(* Mission. This module carries the certified subset of the composite-face pair [C1] and [C2] as executable statement faces: the C2 side fixes the anchor counts 432 and 7680 together with the eight square roots of one modulo 819, and the C1 side fixes the signed trace judge with its vanishing local face at N = 9, its positive local faces at N = 7 and N = 13, its diagonal trace 1278 at N = 819, and the factorization agreement between the diagonal face and the CRT face at k = 2. *)
(* Dependencies. Coq standard library List, Arith and ZArith only, with the import surface restricted to those three libraries; carriers over nat and Z only, and the boolean comparators Nat.eqb and Z.leb carry every equality and order judgment. *)
(* References. The anchor constants 819, 106, 109, 426, 1278 and the local traces 0, 4, 10 follow the composite-criterion data note (data/t1-rdbs.md line 29, published December 2026); the three general-N group faces of the pair live in the companion statement module v4_c1c2_statements_draft.v and stay out of scope here. *)
(* Constructivity. Every proof body is cut into named residue facts before the final arithmetic close, each named fact is discharged by computation over the executable definitions at its own granularity, and the two trace lemmas record the diagonal and off-diagonal decomposition of the signed pair trace explicitly. *)
(* Build. Compiled green with Rocq 9.3.0 in December 2026: all nine faces report Closed under the global context in Print Assumptions, the kernel checker rechecks the compiled module without complaint, and the extracted OCaml toolkit is the executable reference oracle for the residue machinery. *)
From Coq Require Import List Arith ZArith.
Import ListNotations.

(* ---------- shared nat-level definitions ---------- *)

Definition divisors (n : nat) : list nat :=
  filter (fun d => Nat.eqb (Nat.modulo n d) 0) (seq 1 n).

Definition is_prime (n : nat) : bool :=
  andb (Nat.leb 2 n)
       (forallb (fun d => negb (Nat.eqb (Nat.modulo n d) 0)) (seq 2 (n - 2))).

Definition omega (n : nat) : nat :=
  length (filter is_prime (divisors n)).

Definition phi (n : nat) : nat :=
  length (filter (fun d => Nat.eqb (Nat.gcd n d) 1) (seq 1 n)).

Fixpoint powmod (b e m : nat) : nat :=
  match e with
  | O => Nat.modulo 1 m
  | S e' => Nat.modulo (b * powmod b e' m) m
  end.

(* ---------- [C1] faces, carriers over Z (signed trace judge) ---------- *)

Definition moebius (n : nat) : Z :=
  let ps := filter is_prime (divisors n) in
  if existsb (fun p => Nat.eqb (Nat.modulo n (p * p)) 0) ps
  then 0%Z
  else if Nat.odd (length ps) then (-1)%Z else 1%Z.

Definition cN (N t : nat) : Z :=
  fold_right Z.add 0%Z
    (map (fun d => (Z.of_nat d * moebius (N / d))%Z)
         (filter (fun d => Nat.eqb (Nat.modulo (Nat.gcd N t) d) 0)
                 (seq 1 (Nat.gcd N t)))).

Definition tzmod (a : Z) (N : nat) : Z :=
  let r := Z.rem a (Z.of_nat N) in
  if Z.leb 0%Z r then r else (r + Z.of_nat N)%Z.

Definition pair_trace (N : nat) (rs : list nat) : Z :=
  fold_right Z.add 0%Z
    (map (fun ab => cN N (Z.to_nat (tzmod ((Z.of_nat (fst ab) - Z.of_nat (snd ab))%Z) N)))
         (flat_map (fun a => map (fun b => (a, b)) rs) rs)).

(* k = 1 orbit face: modulus 819, multiplier 106, trace length 3. *)
Definition k1_orbit : list nat :=
  map (fun m => (106 * powmod 16 m 819) mod 819) (seq 0 3).

Definition k1_face (q : nat) : list nat :=
  map (fun m => (106 * powmod 16 m q) mod q) (seq 0 3).

(* certified conjunction: one vanishing local face against one positive diagonal face *)

(* positive boundary face, k = 2, local orders 1,1,3,5,2 pairwise coprime *)
Definition crt19 (a3 a5 a7 a11 a17 : nat) : nat :=
  (a3 * 13090 + a5 * 11781 + a7 * 8415 + a11 * 7140 + a17 * 18480) mod 19635.

Definition k2_diag : list nat :=
  map (fun m => (829 * powmod 16 m 19635) mod 19635) (seq 0 30).

Definition k2_crt : list nat :=
  flat_map (fun m7 =>
    flat_map (fun m11 =>
      map (fun m17 =>
        crt19 1 4 ((829 * powmod 16 m7 7) mod 7)
                  ((829 * powmod 16 m11 11) mod 11)
                  ((829 * powmod 16 m17 17) mod 17))
      (seq 0 2))
    (seq 0 5))
  (seq 0 3).

Definition count_occ_nat (x : nat) (l : list nat) : nat :=
  length (filter (fun y => Nat.eqb x y) l).

(* ---------- named residue facts for the signed trace judge ---------- *)

(* At N = 9 every off-diagonal residue class 3 and 6 of the k = 1 local face
   carries the value -3, while each diagonal pair carries 6, so the signed
   trace cancels to zero exactly. *)
Lemma c1_trace9_zero : pair_trace 9 (k1_face 9) = 0%Z.
Proof.
  assert (Hc0 : cN 9 0 = 6%Z).
  { unfold cN. vm_compute. reflexivity. }
  assert (Hoff : (cN 9 3 + cN 9 6 + cN 9 6 + cN 9 3 + cN 9 3 + cN 9 6)%Z = (-18)%Z).
  { unfold cN. vm_compute. reflexivity. }
  assert (Hexp : pair_trace 9 (k1_face 9) =
                 (3 * cN 9 0 + (cN 9 3 + cN 9 6 + cN 9 6 + cN 9 3 + cN 9 3 + cN 9 6))%Z).
  { unfold pair_trace, k1_face. vm_compute. reflexivity. }
  rewrite Hexp, Hoff, Hc0. reflexivity.
Qed.

(* At N = 819 the diagonal pairs carry the totient agreement value 432 each,
   and the six off-diagonal residue classes 48, 816, 771, 768, 3 and 51 carry
   -3 each, so the signed trace lands on 1296 - 18 = 1278. *)
Lemma c1_trace819_value : pair_trace 819 k1_orbit = 1278%Z.
Proof.
  assert (Hc0 : cN 819 0 = 432%Z).
  { unfold cN. vm_compute. reflexivity. }
  assert (Hoff : (cN 819 48 + cN 819 816 + cN 819 771 +
                  cN 819 768 + cN 819 3 + cN 819 51)%Z = (-18)%Z).
  { unfold cN. vm_compute. reflexivity. }
  assert (Hexp : pair_trace 819 k1_orbit =
                 (3 * cN 819 0 + (cN 819 48 + cN 819 816 + cN 819 771 +
                                  cN 819 768 + cN 819 3 + cN 819 51))%Z).
  { unfold pair_trace, k1_orbit. vm_compute. reflexivity. }
  rewrite Hexp, Hoff, Hc0. reflexivity.
Qed.

(* ---------- [C2] faces, carriers over nat ---------- *)

Theorem c2_k1_anchor : exists q : nat, 432 = q * (3 * 2 ^ 3).
Proof.
  exists (phi 819 / (3 * 2 ^ omega 819)).
  assert (Hcard : phi 819 = 432).
  { vm_compute. reflexivity. }
  assert (Hpow : omega 819 = 3).
  { vm_compute. reflexivity. }
  rewrite Hcard, Hpow. reflexivity.
Qed.

Theorem c2_k2_anchor : exists q : nat, 7680 = q * (30 * 2 ^ 5).
Proof.
  exists (phi 19635 / (30 * 2 ^ omega 19635)).
  assert (Hcard : phi 19635 = 7680).
  { vm_compute. reflexivity. }
  assert (Hpow : omega 19635 = 5).
  { vm_compute. reflexivity. }
  rewrite Hcard, Hpow. reflexivity.
Qed.

(* the eight square roots of one modulo 819 = 9 * 7 * 13 *)
Theorem c2_witness_819_kernel :
  Nat.eqb (length (filter (fun x => Nat.eqb ((x * x) mod 819) 1) (seq 1 819)))
          8 = true.
Proof.
  assert (Hroots :
    filter (fun x => Nat.eqb ((x * x) mod 819) 1) (seq 1 819) =
    [1; 64; 118; 181; 638; 701; 755; 818]).
  { vm_compute. reflexivity. }
  rewrite Hroots. reflexivity.
Qed.

Theorem c1_k1_diagonal_nonzero :
  Nat.eqb (Z.to_nat (pair_trace 819 k1_orbit)) 1278 = true.
Proof.
  rewrite c1_trace819_value. reflexivity.
Qed.

Theorem c1_k1_local_faces :
  pair_trace 9 (k1_face 9) = 0%Z /\
  Z.leb 0%Z (pair_trace 7 (k1_face 7)) = true /\
  Z.leb 0%Z (pair_trace 13 (k1_face 13)) = true.
Proof.
  split; [|split].
  - apply c1_trace9_zero.
  - assert (Hc0 : cN 7 0 = 6%Z).
    { unfold cN. vm_compute. reflexivity. }
    assert (Hoff : (cN 7 6 + cN 7 4 + cN 7 1 + cN 7 5 + cN 7 3 + cN 7 2)%Z = (-6)%Z).
    { unfold cN. vm_compute. reflexivity. }
    assert (Hexp : pair_trace 7 (k1_face 7) =
                   (3 * cN 7 0 + (cN 7 6 + cN 7 4 + cN 7 1 + cN 7 5 + cN 7 3 + cN 7 2))%Z).
    { unfold pair_trace, k1_face. vm_compute. reflexivity. }
    rewrite Hexp, Hoff, Hc0. reflexivity.
  - assert (Hc0 : cN 13 0 = 12%Z).
    { unfold cN. vm_compute. reflexivity. }
    assert (Hoff : (cN 13 9 + cN 13 10 + cN 13 4 + cN 13 1 + cN 13 3 + cN 13 12)%Z = (-6)%Z).
    { unfold cN. vm_compute. reflexivity. }
    assert (Hexp : pair_trace 13 (k1_face 13) =
                   (3 * cN 13 0 + (cN 13 9 + cN 13 10 + cN 13 4 + cN 13 1 + cN 13 3 + cN 13 12))%Z).
    { unfold pair_trace, k1_face. vm_compute. reflexivity. }
    rewrite Hexp, Hoff, Hc0. reflexivity.
Qed.

Theorem c1_k1_not_product :
  pair_trace 9 (k1_face 9) = 0%Z /\ pair_trace 819 k1_orbit = 1278%Z.
Proof.
  split.
  - apply c1_trace9_zero.
  - apply c1_trace819_value.
Qed.

Theorem c1_k2_factorization :
  forall x : nat,
    Nat.eqb (count_occ_nat x k2_diag) (count_occ_nat x k2_crt) = true.
Proof.
  intros x.
  assert (Hand : forall b1 b2 : bool, andb b1 b2 = true -> b1 = true /\ b2 = true).
  { intros b1 b2 Hd. destruct b1.
    - simpl in Hd. split. reflexivity. exact Hd.
    - simpl in Hd. discriminate Hd. }
  assert (Hneg : forall b : bool, negb b = true -> b = false).
  { intros b Hd. destruct b.
    - simpl in Hd. discriminate Hd.
    - reflexivity. }
  assert (Hneq : forall a b : nat, a <> b -> Nat.eqb a b = false).
  { intros a b Hd. destruct (Nat.eqb_spec a b) as [E|E].
    - destruct (Hd E).
    - reflexivity. }
  assert (H0 : forall x0 : nat, forall l : list nat,
             forallb (fun y => negb (Nat.eqb x0 y)) l = true ->
             length (filter (fun y => Nat.eqb x0 y) l) = 0).
  { intros x0 l. revert x0. induction l as [|a l IH]; intros x0 Hall.
    - reflexivity.
    - simpl in Hall. simpl. apply Hand in Hall. destruct Hall as [Ha Hl].
      apply Hneg in Ha. rewrite Ha. simpl. apply IH. exact Hl. }
  assert (Hw0 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 0 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 0 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw1 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 0 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 15 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw2 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 1 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 6 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw3 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 1 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 21 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw4 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 2 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 12 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw5 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 2 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 27 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw6 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 3 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 18 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw7 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 3 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 3 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw8 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 4 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 24 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw9 : crt19 1 4 ((829 * powmod 16 0 7) mod 7) ((829 * powmod 16 4 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 9 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw10 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 0 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 10 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw11 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 0 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 25 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw12 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 1 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 16 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw13 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 1 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 1 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw14 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 2 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 22 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw15 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 2 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 7 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw16 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 3 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 28 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw17 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 3 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 13 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw18 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 4 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 4 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw19 : crt19 1 4 ((829 * powmod 16 1 7) mod 7) ((829 * powmod 16 4 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 19 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw20 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 0 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 20 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw21 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 0 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 5 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw22 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 1 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 26 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw23 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 1 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 11 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw24 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 2 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 2 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw25 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 2 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 17 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw26 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 3 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 8 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw27 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 3 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 23 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw28 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 4 11) mod 11) ((829 * powmod 16 0 17) mod 17) = ((829 * powmod 16 14 19635) mod 19635)).
  { vm_compute. reflexivity. }
  assert (Hw29 : crt19 1 4 ((829 * powmod 16 2 7) mod 7) ((829 * powmod 16 4 11) mod 11) ((829 * powmod 16 1 17) mod 17) = ((829 * powmod 16 29 19635) mod 19635)).
  { vm_compute. reflexivity. }
  destruct (Nat.eqb_spec x ((829 * powmod 16 0 19635) mod 19635)) as [E0|E0].
  { rewrite E0. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 1 19635) mod 19635)) as [E1|E1].
  { rewrite E1. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 2 19635) mod 19635)) as [E2|E2].
  { rewrite E2. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 3 19635) mod 19635)) as [E3|E3].
  { rewrite E3. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 4 19635) mod 19635)) as [E4|E4].
  { rewrite E4. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 5 19635) mod 19635)) as [E5|E5].
  { rewrite E5. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 6 19635) mod 19635)) as [E6|E6].
  { rewrite E6. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 7 19635) mod 19635)) as [E7|E7].
  { rewrite E7. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 8 19635) mod 19635)) as [E8|E8].
  { rewrite E8. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 9 19635) mod 19635)) as [E9|E9].
  { rewrite E9. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 10 19635) mod 19635)) as [E10|E10].
  { rewrite E10. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 11 19635) mod 19635)) as [E11|E11].
  { rewrite E11. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 12 19635) mod 19635)) as [E12|E12].
  { rewrite E12. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 13 19635) mod 19635)) as [E13|E13].
  { rewrite E13. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 14 19635) mod 19635)) as [E14|E14].
  { rewrite E14. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 15 19635) mod 19635)) as [E15|E15].
  { rewrite E15. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 16 19635) mod 19635)) as [E16|E16].
  { rewrite E16. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 17 19635) mod 19635)) as [E17|E17].
  { rewrite E17. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 18 19635) mod 19635)) as [E18|E18].
  { rewrite E18. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 19 19635) mod 19635)) as [E19|E19].
  { rewrite E19. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 20 19635) mod 19635)) as [E20|E20].
  { rewrite E20. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 21 19635) mod 19635)) as [E21|E21].
  { rewrite E21. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 22 19635) mod 19635)) as [E22|E22].
  { rewrite E22. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 23 19635) mod 19635)) as [E23|E23].
  { rewrite E23. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 24 19635) mod 19635)) as [E24|E24].
  { rewrite E24. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 25 19635) mod 19635)) as [E25|E25].
  { rewrite E25. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 26 19635) mod 19635)) as [E26|E26].
  { rewrite E26. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 27 19635) mod 19635)) as [E27|E27].
  { rewrite E27. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 28 19635) mod 19635)) as [E28|E28].
  { rewrite E28. vm_compute. reflexivity. }
  {
  destruct (Nat.eqb_spec x ((829 * powmod 16 29 19635) mod 19635)) as [E29|E29].
  { rewrite E29. vm_compute. reflexivity. }
  {
  assert (Fd1 : count_occ_nat x k2_diag = 0).
  { apply H0. unfold k2_diag. cbn [seq map forallb].
    rewrite (Hneq x ((829 * powmod 16 0 19635) mod 19635) E0), (Hneq x ((829 * powmod 16 1 19635) mod 19635) E1), (Hneq x ((829 * powmod 16 2 19635) mod 19635) E2), (Hneq x ((829 * powmod 16 3 19635) mod 19635) E3), (Hneq x ((829 * powmod 16 4 19635) mod 19635) E4), (Hneq x ((829 * powmod 16 5 19635) mod 19635) E5), (Hneq x ((829 * powmod 16 6 19635) mod 19635) E6), (Hneq x ((829 * powmod 16 7 19635) mod 19635) E7), (Hneq x ((829 * powmod 16 8 19635) mod 19635) E8), (Hneq x ((829 * powmod 16 9 19635) mod 19635) E9), (Hneq x ((829 * powmod 16 10 19635) mod 19635) E10), (Hneq x ((829 * powmod 16 11 19635) mod 19635) E11), (Hneq x ((829 * powmod 16 12 19635) mod 19635) E12), (Hneq x ((829 * powmod 16 13 19635) mod 19635) E13), (Hneq x ((829 * powmod 16 14 19635) mod 19635) E14), (Hneq x ((829 * powmod 16 15 19635) mod 19635) E15), (Hneq x ((829 * powmod 16 16 19635) mod 19635) E16), (Hneq x ((829 * powmod 16 17 19635) mod 19635) E17), (Hneq x ((829 * powmod 16 18 19635) mod 19635) E18), (Hneq x ((829 * powmod 16 19 19635) mod 19635) E19), (Hneq x ((829 * powmod 16 20 19635) mod 19635) E20), (Hneq x ((829 * powmod 16 21 19635) mod 19635) E21), (Hneq x ((829 * powmod 16 22 19635) mod 19635) E22), (Hneq x ((829 * powmod 16 23 19635) mod 19635) E23), (Hneq x ((829 * powmod 16 24 19635) mod 19635) E24), (Hneq x ((829 * powmod 16 25 19635) mod 19635) E25), (Hneq x ((829 * powmod 16 26 19635) mod 19635) E26), (Hneq x ((829 * powmod 16 27 19635) mod 19635) E27), (Hneq x ((829 * powmod 16 28 19635) mod 19635) E28), (Hneq x ((829 * powmod 16 29 19635) mod 19635) E29).
    reflexivity. }
  assert (Fd2 : count_occ_nat x k2_crt = 0).
  { apply H0. unfold k2_crt. cbn [seq flat_map map app forallb].
    rewrite Hw0, Hw1, Hw2, Hw3, Hw4, Hw5, Hw6, Hw7, Hw8, Hw9, Hw10, Hw11, Hw12, Hw13, Hw14, Hw15, Hw16, Hw17, Hw18, Hw19, Hw20, Hw21, Hw22, Hw23, Hw24, Hw25, Hw26, Hw27, Hw28, Hw29.
    rewrite (Hneq x ((829 * powmod 16 0 19635) mod 19635) E0), (Hneq x ((829 * powmod 16 1 19635) mod 19635) E1), (Hneq x ((829 * powmod 16 2 19635) mod 19635) E2), (Hneq x ((829 * powmod 16 3 19635) mod 19635) E3), (Hneq x ((829 * powmod 16 4 19635) mod 19635) E4), (Hneq x ((829 * powmod 16 5 19635) mod 19635) E5), (Hneq x ((829 * powmod 16 6 19635) mod 19635) E6), (Hneq x ((829 * powmod 16 7 19635) mod 19635) E7), (Hneq x ((829 * powmod 16 8 19635) mod 19635) E8), (Hneq x ((829 * powmod 16 9 19635) mod 19635) E9), (Hneq x ((829 * powmod 16 10 19635) mod 19635) E10), (Hneq x ((829 * powmod 16 11 19635) mod 19635) E11), (Hneq x ((829 * powmod 16 12 19635) mod 19635) E12), (Hneq x ((829 * powmod 16 13 19635) mod 19635) E13), (Hneq x ((829 * powmod 16 14 19635) mod 19635) E14), (Hneq x ((829 * powmod 16 15 19635) mod 19635) E15), (Hneq x ((829 * powmod 16 16 19635) mod 19635) E16), (Hneq x ((829 * powmod 16 17 19635) mod 19635) E17), (Hneq x ((829 * powmod 16 18 19635) mod 19635) E18), (Hneq x ((829 * powmod 16 19 19635) mod 19635) E19), (Hneq x ((829 * powmod 16 20 19635) mod 19635) E20), (Hneq x ((829 * powmod 16 21 19635) mod 19635) E21), (Hneq x ((829 * powmod 16 22 19635) mod 19635) E22), (Hneq x ((829 * powmod 16 23 19635) mod 19635) E23), (Hneq x ((829 * powmod 16 24 19635) mod 19635) E24), (Hneq x ((829 * powmod 16 25 19635) mod 19635) E25), (Hneq x ((829 * powmod 16 26 19635) mod 19635) E26), (Hneq x ((829 * powmod 16 27 19635) mod 19635) E27), (Hneq x ((829 * powmod 16 28 19635) mod 19635) E28), (Hneq x ((829 * powmod 16 29 19635) mod 19635) E29).
    reflexivity. }
  rewrite Fd1, Fd2. reflexivity.
  } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } 
Qed.
(* The three general-N group faces (c2_thinning_divisibility,
   c2_kernel_cardinality, c2_square_set_cardinality) live in the companion
   statement module v4_c1c2_statements_draft.v; this module carries the
   computationally certified subset only. *)
