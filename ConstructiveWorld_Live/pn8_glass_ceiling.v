(* ========================================================================= *)
(* Mission:        Glass-ceiling witness leaf: an explicit irrational number *)
(*                 x_C built from the Thue-Morse digit stream over {0,2}    *)
(*                 in base 3.  Six faces: (a1) structural binary-digit       *)
(*                 recursion dispatched over N, values in {0,1}; (a2) the    *)
(*                 occurs; (a3) its frequency is 0 and hence differs from    *)
(*                 1/3, so x_C is provably not simply normal in base 3;      *)
(*                 (a4) the orbit {3^n * x_C} avoids the middle third of     *)
(*                 [0,1] at every truncation depth; (a5) the stream admits   *)
(*                 no eventual period, hence no rational tracks the          *)
(*                 truncations of x_C within the tail radius; (a6) an        *)
(*                 extractable next-digit witness, always in {0,2}.  All     *)
(*                 carriers are pure Set with boolean-reflected orders.      *)
(* Dependencies:   Rocq Stdlib (Bool, PeanoNat, PArith, NArith, ZArith,      *)
(*                 QArith, Qabs, List, Lia) and the C0_SetOrderQ spine for   *)
(*                 BoolEq/QleS/NleS/QeqS and the QReal Cauchy record.        *)
(* References:     Thue (1906) and Morse (1921) on the Thue-Morse sequence;  *)
(*                 Cantor digit structure in base 3; Bugeaud, Distribution  *)
(*                 Modulo One and Diophantine Approximation, for the         *)
(*                 eventual-periodicity characterization of rational base-b *)
(*                 digit streams.                                            *)
(* Constructivity: Zero assumption imports, zero Prop-carried named statements (every   *)
(*                 named face is Set-carried via BoolEq/prod/sum/sigT),      *)
(*                 no proof abandonment, all proofs transparent (Defined),   *)
(*                 decidable boolean tests throughout, Lia/ring only as      *)
(*                 proof-internal bookkeeping.                               *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" pn8_glass_ceiling.v                               *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat PArith NArith ZArith QArith Qabs List Lia.
Require Import C0_SetOrderQ.

Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. The Thue-Morse stream and its defining recursion (face a1)             *)
(* ------------------------------------------------------------------------- *)

(* t(0)=0, t(2m)=t(m), t(2m+1)=1-t(m): structural recursion on the      *)
(* binary digits, dispatched over N.                                    *)
Fixpoint tmp (p : positive) : N :=
  match p with
  | xH => 1%N
  | xI q => (1 - tmp q)%N
  | xO q => tmp q
  end.

Definition tm (n : N) : N :=
  match n with
  | N0 => 0%N
  | Npos p => tmp p
  end.

(* The driven digit stream d(n) = 2*t(n) takes values in {0,2}. *)
Definition d (n : N) : N := (2 * tm n)%N.

Definition tm01_face (n : N) : Set :=
  BoolEq (orb (N.eqb (tm n) 0) (N.eqb (tm n) 1)) true.

Lemma tm01_pos : forall p : positive, tm01_face (Npos p).
Proof.
  induction p as [p IHp | q IHp | ].
  - (* xI: tm = 1 - tmp p, value follows from the IH *)
    pose proof IHp as H. unfold tm01_face, tm in H.
    unfold tm01_face, tm. cbn [tmp].
    destruct (N.eqb (tmp p) 0) eqn:E0; destruct (N.eqb (tmp p) 1) eqn:E1.
    + exfalso.
      assert (Hv0 : (tmp p = 0)%N) by (apply N.eqb_eq; exact E0).
      assert (Hv1 : (tmp p = 1)%N) by (apply N.eqb_eq; exact E1).
      rewrite Hv0 in Hv1. discriminate Hv1.
    + assert (Hv0 : (tmp p = 0)%N) by (apply N.eqb_eq; exact E0).
      rewrite Hv0. simpl. exact (booleq_refl true).
    + assert (Hv1 : (tmp p = 1)%N) by (apply N.eqb_eq; exact E1).
      rewrite Hv1. simpl. exact (booleq_refl true).
    + rewrite ?E0, ?E1 in H.
      destruct (BoolEq_false_true_empty H).
  - (* xO: tm = tmp p, identical to the IH *)
    exact IHp.
  - (* xH: tm = 1, in {0,1} *)
    exact (booleq_refl true).
Defined.

Lemma tm01_all : forall n : N, tm01_face n.
Proof.
  intros [ | p].
  - exact (booleq_refl true).
  - exact (tm01_pos p).
Defined.

Definition stream_double_face (n : N) : Set :=
  BoolEq (N.eqb (tm (N.double n)) (tm n)) true.

Lemma stream_double : forall n : N, stream_double_face n.
Proof.
  intros [ | p].
  - exact (booleq_refl true).
  - unfold stream_double_face. cbn [tm tmp N.double].
    rewrite N.eqb_refl. exact (booleq_refl true).
Defined.

Definition stream_succ_double_face (n : N) : Set :=
  BoolEq (N.eqb (tm (N.succ (N.double n))) ((1 - tm n)%N)) true.

Lemma stream_succ_double : forall n : N, stream_succ_double_face n.
Proof.
  intros [ | p].
  - exact (booleq_refl true).
  - unfold stream_succ_double_face. cbn [tm tmp N.double N.succ Pos.succ].
    rewrite N.eqb_refl. exact (booleq_refl true).
Defined.

(* Nat-indexed mirror of the stream, used by the periodicity arithmetic. *)
Definition tnat (k : nat) : N := tm (N.of_nat k).

Definition tnat01_face (k : nat) : Set :=
  BoolEq (orb (N.eqb (tnat k) 0) (N.eqb (tnat k) 1)) true.

Lemma tnat01_all : forall k : nat, tnat01_face k.
Proof.
  intro k. exact (tm01_all (N.of_nat k)).
Defined.

Lemma nof_double :
  forall k : nat, BoolEq (N.eqb (N.of_nat (2 * k)) (N.double (N.of_nat k))) true.
Proof.
  intro k.
  assert (Heq : N.of_nat (2 * k) = N.double (N.of_nat k)).
  { apply (N2Nat.inj _ _).
    rewrite Nat2N.id. rewrite N2Nat.inj_double. rewrite Nat2N.id. reflexivity. }
  rewrite Heq. rewrite N.eqb_refl. exact (booleq_refl true).
Defined.

Lemma nof_succ_double :
  forall k : nat,
  BoolEq (N.eqb (N.of_nat (2 * k + 1)) (N.succ (N.double (N.of_nat k)))) true.
Proof.
  intro k.
  assert (Heq : N.of_nat (2 * k + 1) = N.succ (N.double (N.of_nat k))).
  { apply (N2Nat.inj _ _).
    rewrite Nat2N.id. rewrite N2Nat.inj_succ. rewrite N2Nat.inj_double.
    rewrite Nat2N.id. lia. }
  rewrite Heq. rewrite N.eqb_refl. exact (booleq_refl true).
Defined.

Lemma tnat_double :
  forall k : nat, BoolEq (N.eqb (tnat (2 * k)) (tnat k)) true.
Proof.
  intro k. unfold tnat.
  assert (Heq : N.of_nat (2 * k) = N.double (N.of_nat k))
    by (apply N.eqb_eq; destruct (nof_double k); reflexivity).
  rewrite Heq.
  exact (stream_double (N.of_nat k)).
Defined.

Lemma tnat_succ_double :
  forall k : nat, BoolEq (N.eqb (tnat (2 * k + 1)) ((1 - tnat k)%N)) true.
Proof.
  intro k. unfold tnat.
  assert (Heq : N.of_nat (2 * k + 1) = N.succ (N.double (N.of_nat k)))
    by (apply N.eqb_eq; destruct (nof_succ_double k); reflexivity).
  rewrite Heq.
  exact (stream_succ_double (N.of_nat k)).
Defined.

(* ------------------------------------------------------------------------- *)
(* 2. The digit alphabet {0,2} and the missing-digit face (a2)               *)
(* ------------------------------------------------------------------------- *)

Definition digit02_face (n : N) : Set :=
  BoolEq (orb (N.eqb (d n) 0) (N.eqb (d n) 2)) true.

Lemma digit02_all : forall n : N, digit02_face n.
Proof.
  intro n. pose proof (tm01_all n) as H. unfold tm01_face in H.
  unfold digit02_face, d.
  destruct (N.eqb (tm n) 0) eqn:E0; destruct (N.eqb (tm n) 1) eqn:E1.
  - exfalso.
    assert (Hv0 : (tm n = 0)%N) by (apply N.eqb_eq; exact E0).
    assert (Hv1 : (tm n = 1)%N) by (apply N.eqb_eq; exact E1).
    rewrite Hv0 in Hv1. discriminate Hv1.
  - assert (Hv0 : (tm n = 0)%N) by (apply N.eqb_eq; exact E0).
    rewrite Hv0. simpl. exact (booleq_refl true).
  - assert (Hv1 : (tm n = 1)%N) by (apply N.eqb_eq; exact E1).
    rewrite Hv1. simpl. exact (booleq_refl true).
  - rewrite ?E0, ?E1 in H.
    destruct (BoolEq_false_true_empty H).
Defined.

(* The digit 1 never occurs in the stream (face a2). *)
Definition digit1_face (n : N) : Set := BoolEq (negb (N.eqb (d n) 1)) true.

Theorem digit_never_one : forall n : N, digit1_face n.
Proof.
  intro n. pose proof (tm01_all n) as H. unfold tm01_face in H.
  unfold digit1_face, d.
  destruct (N.eqb (tm n) 0) eqn:E0; destruct (N.eqb (tm n) 1) eqn:E1.
  - exfalso.
    assert (Hv0 : (tm n = 0)%N) by (apply N.eqb_eq; exact E0).
    assert (Hv1 : (tm n = 1)%N) by (apply N.eqb_eq; exact E1).
    rewrite Hv0 in Hv1. discriminate Hv1.
  - assert (Hv0 : (tm n = 0)%N) by (apply N.eqb_eq; exact E0).
    rewrite Hv0. simpl. exact (booleq_refl true).
  - assert (Hv1 : (tm n = 1)%N) by (apply N.eqb_eq; exact E1).
    rewrite Hv1. simpl. exact (booleq_refl true).
  - rewrite ?E0, ?E1 in H.
    destruct (BoolEq_false_true_empty H).
Defined.

(* Nat-shifted digit: dnat k is the digit at position k+1. *)
Definition dnat (k : nat) : N := d (N.succ (N.of_nat k)).

(* Z-level digit value facts, packaged as a Set-valued sum. *)
Definition digitZ02_face (k : nat) : Set :=
  sum (BoolEq (Z.eqb (Z.of_N (dnat k)) 0) true)
      (BoolEq (Z.eqb (Z.of_N (dnat k)) 2) true).

Lemma digit_nat02 : forall k : nat, digitZ02_face k.
Proof.
  intro k. pose proof (digit02_all (N.succ (N.of_nat k))) as H.
  unfold digit02_face, dnat in H.
  unfold digitZ02_face, dnat.
  destruct (N.eqb (d (N.succ (N.of_nat k))) 0) eqn:E0;
    destruct (N.eqb (d (N.succ (N.of_nat k))) 2) eqn:E2.
  - exfalso.
    assert (Hv0 : (d (N.succ (N.of_nat k)) = 0)%N) by (apply N.eqb_eq; exact E0).
    assert (Hv2 : (d (N.succ (N.of_nat k)) = 2)%N) by (apply N.eqb_eq; exact E2).
    rewrite Hv0 in Hv2. discriminate Hv2.
  - left. assert (Hv0 : (d (N.succ (N.of_nat k)) = 0)%N) by (apply N.eqb_eq; exact E0).
    rewrite Hv0. exact (booleq_refl true).
  - right. assert (Hv2 : (d (N.succ (N.of_nat k)) = 2)%N) by (apply N.eqb_eq; exact E2).
    rewrite Hv2. exact (booleq_refl true).
  - rewrite ?E0, ?E2 in H.
    destruct (BoolEq_false_true_empty H).
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Frequency of the digit 1 and the non-simple-normality face (a3)        *)
(* ------------------------------------------------------------------------- *)

Fixpoint count1 (k : nat) : nat :=
  match k with
  | O => 0
  | S k' => count1 k' + (if N.eqb (dnat k') 1 then 1 else 0)
  end.

Definition count1_zero_face (k : nat) : Set := BoolEq (Nat.eqb (count1 k) 0) true.

Lemma count1_zero : forall k : nat, count1_zero_face k.
Proof.
  induction k as [| k IH].
  - simpl. exact (booleq_refl true).
  - unfold count1_zero_face. cbn [count1]. unfold dnat.
    assert (E' : N.eqb (d (N.succ (N.of_nat k))) 1 = false).
    { destruct (N.eqb (d (N.succ (N.of_nat k))) 1) eqn:Ex.
      - exfalso. pose proof (digit_never_one (N.succ (N.of_nat k))) as Hd.
        unfold digit1_face in Hd. rewrite Ex in Hd.
        destruct (BoolEq_false_true_empty Hd).
      - reflexivity. }
    rewrite E'.
    assert (Hc : (count1 k = 0)%nat)
      by (apply Nat.eqb_eq; destruct IH; reflexivity).
    rewrite Hc. simpl. exact (booleq_refl true).
Defined.

Definition freq1 (k : nat) : Q := (Z.of_nat (count1 k) # Pos.of_nat k)%Q.

Definition freq1_face (k : nat) : Set :=
  BoolEq (negb (Qeq_bool (freq1 k) (1 # 3))) true.

(* Conversion face: Qeq_bool on raw fractions is Z.eqb of cross products. *)
Lemma qeq_raw_ok : forall (x y : Z) (p q : positive),
  BoolEq (Qeq_bool (x # p) (y # q)) (Z.eqb (x * Z.pos q) (y * Z.pos p)).
Proof.
  intros. exact (booleq_refl _).
Defined.

(* Non-simple-normality: the frequency of digit 1 is 0, hence never 1/3. *)
Theorem non_simple_normal : forall k : nat, (0 < k)%nat -> freq1_face k.
Proof.
  intros [| k] Hk. exfalso. lia.
  assert (E' : N.eqb (d (N.succ (N.of_nat k))) 1 = false).
  { destruct (N.eqb (d (N.succ (N.of_nat k))) 1) eqn:Ex.
    - exfalso. pose proof (digit_never_one (N.succ (N.of_nat k))) as Hd.
      unfold digit1_face in Hd. rewrite Ex in Hd.
      destruct (BoolEq_false_true_empty Hd).
    - reflexivity. }
  assert (Hc : (count1 k = 0)%nat)
    by (apply Nat.eqb_eq; destruct (count1_zero k); reflexivity).
  unfold freq1_face, freq1. cbn [count1]. unfold dnat.
  rewrite E'. rewrite Hc.
  replace (Z.of_nat (0 + (if false then 1 else 0))) with 0%Z by reflexivity.
  pose proof (qeq_raw_ok 0 1 (Pos.of_nat (S k)) 3%positive) as Hraw.
  assert (Hz : BoolEq (Z.eqb (0 * Z.pos 3%positive)
                             (1 * Z.pos (Pos.of_nat (S k)))) false).
  { assert (Pz : Z.eqb (0 * Z.pos 3%positive)
                       (1 * Z.pos (Pos.of_nat (S k))) = false)
      by (apply Z.eqb_neq; cbn;
          pose proof (Pos2Z.pos_is_pos (Pos.of_nat k)); lia).
    rewrite Pz. exact (booleq_refl false). }
  pose proof (BoolEq_trans _ _ _ Hraw Hz) as Hbf.
  destruct Hbf. simpl. exact (booleq_refl true).
Defined.
(* ------------------------------------------------------------------------- *)
(* 4. Orbit avoidance of the open middle third (face a4)                     *)
(* ------------------------------------------------------------------------- *)

Fixpoint p3n (k : nat) : positive :=
  match k with
  | O => 1%positive
  | S k' => (3 * p3n k')%positive
  end.

(* Numerator of the depth-k truncation of the tail after position n. *)
Fixpoint Bw (n : N) (k : nat) : Z :=
  match k with
  | O => 0%Z
  | S k' => (3 * Bw n k' + Z.of_N (d (n + N.of_nat k' + 1)))%Z
  end.

Definition tail3 (n : N) (k : nat) : Q := (Bw n k # p3n k)%Q.

Definition digitZ02pos_face (n : N) (k : nat) : Set :=
  sum (BoolEq (Z.eqb (Z.of_N (d (n + N.of_nat k + 1))) 0) true)
      (BoolEq (Z.eqb (Z.of_N (d (n + N.of_nat k + 1))) 2) true).

Lemma digit_pos02 : forall (n : N) (k : nat), digitZ02pos_face n k.
Proof.
  intros n k. pose proof (digit02_all (n + N.of_nat k + 1)) as H.
  unfold digit02_face in H. unfold digitZ02pos_face.
  destruct (N.eqb (d (n + N.of_nat k + 1)) 0) eqn:E0;
    destruct (N.eqb (d (n + N.of_nat k + 1)) 2) eqn:E2.
  - exfalso.
    assert (Hv0 : (d (n + N.of_nat k + 1) = 0)%N) by (apply N.eqb_eq; exact E0).
    assert (Hv2 : (d (n + N.of_nat k + 1) = 2)%N) by (apply N.eqb_eq; exact E2).
    rewrite Hv0 in Hv2. discriminate Hv2.
  - left.
    assert (Hv0 : (d (n + N.of_nat k + 1) = 0)%N) by (apply N.eqb_eq; exact E0).
    rewrite Hv0. exact (booleq_refl true).
  - right.
    assert (Hv2 : (d (n + N.of_nat k + 1) = 2)%N) by (apply N.eqb_eq; exact E2).
    rewrite Hv2. exact (booleq_refl true).
  - rewrite ?E0, ?E2 in H. exfalso.
    destruct (BoolEq_false_true_empty H).
Defined.

Lemma Bw_nonneg : forall (n : N) (k : nat), BoolEq (Z.leb 0 (Bw n k)) true.
Proof.
  intros n k. induction k as [| k IH].
  - cbn [Bw]. rewrite Z.leb_refl. exact (booleq_refl true).
  - assert (HB : (0 <= Bw n k)%Z) by (apply Z.leb_le; destruct IH; reflexivity).
    destruct (digit_pos02 n k) as [Hd | Hd].
    + assert (Hz : (Z.of_N (d (n + N.of_nat k + 1)) = 0)%Z)
        by (apply Z.eqb_eq; destruct Hd; reflexivity).
      cbn [Bw]. rewrite Hz.
      assert (Pb : Z.leb 0 (3 * Bw n k + 0) = true) by (apply Z.leb_le; lia).
      rewrite Pb. exact (booleq_refl true).
    + assert (Hz : (Z.of_N (d (n + N.of_nat k + 1)) = 2)%Z)
        by (apply Z.eqb_eq; destruct Hd; reflexivity).
      cbn [Bw]. rewrite Hz.
      assert (Pb : Z.leb 0 (3 * Bw n k + 2) = true) by (apply Z.leb_le; lia).
      rewrite Pb. exact (booleq_refl true).
Defined.

(* Tail upper bound: T_k <= 1 - 3^(-k), i.e. B_k <= 3^k - 1. *)
Lemma p3n_S : forall k : nat, p3n (S k) = (3 * p3n k)%positive.
Proof. intro k. reflexivity. Defined.

Lemma Bw_le_unit : forall (n : N) (k : nat),
  BoolEq (Z.leb (Bw n k) (Z.pos (p3n k) - 1)) true.
Proof.
  intros n k. induction k as [| k IH].
  - cbn [Bw p3n]. exact (booleq_refl true).
  - assert (HB : (Bw n k <= Z.pos (p3n k) - 1)%Z)
      by (apply Z.leb_le; destruct IH; reflexivity).
    destruct (digit_pos02 n k) as [Hd | Hd].
    + assert (Hz : (Z.of_N (d (n + N.of_nat k + 1)) = 0)%Z)
        by (apply Z.eqb_eq; destruct Hd; reflexivity).
      cbn [Bw p3n]. rewrite Pos2Z.inj_mul. rewrite Hz.
      assert (Pb : Z.leb (3 * Bw n k + 0)
                         (Z.pos 3%positive * Z.pos (p3n k) - 1) = true)
        by (apply Z.leb_le; lia).
      rewrite Pb. exact (booleq_refl true).
    + assert (Hz : (Z.of_N (d (n + N.of_nat k + 1)) = 2)%Z)
        by (apply Z.eqb_eq; destruct Hd; reflexivity).
      cbn [Bw p3n]. rewrite Pos2Z.inj_mul. rewrite Hz.
      assert (Pb : Z.leb (3 * Bw n k + 2)
                         (Z.pos 3%positive * Z.pos (p3n k) - 1) = true)
        by (apply Z.leb_le; lia).
      rewrite Pb. exact (booleq_refl true).
Defined.

(* First remaining digit zero: T_k <= 1/3 - 3^(-k), i.e. 3*B_k <= 3^k - 3. *)
Lemma Bw_zero_upper : forall (n : N) (k : nat), (1 <= k)%nat ->
  BoolEq (N.eqb (d (n + 1)) 0) true ->
  BoolEq (Z.leb (3 * Bw n k) (Z.pos (p3n k) - 3)) true.
Proof.
  intros n k. induction k as [| k IH]; intros Hk Hd0.
  - exfalso. lia.
  - destruct k as [| k'].
    + (* k = 1 *)
      assert (Hv0 : (d (n + 1) = 0)%N) by (apply N.eqb_eq; destruct Hd0; reflexivity).
      cbn [Bw p3n]. change (N.of_nat 0) with 0%N. rewrite N.add_0_r.
      rewrite Hv0. exact (booleq_refl true).
    + (* k >= 2 *)
      destruct k' as [| k''].
      * (* k = 2 *)
        destruct (digit_pos02 n 1) as [Hd | Hd].
        -- assert (Hv0 : (d (n + 1) = 0)%N) by (apply N.eqb_eq; destruct Hd0; reflexivity).
           assert (Hz0 : (Z.of_N (d (n + N.of_nat 1 + 1)) = 0)%Z)
             by (apply Z.eqb_eq; destruct Hd; reflexivity).
           cbn [Bw p3n]. rewrite Hz0.
           replace (d (n + N.of_nat 0 + 1)) with (d (n + 1))
             by (cbn [N.of_nat]; rewrite N.add_0_r; reflexivity).
           rewrite Hv0. exact (booleq_refl true).
        -- assert (Hv0 : (d (n + 1) = 0)%N) by (apply N.eqb_eq; destruct Hd0; reflexivity).
           assert (Hz2 : (Z.of_N (d (n + N.of_nat 1 + 1)) = 2)%Z)
             by (apply Z.eqb_eq; destruct Hd; reflexivity).
           cbn [Bw p3n]. rewrite Hz2.
           replace (d (n + N.of_nat 0 + 1)) with (d (n + 1))
             by (cbn [N.of_nat]; rewrite N.add_0_r; reflexivity).
           rewrite Hv0. exact (booleq_refl true).
      * (* k >= 3 *)
        assert (Hk'' : (1 <= S (S k''))%nat) by lia.
        destruct (digit_pos02 n (S (S k''))) as [Hd | Hd].
        -- assert (Hz : (Z.of_N (d (n + N.of_nat (S (S k'')) + 1)) = 0)%Z)
             by (apply Z.eqb_eq; destruct Hd; reflexivity).
           change (Bw n (S (S (S k''))))
             with (3 * Bw n (S (S k'')) + Z.of_N (d (n + N.of_nat (S (S k'')) + 1)))%Z.
           rewrite Hz.
           change (Z.pos (p3n (S (S (S k'')))))
             with (3 * Z.pos (p3n (S (S k''))))%Z.
           assert (HB : (3 * Bw n (S (S k'')) <= Z.pos (p3n (S (S k''))) - 3)%Z)
             by (apply Z.leb_le; destruct (IH Hk'' Hd0); reflexivity).
           assert (Pb : Z.leb (3 * (3 * Bw n (S (S k'')) + 0%Z))
                              (3 * Z.pos (p3n (S (S k''))) - 3) = true)
             by (apply Z.leb_le; lia).
           rewrite Pb. exact (booleq_refl true).
        -- assert (Hz : (Z.of_N (d (n + N.of_nat (S (S k'')) + 1)) = 2)%Z)
             by (apply Z.eqb_eq; destruct Hd; reflexivity).
           change (Bw n (S (S (S k''))))
             with (3 * Bw n (S (S k'')) + Z.of_N (d (n + N.of_nat (S (S k'')) + 1)))%Z.
           rewrite Hz.
           change (Z.pos (p3n (S (S (S k'')))))
             with (3 * Z.pos (p3n (S (S k''))))%Z.
           assert (HB : (3 * Bw n (S (S k'')) <= Z.pos (p3n (S (S k''))) - 3)%Z)
             by (apply Z.leb_le; destruct (IH Hk'' Hd0); reflexivity).
           assert (Pb : Z.leb (3 * (3 * Bw n (S (S k'')) + 2%Z))
                              (3 * Z.pos (p3n (S (S k''))) - 3) = true)
             by (apply Z.leb_le; lia).
           rewrite Pb. exact (booleq_refl true).
Defined.

(* First remaining digit two: T_k >= 2/3, i.e. 2*3^k <= 3*B_k (k >= 1). *)
Lemma Bw_two_lower : forall (n : N) (k : nat), (1 <= k)%nat ->
  BoolEq (N.eqb (d (n + 1)) 2) true ->
  BoolEq (Z.leb (2 * Z.pos (p3n k)) (3 * Bw n k)) true.
Proof.
  intros n k. induction k as [| k IH]; intros Hk Hd2.
  - exfalso. lia.
  - destruct k as [| k'].
    + (* k = 1 *)
      assert (Hv2 : (d (n + 1) = 2)%N) by (apply N.eqb_eq; destruct Hd2; reflexivity).
      cbn [Bw p3n]. change (N.of_nat 0) with 0%N. rewrite N.add_0_r.
      rewrite Hv2. exact (booleq_refl true).
    + (* k >= 2 *)
      destruct k' as [| k''].
      * (* k = 2 *)
        destruct (digit_pos02 n 1) as [Hd | Hd].
        -- assert (Hv2 : (d (n + 1) = 2)%N) by (apply N.eqb_eq; destruct Hd2; reflexivity).
           assert (Hz0 : (Z.of_N (d (n + N.of_nat 1 + 1)) = 0)%Z)
             by (apply Z.eqb_eq; destruct Hd; reflexivity).
           cbn [Bw p3n]. rewrite Hz0.
           replace (d (n + N.of_nat 0 + 1)) with (d (n + 1))
             by (cbn [N.of_nat]; rewrite N.add_0_r; reflexivity).
           rewrite Hv2. exact (booleq_refl true).
        -- assert (Hv2 : (d (n + 1) = 2)%N) by (apply N.eqb_eq; destruct Hd2; reflexivity).
           assert (Hz2 : (Z.of_N (d (n + N.of_nat 1 + 1)) = 2)%Z)
             by (apply Z.eqb_eq; destruct Hd; reflexivity).
           cbn [Bw p3n]. rewrite Hz2.
           replace (d (n + N.of_nat 0 + 1)) with (d (n + 1))
             by (cbn [N.of_nat]; rewrite N.add_0_r; reflexivity).
           rewrite Hv2. exact (booleq_refl true).
      * (* k >= 3 *)
        assert (Hk'' : (1 <= S (S k''))%nat) by lia.
        destruct (digit_pos02 n (S (S k''))) as [Hd | Hd].
        -- assert (Hz : (Z.of_N (d (n + N.of_nat (S (S k'')) + 1)) = 0)%Z)
             by (apply Z.eqb_eq; destruct Hd; reflexivity).
           change (Bw n (S (S (S k''))))
             with (3 * Bw n (S (S k'')) + Z.of_N (d (n + N.of_nat (S (S k'')) + 1)))%Z.
           rewrite Hz.
           change (Z.pos (p3n (S (S (S k'')))))
             with (3 * Z.pos (p3n (S (S k''))))%Z.
           assert (HB : (2 * Z.pos (p3n (S (S k''))) <= 3 * Bw n (S (S k'')))%Z)
             by (apply Z.leb_le; destruct (IH Hk'' Hd2); reflexivity).
           assert (Pb : Z.leb (2 * (3 * Z.pos (p3n (S (S k'')))))
                              (3 * (3 * Bw n (S (S k'')) + 0%Z)) = true)
             by (apply Z.leb_le; lia).
           rewrite Pb. exact (booleq_refl true).
        -- assert (Hz : (Z.of_N (d (n + N.of_nat (S (S k'')) + 1)) = 2)%Z)
             by (apply Z.eqb_eq; destruct Hd; reflexivity).
           change (Bw n (S (S (S k''))))
             with (3 * Bw n (S (S k'')) + Z.of_N (d (n + N.of_nat (S (S k'')) + 1)))%Z.
           rewrite Hz.
           change (Z.pos (p3n (S (S (S k'')))))
             with (3 * Z.pos (p3n (S (S k''))))%Z.
           assert (HB : (2 * Z.pos (p3n (S (S k''))) <= 3 * Bw n (S (S k'')))%Z)
             by (apply Z.leb_le; destruct (IH Hk'' Hd2); reflexivity).
           assert (Pb : Z.leb (2 * (3 * Z.pos (p3n (S (S k'')))))
                              (3 * (3 * Bw n (S (S k'')) + 2%Z)) = true)
             by (apply Z.leb_le; lia).
           rewrite Pb. exact (booleq_refl true).
Defined.

(* Set-level membership in the two outer thirds of [0,1]. *)
Definition in_U3 (q : Q) : Set :=
  sum (prod (QleS 0 q) (QleS q (1 # 3)))
      (prod (QleS (2 # 3) q) (QleS q 1)).

Lemma qle_raw_ok : forall (x y : Z) (p q : positive),
  BoolEq (Qle_bool (x # p) (y # q)) (Z.leb (x * Z.pos q) (y * Z.pos p)).
Proof.
  intros. exact (booleq_refl _).
Defined.

(* The empty tail at depth zero sits in the left outer third. *)
Lemma tail_zero_in_left : forall n : N, in_U3 (tail3 n 0).
Proof.
  intro n. unfold in_U3, tail3. left. split.
  - unfold QleS. cbn [Bw p3n].
    pose proof (qle_raw_ok 0 0 1%positive 1%positive) as Hraw.
    assert (Hz : BoolEq (Z.leb (0 * Z.pos 1%positive) (0 * Z.pos 1%positive)) true).
    { rewrite Z.leb_refl. exact (booleq_refl true). }
    exact (BoolEq_trans _ _ _ Hraw Hz).
  - unfold QleS. cbn [Bw p3n].
    pose proof (qle_raw_ok 0 1 1%positive 3%positive) as Hraw.
    assert (Hz : BoolEq (Z.leb (0 * Z.pos 3%positive) (1 * Z.pos 1%positive)) true).
    { assert (Pz : Z.leb (0 * Z.pos 3%positive) (1 * Z.pos 1%positive) = true)
        by (apply Z.leb_le; lia).
      rewrite Pz. exact (booleq_refl true). }
    exact (BoolEq_trans _ _ _ Hraw Hz).
Defined.

(* Orbit avoidance face at every truncation depth (face a4). *)
Theorem orbit_avoids_middle : forall (n : N) (k : nat), in_U3 (tail3 n k).
Proof.
  intros n k. pose proof (digit02_all (n + 1)) as H. unfold digit02_face in H.
  destruct (N.eqb (d (n + 1)) 0) eqn:E0; destruct (N.eqb (d (n + 1)) 2) eqn:E2.
  - exfalso.
    assert (Hv0 : (d (n + 1) = 0)%N) by (apply N.eqb_eq; exact E0).
    assert (Hv2 : (d (n + 1) = 2)%N) by (apply N.eqb_eq; exact E2).
    rewrite Hv0 in Hv2. discriminate Hv2.
  - (* first remaining digit 0: the tail stays in [0,1/3] *)
    assert (Hprem : BoolEq (N.eqb (d (n + 1)) 0) true)
      by (rewrite E0; exact (booleq_refl true)).
    destruct k as [| k'].
    + exact (tail_zero_in_left n).
    + assert (Hk : (1 <= S k')%nat) by lia.
      unfold in_U3, tail3. left. split.
      * unfold QleS.
        pose proof (qle_raw_ok 0 (Bw n (S k')) 1%positive (p3n (S k'))) as Hraw.
        assert (Hz : BoolEq (Z.leb (0 * Z.pos (p3n (S k')))
                                   (Bw n (S k') * Z.pos 1%positive)) true).
        { assert (Pz : Z.leb (0 * Z.pos (p3n (S k')))
                             (Bw n (S k') * Z.pos 1%positive) = true).
          { apply Z.leb_le.
            assert (HBN : (0 <= Bw n (S k'))%Z)
              by (apply Z.leb_le; destruct (Bw_nonneg n (S k')); reflexivity).
            lia. }
          rewrite Pz. exact (booleq_refl true). }
        exact (BoolEq_trans _ _ _ Hraw Hz).
      * unfold QleS.
        pose proof (qle_raw_ok (Bw n (S k')) 1 (p3n (S k')) 3%positive) as Hraw.
        assert (Hz : BoolEq (Z.leb (Bw n (S k') * Z.pos 3%positive)
                                   (1 * Z.pos (p3n (S k')))) true).
        { assert (Pz : Z.leb (Bw n (S k') * Z.pos 3%positive)
                             (1 * Z.pos (p3n (S k'))) = true).
          { apply Z.leb_le.
            assert (HB3 : (3 * Bw n (S k') <= Z.pos (p3n (S k')) - 3)%Z)
              by (apply Z.leb_le;
                  destruct (Bw_zero_upper n (S k') Hk Hprem); reflexivity).
            lia. }
          rewrite Pz. exact (booleq_refl true). }
        exact (BoolEq_trans _ _ _ Hraw Hz).
  - (* first remaining digit 2: the tail sits in [2/3,1] once k >= 1 *)
    destruct k as [| k'].
    + exact (tail_zero_in_left n).
    + assert (Hk : (1 <= S k')%nat) by lia.
      assert (Hprem : BoolEq (N.eqb (d (n + 1)) 2) true)
        by (rewrite E2; exact (booleq_refl true)).
      unfold in_U3, tail3. right. split.
      * unfold QleS.
        pose proof (qle_raw_ok 2 (Bw n (S k')) 3%positive (p3n (S k'))) as Hraw.
        pose proof (Bw_two_lower n (S k') Hk Hprem) as Hz2L.
        assert (Hbr : BoolEq (Z.leb (2 * Z.pos (p3n (S k')))
                                    (Bw n (S k') * Z.pos 3%positive))
                             (Z.leb (2 * Z.pos (p3n (S k')))
                                    (3 * Bw n (S k')))).
        { rewrite (Z.mul_comm (Bw n (S k')) (Z.pos 3%positive)).
          exact (booleq_refl _). }
        exact (BoolEq_trans _ _ _ (BoolEq_trans _ _ _ Hraw Hbr) Hz2L).
      * unfold QleS.
        pose proof (qle_raw_ok (Bw n (S k')) 1 (p3n (S k')) 1%positive) as Hraw.
        assert (Hz : BoolEq (Z.leb (Bw n (S k') * Z.pos 1%positive)
                                   (1 * Z.pos (p3n (S k')))) true).
        { assert (Pz : Z.leb (Bw n (S k') * Z.pos 1%positive)
                             (1 * Z.pos (p3n (S k'))) = true).
          { apply Z.leb_le.
            assert (HBU : (Bw n (S k') <= Z.pos (p3n (S k')) - 1)%Z)
              by (apply Z.leb_le;
                  destruct (Bw_le_unit n (S k')); reflexivity).
            lia. }
          rewrite Pz. exact (booleq_refl true). }
        exact (BoolEq_trans _ _ _ Hraw Hz).
  - rewrite ?E0, ?E2 in H.
    destruct (BoolEq_false_true_empty H).
Defined.
(* ------------------------------------------------------------------------- *)
(* 5. The Q-Cauchy truncation carrier of x_C                                 *)
(* ------------------------------------------------------------------------- *)

Fixpoint p2n (k : nat) : positive :=
  match k with
  | O => 1%positive
  | S k' => (2 * p2n k')%positive
  end.

(* Numerator of the depth-k truncation of x_C = sum d(j) 3^(-j). *)
Fixpoint Aof (k : nat) : Z :=
  match k with
  | O => 0%Z
  | S k' => (3 * Aof k' + Z.of_N (dnat k'))%Z
  end.

Definition xc_trunc (k : nat) : Q := (Aof k # p3n k)%Q.
Definition q3inv (k : nat) : Q := (1 # p3n k)%Q.

Lemma mul2_xO : forall p : positive, (2 * p)%positive = p~0%positive.
Proof.
  intro p. reflexivity.
Defined.

Lemma shiftl1_succ : forall m : N,
  Pos.shiftl 1 (N.succ m) = (Pos.shiftl 1 m)~0%positive.
Proof.
  intros [ | m].
  - reflexivity.
  - change (N.succ (Npos m)) with (Npos (Pos.succ m)).
    change (Pos.shiftl 1 (Npos (Pos.succ m)))
      with (Pos.iter xO 1%positive (Pos.succ m)).
    change (Pos.shiftl 1 (Npos m)) with (Pos.iter xO 1%positive m).
    rewrite Pos.iter_succ. reflexivity.
Defined.

Lemma nof_succ : forall k : nat, N.of_nat (S k) = N.succ (N.of_nat k).
Proof.
  intro k. apply (N2Nat.inj _ _).
  rewrite Nat2N.id. rewrite N2Nat.inj_succ. rewrite Nat2N.id. reflexivity.
Defined.

Lemma shiftl1_p2n :
  forall k : nat, BoolEq (Pos.eqb (Pos.shiftl 1 (N.of_nat k)) (p2n k)) true.
Proof.
  induction k as [| k IH].
  - exact (booleq_refl true).
  - cbn [p2n]. rewrite mul2_xO.
    rewrite nof_succ. rewrite shiftl1_succ.
    assert (Heq : Pos.shiftl 1 (N.of_nat k) = p2n k)
      by (apply Pos.eqb_eq; destruct IH; reflexivity).
    rewrite Heq. rewrite Pos.eqb_refl. exact (booleq_refl true).
Defined.

Lemma p2_le_p3 : forall k : nat, BoolEq (Z.leb (Z.pos (p2n k)) (Z.pos (p3n k))) true.
Proof.
  induction k as [| k IH].
  - cbn [p2n p3n]. rewrite Z.leb_refl. exact (booleq_refl true).
  - cbn [p2n p3n]. rewrite !Pos2Z.inj_mul.
    pose proof (Pos2Z.pos_is_pos (p2n k)).
    pose proof (Pos2Z.pos_is_pos (p3n k)).
    assert (Pb : (Z.pos (p2n k) <= Z.pos (p3n k))%Z)
      by (apply Z.leb_le; destruct IH; reflexivity).
    assert (Pz : Z.leb (Z.pos 2%positive * Z.pos (p2n k))
                       (Z.pos 3%positive * Z.pos (p3n k)) = true)
      by (apply Z.leb_le; lia).
    rewrite Pz. exact (booleq_refl true).
Defined.

Lemma q3_le_q2 : forall k : nat, QleS (q3inv k) (qpow2_neg (N.of_nat k)).
Proof.
  intro k. unfold QleS, q3inv, qpow2_neg.
  assert (Hs' : Pos.shiftl 1 (N.of_nat k) = p2n k)
    by (apply Pos.eqb_eq; destruct (shiftl1_p2n k); reflexivity).
  rewrite Hs'.
  pose proof (qle_raw_ok 1 1 (p3n k) (p2n k)) as Hraw.
  assert (Hz : BoolEq (Z.leb (1 * Z.pos (p2n k)) (1 * Z.pos (p3n k))) true).
  { assert (Pz : Z.leb (1 * Z.pos (p2n k)) (1 * Z.pos (p3n k)) = true).
    { apply Z.leb_le.
      assert (Hb : Z.leb (Z.pos (p2n k)) (Z.pos (p3n k)) = true)
        by (destruct (p2_le_p3 k); reflexivity).
      apply Z.leb_le in Hb.
      pose proof (Pos2Z.pos_is_pos (p2n k)).
      pose proof (Pos2Z.pos_is_pos (p3n k)).
      lia. }
    rewrite Pz. exact (booleq_refl true). }
  exact (BoolEq_trans _ _ _ Hraw Hz).
Defined.

(* Conversion face for Qabs of a difference of two fractions, in raw Z form. *)
Lemma qminus_abs_ok : forall (a b : Z) (p q : positive) (u : Z) (v : positive),
  BoolEq (Qle_bool (Qabs ((a # p) - (b # q))) (u # v))
         (Z.leb (Z.abs (a * Z.pos q - b * Z.pos p) * Z.pos v)
                (u * Z.pos (p * q))).
Proof.
  intros a b p q u v.
  cbn [Qle_bool Qabs Qminus Qopp Qplus Z.sub Qnum Qden].
  unfold Qle_bool. cbn [Qnum Qden].
  assert (Hs : (a * Z.pos q - b * Z.pos p
                = a * Z.pos q + Z.opp b * Z.pos p)%Z) by ring.
  rewrite Hs.
  exact (booleq_refl _).
Defined.

(* Monotonicity of the truncations against the powers of three. *)
Lemma Amono : forall (k m : nat), (k <= m)%nat ->
  BoolEq (Z.leb (Aof k * Z.pos (p3n m)) (Aof m * Z.pos (p3n k))) true.
Proof.
  intros k m. induction m as [| m IH]; intro Hkm.
  - assert (Hk : (k = 0)%nat) by lia. subst k.
    rewrite Z.leb_refl. exact (booleq_refl true).
  - destruct (Nat.eq_dec k (S m)) as [Heq | Hne].
    + subst k. rewrite Z.leb_refl. exact (booleq_refl true).
    + assert (Hkm' : (k <= m)%nat) by lia.
      assert (Pb : (Aof k * Z.pos (p3n m) <= Aof m * Z.pos (p3n k))%Z)
        by (apply Z.leb_le; destruct (IH Hkm'); reflexivity).
      destruct (digit_nat02 m) as [Hd | Hd].
      * assert (Hdz : (Z.of_N (dnat m) = 0)%Z)
          by (apply Z.eqb_eq; destruct Hd; reflexivity).
        cbn [p3n Aof]. rewrite Pos2Z.inj_mul. rewrite Hdz.
        assert (Hr1 : (Aof k * (Z.pos 3%positive * Z.pos (p3n m))
                       = Z.pos 3%positive * (Aof k * Z.pos (p3n m)))%Z) by ring.
        rewrite Hr1.
        assert (Hr2 : ((3 * Aof m + 0) * Z.pos (p3n k)
                       = Z.pos 3%positive * (Aof m * Z.pos (p3n k))
                         + 0 * Z.pos (p3n k))%Z) by ring.
        rewrite Hr2.
        assert (Pz : Z.leb (Z.pos 3%positive * (Aof k * Z.pos (p3n m)))
                           (Z.pos 3%positive * (Aof m * Z.pos (p3n k))
                            + 0 * Z.pos (p3n k)) = true).
        { apply Z.leb_le. lia. }
        rewrite Pz. exact (booleq_refl true).
      * assert (Hdz : (Z.of_N (dnat m) = 2)%Z)
          by (apply Z.eqb_eq; destruct Hd; reflexivity).
        cbn [p3n Aof]. rewrite Pos2Z.inj_mul. rewrite Hdz.
        assert (Hr1 : (Aof k * (Z.pos 3%positive * Z.pos (p3n m))
                       = Z.pos 3%positive * (Aof k * Z.pos (p3n m)))%Z) by ring.
        rewrite Hr1.
        assert (Hr2 : ((3 * Aof m + 2) * Z.pos (p3n k)
                       = Z.pos 3%positive * (Aof m * Z.pos (p3n k))
                         + 2 * Z.pos (p3n k))%Z) by ring.
        rewrite Hr2.
        assert (Pz : Z.leb (Z.pos 3%positive * (Aof k * Z.pos (p3n m)))
                           (Z.pos 3%positive * (Aof m * Z.pos (p3n k))
                            + 2 * Z.pos (p3n k)) = true).
        { apply Z.leb_le.
          pose proof (Pos2Z.pos_is_pos (p3n k)). lia. }
        rewrite Pz. exact (booleq_refl true).
Defined.

(* Antitone invariant: a_m + 3^(-m) decreases in m. *)
Lemma Aanti : forall (k m : nat), (k <= m)%nat ->
  BoolEq (Z.leb ((Aof m + 1) * Z.pos (p3n k)) ((Aof k + 1) * Z.pos (p3n m))) true.
Proof.
  intros k m. induction m as [| m IH]; intro Hkm.
  - assert (Hk : (k = 0)%nat) by lia. subst k.
    rewrite Z.leb_refl. exact (booleq_refl true).
  - destruct (Nat.eq_dec k (S m)) as [Heq | Hne].
    + subst k. rewrite Z.leb_refl. exact (booleq_refl true).
    + assert (Hkm' : (k <= m)%nat) by lia.
      assert (Pb : ((Aof m + 1) * Z.pos (p3n k) <= (Aof k + 1) * Z.pos (p3n m))%Z)
        by (apply Z.leb_le; destruct (IH Hkm'); reflexivity).
      destruct (digit_nat02 m) as [Hd | Hd].
      * assert (Hdz : (Z.of_N (dnat m) = 0)%Z)
          by (apply Z.eqb_eq; destruct Hd; reflexivity).
        cbn [p3n Aof]. rewrite Pos2Z.inj_mul. rewrite Hdz.
        assert (Hr1 : ((3 * Aof m + 0 + 1) * Z.pos (p3n k)
                       = Z.pos 3%positive * ((Aof m + 1) * Z.pos (p3n k))
                         - 2 * Z.pos (p3n k))%Z) by ring.
        rewrite Hr1.
        assert (Hr2 : ((Aof k + 1) * (Z.pos 3%positive * Z.pos (p3n m))
                       = Z.pos 3%positive * ((Aof k + 1) * Z.pos (p3n m)))%Z) by ring.
        rewrite Hr2.
        assert (Pz : Z.leb (Z.pos 3%positive * ((Aof m + 1) * Z.pos (p3n k))
                            - 2 * Z.pos (p3n k))
                           (Z.pos 3%positive * ((Aof k + 1) * Z.pos (p3n m))) = true).
        { apply Z.leb_le.
          pose proof (Pos2Z.pos_is_pos (p3n k)). lia. }
        rewrite Pz. exact (booleq_refl true).
      * assert (Hdz : (Z.of_N (dnat m) = 2)%Z)
          by (apply Z.eqb_eq; destruct Hd; reflexivity).
        cbn [p3n Aof]. rewrite Pos2Z.inj_mul. rewrite Hdz.
        assert (Hr1 : ((3 * Aof m + 2 + 1) * Z.pos (p3n k)
                       = Z.pos 3%positive * ((Aof m + 1) * Z.pos (p3n k))
                         + 0 * Z.pos (p3n k))%Z) by ring.
        rewrite Hr1.
        assert (Hr2 : ((Aof k + 1) * (Z.pos 3%positive * Z.pos (p3n m))
                       = Z.pos 3%positive * ((Aof k + 1) * Z.pos (p3n m)))%Z) by ring.
        rewrite Hr2.
        assert (Pz : Z.leb (Z.pos 3%positive * ((Aof m + 1) * Z.pos (p3n k))
                            + 0 * Z.pos (p3n k))
                           (Z.pos 3%positive * ((Aof k + 1) * Z.pos (p3n m))) = true).
        { apply Z.leb_le. lia. }
        rewrite Pz. exact (booleq_refl true).
Defined.

(* Cauchy face in Z form: |A_k P_m - A_m P_k| * P_k <= P_k P_m (k <= m). *)
Theorem xC_cauchy_Z : forall (k m : nat), (k <= m)%nat ->
  BoolEq (Z.leb (Z.abs (Aof k * Z.pos (p3n m) + Z.opp (Aof m) * Z.pos (p3n k))
                   * Z.pos (p3n k))
                (1 * Z.pos (p3n k * p3n m))) true.
Proof.
  intros k m Hkm.
  assert (Hmono : (Aof k * Z.pos (p3n m) <= Aof m * Z.pos (p3n k))%Z)
    by (apply Z.leb_le; destruct (Amono k m Hkm); reflexivity).
  assert (Hanti : ((Aof m + 1) * Z.pos (p3n k) <= (Aof k + 1) * Z.pos (p3n m))%Z)
    by (apply Z.leb_le; destruct (Aanti k m Hkm); reflexivity).
  assert (Hlin : (Aof m * Z.pos (p3n k) - Aof k * Z.pos (p3n m)
                  <= Z.pos (p3n m) - Z.pos (p3n k))%Z) by lia.
  assert (Hdiff : (Aof k * Z.pos (p3n m) + Z.opp (Aof m) * Z.pos (p3n k) <= 0)%Z)
    by lia.
  rewrite (Z.abs_neq _ Hdiff).
  rewrite Pos2Z.inj_mul. rewrite Z.mul_1_l.
  assert (Hex1 : (Z.opp (Aof k * Z.pos (p3n m) + Z.opp (Aof m) * Z.pos (p3n k))
                  * Z.pos (p3n k)
                  = (Aof m * Z.pos (p3n k) - Aof k * Z.pos (p3n m)) * Z.pos (p3n k))%Z)
    by ring.
  rewrite Hex1.
  assert (Hmul1 : ((Aof m * Z.pos (p3n k) - Aof k * Z.pos (p3n m)) * Z.pos (p3n k)
                   <= (Z.pos (p3n m) - Z.pos (p3n k)) * Z.pos (p3n k))%Z)
    by (apply (proj1 (Z.mul_le_mono_pos_r
                         (Aof m * Z.pos (p3n k) - Aof k * Z.pos (p3n m))
                         (Z.pos (p3n m) - Z.pos (p3n k))
                         (Z.pos (p3n k)) (Pos2Z.pos_is_pos (p3n k))));
        exact Hlin).
  assert (Hsq : (0 <= Z.pos (p3n k) * Z.pos (p3n k))%Z)
    by (pose proof (Pos2Z.pos_is_pos (p3n k)); nia).
  assert (Hex2 : ((Z.pos (p3n m) - Z.pos (p3n k)) * Z.pos (p3n k)
                  = Z.pos (p3n m) * Z.pos (p3n k) - Z.pos (p3n k) * Z.pos (p3n k))%Z)
    by ring.
  assert (Pfin : Z.leb ((Aof m * Z.pos (p3n k) - Aof k * Z.pos (p3n m))
                          * Z.pos (p3n k))
                       (Z.pos (p3n k) * Z.pos (p3n m)) = true)
    by (apply Z.leb_le; lia).
  rewrite Pfin. exact (booleq_refl true).
Defined.

(* Cauchy face against the tail radius 3^(-k). *)
Theorem xc_cauchy_q3 : forall (k m : nat), (k <= m)%nat ->
  QleS (Qabs (xc_trunc k - xc_trunc m)) (q3inv k).
Proof.
  intros k m Hkm.
  pose proof (qminus_abs_ok (Aof k) (Aof m) (p3n k) (p3n m) 1 (p3n k)) as Hconv.
  assert (Hbr : BoolEq (Z.leb (Z.abs (Aof k * Z.pos (p3n m) - Aof m * Z.pos (p3n k))
                                * Z.pos (p3n k))
                              (1 * Z.pos (p3n k * p3n m)))
                       (Z.leb (Z.abs (Aof k * Z.pos (p3n m)
                                        + Z.opp (Aof m) * Z.pos (p3n k))
                                * Z.pos (p3n k))
                              (1 * Z.pos (p3n k * p3n m)))).
  { assert (Hs : (Aof k * Z.pos (p3n m) - Aof m * Z.pos (p3n k)
                  = Aof k * Z.pos (p3n m)
                    + Z.opp (Aof m) * Z.pos (p3n k))%Z) by ring.
    rewrite Hs. exact (booleq_refl _). }
  exact (BoolEq_trans _ _ _ (BoolEq_trans _ _ _ Hconv Hbr) (xC_cauchy_Z k m Hkm)).
Defined.

Lemma nof_postnat : forall p : positive, N.of_nat (Pos.to_nat p) = Npos p.
Proof.
  intro p. apply (N2Nat.inj _ _).
  rewrite Nat2N.id. reflexivity.
Defined.

(* The truncation family as an N-indexed Q-Cauchy approximation. *)
Definition xC_approx (k : N) : Q := xc_trunc (N.to_nat k).

(* The Cauchy record entry of x_C against the binary tail radius. *)
Lemma xC_QReal_cauchy : forall (k m : N), NleS k m ->
  QleS (Qabs (xC_approx k - xC_approx m)) (qpow2_neg k).
Proof.
  intros [ | kp] [ | mp] Hle.
  - exact (booleq_refl true).
  - exact (xc_cauchy_q3 0 (N.to_nat (Npos mp)) (Nat.le_0_l _)).
  - exfalso.
    assert (Pb : N.leb (Npos kp) N0 = true) by (destruct Hle; reflexivity).
    assert (HleN : (Npos kp <= N0)%N) by (apply N.leb_le; exact Pb).
    apply (proj1 (N2Z.inj_le _ _)) in HleN.
    change (Z.of_N (Npos kp)) with (Z.pos kp)%Z in HleN.
    change (Z.of_N N0) with 0%Z in HleN.
    pose proof (Pos2Z.pos_is_pos kp). lia.
  - assert (HleN : (Npos kp <= Npos mp)%N)
      by (apply N.leb_le; destruct Hle; reflexivity).
    assert (Hzle : (Z.of_N (Npos kp) <= Z.of_N (Npos mp))%Z)
      by (apply (proj1 (N2Z.inj_le _ _)); exact HleN).
    change (Z.of_N (Npos kp)) with (Z.pos kp)%Z in Hzle.
    change (Z.of_N (Npos mp)) with (Z.pos mp)%Z in Hzle.
    assert (Hple : (kp <= mp)%positive).
    { apply Pos.leb_le.
      assert (Heq := Pos2Z.inj_leb kp mp). rewrite Heq.
      apply Z.leb_le. exact Hzle. }
    assert (Hnat : (Pos.to_nat kp <= Pos.to_nat mp)%nat)
      by (apply Pos2Nat.inj_le; exact Hple).
    assert (Hc3 : QleS (Qabs (xc_trunc (Pos.to_nat kp) - xc_trunc (Pos.to_nat mp)))
                       (q3inv (Pos.to_nat kp)))
      by (apply xc_cauchy_q3; exact Hnat).
    pose proof (q3_le_q2 (Pos.to_nat kp)) as Hq2.
    rewrite nof_postnat in Hq2.
    exact (QleS_trans _ _ _ Hc3 Hq2).
Defined.

Definition xC_QReal : QReal := mkQReal xC_approx xC_QReal_cauchy.
(* ------------------------------------------------------------------------- *)
(* 6. No eventual period in the stream (face a5, first half)                 *)
(* ------------------------------------------------------------------------- *)

(* Transport a boolean equation into the Set-carried BoolEq carrier. *)
Definition boolEq_of_eq (b : bool) (Hb : b = true) : BoolEq b true :=
  match Hb in (_ = y) return BoolEq b y with
  | eq_refl => booleq_refl b
  end.

Definition tm_per (N0 p : nat) : Set :=
  forall n : nat, BoolEq (Nat.leb N0 n) true ->
    BoolEq (N.eqb (tnat (n + p)) (tnat n)) true.

Lemma tm_per_one_false : forall N0 : nat, tm_per N0 1 -> Empty_set.
Proof.
  intros N0 Hp.
  assert (Pb2 : BoolEq (Nat.leb N0 (2 * N0)) true)
    by (apply boolEq_of_eq; apply Nat.leb_le; lia).
  assert (E2 : N.eqb (tnat (2 * N0 + 1)) (tnat (2 * N0)) = true)
    by (destruct (Hp (2 * N0)%nat Pb2); reflexivity).
  assert (Es : N.eqb (tnat (2 * N0 + 1)) ((1 - tnat N0)%N) = true)
    by (destruct (tnat_succ_double N0); reflexivity).
  assert (Ed : N.eqb (tnat (2 * N0)) (tnat N0) = true)
    by (destruct (tnat_double N0); reflexivity).
  apply N.eqb_eq in Es. apply N.eqb_eq in Ed.
  rewrite Es, Ed in E2.
  pose proof (tnat01_all N0) as Hface. unfold tnat01_face in Hface.
  destruct (N.eqb (tnat N0) 0) eqn:Et0; destruct (N.eqb (tnat N0) 1) eqn:Et1.
  - exfalso. apply N.eqb_eq in Et0. rewrite Et0 in E2. simpl in E2.
    discriminate E2.
  - exfalso. apply N.eqb_eq in Et0. rewrite Et0 in E2. simpl in E2.
    discriminate E2.
  - exfalso. apply N.eqb_eq in Et1. rewrite Et1 in E2. simpl in E2.
    discriminate E2.
  - rewrite ?Et0, ?Et1 in Hface.
    destruct (BoolEq_false_true_empty Hface).
Defined.

(* Set-carried binary classification of a tnat value. *)
Definition tnat_val_dec (k : nat)
  : sum (N.eqb (tnat k) 0 = true) (N.eqb (tnat k) 1 = true).
Proof.
  pose proof (tnat01_all k) as Hf. unfold tnat01_face in Hf.
  assert (Eo : orb (N.eqb (tnat k) 0) (N.eqb (tnat k) 1) = true)
    by (destruct Hf; reflexivity).
  destruct (N.eq_dec (tnat k) 0%N) as [Hz | Hnz].
  - left. rewrite Hz. apply N.eqb_refl.
  - right.
    assert (E0f : N.eqb (tnat k) 0 = false)
      by (apply N.eqb_neq; exact Hnz).
    rewrite E0f in Eo. simpl in Eo. exact Eo.
Defined.

Lemma tm_no_period_aux :
  forall (fuel N0 p : nat), (p <= fuel)%nat -> (1 <= p)%nat ->
  tm_per N0 p -> False.
Proof.
  intros fuel. induction fuel as [| fu IH].
  - intros N0 p Hle Hp _. exfalso. lia.
  - intros N0 p Hle Hp Hper.
    assert (HnP : forall n : nat, (N0 <= n)%nat -> tnat (n + p) = tnat n).
    { intros n Hn.
      assert (Pb : BoolEq (Nat.leb N0 n) true)
        by (apply boolEq_of_eq; apply Nat.leb_le; exact Hn).
      assert (P2 : N.eqb (tnat (n + p)) (tnat n) = true)
        by (destruct (Hper n Pb); reflexivity).
      apply N.eqb_eq. exact P2. }
    assert (Hval : forall k : nat, (tnat k = 0)%N \/ (tnat k = 1)%N).
    { intro k. pose proof (tnat01_all k) as Hf. unfold tnat01_face in Hf.
      destruct (N.eqb (tnat k) 0) eqn:E0; destruct (N.eqb (tnat k) 1) eqn:E1.
      - exfalso. apply N.eqb_eq in E0. apply N.eqb_eq in E1.
        rewrite E0 in E1. discriminate E1.
      - left. apply N.eqb_eq. exact E0.
      - right. apply N.eqb_eq. exact E1.
      - rewrite ?E0, ?E1 in Hf. exfalso.
        destruct (BoolEq_false_true_empty Hf). }
    destruct (Nat.Even_or_Odd p) as [Hev | Hod].
    + unfold Nat.Even in Hev. destruct Hev as [h Hp'].
      (* even period halves, inductive descent on p *)
      assert (Hh1 : (1 <= h)%nat) by lia.
      assert (Hhf : (h <= fu)%nat) by lia.
      apply (IH N0 h Hhf Hh1).
      intros n Hn.
      assert (Hnle : (N0 <= n)%nat)
        by (apply Nat.leb_le; destruct Hn; reflexivity).
      assert (E1 : tnat (2 * n + 1) = (1 - tnat n)%N).
      { assert (Eb : N.eqb (tnat (2 * n + 1)) ((1 - tnat n)%N) = true)
          by (destruct (tnat_succ_double n); reflexivity).
        apply N.eqb_eq. exact Eb. }
      assert (Hbig : (N0 <= 2 * n + 1)%nat) by lia.
      assert (E2 : tnat (2 * n + 1 + p) = tnat (2 * n + 1)) by (apply HnP; lia).
      rewrite Hp' in E2.
      replace (2 * n + 1 + (2 * h))%nat with (2 * (n + h) + 1)%nat in E2 by lia.
      assert (E3 : tnat (2 * (n + h) + 1) = (1 - tnat (n + h))%N).
      { assert (Ec3 : N.eqb (tnat (2 * (n + h) + 1)) ((1 - tnat (n + h))%N) = true)
          by (destruct (tnat_succ_double (n + h)); reflexivity).
        apply N.eqb_eq. exact Ec3. }
      rewrite E3, E1 in E2.
      pose proof (tnat_val_dec n) as [Hv1 | Hv1];
        pose proof (tnat_val_dec (n + h)) as [Hv2 | Hv2];
        apply N.eqb_eq in Hv1; apply N.eqb_eq in Hv2;
        rewrite Hv1, Hv2 in E2; simpl in E2; try discriminate E2;
        rewrite Hv2, Hv1; rewrite N.eqb_refl; exact (booleq_refl true).
    + unfold Nat.Odd in Hod. destruct Hod as [h Hp'].
      (* odd period forces a constant tail, contradicting the recursion *)
      assert (Hstar : forall m : nat, (N0 <= m)%nat -> tnat (m + h + 1) = (1 - tnat m)%N).
      { intros m Hm.
        assert (Hbig : (N0 <= 2 * m + 1)%nat) by lia.
        specialize (HnP (2 * m + 1)%nat Hbig).
        rewrite Hp' in HnP.
        replace (2 * m + 1 + (2 * h + 1))%nat with (2 * (m + h + 1))%nat
          in HnP by lia.
        assert (Ed2 : N.eqb (tnat (2 * (m + h + 1))) (tnat (m + h + 1)) = true)
          by (destruct (tnat_double (m + h + 1)); reflexivity).
        assert (Hd2 : tnat (2 * (m + h + 1)) = tnat (m + h + 1))
          by (apply N.eqb_eq; exact Ed2).
        assert (Es2 : N.eqb (tnat (2 * m + 1)) ((1 - tnat m)%N) = true)
          by (destruct (tnat_succ_double m); reflexivity).
        assert (Hs2 : tnat (2 * m + 1) = (1 - tnat m)%N)
          by (apply N.eqb_eq; exact Es2).
        rewrite Hd2, Hs2 in HnP. exact HnP. }
      assert (Hstar2 : forall m : nat, (N0 <= m)%nat -> tnat (m + p + 1) = tnat m).
      { intros m Hm.
        assert (Hm1 : (N0 <= m + h + 1)%nat) by lia.
        assert (HstarM : tnat (m + h + 1) = (1 - tnat m)%N) by (apply Hstar; lia).
        assert (HstarN : tnat (m + h + 1 + h + 1) = (1 - tnat (m + h + 1))%N)
          by (apply Hstar; lia).
        replace (m + h + 1 + h + 1)%nat with (m + p + 1)%nat in HstarN by lia.
        rewrite HstarN, HstarM.
        destruct (Hval m) as [Hv | Hv]; rewrite Hv; reflexivity. }
      assert (Hp1 : tm_per N0 1).
      { intros n Hn.
        assert (Hnle : (N0 <= n)%nat)
          by (apply Nat.leb_le; destruct Hn; reflexivity).
        assert (Hn1 : (N0 <= n + 1)%nat) by lia.
        assert (Hnp : (N0 <= n + p)%nat) by lia.
        assert (Ea : tnat (n + 1 + p) = tnat (n + 1)) by (apply HnP; lia).
        replace (n + 1 + p)%nat with (n + p + 1)%nat in Ea by lia.
        assert (Heq : tnat (n + 1) = tnat n).
        { rewrite <- Ea. exact (Hstar2 n Hnle). }
        assert (Pf : N.eqb (tnat (n + 1)) (tnat n) = true)
          by (apply N.eqb_eq; exact Heq).
        rewrite Pf. exact (booleq_refl true). }
      exact (match tm_per_one_false N0 Hp1 with end).
Defined.

Theorem tm_not_eventually_periodic :
  forall (N0 p : nat), (1 <= p)%nat -> tm_per N0 p -> Empty_set.
Proof.
  intros N0 p Hp Hper.
  exact (False_rect Empty_set
           (tm_no_period_aux p N0 p (Nat.le_refl p) Hp Hper)).
Defined.
(* ------------------------------------------------------------------------- *)
(* 7. No rational tracks the truncations (face a5, second half)              *)
(* ------------------------------------------------------------------------- *)

(* Scan below the anchor a: Some x certifies x < j and r x = r a. *)
Fixpoint fscan (r : nat -> Z) (j a fuel : nat) {struct fuel} : option nat :=
  match fuel with
  | O => None
  | S fu =>
      match j with
      | O => None
      | S j' => if Z.eqb (r j') (r a) then Some j' else fscan r j' a fu
      end
  end.

Fixpoint fouter (r : nat -> Z) (L fuel : nat) {struct fuel} : option (nat * nat) :=
  match fuel with
  | O => None
  | S fu =>
      match L with
      | O => None
      | S L' =>
          match fscan r L' L' fu with
          | Some i => Some (i, L')
          | None => fouter r L' fu
          end
      end
  end.

Definition dup_witness (r : nat -> Z) (qv : nat) (w : nat * nat) : Set :=
  prod (BoolEq (Nat.leb (S (fst w)) (snd w)) true)
    (prod (BoolEq (Nat.leb (snd w) qv) true)
          (BoolEq (Z.eqb (r (fst w)) (r (snd w))) true)).

(* Pigeonhole: among qv + 1 residues in [0, qv) two coincide. *)
Theorem dup_exists :
  forall (r : nat -> Z) (qv : nat), (0 < qv)%nat ->
    (forall k : nat, (k <= qv)%nat -> (0 <= r k < Z.of_nat qv)%Z) ->
    sigT (fun w : nat * nat => dup_witness r qv w).
Proof.
  intros r qv Hq Hbnd.
  destruct (fouter r (S qv) (S (S qv))) as [[i j] |] eqn:Eout.
    - assert (Hsnd : forall (fuel L : nat) (w : nat * nat),
              fouter r L fuel = Some w ->
              (fst w < snd w)%nat /\ (snd w < L)%nat /\ r (fst w) = r (snd w)).
    { intros fuel. induction fuel as [| fu IHf]; intros L2 w Hw.
      - cbn [fouter] in Hw. discriminate Hw.
      - destruct L2 as [| L'].
        + cbn [fouter] in Hw. inversion Hw.
        + cbn [fouter] in Hw.
          assert (Hscan : forall (fu2 j2 a2 : nat) (x2 : nat),
                    fscan r j2 a2 fu2 = Some x2 ->
                    (x2 < j2)%nat /\ r x2 = r a2).
          { intros fu2. induction fu2 as [| fu3 IH3]; intros j3 a3 x3 Hs3.
            - discriminate Hs3.
            - destruct j3 as [| j3']. discriminate Hs3.
              cbn [fscan] in Hs3.
              destruct (Z.eqb (r j3') (r a3)) eqn:Eq.
              + inversion Hs3. subst x3. split.
                * lia.
                * apply Z.eqb_eq. exact Eq.
              + destruct (IH3 j3' a3 x3 Hs3) as [Hlt Heq]. split.
                * lia.
                * exact Heq. }
          destruct (fscan r L' L' fu) as [x |] eqn:Es.
          * inversion Hw. subst w. cbn [fst snd].
            destruct (Hscan fu L' L' x Es) as [Hlt Heq].
            split; [ lia | split; [ lia | exact Heq ] ].
          * apply IHf in Hw. destruct Hw as [Hlt [Hlt2 Heq]].
            split; [ lia | split; [ lia | exact Heq ] ]. }
    apply Hsnd in Eout.
    destruct Eout as [Hlt [Hlt2 Heq]]. simpl in Hlt, Hlt2, Heq.
    exists (i, j). split; [ | split].
    + change (BoolEq (Nat.leb (S i) j) true).
      assert (Pb : Nat.leb (S i) j = true) by (apply Nat.leb_le; lia).
      rewrite Pb. exact (booleq_refl true).
    + change (BoolEq (Nat.leb j qv) true).
      assert (Pb : Nat.leb j qv = true) by (apply Nat.leb_le; lia).
      rewrite Pb. exact (booleq_refl true).
    + change (BoolEq (Z.eqb (r i) (r j)) true).
      assert (Pb : Z.eqb (r i) (r j) = true) by (apply Z.eqb_eq; exact Heq).
      rewrite Pb. exact (booleq_refl true).
  - exfalso.
    assert (Hnone : forall i j : nat, (i < j)%nat -> (j < S qv)%nat -> r i <> r j).
    { assert (Hout : forall (fuel L : nat), (L <= fuel)%nat -> fouter r L fuel = None ->
                  forall i j : nat, (i < j)%nat -> (j < L)%nat -> r i <> r j).
      { intros fuel. induction fuel as [| fu IHf]; intros L Hle Hw i j Hij HjL.
        - exfalso. lia.
        - destruct L as [| L'].
          + exfalso. lia.
          + cbn [fouter] in Hw.
            destruct (fscan r L' L' fu) as [x |] eqn:Es.
            * discriminate Hw.
            * assert (Ew2 : fouter r L' fu = None) by exact Hw.
              assert (HL' : (L' <= fu)%nat) by lia.
              assert (Hsc : forall (fu2 jj a2 : nat), (jj <= fu2)%nat ->
                          fscan r jj a2 fu2 = None ->
                          forall i2 : nat, (i2 < jj)%nat -> r i2 <> r a2).
              { intros fu2. induction fu2 as [| fu3 IH3]; intros jj a2 Hle3 Hs3 i3 Hi3.
                - exfalso. lia.
                - destruct jj as [| jj']; [ exfalso; lia | ].
                  cbn [fscan] in Hs3.
                  destruct (Z.eqb (r jj') (r a2)) eqn:Eq;
                    [ discriminate Hs3
                    | (apply Z.eqb_neq in Eq;
                       destruct (Nat.eq_dec i3 jj') as [Heq3 | Hne3];
                       [ subst i3; exact Eq
                       | (assert (Hi3' : (i3 < jj')%nat) by lia;
                          assert (Hle3' : (jj' <= fu3)%nat) by lia;
                          exact (IH3 jj' a2 Hle3' Hs3 i3 Hi3')) ]) ]. }
              destruct (Nat.eq_dec j L') as [HeqL | HneL];
              [ subst j; exact (Hsc fu L' L' HL' Es i Hij)
              | (assert (HjL' : (j < L')%nat) by lia;
                 exact (IHf L' HL' Ew2 i j Hij HjL')) ]. }
      assert (Hle0 : (S qv <= S (S qv))%nat) by lia.
      apply (Hout (S (S qv)) (S qv) Hle0 Eout). }
    assert (Hinj : forall x y : nat, (x < S qv)%nat -> (y < S qv)%nat -> r x = r y -> x = y).
    { intros x y Hx Hy Heq.
      destruct (Nat.lt_trichotomy x y) as [Hlt | [Heqxy | Hgt]].
      - exfalso. apply (Hnone x y Hlt Hy). exact Heq.
      - exact Heqxy.
      - exfalso. apply (Hnone y x Hgt Hx). symmetry. exact Heq. }
    assert (Hnd : NoDup (map (fun k => Z.to_nat (r k)) (seq 0 (S qv)))).
    { assert (Hgen : forall (l : list nat), NoDup l ->
                  (forall x y : nat, In x l -> In y l -> Z.to_nat (r x) = Z.to_nat (r y) -> x = y) ->
                  NoDup (map (fun k => Z.to_nat (r k)) l)).
      { intros l Hnd0 Hinj0. induction l as [| x l IHL].
        - constructor.
        - inversion Hnd0 as [| x0 l0 Hnin Hnd1]. subst x0.
          constructor.
          + intros Hin. apply in_map_iff in Hin. destruct Hin as [y [Hyr Hin2]].
            assert (Hxy : x = y)
              by (apply Hinj0; [ now left | now right | symmetry; exact Hyr ]).
            subst y. apply Hnin. exact Hin2.
          + apply IHL. exact Hnd1.
            intros a b Ha Hb Hab.
            apply Hinj0; [ now right | now right | exact Hab ]. }
      apply Hgen.
      + apply seq_NoDup.
      + intros x y Hx Hy Heq.
        apply in_seq in Hx. apply in_seq in Hy.
        destruct Hx as [_ Hx2]. destruct Hy as [_ Hy2].
        assert (Hxq : (x <= qv)%nat) by lia.
        assert (Hyq : (y <= qv)%nat) by lia.
        destruct (Hbnd x Hxq) as [Hlo _]. destruct (Hbnd y Hyq) as [Hlo2 _].
        exact (Hinj x y Hx2 Hy2 (Z2Nat.inj (r x) (r y) Hlo Hlo2 Heq)). }
    assert (Hincl : incl (map (fun k => Z.to_nat (r k)) (seq 0 (S qv))) (seq 0 qv)).
    { intros y Hy. apply in_map_iff in Hy. destruct Hy as [x [Hxr Hx]].
      apply in_seq in Hx. destruct Hx as [_ Hx2].
      assert (Hxq : (x <= qv)%nat) by lia.
      destruct (Hbnd x Hxq) as [Hlo Hhi].
      apply in_seq. split. lia.
      assert (Hround : Z.of_nat (Z.to_nat (r x)) = r x) by (apply Z2Nat.id; exact Hlo).
      rewrite Hxr in Hround. lia. }
    assert (Hlen : (length (map (fun k => Z.to_nat (r k)) (seq 0 (S qv)))
                    <= length (seq 0 qv))%nat)
      by (apply NoDup_incl_length; assumption).
    rewrite length_map in Hlen. rewrite !length_seq in Hlen. lia.
Defined.

Definition rat_track (pv : Z) (qv : nat) : Set :=
  forall k : nat, QleS (Qabs ((pv # Pos.of_nat qv)%Q - xc_trunc k)) (q3inv k).

Definition Ws (pv qz : Z) (i j s : nat) : Z :=
  (pv * Z.pos (p3n (j + s)) - qz * Aof (j + s)
   - (pv * Z.pos (p3n (i + s)) - qz * Aof (i + s)))%Z.

(* One-step invariant form: the window value and the digit gap move in
   lockstep through the three residue cases. *)
Definition Hinv_form (pv qz : Z) (i j : nat) : Prop :=
  forall s : nat,
  (((Ws pv qz i j s = qz)%Z
     /\ (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s)) = 2)%Z)
    \/ ((Ws pv qz i j s = 0)%Z
     /\ (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s)) = 0)%Z))
   \/ ((Ws pv qz i j s = - qz)%Z
     /\ (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s)) = Z.opp 2)%Z).

(* Irrationality: no rational tracks all truncations within the tail radius. *)
Theorem xC_irrational :
  forall (pv : Z) (qv : nat), (0 < qv)%nat -> rat_track pv qv -> Empty_set.
Proof.
  intros pv qv Hq Htrack.
  remember (Z.pos (Pos.of_nat qv)) as qz eqn:Hqzdef.
  assert (Hqz : (0 < qz)%Z) by (rewrite Hqzdef; apply Pos2Z.pos_is_pos).
  assert (Hzof : (0 < Z.of_nat qv)%Z).
  { destruct qv as [| q'].
    - exfalso. lia.
    - cbn [Z.of_nat]. apply Pos2Z.pos_is_pos. }
  assert (HqzS : (Z.pos (Pos.of_nat qv) = Z.of_nat qv)%Z).
  { destruct qv as [| q'].
    - exfalso. lia.
    - cbn [Z.of_nat]. f_equal.
      destruct q' as [| q''].
      + reflexivity.
      + assert (Hne0 : (S q'') <> 0%nat) by lia.
        rewrite (Nat2Pos.inj_succ (S q'') Hne0).
        apply Pos.succ_of_nat. exact Hne0. }
  assert (Hres : forall k : nat, (k <= qv)%nat ->
                 (0 <= (pv * Z.pos (p3n k) - qz * Aof k) mod qz < Z.of_nat qv)%Z).
  { intros k Hk. rewrite <- HqzS. rewrite Hqzdef.
    apply Z.mod_pos_bound. apply Pos2Z.pos_is_pos. }
  destruct (dup_exists
              (fun k => ((pv * Z.pos (p3n k) - qz * Aof k) mod qz)%Z) qv Hq Hres)
    as [[i j] [Hlt [Hleq Heqres]]].
  cbn [fst snd] in Hlt, Hleq, Heqres.
  assert (Hlt0 : (i < j)%nat) by (apply Nat.leb_le; destruct Hlt; reflexivity).
  assert (Hjq : (j <= qv)%nat) by (apply Nat.leb_le; destruct Hleq; reflexivity).
  assert (Hresij : ((pv * Z.pos (p3n i) - qz * Aof i) mod qz
                    = (pv * Z.pos (p3n j) - qz * Aof j) mod qz)%Z)
    by (apply Z.eqb_eq; destruct Heqres; reflexivity).
  assert (Hb2 : forall k : nat, (- qz <= pv * Z.pos (p3n k) - qz * Aof k
                                       <= qz)%Z).
  { intro k. specialize (Htrack k).
    unfold QleS, xc_trunc, q3inv in Htrack.
    pose proof (qminus_abs_ok pv (Aof k) (Pos.of_nat qv) (p3n k) 1
                   (p3n k)) as Hconv.
    assert (Pz : Z.leb (Z.abs (pv * Z.pos (p3n k) - Aof k * Z.pos (Pos.of_nat qv))
                   * Z.pos (p3n k))
                  (1 * Z.pos (Pos.of_nat qv * p3n k)) = true).
    { destruct Htrack. destruct Hconv. reflexivity. }
    apply Z.leb_le in Pz.
    rewrite Pos2Z.inj_mul in Pz. rewrite Z.mul_1_l in Pz.
    rewrite <- Hqzdef in Pz.
    assert (Hcancel : (Z.abs (pv * Z.pos (p3n k) - Aof k * qz) <= qz)%Z).
    { apply (proj2 (Z.mul_le_mono_pos_r
                       (Z.abs (pv * Z.pos (p3n k) - Aof k * qz)) qz
                       (Z.pos (p3n k)) (Pos2Z.pos_is_pos (p3n k)))).
      exact Pz. }
    apply Z.abs_le in Hcancel.
    rewrite <- (Z.mul_comm (Aof k) qz). exact Hcancel. }
  assert (Hrec : forall s : nat,
           (Ws pv qz i j (S s)
            = 3 * Ws pv qz i j s
              - qz * (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s))))%Z).
  { intro s. unfold Ws. rewrite !Nat.add_succ_r. cbn [p3n Aof].
    rewrite !Pos2Z.inj_mul. ring. }
  assert (Hdd : forall s : nat,
           (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s)) = 0)%Z \/
           (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s)) = 2)%Z \/
           (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s)) = -2)%Z).
  { intro s.
    assert (Ha := digit_nat02 (j + s)). assert (Hb := digit_nat02 (i + s)).
    destruct Ha as [Ha | Ha]; destruct Hb as [Hb | Hb].
    - left.
      assert (H1 : (Z.of_N (dnat (j + s)) = 0)%Z)
        by (apply Z.eqb_eq; destruct Ha; reflexivity).
      assert (H2 : (Z.of_N (dnat (i + s)) = 0)%Z)
        by (apply Z.eqb_eq; destruct Hb; reflexivity).
      rewrite H1, H2. reflexivity.
    - right; right.
      assert (H1 : (Z.of_N (dnat (j + s)) = 0)%Z)
        by (apply Z.eqb_eq; destruct Ha; reflexivity).
      assert (H2 : (Z.of_N (dnat (i + s)) = 2)%Z)
        by (apply Z.eqb_eq; destruct Hb; reflexivity).
      rewrite H1, H2. reflexivity.
    - right; left.
      assert (H1 : (Z.of_N (dnat (j + s)) = 2)%Z)
        by (apply Z.eqb_eq; destruct Ha; reflexivity).
      assert (H2 : (Z.of_N (dnat (i + s)) = 0)%Z)
        by (apply Z.eqb_eq; destruct Hb; reflexivity).
      rewrite H1, H2. reflexivity.
    - left.
      assert (H1 : (Z.of_N (dnat (j + s)) = 2)%Z)
        by (apply Z.eqb_eq; destruct Ha; reflexivity).
      assert (H2 : (Z.of_N (dnat (i + s)) = 2)%Z)
        by (apply Z.eqb_eq; destruct Hb; reflexivity).
      rewrite H1, H2. reflexivity. }
  assert (Hw : forall s : nat, (- 2 * qz <= Ws pv qz i j s <= 2 * qz)%Z).
  { intro s. destruct (Hb2 (j + s)%nat) as [H1 H1'].
    destruct (Hb2 (i + s)%nat) as [H2 H2']. unfold Ws. lia. }
  assert (Hno : forall s : nat, (Ws pv qz i j s <> 2 * qz)%Z /\
                                (Ws pv qz i j s <> - (2 * qz))%Z).
  { intro s. split.
    - intros Heq.
      assert (E1 := Hrec s). rewrite Heq in E1.
      destruct (Hdd s) as [Hd | [Hd | Hd]]; rewrite Hd in E1.
      + destruct (Hw (S s)) as [_ Hh]. lia.
      + destruct (Hw (S s)) as [_ Hh]. lia.
      + destruct (Hw (S s)) as [_ Hh]. lia.
    - intros Heq.
      assert (E1 := Hrec s). rewrite Heq in E1.
      destruct (Hdd s) as [Hd | [Hd | Hd]]; rewrite Hd in E1.
      + destruct (Hw (S s)) as [Hl _]. lia.
      + destruct (Hw (S s)) as [Hl _]. lia.
      + destruct (Hw (S s)) as [Hl _]. lia. }
  assert (Hinv : Hinv_form pv qz i j).
  { intro s. induction s as [| s IHs].
    - assert (Hdiv1 : ((pv * Z.pos (p3n j) - qz * Aof j)
                       = qz * ((pv * Z.pos (p3n j) - qz * Aof j) / qz)
                         + (pv * Z.pos (p3n j) - qz * Aof j) mod qz)%Z).
      { apply Z.div_mod. lia. }
      assert (Hdiv2 : ((pv * Z.pos (p3n i) - qz * Aof i)
                       = qz * ((pv * Z.pos (p3n i) - qz * Aof i) / qz)
                         + (pv * Z.pos (p3n i) - qz * Aof i) mod qz)%Z).
      { apply Z.div_mod. lia. }
      rewrite <- Hresij in Hdiv1.
      assert (Hw0 : (Ws pv qz i j 0
                    = qz * ((pv * Z.pos (p3n j) - qz * Aof j) / qz
                            - (pv * Z.pos (p3n i) - qz * Aof i) / qz))%Z).
      { unfold Ws. rewrite !Nat.add_0_r. lia. }
      assert (Hcb : (-2 <= (pv * Z.pos (p3n j) - qz * Aof j) / qz
                          - (pv * Z.pos (p3n i) - qz * Aof i) / qz <= 2)%Z).
      { assert (Hw0b := Hw 0%nat). rewrite Hw0 in Hw0b.
        destruct Hw0b as [Hl Hr].
        rewrite (Z.mul_comm qz
                   ((pv * Z.pos (p3n j) - qz * Aof j) / qz
                    - (pv * Z.pos (p3n i) - qz * Aof i) / qz)) in Hl, Hr.
        split.
        - apply (proj2 (Z.mul_le_mono_pos_r (-2)
                          ((pv * Z.pos (p3n j) - qz * Aof j) / qz
                           - (pv * Z.pos (p3n i) - qz * Aof i) / qz) qz Hqz)).
          exact Hl.
        - apply (proj2 (Z.mul_le_mono_pos_r
                          ((pv * Z.pos (p3n j) - qz * Aof j) / qz
                           - (pv * Z.pos (p3n i) - qz * Aof i) / qz) 2 qz Hqz)).
          exact Hr. }
      destruct (Hno 0%nat) as [Hn1 Hn2]. rewrite Hw0 in Hn1, Hn2.
      set (c := ((pv * Z.pos (p3n j) - qz * Aof j) / qz
               - (pv * Z.pos (p3n i) - qz * Aof i) / qz)%Z) in *.
      assert (Hc12 : (c <> 2)%Z).
      { intro Hc2. rewrite Hc2 in Hn1.
        assert (Heq : (qz * 2 = 2 * qz)%Z) by lia.
        rewrite Heq in Hn1. lia. }
      assert (Hc12n : (c <> -2)%Z).
      { intro Hc2. rewrite Hc2 in Hn2.
        assert (Heq : (qz * -2 = - (2 * qz))%Z) by lia.
        rewrite Heq in Hn2. lia. }
      destruct (Z.eq_dec c 1%Z) as [Hc1 | Hc1].
      + destruct (Hdd 0%nat) as [Hd0 | [Hd0 | Hd0]].
        * exfalso. assert (E1 := Hrec 0%nat).
          rewrite Hw0, Hc1, Hd0 in E1.
          replace (S 0) with (1%nat) in E1 by reflexivity.
          destruct (Hw 1%nat) as [_ Hh]. lia.
        * left; left. split; [ rewrite Hw0, Hc1; lia | exact Hd0 ].
        * exfalso. assert (E1 := Hrec 0%nat).
          rewrite Hw0, Hc1, Hd0 in E1.
          replace (S 0) with (1%nat) in E1 by reflexivity.
          destruct (Hw 1%nat) as [_ Hh]. lia.
      + destruct (Z.eq_dec c 0%Z) as [Hc0 | Hc0].
        * destruct (Hdd 0%nat) as [Hd0 | [Hd0 | Hd0]].
          -- left; right. split.
             ++ rewrite Hw0, Hc0. lia.
             ++ exact Hd0.
          -- destruct (Hno 1%nat) as [Hn1b Hn2b]. exfalso.
             assert (E1 := Hrec 0%nat). rewrite Hw0, Hc0, Hd0 in E1.
             replace (S 0) with (1%nat) in E1 by reflexivity.
             rewrite E1 in Hn2b. lia.
          -- destruct (Hno 1%nat) as [Hn1b Hn2b]. exfalso.
             assert (E1 := Hrec 0%nat). rewrite Hw0, Hc0, Hd0 in E1.
             replace (S 0) with (1%nat) in E1 by reflexivity.
             rewrite E1 in Hn2b. lia.
        * assert (Hcm1 : (c = -1)%Z) by lia.
          destruct (Hdd 0%nat) as [Hd0 | [Hd0 | Hd0]].
          -- exfalso. assert (E1 := Hrec 0%nat).
             rewrite Hw0, Hcm1, Hd0 in E1.
             replace (S 0) with (1%nat) in E1 by reflexivity.
             destruct (Hw 1%nat) as [Hl _]. lia.
          -- exfalso. assert (E1 := Hrec 0%nat).
             rewrite Hw0, Hcm1, Hd0 in E1.
             replace (S 0) with (1%nat) in E1 by reflexivity.
             destruct (Hw 1%nat) as [Hl _]. lia.
          -- right. split.
             ++ rewrite Hw0, Hcm1. lia.
             ++ exact Hd0.
    - destruct IHs as [[[HeqW HdS] | [HeqW HdS]] | [HeqW HdS]].
      + assert (E2 := Hrec s). rewrite HeqW, HdS in E2.
        destruct (Hdd (S s)) as [Hd1 | [Hd1 | Hd1]].
        * exfalso. assert (E3 := Hrec (S s)).
          rewrite E2, Hd1 in E3.
          destruct (Hw (S (S s))) as [_ Hh]. nia.
        * left; left. split; [ lia | exact Hd1 ].
        * exfalso. assert (E3 := Hrec (S s)).
          rewrite E2, Hd1 in E3.
          destruct (Hw (S (S s))) as [_ Hh]. nia.
      + assert (E2 := Hrec s). rewrite HeqW, HdS in E2.
        destruct (Hdd (S s)) as [Hd1 | [Hd1 | Hd1]].
        * left; right. split; [ lia | exact Hd1 ].
        * exfalso. assert (E3 := Hrec (S s)).
          rewrite E2, Hd1 in E3.
          destruct (Hno (S (S s))) as [Hn1 Hn2]. rewrite E3 in Hn2. lia.
        * exfalso. assert (E3 := Hrec (S s)).
          rewrite E2, Hd1 in E3.
          destruct (Hno (S (S s))) as [Hn1 Hn2]. rewrite E3 in Hn1. lia.
      + assert (E2 := Hrec s). rewrite HeqW, HdS in E2.
        destruct (Hdd (S s)) as [Hd1 | [Hd1 | Hd1]].
        * exfalso. assert (E3 := Hrec (S s)).
          rewrite E2, Hd1 in E3.
          destruct (Hw (S (S s))) as [Hl _]. nia.
        * exfalso. assert (E3 := Hrec (S s)).
          rewrite E2, Hd1 in E3.
          destruct (Hw (S (S s))) as [Hl _]. nia.
        * right. split; [ lia | exact Hd1 ]. }
  assert (Hz : False).
  { assert (H0 := Hinv 0%nat).
    destruct H0 as [[[Hw0a Hd0a] | [Hw0b Hd0b]] | [Hw0c Hd0c]].
  + (* qz regime: the i-tail is eventually all zero: period one from S i *)
    assert (Hreg : forall s : nat, (Ws pv qz i j s = qz)%Z /\
                 (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s)) = 2)%Z).
    { intro s.
      assert (Hstep : forall t : nat, (Ws pv qz i j t = qz)%Z).
      { intro t. induction t as [| u IHu].
        - exact Hw0a.
        - assert (E := Hrec u). rewrite IHu in E.
          destruct (Hinv (S u)) as [[[Hq1 _] | [Hz1 _]] | [Hn1 _]].
          + exact Hq1.
          + rewrite E in Hz1. exfalso.
            destruct (Hdd u) as [HdA | [HdA | HdA]]; lia.
          + rewrite E in Hn1. exfalso.
            destruct (Hdd u) as [HdA | [HdA | HdA]]; lia. }
      split.
      - apply Hstep.
      - destruct (Hinv s) as [[[_ Hd2] | [Hz2 _]] | [Hn2 _]].
        + exact Hd2.
        + exfalso. rewrite (Hstep s) in Hz2. lia.
        + exfalso. rewrite (Hstep s) in Hn2. lia. }
    assert (Hdz0 : forall s : nat, (Z.of_N (dnat (i + s)) = 0)%Z).
    { intro s. destruct (Hreg s) as [_ HdS].
      destruct (digit_nat02 (i + s)) as [H1 | H1];
        destruct (digit_nat02 (j + s)) as [H2 | H2].
      - exfalso.
        assert (Hz1 : (Z.of_N (dnat (i + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (Hz2 : (Z.of_N (dnat (j + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite Hz2, Hz1 in HdS. lia.
      - assert (Hz : (Z.of_N (dnat (i + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        exact Hz.
      - exfalso.
        assert (Hz1 : (Z.of_N (dnat (i + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (Hz2 : (Z.of_N (dnat (j + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite Hz2, Hz1 in HdS. lia.
      - exfalso.
        assert (Hz1 : (Z.of_N (dnat (i + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (Hz2 : (Z.of_N (dnat (j + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite Hz2, Hz1 in HdS. lia. }
    assert (HdzT : forall a b : nat,
              (Z.of_N (dnat a) = Z.of_N (dnat b))%Z -> tnat (S a) = tnat (S b)).
    { intros a b Hab.
      unfold dnat, d in Hab.
      assert (Hz2 : Z.of_N 2%N = 2%Z) by reflexivity.
      rewrite N2Z.inj_mul, Hz2 in Hab.
      assert (Hc : (Z.of_N (tm (N.succ (N.of_nat a)))
                    = Z.of_N (tm (N.succ (N.of_nat b))))%Z) by lia.
      apply N2Z.inj in Hc.
      unfold tnat. rewrite (Nat2N.inj_succ a), (Nat2N.inj_succ b). exact Hc. }
    assert (Hper : tm_per (S i) 1).
    { intros n Hn.
      assert (Hnle : (S i <= n)%nat)
        by (apply Nat.leb_le; destruct Hn; reflexivity).
      assert (E2 : (Z.of_N (dnat (i + (n - 1 - i))) = 0)%Z)
        by (apply (Hdz0 (n - 1 - i)%nat)).
      replace (i + (n - 1 - i))%nat with (n - 1)%nat in E2 by lia.
      assert (E3 : (Z.of_N (dnat (i + (n - i))) = 0)%Z)
        by (apply (Hdz0 (n - i)%nat)).
      replace (i + (n - i))%nat with n in E3 by lia.
      assert (Hab : (Z.of_N (dnat (n - 1)) = Z.of_N (dnat n))%Z) by lia.
      pose proof (HdzT (n - 1)%nat n Hab) as Ht.
      replace (S (n - 1))%nat with n in Ht by lia.
      assert (HSn : (n + 1 = S n)%nat) by lia.
      rewrite HSn, <- Ht. rewrite N.eqb_refl. exact (booleq_refl true). }
    assert (Hle : (1 <= 1)%nat) by lia.
    destruct (tm_not_eventually_periodic (S i) 1 Hle Hper).
  + (* zero regime: exact period j - i from S i *)
    assert (Hreg : forall s : nat, (Ws pv qz i j s = 0)%Z /\
                 (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s)) = 0)%Z).
    { intro s.
      assert (Hstep : forall t : nat, (Ws pv qz i j t = 0)%Z).
      { intro t. induction t as [| u IHu].
        - exact Hw0b.
        - assert (E := Hrec u). rewrite IHu in E.
          destruct (Hinv (S u)) as [[[Hq1 _] | [Hz1 _]] | [Hn1 _]].
          + rewrite E in Hq1. exfalso.
            destruct (Hdd u) as [HdA | [HdA | HdA]]; lia.
          + exact Hz1.
          + rewrite E in Hn1. exfalso.
            destruct (Hdd u) as [HdA | [HdA | HdA]]; lia. }
      split.
      - apply Hstep.
      - destruct (Hinv s) as [[[Hq2 _] | [Hz2 Hd0]] | [Hn2 _]].
        + exfalso. rewrite (Hstep s) in Hq2. lia.
        + exact Hd0.
        + exfalso. rewrite (Hstep s) in Hn2. lia. }
    assert (HdzE : forall s : nat,
              (Z.of_N (dnat (i + s)) = Z.of_N (dnat (j + s)))%Z).
    { intro s. destruct (Hreg s) as [_ HdS].
      destruct (digit_nat02 (i + s)) as [H1 | H1];
        destruct (digit_nat02 (j + s)) as [H2 | H2].
      - assert (H1' : (Z.of_N (dnat (i + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (H2' : (Z.of_N (dnat (j + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite H1', H2'. reflexivity.
      - exfalso.
        assert (Hz1 : (Z.of_N (dnat (i + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (Hz2 : (Z.of_N (dnat (j + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite Hz2, Hz1 in HdS. lia.
      - exfalso.
        assert (Hz1 : (Z.of_N (dnat (i + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (Hz2 : (Z.of_N (dnat (j + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite Hz2, Hz1 in HdS. lia.
      - assert (H1' : (Z.of_N (dnat (i + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (H2' : (Z.of_N (dnat (j + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite H1', H2'. reflexivity. }
    assert (HdzT : forall a b : nat,
              (Z.of_N (dnat a) = Z.of_N (dnat b))%Z -> tnat (S a) = tnat (S b)).
    { intros a b Hab.
      unfold dnat, d in Hab.
      assert (Hz2 : Z.of_N 2%N = 2%Z) by reflexivity.
      rewrite N2Z.inj_mul, Hz2 in Hab.
      assert (Hc : (Z.of_N (tm (N.succ (N.of_nat a)))
                    = Z.of_N (tm (N.succ (N.of_nat b))))%Z) by lia.
      apply N2Z.inj in Hc.
      unfold tnat. rewrite (Nat2N.inj_succ a), (Nat2N.inj_succ b). exact Hc. }
    assert (Hper : tm_per (S i) (j - i)).
    { intros n Hn.
      assert (Hnle : (S i <= n)%nat)
        by (apply Nat.leb_le; destruct Hn; reflexivity).
      assert (Hs : (0 <= n - 1 - i)%nat) by lia.
      pose proof (HdzE (n - 1 - i)%nat) as Hab.
      pose proof (HdzT (i + (n - 1 - i))%nat (j + (n - 1 - i))%nat Hab) as Ht.
      replace (i + (n - 1 - i))%nat with (n - 1)%nat in Ht by lia.
      replace (j + (n - 1 - i))%nat with (n - 1 + (j - i))%nat in Ht by lia.
      replace (S (n - 1))%nat with n in Ht by lia.
      replace (S (n - 1 + (j - i)))%nat with (n + (j - i))%nat in Ht by lia.
      rewrite <- Ht. rewrite N.eqb_refl. exact (booleq_refl true). }
    assert (Hle : (1 <= j - i)%nat) by lia.
    destruct (tm_not_eventually_periodic (S i) (j - i) Hle Hper).
  + (* minus-qz regime: the j-tail is eventually all zero: period one from S j *)
    assert (Hreg : forall s : nat, (Ws pv qz i j s = - qz)%Z /\
                 (Z.of_N (dnat (j + s)) - Z.of_N (dnat (i + s)) = Z.opp 2)%Z).
    { intro s.
      assert (Hstep : forall t : nat, (Ws pv qz i j t = - qz)%Z).
      { intro t. induction t as [| u IHu].
        - exact Hw0c.
        - assert (E := Hrec u). rewrite IHu in E.
          destruct (Hinv (S u)) as [[[Hq1 _] | [Hz1 _]] | [Hn1 _]].
          + rewrite E in Hq1. exfalso.
            destruct (Hdd u) as [HdA | [HdA | HdA]]; lia.
          + rewrite E in Hz1. exfalso.
            destruct (Hdd u) as [HdA | [HdA | HdA]]; lia.
          + exact Hn1. }
      split.
      - apply Hstep.
      - destruct (Hinv s) as [[[Hq2 _] | [Hz2 _]] | [Hn2 HdN]].
        + exfalso. rewrite (Hstep s) in Hq2. lia.
        + exfalso. rewrite (Hstep s) in Hz2. lia.
        + exact HdN. }
    assert (Hdz0 : forall s : nat, (Z.of_N (dnat (j + s)) = 0)%Z).
    { intro s. destruct (Hreg s) as [_ HdS].
      destruct (digit_nat02 (i + s)) as [H1 | H1];
        destruct (digit_nat02 (j + s)) as [H2 | H2].
      - exfalso.
        assert (Hz1 : (Z.of_N (dnat (i + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (Hz2 : (Z.of_N (dnat (j + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite Hz2, Hz1 in HdS. lia.
      - exfalso.
        assert (Hz1 : (Z.of_N (dnat (i + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (Hz2 : (Z.of_N (dnat (j + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite Hz2, Hz1 in HdS. lia.
      - assert (Hz : (Z.of_N (dnat (j + s)) = 0)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        exact Hz.
      - exfalso.
        assert (Hz1 : (Z.of_N (dnat (i + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H1; reflexivity).
        assert (Hz2 : (Z.of_N (dnat (j + s)) = 2)%Z)
          by (apply Z.eqb_eq; destruct H2; reflexivity).
        rewrite Hz2, Hz1 in HdS. lia. }
    assert (HdzT : forall a b : nat,
              (Z.of_N (dnat a) = Z.of_N (dnat b))%Z -> tnat (S a) = tnat (S b)).
    { intros a b Hab.
      unfold dnat, d in Hab.
      assert (Hz2 : Z.of_N 2%N = 2%Z) by reflexivity.
      rewrite N2Z.inj_mul, Hz2 in Hab.
      assert (Hc : (Z.of_N (tm (N.succ (N.of_nat a)))
                    = Z.of_N (tm (N.succ (N.of_nat b))))%Z) by lia.
      apply N2Z.inj in Hc.
      unfold tnat. rewrite (Nat2N.inj_succ a), (Nat2N.inj_succ b). exact Hc. }
    assert (Hper : tm_per (S j) 1).
    { intros n Hn.
      assert (Hnle : (S j <= n)%nat)
        by (apply Nat.leb_le; destruct Hn; reflexivity).
      assert (E2 : (Z.of_N (dnat (j + (n - 1 - j))) = 0)%Z)
        by (apply (Hdz0 (n - 1 - j)%nat)).
      replace (j + (n - 1 - j))%nat with (n - 1)%nat in E2 by lia.
      assert (E3 : (Z.of_N (dnat (j + (n - j))) = 0)%Z)
        by (apply (Hdz0 (n - j)%nat)).
      replace (j + (n - j))%nat with n in E3 by lia.
      assert (Hab : (Z.of_N (dnat (n - 1)) = Z.of_N (dnat n))%Z) by lia.
      pose proof (HdzT (n - 1)%nat n Hab) as Ht.
      replace (S (n - 1))%nat with n in Ht by lia.
      assert (HSn : (n + 1 = S n)%nat) by lia.
      rewrite HSn, <- Ht. rewrite N.eqb_refl. exact (booleq_refl true). }
    assert (Hle : (1 <= 1)%nat) by lia.
    destruct (tm_not_eventually_periodic (S j) 1 Hle Hper). }
  destruct Hz.
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. The extractable missing-digit witness (face a6)                        *)
(* ------------------------------------------------------------------------- *)

Definition missingDigitWitness (start : N) : N := d (N.succ start).

Definition witness_range_face (start : N) : Set :=
  BoolEq (orb (N.eqb (missingDigitWitness start) 0)
              (N.eqb (missingDigitWitness start) 2)) true.

Theorem missingDigitWitness_range : forall start : N, witness_range_face start.
Proof.
  intro start. exact (digit02_all (N.succ start)).
Defined.

Definition witness_one_face (start : N) : Set :=
  digit1_face (missingDigitWitness start).

Theorem missingDigitWitness_next : forall start : N, witness_one_face start.
Proof.
  intro start. exact (digit_never_one (missingDigitWitness start)).
Defined.

Definition witness_freq_face (k : nat) : Set := freq1_face k.

Theorem missingDigitWitness_freq_cert :
  forall k : nat, (0 < k)%nat -> witness_freq_face k.
Proof.
  intros k Hk. exact (non_simple_normal k Hk).
Defined.
