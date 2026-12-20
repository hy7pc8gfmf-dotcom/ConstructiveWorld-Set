(* Mission. Zero-axiom closure leaf.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.


(* ---------------- generic computation helpers ---------------- *)
(* All numerals are carrier-annotated; all Q/Z/N operations are fully
   qualified. Division names are never written with the bare slash
   notation. *)
Definition cp89_data_Npos (n : N) : positive :=
  match n with
  | N0 => xH
  | Npos p => p end.
Definition cp89_data_natpos (n : nat) : positive :=
  match N.of_nat n with
  | N0 => xH
  | Npos p => p end.
Definition cp89_data_QN (a b : N) : Q := Qmake (Z.of_N a) (cp89_data_Npos b).
Definition cp89_data_Q1 : Q := Qmake (1 : Z) xH.
(* Rocq 9.3 removed the Q0 constructor of Q; the additive zero is built  *)
(* from the Qmake constructor instead, which the probe verified. *)
Definition cp89_data_Q0 : Q := Qmake (0 : Z) xH.
Fixpoint cp89_data_Qpow (x : Q) (k : nat) : Q :=
  match k with
  | O => cp89_data_Q1
  | S k1 => Qmult x (cp89_data_Qpow x k1)
  end.
Fixpoint cp89_data_atanh_part (t : Q) (j K : nat) : Q :=
  match K with
  | O => cp89_data_Q0
  | S K1 =>
      Qplus (Qmult (cp89_data_Qpow t ((2 * j + 1)%nat))
                   (Qmake (2 : Z) (cp89_data_natpos ((2 * j + 1)%nat))))
            (cp89_data_atanh_part t (S j) K1)
  end.
Fixpoint cp89_data_sortedN (l : list N) : bool :=
  match l with
  | nil => true
  | x :: rest =>
      match rest with
      | nil => true
      | y :: _ => andb (N.ltb x y) (cp89_data_sortedN rest)
      end
  end.
Fixpoint cp89_data_prime_aux (fuel : nat) (d n : N) : bool :=
  match fuel with
  | O => false
  | S f =>
      if N.ltb n (N.mul d d)
      then true
      else if N.eqb (N.modulo n d) (0 : N)
           then false
           else cp89_data_prime_aux f (N.succ d) n
  end.
Definition cp89_data_primeb (n : N) : bool :=
  andb (N.ltb (1 : N) n)
       (cp89_data_prime_aux (N.to_nat (N.sqrt n)) (2 : N) n).
Fixpoint cp89_data_powcheck (fuel : nat) (q p : N) : bool :=
  match fuel with
  | O => false
  | S f =>
      if N.eqb q (1 : N)
      then false
      else if N.eqb (N.modulo q p) (0 : N)
           then match N.eqb (N.div q p) (1 : N) with
                | true => true
                | false => cp89_data_powcheck f (N.div q p) p
                end
           else false
  end.
Definition cp89_data_qN (n : N) : Q := Qmake (Z.of_N n) xH.





(* ---------------- scalar machine data (spec 3.4) ---------------- *)
Definition cp89_data_tau : N := (30030 : N).
Definition cp89_data_maxR : N := (182 : N).
Definition cp89_data_m0 : N := (17 : N).
Definition cp89_data_N0 : N := (877 : N).
Definition cp89_data_N0prime : N := (440 : N).
Definition cp89_data_Nbig : N := (100000 : N).
Definition cp89_data_x2416 : N := (2416 : N).
Definition cp89_data_n1208 : N := (1208 : N).





(* ---------------- block A: the m=17 machine (spec 3.4) ---------------- *)
(* Support table of v(t) = mu(t) for t < 17 plus the four long entries;  *)
(* the paper's period, breakpoints, and the F-scan re-checks.            *)
Definition vtab : list (N * Z) :=
    ((1 : N), (1 : Z)) :: ((2 : N), (Z.opp (1 : Z))) :: ((3 : N), (Z.opp (1 : Z))) :: ((5 : N), (Z.opp (1 : Z))) ::
    ((6 : N), (1 : Z)) :: ((7 : N), (Z.opp (1 : Z))) :: ((10 : N), (1 : Z)) :: ((11 : N), (Z.opp (1 : Z))) ::
    ((13 : N), (Z.opp (1 : Z))) :: ((14 : N), (1 : Z)) :: ((15 : N), (1 : Z)) :: ((30 : N), (Z.opp (1 : Z))) ::
    ((42 : N), (Z.opp (1 : Z))) :: ((110 : N), (Z.opp (1 : Z))) :: ((182 : N), (1 : Z)) :: nil
.

Definition cp89_data_F (x : N) : Z :=
  fold_right (fun kv acc => Z.add (Z.mul (snd kv) (Z.of_N (N.div x (fst kv)))) acc)
             Z0 vtab.

Definition cp89_data_vsum_Z : Z :=
  fold_right (fun kv acc => Z.add (snd kv) acc) Z0 vtab.
Lemma cp89_data_vsum_Z_eq : Z.eqb cp89_data_vsum_Z (Z.opp (3 : Z)) = true.
Proof. vm_compute. reflexivity. Qed.

Definition cp89_data_vsum_abs : N :=
  fold_right (fun kv acc => N.add (N.mul (Z.to_N (Z.abs (snd kv))) (fst kv)) acc)
             (0 : N) vtab.
Lemma cp89_data_vsum_abs_eq : N.eqb cp89_data_vsum_abs (451 : N) = true.
Proof. vm_compute. reflexivity. Qed.

Definition cp89_data_vsum_ratio : Q :=
  fold_right (fun kv acc =>
                Qplus (Qmake (snd kv) (cp89_data_Npos (fst kv))) acc)
             cp89_data_Q0 vtab.
Lemma cp89_data_vsum_ratio_eq : Qeq_bool (Qred cp89_data_vsum_ratio) cp89_data_Q0 = true.
Proof. vm_compute. reflexivity. Qed.





Definition cp89_data_F16 : bool := Z.eqb (cp89_data_F (16 : N)) (1 : Z).
Lemma cp89_data_F16_true : cp89_data_F16 = true.
Proof. vm_compute. reflexivity. Qed.

(* 15 upper pairs (s, b, c): F >= s on [b,c), paper-faithful predicate. *)
Definition Ipairs : list (N * N * N) :=
    ((1 : N), (67 : N), (126 : N)) :: ((1 : N), (157 : N), (176 : N)) :: ((1 : N), (179 : N), (220 : N)) ::
    ((1 : N), (223 : N), (275 : N)) :: ((1 : N), (277 : N), (330 : N)) :: ((1 : N), (359 : N), (429 : N)) ::
    ((2 : N), (17 : N), (22 : N)) :: ((2 : N), (23 : N), (26 : N)) :: ((2 : N), (29 : N), (35 : N)) ::
    ((2 : N), (47 : N), (52 : N)) :: ((2 : N), (59 : N), (65 : N)) :: ((2 : N), (71 : N), (78 : N)) ::
    ((2 : N), (79 : N), (88 : N)) :: ((2 : N), (191 : N), (210 : N)) :: ((3 : N), (19 : N), (21 : N)) :: nil
.
(* 14 lower pairs (s, b, c): F < s on [b,c). *)
Definition Jpairs : list (N * N * N) :=
    ((2 : N), (26 : N), (29 : N)) :: ((2 : N), (65 : N), (71 : N)) :: ((2 : N), (117 : N), (139 : N)) ::
    ((3 : N), (21 : N), (31 : N)) :: ((3 : N), (33 : N), (61 : N)) :: ((3 : N), (63 : N), (73 : N)) ::
    ((3 : N), (84 : N), (103 : N)) :: ((3 : N), (110 : N), (193 : N)) :: ((3 : N), (208 : N), (229 : N)) ::
    ((3 : N), (242 : N), (271 : N)) :: ((3 : N), (294 : N), (323 : N)) :: ((3 : N), (325 : N), (373 : N)) ::
    ((3 : N), (440 : N), (493 : N)) :: ((4 : N), (440 : N), (877 : N)) :: nil
.

Definition cp89_data_Ipair_ok (sbc : N * N * N) : bool :=
  match sbc with
  | (s, b, c) =>
      forallb (fun n => N.leb s (Z.to_N (cp89_data_F (N.of_nat n))))
              (seq (N.to_nat b) (N.to_nat (N.sub c b)))
  end.
Definition cp89_data_Jpair_ok (sbc : N * N * N) : bool :=
  match sbc with
  | (s, b, c) =>
      forallb (fun n => N.ltb (Z.to_N (cp89_data_F (N.of_nat n))) s)
              (seq (N.to_nat b) (N.to_nat (N.sub c b)))
  end.
Definition cp89_data_pairs_ok : bool :=
  andb (forallb cp89_data_Ipair_ok Ipairs) (forallb cp89_data_Jpair_ok Jpairs).
Lemma cp89_data_pairs_ok_true : cp89_data_pairs_ok = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cp89_data_pairs_count :
  andb (Nat.eqb (length Ipairs) (15 : nat)) (Nat.eqb (length Jpairs) (14 : nat)) = true.
Proof. vm_compute. reflexivity. Qed.

(* a_s breakpoint lists (spec 2.2 faces). *)
Definition a_up : list (N * N) := ((0 : N), (877 : N)) :: ((1 : N), (66 : N)) :: nil.
Definition a_lo : list (N * N) :=
  ((2 : N), (17 : N)) :: ((3 : N), (19 : N)) :: ((4 : N), (439 : N)) :: nil.

(* A, B, C, D in lowest terms; the generator recomputed them from the 29
   pairs and the a_s lists and they match these pinned literals. *)
Definition cp89_A : Q := (330879821 # 451479600)%Q.
Definition cp89_B : Q := (7947263209133439319019813175 # 26724131485672501961983321763)%Q.
Definition cp89_C : Q := (596254505776048463434437925167 # 2260790452838376035148667659251)%Q.
Definition cp89_D : Q := (17136403 # 21344400)%Q.
Definition cp89_data_det : Q := (338551707943854147307060175938105488002003855646143230462378838768707547 # 663875130382653464643342149182697481069186289834100955633830246302560000)%Q.
Lemma cp89_data_ABCD_det_eq :
  Qeq_bool (Qred (Qminus (Qmult cp89_A cp89_D) (Qmult cp89_B cp89_C)))
           (Qred cp89_data_det) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cp89_data_ABCD_det_pos : negb (Qle_bool cp89_data_det cp89_data_Q0) = true.
Proof. vm_compute. reflexivity. Qed.



Print Assumptions cp89_data_pairs_ok_true.

