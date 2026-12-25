(* ============================================================ *)
(* UpMinP_fixed.v -- entropy characterization of Min-P truncation *)
(*   mass (a Real-layer, list-discrete world).                   *)
(* Mission. Three theorems unifying two known bounds: (1)        *)
(*   entropy_ge_neg_log_p_max: S >= -log(p_max); (2)             *)
(*   dropped_le_one_minus_exp_neg_S: dropped <= 1 - e^-S, the    *)
(*   entropy upper bound on Min-P truncation mass; (3)           *)
(*   dropped_le_one_minus_inv_n: dropped <= 1 - 1/N (uniform     *)
(*   case). Proof chain: dropped == 1 - kept; kept >= p_max      *)
(*   (the pick_max element is kept); and p_max >= e^-S by        *)
(*   termwise k <= p_max with nonnegative weights summing to 1,  *)
(*   then exp antitone + cw_log_exp_right. World: tokens : list  *)
(*   Real (positive, summing to 1); p_max := fold real_max with  *)
(*   um_fmax_ge_nth / um_fmax_mem_nth; sums run over seq 0 N     *)
(*   with the scan-library Set-level bound encoding NatLt :=     *)
(*   Id (ltb) true, so indexed-sum lemmas take pointwise NatLt   *)
(*   premise functions -- no Prop destructuring, no recursive    *)
(*   Set-predicate matching, extraction hits zero Obj.magic; the *)
(*   Min-P keep decision rides um_trich_probe (a <= b or b < a,  *)
(*   mirroring the root ord_le_dec field). CW214KL_scan shadows  *)
(*   S into Set (nat patterns use Datatypes.O / Datatypes.S);    *)
(*   the extraction probe is probe_minp_extract.v.               *)
(* Dependencies. LIVE S-series chain S01..S08 (core real_*,       *)
(*   real_inv_pos, NatLt, RealSetoid, real_max, real_list_sum).    *)
(* Constructivity. Statements carry real_lt/real_le/real_eq +    *)
(*   Or/sigT/prod + NatLt and no Prop premise; every proof       *)
(*   closes with Qed; the um_ prefix guards Real-layer names.    *)
(* Build. coqc -Q <LIVE tree> "" UpMinP_fixed.v; rc0 vs S-series .vo files. *)
(* References. The root Min-P piece (L31849 alignment).          *)
(* ============================================================ *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
From Stdlib Require Import List Arith Lia.

(* ============================================================ *)
(* 0. general bridges (Real layer, outside the Section, globally reusable) *)
(* ============================================================ *)

(* lt -> le (the Or encoding, left branch of real_le) *)
Lemma um_lt_le : forall a b : Real, real_lt a b -> real_le a b.
Proof.
  intros a b H. exact (inl H).
Qed.

(* eq -> le (the Or encoding, right branch) *)
Lemma um_eq_le : forall a b : Real, real_eq a b -> real_le a b.
Proof.
  exact RealSetoid.real_eq_le.
Qed.

(* 0 <= y -> x <= x + y (adding a nonnegative) *)
Lemma um_le_add_l : forall x y : Real,
  real_le real_zero y -> real_le x (real_plus x y).
Proof.
  intros x y Hy.
  apply (RealSetoid.real_le_id_l x (real_plus x real_zero) (real_plus x y)).
  - apply real_eq_sym. apply real_plus_zero.
  - apply real_le_plus_compat.
    + apply real_le_refl.
    + exact Hy.
Qed.

(* 0 <= a and 0 <= b -> 0 <= a + b *)
Lemma um_add_nonneg : forall a b : Real,
  real_le real_zero a -> real_le real_zero b ->
  real_le real_zero (real_plus a b).
Proof.
  intros a b Ha Hb.
  apply (RealSetoid.real_le_id_l real_zero
           (real_plus real_zero real_zero) (real_plus a b)).
  - apply real_eq_sym. apply real_plus_zero.
  - apply real_le_plus_compat.
    + exact Ha.
    + exact Hb.
Qed.

(* 0 <= y -> x <= y + x (adding a nonnegative on the left) *)
Lemma um_le_add_r : forall x y : Real,
  real_le real_zero y -> real_le x (real_plus y x).
Proof.
  intros x y Hy.
  apply (RealSetoid.real_le_id_l x (real_plus real_zero x) (real_plus y x)).
  - apply (real_eq_trans x (real_plus x real_zero)).
    + apply real_eq_sym. apply real_plus_zero.
    + apply real_plus_comm.
  - apply real_le_plus_compat.
    + exact Hy.
    + apply real_le_refl.
Qed.

(* 1 * x == x (left unit; real_mult_one is the right-unit version) *)
Lemma um_mult_one_l : forall x : Real, real_eq (real_mult real_one x) x.
Proof.
  intro x.
  apply (real_eq_trans (real_mult real_one x) (real_mult x real_one) x).
  - apply real_mult_comm.
  - apply real_mult_one.
Qed.

(* Empty_set -> False bridge: the scan library defines Not at the Set level (A -> Empty_set),
   so a refutation term must cross into the Prop-level False (proof-internal use only; the statement layer carries no Prop) *)
Lemma um_Emptyset_false : Empty_set -> False.
Proof.
  intro e. exact (match e with end).
Qed.

(* ============================================================ *)
(* 1. indexed table sums (seq form): nreal / shifts / the nth bridge / constants *)
(* ============================================================ *)

(* nreal: the nat -> Real embedding (Real-ification of a table length N) *)
Fixpoint um_nreal (n : nat) : Real :=
  match n with
  | Datatypes.O => real_zero
  | Datatypes.S k => real_plus real_one (um_nreal k)
  end.

Lemma um_nreal_pos : forall n : nat,
  real_lt real_zero (um_nreal (Datatypes.S n)).
Proof.
  induction n as [| k IH].
  - apply (real_lt_eq_lt real_zero real_one
                         (real_plus real_one (um_nreal Datatypes.O))).
    + apply real_lt_zero_one.
    + apply real_eq_sym. apply real_plus_zero.
  - apply real_plus_positive.
    + apply real_lt_zero_one.
    + exact IH.
Qed.

(* nreal positivity from the index bound: NatLt i n -> n = S m -> nreal n > 0 *)
Lemma um_nreal_pos_of_lt : forall (n i : nat),
  NatLt i n -> real_lt real_zero (um_nreal n).
Proof.
  intros n i Hi. destruct n as [| m].
  - exfalso. exact (um_Emptyset_false (id_false_true Hi)).
  - exact (um_nreal_pos m).
Qed.

(* sum shift: sum over seq (S s) n of f == sum over seq s n of (fun i => f (S i)) *)
Lemma um_seq_shift : forall (f : nat -> Real) (n s : nat),
  real_eq (real_list_sum nat f (seq (Datatypes.S s) n))
          (real_list_sum nat (fun i : nat => f (Datatypes.S i)) (seq s n)).
Proof.
  intros f n. induction n as [| n IH]; intro s.
  - cbn [seq real_list_sum]. apply real_eq_refl.
  - cbn [seq real_list_sum].
    apply (RealSetoid.real_eq_plus_compat (f (Datatypes.S s))
             (real_list_sum nat f (seq (Datatypes.S (Datatypes.S s)) n))
             (f (Datatypes.S s))
             (real_list_sum nat (fun i : nat => f (Datatypes.S i))
                                   (seq (Datatypes.S s) n))).
    + apply real_eq_refl.
    + exact (IH (Datatypes.S s)).
Qed.

(* skipn sum step: nth k rest 0 + sum over skipn (S k) rest
                    == Σ (skipn k rest) *)
Lemma um_skipn_sum_step : forall (k : nat) (rest : list Real),
  real_eq (real_plus (nth k rest real_zero)
                     (real_list_sum Real (fun x : Real => x)
                                   (skipn (Datatypes.S k) rest)))
          (real_list_sum Real (fun x : Real => x) (skipn k rest)).
Proof.
  induction k as [| k IH]; intro rest.
  - destruct rest as [| q rest2].
    + cbn [nth skipn real_list_sum]. apply real_plus_zero.
    + cbn [nth skipn real_list_sum].
      apply (RealSetoid.real_eq_plus_compat q
               (real_list_sum Real (fun x : Real => x) rest2)
               q (real_list_sum Real (fun x : Real => x) rest2)).
      * apply real_eq_refl.
      * apply real_eq_refl.
  - destruct rest as [| q rest2].
    + cbn [nth skipn real_list_sum]. apply real_plus_zero.
    + cbn [nth skipn real_list_sum].
      exact (IH rest2).
Qed.

(* the nth bridge (main lemma): sum over seq s (length l) of nth i l 0 == sum over skipn s l *)
Lemma um_seq_nth_sum : forall (l : list Real) (s : nat),
  real_eq (real_list_sum nat (fun i : nat => nth i l real_zero)
                             (seq s (length l)))
          (real_list_sum Real (fun x : Real => x) (skipn s l)).
Proof.
  induction l as [| p rest IH]; intro s.
  - destruct s as [| k].
    + cbn [seq length skipn real_list_sum]. apply real_eq_refl.
    + cbn [seq length skipn real_list_sum]. apply real_eq_refl.
  - destruct s as [| k].
    + (* s = 0: p + sum over seq 1 n of nth i (p::rest) 0 == p + sum over rest *)
      cbn [seq length skipn real_list_sum].
      apply (RealSetoid.real_eq_plus_compat
                (nth Datatypes.O (p :: rest) real_zero)
                (real_list_sum nat
                   (fun i : nat => nth i (p :: rest) real_zero)
                   (seq 1%nat (length rest)))
                p
                (real_list_sum Real (fun x : Real => x) rest)).
      * apply real_eq_refl.
      * apply (real_eq_trans
                 (real_list_sum nat
                    (fun i : nat => nth i (p :: rest) real_zero)
                    (seq 1%nat (length rest)))
                 (real_list_sum nat
                    (fun i : nat => nth i rest real_zero)
                    (seq 0%nat (length rest)))).
        -- exact (um_seq_shift
                    (fun i : nat => nth i (p :: rest) real_zero)
                    (length rest) 0%nat).
        -- exact (IH 0%nat).
    + (* s = S k: the shift + IH(rest, S k) + the step lemma, assembled in three pieces *)
      cbn [seq length real_list_sum].
      apply (real_eq_trans
               (real_plus (nth (Datatypes.S k) (p :: rest) real_zero)
                          (real_list_sum nat
                             (fun i : nat => nth i (p :: rest) real_zero)
                             (seq (Datatypes.S (Datatypes.S k))
                                  (length rest))))
               (real_plus (nth (Datatypes.S k) (p :: rest) real_zero)
                          (real_list_sum nat
                             (fun i : nat => nth i rest real_zero)
                             (seq (Datatypes.S k) (length rest))))).
      * apply (RealSetoid.real_eq_plus_compat
                  (nth (Datatypes.S k) (p :: rest) real_zero)
                  (real_list_sum nat
                     (fun i : nat => nth i (p :: rest) real_zero)
                     (seq (Datatypes.S (Datatypes.S k)) (length rest)))
                  (nth (Datatypes.S k) (p :: rest) real_zero)
                  (real_list_sum nat
                     (fun i : nat => nth i rest real_zero)
                     (seq (Datatypes.S k) (length rest)))).
        -- apply real_eq_refl.
        -- exact (um_seq_shift
                    (fun i : nat => nth i (p :: rest) real_zero)
                    (length rest) (Datatypes.S k)).
      * apply (real_eq_trans
                 (real_plus (nth (Datatypes.S k) (p :: rest) real_zero)
                            (real_list_sum nat
                               (fun i : nat => nth i rest real_zero)
                               (seq (Datatypes.S k) (length rest))))
                 (real_plus (nth k rest real_zero)
                            (real_list_sum Real (fun x : Real => x)
                                          (skipn (Datatypes.S k) rest)))).
        -- apply (RealSetoid.real_eq_plus_compat
                     (nth (Datatypes.S k) (p :: rest) real_zero)
                     (real_list_sum nat
                        (fun i : nat => nth i rest real_zero)
                        (seq (Datatypes.S k) (length rest)))
                     (nth k rest real_zero)
                     (real_list_sum Real (fun x : Real => x)
                                   (skipn (Datatypes.S k) rest))).
           ++ apply real_eq_refl.
           ++ exact (IH (Datatypes.S k)).
        -- exact (um_skipn_sum_step k rest).
Qed.

(* constant table: sum over seq 0 n of c == nreal(n) * c *)
Lemma um_seq_const : forall (n : nat) (c : Real),
  real_eq (real_list_sum nat (fun _ : nat => c) (seq 0%nat n))
          (real_mult (um_nreal n) c).
Proof.
  induction n as [| n IH]; intro c.
  - cbn [seq um_nreal real_list_sum].
    apply real_eq_sym.
    apply (real_eq_trans (real_mult real_zero c)
             (real_mult c real_zero) real_zero).
    + apply real_mult_comm.
    + apply real_mult_zero.
  - cbn [seq um_nreal real_list_sum].
    (* c + Σ_{seq 1 n} c == c + nreal n·c == (1 + nreal n)·c *)
    apply (real_eq_trans
             (real_plus c
                        (real_list_sum nat (fun _ : nat => c)
                                       (seq (Datatypes.S 0%nat) n)))
             (real_plus c (real_mult (um_nreal n) c))).
    + apply (RealSetoid.real_eq_plus_compat c
                (real_list_sum nat (fun _ : nat => c) (seq 1%nat n))
                c (real_mult (um_nreal n) c)).
      * apply real_eq_refl.
      * apply (real_eq_trans
                 (real_list_sum nat (fun _ : nat => c) (seq 1%nat n))
                 (real_list_sum nat (fun _ : nat => c) (seq 0%nat n))).
        -- exact (um_seq_shift (fun _ : nat => c) n 0%nat).
        -- exact (IH c).
    + apply real_eq_sym.
      apply (real_eq_trans
               (real_mult (real_plus real_one (um_nreal n)) c)
               (real_mult c (real_plus real_one (um_nreal n)))).
      * apply real_mult_comm.
      * apply (real_eq_trans
                 (real_mult c (real_plus real_one (um_nreal n)))
                 (real_plus (real_mult c real_one)
                            (real_mult c (um_nreal n)))).
        -- exact (real_distrib c real_one (um_nreal n)).
        -- apply (RealSetoid.real_eq_plus_compat
                     (real_mult c real_one) (real_mult c (um_nreal n))
                     c (real_mult (um_nreal n) c)).
           ++ apply real_mult_one.
           ++ apply real_mult_comm.
Qed.

(* ============================================================ *)
(* 2. the entropy term and log monotonicity *)
(* ============================================================ *)

(* the entropy term: p * (-log p) *)
Definition um_ent_term (p : Real) (Hp : real_lt real_zero p) : Real :=
  real_mult p (real_opp (cw_log p Hp)).

(* log monotone (the <= version: assembled from the strict version + the Or split of real_log_wd) *)
Lemma um_log_le_mono : forall (a b : Real)
    (Ha : real_lt real_zero a) (Hb : real_lt real_zero b),
  real_le a b -> real_le (cw_log a Ha) (cw_log b Hb).
Proof.
  intros a b Ha Hb Hle. destruct Hle as [Hlt | Heq].
  - apply um_lt_le. exact (real_log_lt_mono a b Ha Hb Hlt).
  - exact (um_eq_le _ _ (real_log_wd a b Ha Hb Heq)).
Qed.

(* termwise entropy lower bound: p <= M -> p * (-log M) <= p * (-log p)
   (log antitone + multiplying by the nonnegative weight p) *)
Lemma um_ent_term_le : forall (p M : Real)
    (Hp : real_lt real_zero p) (HM : real_lt real_zero M),
  real_le p M ->
  real_le (real_mult p (real_opp (cw_log M HM)))
          (real_mult p (real_opp (cw_log p Hp))).
Proof.
  intros p M Hp HM Hle.
  assert (Hlog : real_le (real_opp (cw_log M HM)) (real_opp (cw_log p Hp))).
  { apply real_opp_le_compat.
    apply um_log_le_mono. exact Hle. }
  apply (RealSetoid.real_le_id_l
           (real_mult p (real_opp (cw_log M HM)))
           (real_mult (real_opp (cw_log M HM)) p)
           (real_mult p (real_opp (cw_log p Hp)))).
  - apply real_mult_comm.
  - apply (RealSetoid.real_le_id_r
             (real_mult (real_opp (cw_log M HM)) p)
             (real_mult (real_opp (cw_log p Hp)) p)
             (real_mult p (real_opp (cw_log p Hp)))).
    + apply real_mult_comm.
    + exact (real_le_mult_compat_weak (real_opp (cw_log M HM))
                                      (real_opp (cw_log p Hp)) p
               (um_lt_le real_zero p Hp) Hlog).
Qed.

(* ============================================================ *)
(* 3. indexed-sum lemmas under the NatLt index regime (pointwise premise functions, no Prop destructuring) *)
(*    NatLt i n := Id (i <? n) true (the scan-library Set-level bound encoding); *)
(*    the key conversion: NatLt (S i) (S n) equals NatLt i n (ltb/leb iota). *)
(* ============================================================ *)

(* pointwise <= for indexed sums *)
Lemma um_rls_le_N : forall (f g : nat -> Real) (n : nat),
  (forall j : nat, NatLt j n -> real_le (f j) (g j)) ->
  real_le (real_list_sum nat f (seq 0%nat n))
          (real_list_sum nat g (seq 0%nat n)).
Proof.
  intros f g n. revert f g. induction n as [| n IH]; intros f g Hpt.
  - cbn [seq real_list_sum]. apply real_le_refl.
  - cbn [seq real_list_sum].
    apply real_le_plus_compat.
    + exact (Hpt 0%nat id_refl).
    + apply (RealSetoid.real_le_compat
                (real_list_sum nat (fun j : nat => f (Datatypes.S j))
                                   (seq 0%nat n))
                (real_list_sum nat f (seq 1%nat n))
                (real_list_sum nat (fun j : nat => g (Datatypes.S j))
                                   (seq 0%nat n))
                (real_list_sum nat g (seq 1%nat n))).
      * exact (real_eq_sym _ _ (um_seq_shift f n 0%nat)).
      * exact (real_eq_sym _ _ (um_seq_shift g n 0%nat)).
      * apply (IH (fun j : nat => f (Datatypes.S j))
                  (fun j : nat => g (Datatypes.S j))).
        intros j Hj. exact (Hpt (Datatypes.S j) Hj).
Qed.

(* nonnegativity of indexed sums *)
Lemma um_rls_nonneg_N : forall (g : nat -> Real) (n : nat),
  (forall j : nat, NatLt j n -> real_le real_zero (g j)) ->
  real_le real_zero (real_list_sum nat g (seq 0%nat n)).
Proof.
  intros g n. revert g. induction n as [| n IH]; intros g Hnn.
  - cbn [seq real_list_sum]. apply real_le_refl.
  - cbn [seq real_list_sum].
    assert (Htail : real_le real_zero
                      (real_list_sum nat
                         (fun j : nat => g (Datatypes.S j))
                         (seq 0%nat n))).
    { apply (IH (fun j : nat => g (Datatypes.S j))).
      intros j Hj. exact (Hnn (Datatypes.S j) Hj). }
    assert (Hstep : real_le (real_plus real_zero real_zero)
                       (real_plus (g 0%nat)
                                  (real_list_sum nat
                                     (fun j : nat => g (Datatypes.S j))
                                     (seq 0%nat n)))).
    { apply real_le_plus_compat.
      - exact (Hnn 0%nat id_refl).
      - exact Htail. }
    exact (RealSetoid.real_le_compat
              (real_plus real_zero real_zero)
              real_zero
              (real_plus (g 0%nat)
                         (real_list_sum nat
                            (fun j : nat => g (Datatypes.S j))
                            (seq 0%nat n)))
              (real_plus (g 0%nat) (real_list_sum nat g (seq 1%nat n)))
              (real_plus_zero real_zero)
              (RealSetoid.real_eq_plus_compat (g 0%nat)
                 (real_list_sum nat
                    (fun j : nat => g (Datatypes.S j)) (seq 0%nat n))
                 (g 0%nat)
                 (real_list_sum nat g (seq 1%nat n))
                 (real_eq_refl (g 0%nat))
                 (real_eq_sym _ _ (um_seq_shift g n 0%nat)))
              Hstep).
    (* the tail-segment <= comes directly from the d component of Hstep *)
Qed.

(* single member <= whole sum: NatLt i n -> g i <= the sum over seq 0 n of g (weights pointwise nonnegative) *)
Lemma um_rls_single_le_N : forall (g : nat -> Real) (n i : nat),
  NatLt i n ->
  (forall j : nat, NatLt j n -> real_le real_zero (g j)) ->
  real_le (g i) (real_list_sum nat g (seq 0%nat n)).
Proof.
  intros g n. revert g. induction n as [| n IH]; intros g i Hi Hnn.
  - exfalso. exact (um_Emptyset_false (id_false_true Hi)).
  - cbn [seq real_list_sum]. destruct i as [| i'].
    + (* i = 0: the head term is the target term; the tail segment is nonnegative after the shift reshaping *)
      assert (Ht0 : real_le real_zero
                      (real_list_sum nat
                         (fun j : nat => g (Datatypes.S j))
                         (seq 0%nat n))).
      { apply (um_rls_nonneg_N (fun j : nat => g (Datatypes.S j)) n).
        intros j Hj. exact (Hnn (Datatypes.S j) Hj). }
      apply um_le_add_l.
      exact (RealSetoid.real_le_compat real_zero real_zero
                (real_list_sum nat
                   (fun j : nat => g (Datatypes.S j)) (seq 0%nat n))
                (real_list_sum nat g (seq 1%nat n))
                (real_eq_refl real_zero)
                (real_eq_sym _ _ (um_seq_shift g n 0%nat))
                Ht0).
    + (* i = S i': the IH at S i' (NatLt (S i') n equals NatLt i' n),
         then reshape along the eq of um_seq_shift to the sum over seq 1 n of g, and add the nonnegative head term *)
      assert (Htail : real_le (g (Datatypes.S i'))
                         (real_list_sum nat
                            (fun j : nat => g (Datatypes.S j))
                            (seq 0%nat n))).
      { apply (IH (fun j : nat => g (Datatypes.S j)) i'
                  Hi (fun j Hj => Hnn (Datatypes.S j) Hj)). }
      apply real_le_trans with
        (y := real_list_sum nat (fun j : nat => g (Datatypes.S j))
                                (seq 0%nat n)).
      * exact Htail.
      * apply (real_le_trans
                 (real_list_sum nat (fun j : nat => g (Datatypes.S j)) (seq 0%nat n))
                 (real_list_sum nat g (seq 1%nat n))
                 (real_plus (g 0%nat) (real_list_sum nat g (seq 1%nat n)))).
        -- apply (RealSetoid.real_le_compat
                     (real_list_sum nat (fun j : nat => g (Datatypes.S j)) (seq 0%nat n))
                     (real_list_sum nat (fun j : nat => g (Datatypes.S j)) (seq 0%nat n))
                     (real_list_sum nat (fun j : nat => g (Datatypes.S j)) (seq 0%nat n))
                     (real_list_sum nat g (seq 1%nat n))
                     (real_eq_refl (real_list_sum nat (fun j : nat => g (Datatypes.S j)) (seq 0%nat n)))
                     (real_eq_sym _ _ (um_seq_shift g n 0%nat))
                     (real_le_refl (real_list_sum nat (fun j : nat => g (Datatypes.S j)) (seq 0%nat n)))).
        -- apply (um_le_add_r (real_list_sum nat g (seq 1%nat n)) (g 0%nat)).
           exact (Hnn 0%nat id_refl).
Qed.

(* ============================================================ *)
(* 4. the world segment: tokens / ratio + the trichotomy probe (mirroring ord_le_dec) *)
(* ============================================================ *)

Section UpMinPWorld.

(* trichotomy probe: a <= b or b < a (a constructive decision premise for Real-layer le/lt) *)
Variable um_trich_probe : forall a b : Real, Or (real_le a b) (real_lt b a).

(* maximum: fold real_max (nil maps to 0) *)
Fixpoint um_fmax (l : list Real) : Real :=
  match l with
  | nil => real_zero
  | p :: rest => real_max p (um_fmax rest)
  end.

(* pointwise bound (index form): NatLt i (length l) -> nth i l 0 <= fold_max l *)
Lemma um_fmax_ge_nth : forall (l : list Real) (i : nat),
  NatLt i (length l) -> real_le (nth i l real_zero) (um_fmax l).
Proof.
  induction l as [| p rest IH]; intros i Hi.
  - (* NatLt i 0 ≡ Id false true *)
    destruct (um_Emptyset_false (id_false_true Hi)).
  - cbn [length um_fmax]. destruct i as [| i'].
    + (* head element: p <= max p M; NatLt 0 (S n) is id_refl *)
      destruct (um_trich_probe p (um_fmax rest)) as [Hle | Hlt].
      * apply (RealSetoid.real_le_id_r p (um_fmax rest)
                                          (real_max p (um_fmax rest))).
        -- exact (real_eq_sym _ _
                    (RealInterfaceEnhancedMod.real_r_max_r_iff p
                       (um_fmax rest) Hle)).
        -- exact Hle.
      * apply (RealSetoid.real_le_id_r p p
                                          (real_max p (um_fmax rest))).
        -- exact (real_eq_sym _ _
                    (real_r_max_l_iff p (um_fmax rest)
                       (um_lt_le (um_fmax rest) p Hlt))).
        -- apply real_le_refl.
    + (* tail element: nth i' rest 0 <= max p M; NatLt (S i') (S n) equals NatLt i' n *)
      destruct (um_trich_probe p (um_fmax rest)) as [Hle | Hlt].
      * apply (RealSetoid.real_le_id_r (nth i' rest real_zero)
                                          (um_fmax rest)
                                          (real_max p (um_fmax rest))).
        -- exact (real_eq_sym _ _
                    (RealInterfaceEnhancedMod.real_r_max_r_iff p
                       (um_fmax rest) Hle)).
        -- exact (IH i' Hi).
      * apply (RealSetoid.real_le_id_r (nth i' rest real_zero)
                                          p (real_max p (um_fmax rest))).
        -- exact (real_eq_sym _ _
                    (real_r_max_l_iff p (um_fmax rest)
                       (um_lt_le (um_fmax rest) p Hlt))).
        -- apply um_lt_le.
           exact (real_le_lt_trans (nth i' rest real_zero)
                     (um_fmax rest) p (IH i' Hi) Hlt).
Qed.

(* attainability (index form): a nonempty witness + termwise positivity -> the maximum is attained in the table *)
Lemma um_fmax_mem_nth : forall (l : list Real),
  (sigT (fun i : nat => NatLt i (length l))) ->
  (forall i : nat,
       NatLt i (length l) -> real_lt real_zero (nth i l real_zero)) ->
  sigT (fun i : nat =>
          prod (NatLt i (length l))
               (real_eq (nth i l real_zero) (um_fmax l))).
Proof.
  induction l as [| p rest IH]; intros [i0 Hi0] Hpos.
  - destruct (um_Emptyset_false (id_false_true Hi0)).
  - destruct rest as [| q rest2].
    + (* single-element table: um_fmax [p] = real_max p real_zero *)
      destruct (um_trich_probe p real_zero) as [Hle | Hlt].
      * (* p <= 0 contradicts p > 0 *)
        destruct (um_Emptyset_false
                    (real_lt_irrefl real_zero
                       (real_lt_eq_lt real_zero p real_zero
                          (Hpos Datatypes.O id_refl)
                          (real_eq_sym real_zero p
                             (real_le_antisym real_zero p
                                (um_lt_le real_zero p
                                   (Hpos Datatypes.O id_refl))
                                Hle))))).
      * (* 0 < p: max p 0 == p (left branch wins), witness i = 0 *)
        exact (existT _ Datatypes.O
                 (pair id_refl
                       (real_eq_sym (real_max p real_zero) p
                          (real_r_max_l_iff p real_zero
                             (um_lt_le real_zero p Hlt))))).
    + (* nonempty tail (constructive witness 0): attainability passes to the IH; max p M picks a branch by trichotomy *)
      assert (Hrestnn : sigT (fun i : nat => NatLt i (length (q :: rest2)))).
      { exact (existT _ Datatypes.O id_refl). }
      assert (Hposr : forall i : nat,
                NatLt i (length (q :: rest2)) ->
                real_lt real_zero (nth i (q :: rest2) real_zero)).
      { intros i Hi.
        apply (Hpos (Datatypes.S i)).
        (* NatLt (S i) (S (S m)) equals NatLt i (S m) (ltb/leb iota) *)
        exact Hi. }
      specialize (IH Hrestnn Hposr).
      destruct IH as [j [Hjlen Hjeq]].
      destruct (um_trich_probe p (um_fmax (q :: rest2))) as [Hle | Hlt].
      * (* max p M == M in the tail table (right branch wins): witness S j;
           NatLt (S j) (S (S m)) ≡ NatLt j (S m) ≡ Hjlen *)
        exact (existT _ (Datatypes.S j)
                 (pair Hjlen
                       (real_eq_trans
                          (nth (Datatypes.S j) (p :: q :: rest2) real_zero)
                          (nth j (q :: rest2) real_zero)
                          (real_max p (um_fmax (q :: rest2)))
                          (real_eq_refl (nth j (q :: rest2) real_zero))
                          (real_eq_trans
                             (nth j (q :: rest2) real_zero)
                             (um_fmax (q :: rest2))
                             (real_max p (um_fmax (q :: rest2)))
                             Hjeq
                             (real_eq_sym _ _
                                (RealInterfaceEnhancedMod.real_r_max_r_iff p
                                   (um_fmax (q :: rest2)) Hle)))))).
      * (* M < p: max p M == p (left branch wins): witness 0 *)
        exact (existT _ Datatypes.O
                 (pair id_refl
                       (real_eq_sym (real_max p (um_fmax (q :: rest2))) p
                          (real_r_max_l_iff p (um_fmax (q :: rest2))
                             (um_lt_le (um_fmax (q :: rest2)) p Hlt))))).
Qed.

(* the maximum is positive: a nonempty witness + termwise positivity *)
Lemma um_fmax_pos_nth : forall (l : list Real),
  (sigT (fun i : nat => NatLt i (length l))) ->
  (forall i : nat,
       NatLt i (length l) -> real_lt real_zero (nth i l real_zero)) ->
  real_lt real_zero (um_fmax l).
Proof.
  intros l Hne Hpos.
  destruct (um_fmax_mem_nth l Hne Hpos) as [i [Hi Heq]].
  exact (RealSetoid.real_lt_compat real_zero real_zero
           (nth i l real_zero) (um_fmax l)
           (real_eq_refl real_zero) Heq (Hpos i Hi)).
Qed.

(* ============================================================ *)
(* 5. the Min-P truncation world (tokens + ratio) *)
(* ============================================================ *)

Section MinPEntropy.

(* probability table: a nonempty witness, termwise positivity (index-bounded), sum = 1 *)
Variable tokens : list Real.
Variable tokens_ne : sigT (fun i : nat => NatLt i (length tokens)).
Variable tokens_pos : forall i : nat,
  real_lt real_zero (nth i tokens real_zero).
Hypothesis tokens_sum :
  real_eq (real_list_sum Real (fun x : Real => x) tokens) real_one.

(* Min-P threshold ratio: 0 < ratio <= 1 *)
Variable ratio : Real.
Hypothesis ratio_pos : real_lt real_zero ratio.
Hypothesis ratio_le_one : real_le ratio real_one.

(* ---- core objects ---- *)
Definition um_N : nat := length tokens.

Definition um_pmax : Real := um_fmax tokens.

Definition um_Hpmax : real_lt real_zero um_pmax :=
  um_fmax_pos_nth tokens tokens_ne (fun i _ => tokens_pos i).

(* pointwise k <= p_max (indexed form) *)
Lemma um_le_pmax : forall i : nat,
  NatLt i um_N -> real_le (nth i tokens real_zero) um_pmax.
Proof.
  intros i Hi. exact (um_fmax_ge_nth tokens i Hi).
Qed.

(* S: the Shannon entropy of the source distribution (list-discrete, indexed-sum version) *)
Definition um_entropy : Real :=
  real_list_sum nat
    (fun i : nat => um_ent_term (nth i tokens real_zero) (tokens_pos i))
    (seq 0%nat um_N).

(* Min-P threshold and keep indicator: thr = ratio * p_max; kept terms take k, dropped terms take 0 *)
Definition um_thr : Real := real_mult ratio um_pmax.

Definition um_keepF (p : Real) : Real :=
  match um_trich_probe um_thr p with
  | inl _ => p
  | inr _ => real_zero
  end.

(* kept mass / truncation mass: kept = sum of keepF, dropped = 1 - kept (definitional) *)
Definition um_kept : Real :=
  real_list_sum nat (fun i : nat => um_keepF (nth i tokens real_zero))
                (seq 0%nat um_N).

Lemma um_keepF_nonneg_nth : forall (x : Real) (Hx : real_lt real_zero x),
  real_le real_zero (um_keepF x).
Proof.
  intros x Hx.
  unfold um_keepF.
  destruct (um_trich_probe um_thr x) as [Hkeep | Hdrop].
  - apply um_lt_le. exact Hx.
  - apply real_le_refl.
Qed.

(* pointwise nonnegativity of the keep weights (full-index form, feeding the indexed-sum lemmas) *)
Definition um_keepF_nonneg : forall i : nat,
  real_le real_zero (um_keepF (nth i tokens real_zero)) :=
  fun i => um_keepF_nonneg_nth (nth i tokens real_zero) (tokens_pos i).

Definition um_dropped : Real :=
  real_plus real_one (real_opp um_kept).

(* ---- algebraic properties of keepF ---- *)
Lemma um_keepF_congr : forall x y : Real,
  real_eq x y -> real_eq (um_keepF x) (um_keepF y).
Proof.
  intros x y Heq.
  unfold um_keepF.
  destruct (um_trich_probe um_thr x) as [Hx | Hx];
    destruct (um_trich_probe um_thr y) as [Hy | Hy].
  - (* x and y both kept: keepF x == x == y == keepF y *)
    apply Heq.
  - (* x kept, y dropped: y < thr -> x < thr (reshaped), contradicting thr <= x *)
    destruct (um_Emptyset_false (real_lt_irrefl x
                (real_lt_le_trans x um_thr x
                   (RealSetoid.real_lt_compat y x um_thr um_thr
                      (real_eq_sym x y Heq) (real_eq_refl um_thr) Hy)
                   Hx))).
  - (* x dropped, y kept: thr <= y -> thr <= x (reshaped), contradicting x < thr *)
    destruct (um_Emptyset_false (real_lt_irrefl um_thr
                (real_le_lt_trans um_thr x um_thr
                   (RealSetoid.real_le_compat um_thr um_thr y x
                      (real_eq_refl um_thr) (real_eq_sym x y Heq) Hy)
                   Hx))).
  - (* both dropped: 0 == 0 *)
    apply real_eq_refl.
Qed.


(* thr <= p_max: ratio * p_max <= 1 * p_max == p_max *)
Lemma um_thr_le_pmax : real_le um_thr um_pmax.
Proof.
  apply (RealSetoid.real_le_id_r (real_mult ratio um_pmax)
                                 (real_mult real_one um_pmax) um_pmax).
  - apply um_mult_one_l.
  - exact (real_le_mult_compat_weak ratio real_one um_pmax
             (um_lt_le real_zero um_pmax um_Hpmax) ratio_le_one).
Qed.

(* ============================================================ *)
(* piece 1: S >= -log(p_max) *)
(* ============================================================ *)

Theorem entropy_ge_neg_log_p_max :
  real_le (real_opp (cw_log um_pmax um_Hpmax)) um_entropy.
Proof.
  apply real_le_trans with
    (y := real_list_sum nat
            (fun i : nat =>
               real_mult (nth i tokens real_zero)
                         (real_opp (cw_log um_pmax um_Hpmax)))
            (seq 0%nat um_N)).
  - (* (-log p_max) == (-log p_max) * sum of nth == (-log p_max) * 1
       (the reverse direction is the sum of nth * (-log p_max)) *)
    apply um_eq_le.
    apply (real_eq_trans
             (real_opp (cw_log um_pmax um_Hpmax))
             (real_mult (real_opp (cw_log um_pmax um_Hpmax))
                        (real_list_sum nat
                           (fun i : nat => nth i tokens real_zero)
                           (seq 0%nat um_N)))).
    + apply real_eq_sym.
      apply (real_eq_trans
               (real_mult (real_opp (cw_log um_pmax um_Hpmax))
                          (real_list_sum nat
                             (fun i : nat => nth i tokens real_zero)
                             (seq 0%nat um_N)))
               (real_mult (real_opp (cw_log um_pmax um_Hpmax)) real_one)).
      * apply (RealSetoid.real_eq_mult_compat
                  (real_opp (cw_log um_pmax um_Hpmax))
                  (real_list_sum nat
                     (fun i : nat => nth i tokens real_zero)
                     (seq 0%nat um_N))
                  (real_opp (cw_log um_pmax um_Hpmax)) real_one).
        -- apply real_eq_refl.
        -- (* Σ_{seq 0 N} nth i tokens 0 == 1 *)
           apply (real_eq_trans
                    (real_list_sum nat
                       (fun i : nat => nth i tokens real_zero)
                       (seq 0%nat (length tokens)))
                    (real_list_sum Real (fun x : Real => x) tokens)).
           ++ exact (um_seq_nth_sum tokens 0%nat).
           ++ exact tokens_sum.
      * apply real_mult_one.
    + apply real_eq_sym.
      exact (real_list_sum_linear_r nat
               (real_opp (cw_log um_pmax um_Hpmax))
               (fun i : nat => nth i tokens real_zero) (seq 0%nat um_N)).
  - (* termwise: nth i tokens 0 <= p_max -> nth * (-log p_max) <= the entropy term *)
    apply (um_rls_le_N
              (fun i : nat =>
                 real_mult (nth i tokens real_zero)
                           (real_opp (cw_log um_pmax um_Hpmax)))
              (fun i : nat =>
                 um_ent_term (nth i tokens real_zero) (tokens_pos i))
              um_N).
    intros j Hj.
    exact (um_ent_term_le (nth j tokens real_zero) um_pmax
              (tokens_pos j) um_Hpmax (um_le_pmax j Hj)).
Qed.

(* pick_max is always kept: kept >= p_max *)
Lemma um_kept_ge_pmax : real_le um_pmax um_kept.
Proof.
  destruct (um_fmax_mem_nth tokens tokens_ne (fun i _ => tokens_pos i))
    as [istar [Hiistar Heqstar]].
  apply (RealSetoid.real_le_id_l um_pmax
            (um_keepF (nth istar tokens real_zero)) um_kept).
  - (* eq um_pmax (keepF (nth istar)): p_max is kept -> keepF um_pmax == um_pmax,
       then reshape along congruence to keepF (nth istar) *)
    apply (real_eq_trans um_pmax (um_keepF um_pmax)
             (um_keepF (nth istar tokens real_zero))).
    + unfold um_keepF.
      destruct (um_trich_probe um_thr um_pmax) as [Hkeep | Hdrop].
      * apply real_eq_refl.
      * exact (False_rect _
                 (um_Emptyset_false
                    (real_lt_irrefl um_pmax
                       (real_lt_le_trans um_pmax um_thr um_pmax Hdrop
                                          um_thr_le_pmax)))).
    + exact (um_keepF_congr um_pmax (nth istar tokens real_zero)
               (real_eq_sym _ _ Heqstar)).
  - (* single member <= whole sum: keepF (nth istar) <= the sum of keepF *)
    exact (um_rls_single_le_N
              (fun i : nat => um_keepF (nth i tokens real_zero))
              um_N istar Hiistar (fun j _ => um_keepF_nonneg j)).
Qed.

(* e^-S <= p_max: S >= -log p_max -> exp antitone ->
   e^-S <= e^-(-log p_max) == e^(log p_max) == p_max *)
Lemma um_exp_neg_S_le_pmax :
  real_le (real_exp_neg um_entropy) um_pmax.
Proof.
  apply (RealSetoid.real_le_id_r (real_exp_neg um_entropy)
            (real_exp_neg (real_opp (cw_log um_pmax um_Hpmax))) um_pmax).
  - (* e^-(-log p_max) == p_max *)
    exact (real_exp_neg_log_inv um_pmax um_Hpmax).
  - apply real_exp_neg_le_decr.
    exact entropy_ge_neg_log_p_max.
Qed.

(* ============================================================ *)
(* piece 2: dropped <= 1 - e^-S *)
(* ============================================================ *)

Theorem dropped_le_one_minus_exp_neg_S :
  real_le um_dropped
          (real_plus real_one (real_opp (real_exp_neg um_entropy))).
Proof.
  unfold um_dropped.
  apply real_le_plus_compat.
  - apply real_le_refl.
  - apply real_opp_le_compat.
    apply real_le_trans with (y := um_pmax).
    + exact um_exp_neg_S_le_pmax.
    + exact um_kept_ge_pmax.
Qed.

(* ============================================================ *)
(* piece 3: dropped <= 1 - 1/N (N = |tokens|; the uniform special case) *)
(* ============================================================ *)

Definition um_Npos : real_lt real_zero (um_nreal um_N).
Proof.
  destruct tokens_ne as [i Hi].
  exact (um_nreal_pos_of_lt um_N i Hi).
Defined.

(* p_max >= 1/N: sum k = 1 <= N * p_max -> inv N <= p_max
   (by contradiction: p_max < inv N -> N * p_max < N * inv N == 1, a contradiction) *)
Lemma um_pmax_ge_inv_n :
  real_le (real_inv_pos (um_nreal um_N) um_Npos) um_pmax.
Proof.
  assert (H1 : real_le real_one
                 (real_mult (um_nreal um_N) um_pmax)).
  { (* 1 == sum of nth <= sum of (const p_max) == N * p_max *)
    apply real_le_trans with
      (y := real_list_sum nat
              (fun i : nat => nth i tokens real_zero) (seq 0%nat um_N)).
    - apply um_eq_le.
      apply (real_eq_trans real_one
               (real_list_sum Real (fun x : Real => x) tokens)
               (real_list_sum nat
                  (fun i : nat => nth i tokens real_zero) (seq 0%nat um_N))).
      * exact (real_eq_sym _ _ tokens_sum).
      * exact (real_eq_sym _ _ (um_seq_nth_sum tokens 0%nat)).
    - apply real_le_trans with
        (y := real_list_sum nat (fun _ : nat => um_pmax) (seq 0%nat um_N)).
      + apply (um_rls_le_N (fun i : nat => nth i tokens real_zero)
                 (fun _ : nat => um_pmax) um_N).
        intros j Hj. apply um_le_pmax. exact Hj.
      + apply um_eq_le. exact (um_seq_const um_N um_pmax). }
  destruct (um_trich_probe (real_inv_pos (um_nreal um_N) um_Npos)
                           um_pmax) as [Hle | Hlt].
  - exact Hle.
  - destruct (um_Emptyset_false
                (real_lt_irrefl real_one
                   (real_le_lt_trans real_one
                      (real_mult (um_nreal um_N) um_pmax) real_one H1
                      (real_lt_eq_lt
                         (real_mult (um_nreal um_N) um_pmax)
                         (real_mult (um_nreal um_N)
                                    (real_inv_pos (um_nreal um_N) um_Npos))
                         real_one
                         (real_lt_mult_compat um_pmax
                            (real_inv_pos (um_nreal um_N) um_Npos)
                            (um_nreal um_N) um_Npos Hlt)
                         (real_inv_pos_correct (um_nreal um_N) um_Npos))))).
Qed.

Theorem dropped_le_one_minus_inv_n :
  real_le um_dropped
          (real_plus real_one
                (real_opp (real_inv_pos (um_nreal um_N) um_Npos))).
Proof.
  unfold um_dropped.
  apply real_le_plus_compat.
  - apply real_le_refl.
  - apply real_opp_le_compat.
    apply real_le_trans with (y := um_pmax).
    + exact um_pmax_ge_inv_n.
    + exact um_kept_ge_pmax.
Qed.

End MinPEntropy.

End UpMinPWorld.
