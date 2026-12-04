(* ========================================================================= *)
(* Module   : UpAblAlmConsumption                                            *)
(* Mission.  Q-literal-to-Real embedding kit (pos->nat, Z->Real, Q->Real     *)
(*            via num/den, the T0 := 299/1000 pin with its decidable         *)
(*            Qlt_bool certificate and positivity transport), general-token  *)
(*            instantiations of ams_mass_rest_le and ams_l1_le at aqt_q2r    *)
(*            aqt_T0, and the two-token tied world (bool vocabulary, unit    *)
(*            logits, gamma := 0) chaining L1 <= n*decay + n*decay to        *)
(*            TV <= eps modulo one explicit remaining premise.               *)
(* Dependencies. UpReqAttnUniformLimit, UpReqAttnMassSplit, AttnHardLimit218,*)
(*            S01_BaseRing, S02_CauchyComplete, S03_QExp,                    *)
(*            S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,    *)
(*            S12_B5RecycleSF; Stdlib List, Arith, Lia, QArith, Extraction.  *)
(* References. ConstructiveWorld-Main UpAblAlmConsumption.v (statement names *)
(*            carried over); UpReqAttnMassSplit.v; NsepBudgetVerify.v.       *)
(* Constructivity. Every statement face is Set-carried (S02 real_eq/real_lt/ *)
(*            real_le and S01 Id/InT/Not/Or, all Set); boolean pins use S01  *)
(*            Id on bool.  All definitions and proofs end in Defined         *)
(*            (transparent, zero Qed); zero axioms, zero classical logic,    *)
(*            zero admits.                                                   *)
(* Build. rocq c -native-compiler no -q -Q <Set tree root> ""                *)
(*            UpAblAlmConsumption.v                                          *)
(* ========================================================================= *)

Require Import UpReqAttnUniformLimit.
Require Import UpReqAttnMassSplit.
Require Import AttnHardLimit218.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S12_B5RecycleSF.
From Stdlib Require Import List Arith Lia QArith.QArith.
From Stdlib Require Import Extraction.

(* ================= Section 1: the aqt_pos_nat family ================= *)

(* Part T1: the Q-literal carrier and the Q -> Real transport base      *)

(* positive -> nat conversion, self-built (the installed Pos2Nat family *)
(* is incomplete: Pos2Nat.neq_0 is missing, so we avoid the stdlib API  *)
(* drift; S is shadowed by the base library, hence Datatypes.S).        *)
Fixpoint aqt_pos_nat (p : positive) : nat :=
  match p with
  | xH => 1%nat
  | xO p => (2 * aqt_pos_nat p)%nat
  | xI p => Datatypes.S (2 * aqt_pos_nat p)%nat
  end.

Lemma aqt_pos_nat_pos : forall p : positive, Id (Nat.leb 1 (aqt_pos_nat p)) true.
Proof.
  induction p as [p IH | p IH | ]; cbn [aqt_pos_nat].
  - exact (@id_refl bool true).
  - destruct (aqt_pos_nat p) as [| k] eqn:Hk.
    + exact IH.
    + cbn [Nat.mul Nat.add Nat.leb]. exact (@id_refl bool true).
  - exact (@id_refl bool true).
Defined.

(* Strict positivity of a positive nat on the Real layer *)
Lemma aqt_of_nat_pos : forall n : nat,
  Id (Nat.leb 1 n) true -> real_lt real_zero (real_of_nat n).
Proof.
  intros n Hn. destruct n as [| j].
  - cbn [Nat.leb] in Hn.
    (* The zero branch is vacuous: the pin computes to false, so the
       premise carries a constructor mismatch on the identity type.
       Discharge it with the tree-standard index-exclusion paradigm
       (as in abl_s01_supply / AttnHardLimit218 hard_token_eq_dec_supply):
       the mismatch exclusion compiles to an unreachable-branch stub at
       the extraction face instead of a magic escape. *)
    inversion Hn.
  - apply (real_lt_eq_lt real_zero
             (real_plus real_one (real_of_nat j))
             (real_of_nat (Datatypes.S j))).
    + apply (real_eq_lt_lt real_zero (real_plus real_zero real_zero)
               (real_plus real_one (real_of_nat j))).
      * apply real_eq_sym. apply real_plus_zero.
      * apply real_lt_plus_compat_lt_le.
        -- apply real_lt_zero_one.
        -- apply real_of_nat_nonneg_aux.
    + apply real_eq_refl.
Defined.

(* Z -> Real: the trichotomy written out (signs explicit) *)
Definition aqt_z2r (n : Z) : Real :=
  match n with
  | Z0 => real_zero
  | Zpos p => real_of_nat (aqt_pos_nat p)
  | Zneg p => real_opp (real_of_nat (aqt_pos_nat p))
  end.

Definition aqt_den_nat (q : Q) : nat := aqt_pos_nat (Qden q).

Lemma aqt_den_pos : forall q : Q, real_lt real_zero (real_of_nat (aqt_den_nat q)).
Proof.
  intro q. apply aqt_of_nat_pos. apply aqt_pos_nat_pos.
Defined.

(* Q-literal -> Real embedding: the num/den direct form *)
Definition aqt_q2r (q : Q) : Real :=
  real_mult (aqt_z2r (Qnum q))
            (real_inv_pos (real_of_nat (aqt_den_nat q)) (aqt_den_pos q)).

(* Part T2: the well-definedness algebraic core on the Real layer       *)
(* compat argument order: compat A B C D carries eq A C and eq B D,     *)
(* yielding eq (A*B) (C*D) -- A/C outer pair, B/D inner pair.           *)

(* Left cancellation by eq (absorption by a positive factor) *)
Lemma aqt_eq_cancel_l : forall (c a b : Real) (Hc : real_lt real_zero c),
  real_eq (real_mult c a) (real_mult c b) -> real_eq a b.
Proof.
  intros c a b Hc H.
  apply (real_eq_trans _ (real_mult (real_mult c a) (real_inv_pos c Hc)) _).
  - apply real_eq_sym.
    exact (eq_mult_inv_absorb c a Hc (real_inv_pos_correct c Hc)).
  - apply (real_eq_trans _ (real_mult (real_mult c b) (real_inv_pos c Hc)) _).
    + apply (RealSetoid.real_eq_mult_compat (real_mult c a) (real_inv_pos c Hc)
               (real_mult c b) (real_inv_pos c Hc) H (real_eq_refl _)).
    + exact (eq_mult_inv_absorb c b Hc (real_inv_pos_correct c Hc)).
Defined.

(* Well-definedness of inv: eq x y implies eq (inv x) (inv y) *)
Lemma aqt_inv_wd : forall (x y : Real) (Hx : real_lt real_zero x)
  (Hy : real_lt real_zero y) (Heq : real_eq x y),
  real_eq (real_inv_pos x Hx) (real_inv_pos y Hy).
Proof.
  intros x y Hx Hy Heq.
  apply (aqt_eq_cancel_l x _ _ Hx).
  apply (real_eq_trans _ real_one _).
  - exact (real_inv_pos_correct x Hx).
  - apply (real_eq_trans _ (real_mult y (real_inv_pos y Hy)) _).
    + apply real_eq_sym. exact (real_inv_pos_correct y Hy).
    + apply (RealSetoid.real_eq_mult_compat y (real_inv_pos y Hy) x
               (real_inv_pos y Hy) (real_eq_sym x y Heq) (real_eq_refl _)).
Defined.

(* Multiplicative splitting of inv: inv(a*b) == inv a * inv b *)
Lemma aqt_inv_prod : forall (a b : Real) (Ha : real_lt real_zero a)
  (Hb : real_lt real_zero b) (Hab : real_lt real_zero (real_mult a b)),
  real_eq (real_inv_pos (real_mult a b) Hab)
          (real_mult (real_inv_pos a Ha) (real_inv_pos b Hb)).
Proof.
  intros a b Ha Hb Hab.
  assert (Hca : real_eq (real_mult a (real_inv_pos a Ha)) real_one)
    by exact (real_inv_pos_correct a Ha).
  assert (Hcb : real_eq (real_mult b (real_inv_pos b Hb)) real_one)
    by exact (real_inv_pos_correct b Hb).
  (* core one: (a*b)*(Ia*Ib) == 1 (reassociation + double normalization) *)
  assert (Hstep1 : real_eq
    (real_mult (real_mult a b)
               (real_mult (real_inv_pos a Ha) (real_inv_pos b Hb)))
    real_one).
  { apply (real_eq_trans _
             (real_mult a (real_mult b
                (real_mult (real_inv_pos a Ha) (real_inv_pos b Hb)))) _).
    - apply real_eq_sym. apply real_mult_assoc.
    - apply (real_eq_trans _
               (real_mult a (real_mult (real_mult b (real_inv_pos a Ha))
                  (real_inv_pos b Hb))) _).
      + apply (RealSetoid.real_eq_mult_compat a
                 (real_mult b (real_mult (real_inv_pos a Ha) (real_inv_pos b Hb)))
                 a
                 (real_mult (real_mult b (real_inv_pos a Ha)) (real_inv_pos b Hb))).
        * apply real_eq_refl.
        * apply real_mult_assoc.
      + apply (real_eq_trans _
                 (real_mult a (real_mult (real_mult (real_inv_pos a Ha) b)
                            (real_inv_pos b Hb))) _).
        * apply (RealSetoid.real_eq_mult_compat a
                   (real_mult (real_mult b (real_inv_pos a Ha)) (real_inv_pos b Hb))
                   a
                   (real_mult (real_mult (real_inv_pos a Ha) b) (real_inv_pos b Hb))).
          -- apply real_eq_refl.
          -- apply (RealSetoid.real_eq_mult_compat
                       (real_mult b (real_inv_pos a Ha)) (real_inv_pos b Hb)
                       (real_mult (real_inv_pos a Ha) b) (real_inv_pos b Hb)).
             ** apply real_mult_comm.
             ** apply real_eq_refl.
        * apply (real_eq_trans _
                   (real_mult a (real_mult (real_inv_pos a Ha)
                      (real_mult b (real_inv_pos b Hb)))) _).
          -- apply (RealSetoid.real_eq_mult_compat a
                       (real_mult (real_mult (real_inv_pos a Ha) b)
                          (real_inv_pos b Hb))
                       a
                       (real_mult (real_inv_pos a Ha)
                          (real_mult b (real_inv_pos b Hb)))).
             ++ apply real_eq_refl.
             ++ apply real_eq_sym. apply real_mult_assoc.
          -- apply (real_eq_trans _
                       (real_mult (real_mult a (real_inv_pos a Ha))
                          (real_mult b (real_inv_pos b Hb))) _).
             ++ apply real_mult_assoc.
             ++ apply (real_eq_trans _ (real_mult real_one real_one) _).
                ** apply (RealSetoid.real_eq_mult_compat
                            (real_mult a (real_inv_pos a Ha))
                            (real_mult b (real_inv_pos b Hb))
                            real_one real_one Hca Hcb).
                ** apply real_mult_one.
  }
  (* core two: Iab == 1*Iab == ((a*b)*(Ia*Ib))*Iab == Ia*Ib (absorption close) *)
  apply (real_eq_trans _ (real_mult real_one (real_inv_pos (real_mult a b) Hab)) _).
  - apply (real_eq_trans _
             (real_mult (real_inv_pos (real_mult a b) Hab) real_one) _).
    + apply real_eq_sym. apply real_mult_one.
    + apply real_mult_comm.
  - apply (real_eq_trans _
             (real_mult (real_mult (real_mult a b)
                        (real_mult (real_inv_pos a Ha) (real_inv_pos b Hb)))
                        (real_inv_pos (real_mult a b) Hab)) _).
    + apply (RealSetoid.real_eq_mult_compat real_one
               (real_inv_pos (real_mult a b) Hab)
               (real_mult (real_mult a b)
                  (real_mult (real_inv_pos a Ha) (real_inv_pos b Hb)))
               (real_inv_pos (real_mult a b) Hab)).
      * apply real_eq_sym. exact Hstep1.
      * apply real_eq_refl.
    + exact (eq_mult_inv_absorb (real_mult a b)
               (real_mult (real_inv_pos a Ha) (real_inv_pos b Hb)) Hab
               (real_inv_pos_correct (real_mult a b) Hab)).
Defined.

(* Common-denominator reshuffle: x*inv(d1) == (x*d2)*inv(d1*d2) (eight steps) *)
Lemma aqt_inv_common : forall (x d1 d2 : Real) (Hd1 : real_lt real_zero d1)
  (Hd2 : real_lt real_zero d2) (Hd12 : real_lt real_zero (real_mult d1 d2)),
  real_eq (real_mult x (real_inv_pos d1 Hd1))
          (real_mult (real_mult x d2)
                     (real_inv_pos (real_mult d1 d2) Hd12)).
Proof.
  intros x d1 d2 Hd1 Hd2 Hd12.
  assert (Hpd2 : real_eq (real_mult d2 (real_inv_pos d2 Hd2)) real_one)
    by exact (real_inv_pos_correct d2 Hd2).
  apply real_eq_sym.
  (* A: (x*d2)*I12 == (x*d2)*(I1*I2) *)
  apply (real_eq_trans _
           (real_mult (real_mult x d2)
              (real_mult (real_inv_pos d1 Hd1) (real_inv_pos d2 Hd2))) _).
  { apply (RealSetoid.real_eq_mult_compat (real_mult x d2)
             (real_inv_pos (real_mult d1 d2) Hd12)
             (real_mult x d2)
             (real_mult (real_inv_pos d1 Hd1) (real_inv_pos d2 Hd2))).
    - apply real_eq_refl.
    - exact (aqt_inv_prod d1 d2 Hd1 Hd2 Hd12). }
  (* B: (x*d2)*(I1*I2) == x*(d2*(I1*I2)) *)
  apply (real_eq_trans _
           (real_mult x (real_mult d2
              (real_mult (real_inv_pos d1 Hd1) (real_inv_pos d2 Hd2)))) _).
  { apply real_eq_sym. apply real_mult_assoc. }
  (* C: == x*((d2*I1)*I2) *)
  apply (real_eq_trans _
           (real_mult x (real_mult (real_mult d2 (real_inv_pos d1 Hd1))
              (real_inv_pos d2 Hd2))) _).
  { apply (RealSetoid.real_eq_mult_compat x
             (real_mult d2 (real_mult (real_inv_pos d1 Hd1) (real_inv_pos d2 Hd2)))
             x
             (real_mult (real_mult d2 (real_inv_pos d1 Hd1)) (real_inv_pos d2 Hd2))).
    - apply real_eq_refl.
    - apply real_mult_assoc. }
  (* D: == x*((I1*d2)*I2) *)
  apply (real_eq_trans _
           (real_mult x (real_mult (real_mult (real_inv_pos d1 Hd1) d2)
              (real_inv_pos d2 Hd2))) _).
  { apply (RealSetoid.real_eq_mult_compat x
             (real_mult (real_mult d2 (real_inv_pos d1 Hd1)) (real_inv_pos d2 Hd2))
             x
             (real_mult (real_mult (real_inv_pos d1 Hd1) d2) (real_inv_pos d2 Hd2))).
    - apply real_eq_refl.
    - apply (RealSetoid.real_eq_mult_compat
               (real_mult d2 (real_inv_pos d1 Hd1)) (real_inv_pos d2 Hd2)
               (real_mult (real_inv_pos d1 Hd1) d2) (real_inv_pos d2 Hd2)).
      + apply real_mult_comm.
      + apply real_eq_refl. }
  (* E: == x*(I1*(d2*I2)) *)
  apply (real_eq_trans _
           (real_mult x (real_mult (real_inv_pos d1 Hd1)
              (real_mult d2 (real_inv_pos d2 Hd2)))) _).
  { apply (RealSetoid.real_eq_mult_compat x
             (real_mult (real_mult (real_inv_pos d1 Hd1) d2) (real_inv_pos d2 Hd2))
             x
             (real_mult (real_inv_pos d1 Hd1)
                (real_mult d2 (real_inv_pos d2 Hd2)))).
    - apply real_eq_refl.
    - apply real_eq_sym. apply real_mult_assoc. }
  (* F: == (x*I1)*(d2*I2) *)
  apply (real_eq_trans _
           (real_mult (real_mult x (real_inv_pos d1 Hd1))
              (real_mult d2 (real_inv_pos d2 Hd2))) _).
  { apply real_mult_assoc. }
  (* G: == (x*I1)*1 *)
  apply (real_eq_trans _
           (real_mult (real_mult x (real_inv_pos d1 Hd1)) real_one) _).
  { apply (RealSetoid.real_eq_mult_compat
             (real_mult x (real_inv_pos d1 Hd1))
             (real_mult d2 (real_inv_pos d2 Hd2))
             (real_mult x (real_inv_pos d1 Hd1)) real_one).
    - apply real_eq_refl.
    - exact Hpd2. }
  (* H: == x*I1 *)
  apply real_mult_one.
Defined.

(* wd core: a cross-multiplication equation implies same value          *)
(* (common denominator assembled twice + the compat bridge)             *)
Lemma aqt_q2r_wd_core : forall (a b d1 d2 : Real) (Hd1 : real_lt real_zero d1)
  (Hd2 : real_lt real_zero d2) (Hd12 : real_lt real_zero (real_mult d1 d2))
  (Hx : real_eq (real_mult a d2) (real_mult b d1)),
  real_eq (real_mult a (real_inv_pos d1 Hd1))
          (real_mult b (real_inv_pos d2 Hd2)).
Proof.
  intros a b d1 d2 Hd1 Hd2 Hd12 Hx.
  assert (H21 : real_lt real_zero (real_mult d2 d1)).
  { apply (real_lt_eq_lt real_zero (real_mult d1 d2) (real_mult d2 d1)).
    - exact Hd12.
    - apply real_mult_comm. }
  apply (real_eq_trans _
           (real_mult (real_mult a d2)
              (real_inv_pos (real_mult d1 d2) Hd12)) _).
  - apply (aqt_inv_common a d1 d2 Hd1 Hd2 Hd12).
  - apply (real_eq_trans _
             (real_mult (real_mult b d1)
                (real_inv_pos (real_mult d1 d2) Hd12)) _).
    + apply (RealSetoid.real_eq_mult_compat (real_mult a d2)
               (real_inv_pos (real_mult d1 d2) Hd12)
               (real_mult b d1)
               (real_inv_pos (real_mult d1 d2) Hd12) Hx (real_eq_refl _)).
    + apply real_eq_sym.
      apply (real_eq_trans _
               (real_mult (real_mult b d1)
                  (real_inv_pos (real_mult d2 d1) H21)) _).
      * apply (aqt_inv_common b d2 d1 Hd2 Hd1 H21).
      * apply (RealSetoid.real_eq_mult_compat (real_mult b d1)
                 (real_inv_pos (real_mult d2 d1) H21)
                 (real_mult b d1)
                 (real_inv_pos (real_mult d1 d2) Hd12)).
        -- apply real_eq_refl.
        -- apply (aqt_inv_wd _ _ H21 Hd12 (real_mult_comm d2 d1)).
Defined.

(* Part T3: the T0 literal carrier and the decidable numeric anchor     *)

(* Q-literal carrier: the canonical instance gamma = 2, n = 4,          *)
(* eps = 1/100 has the threshold T0* = gamma/ln(1+2n/eps) = 2/ln(801)   *)
(* = 0.2991137...; the literal T0 = 299/1000 is a strict LOWER bound    *)
(* of T0* (safe direction: a smaller threshold keeps the T < T0         *)
(* premise true), margin about 1.387e-4.                                *)
Definition aqt_T0 : Q := (299 # 1000)%Q.

(* Decidable numeric anchor certificate: Qlt_bool computes without rounding *)
Lemma aqt_T0_pos_q : Id (Qlt_bool 0%Q aqt_T0) true.
Proof. exact (@id_refl bool true). Defined.

(* Strict positivity transport: the Qlt_bool certificate yields strict  *)
(* positivity on the Real layer (three-way sign split)                  *)
Lemma aqt_q2r_pos : forall q : Q,
  Id (Qlt_bool 0%Q q) true -> real_lt real_zero (aqt_q2r q).
Proof.
  intros q Hq. unfold aqt_q2r.
  destruct (Qnum q) as [| p | p] eqn:Hn.
  - unfold Qlt_bool in Hq. cbn in Hq. rewrite Hn in Hq. cbn in Hq.
    (* Zero numerator: the pin computes to false, so the premise carries
       a constructor mismatch; discharge with the tree-standard
       index-exclusion paradigm (cf. abl_s01_supply). *)
    inversion Hq.
  - apply real_mult_pos_compat.
    + apply aqt_of_nat_pos. apply aqt_pos_nat_pos.
    + apply real_inv_pos_pos.
  - unfold Qlt_bool in Hq. cbn in Hq. rewrite Hn in Hq. cbn in Hq.
    (* Negative numerator: same vacuous branch, same index-exclusion
       paradigm; the negative-sign goal is unreachable. *)
    inversion Hq.
Defined.

(* The T0 argument instantiated: the literal temperature is legal (strictly positive) *)
Lemma aqt_T0_pos : real_lt real_zero (aqt_q2r aqt_T0).
Proof. exact (aqt_q2r_pos aqt_T0 aqt_T0_pos_q). Defined.

(* Part S: cross-token same-value items + the Section-1 consumption     *)
(* instantiations at the literal temperature                            *)

Section AqtTail.

Variable Token : Set.
Variable vocab : list Token.
Variable vocab_nonempty : Not (Id vocab nil).
Variable token_eq_dec : forall a b : Token, Or (Id a b) (Not (Id a b)).
Variable z : Token -> Real.
Variable m : Token.
Variable m_in_vocab : InT m vocab.
Variable gamma : Real.
Variable gap_le : forall x : Token, Not (Id x m) ->
  real_le (real_plus (z x) gamma) (z m).

(* Same-value item 2.1: weight same-value (id_cong z + aid_real_eq +    *)
(* exp well-definedness + mult compat: a four-layer transport chain)    *)
Lemma aqt_w_congr : forall (T : Real) (Ht : real_lt real_zero T) (x y : Token),
  Id x y ->
  real_eq (ams_w Token vocab vocab_nonempty z T Ht x)
          (ams_w Token vocab vocab_nonempty z T Ht y).
Proof.
  intros T Ht x y Hxy.
  unfold ams_w, w_T.
  apply (RealSetoid.real_eq_mult_compat _ _ _ _).
  - unfold factor_T. apply cauchy_real_exp_wd.
    apply (RealSetoid.real_eq_mult_compat _ _ _ _).
    + apply real_eq_refl.
    + exact (aid_real_eq (z x) (z y) (id_cong z Hxy)).
  - apply real_eq_refl.
Defined.

(* Same-value item 2.2: the alm_switch contribution (Id form) *)
Lemma aqt_switch_id : forall (c1 c2 : Real) (x y : Token), Id x y ->
  Id (alm_switch Token token_eq_dec m c1 c2 x)
     (alm_switch Token token_eq_dec m c1 c2 y).
Proof.
  intros c1 c2 x y Hxy. unfold alm_switch.
  destruct (token_eq_dec x m) as [Hxm | Hxnm];
    destruct (token_eq_dec y m) as [Hym | Hynm].
  - apply id_refl.
  - exfalso. exact (match Hynm (id_trans (id_sym Hxy) Hxm) with end).
  - exfalso. exact (match Hxnm (id_trans Hxy Hym) with end).
  - apply id_refl.
Defined.

(* The alm_switch contribution (real_eq form: the aid_real_eq bridge) *)
Lemma aqt_switch_congr : forall (c1 c2 : Real) (x y : Token), Id x y ->
  real_eq (alm_switch Token token_eq_dec m c1 c2 x)
          (alm_switch Token token_eq_dec m c1 c2 y).
Proof.
  intros c1 c2 x y Hxy.
  exact (aid_real_eq _ _ (aqt_switch_id c1 c2 x y Hxy)).
Defined.

(* Same-value item 2.3: the ams_mswitch contribution (function-form      *)
(* switch sum auxiliary; the same-value branch uses aqt_w_congr)         *)
Lemma aqt_mswitch_congr : forall (c : Real) (T : Real) (Ht : real_lt real_zero T)
  (x y : Token), Id x y ->
  real_eq (ams_mswitch Token token_eq_dec m c
             (ams_w Token vocab vocab_nonempty z T Ht) x)
          (ams_mswitch Token token_eq_dec m c
             (ams_w Token vocab vocab_nonempty z T Ht) y).
Proof.
  intros c T Ht x y Hxy.
  unfold ams_mswitch.
  destruct (token_eq_dec x m) as [Hxm | Hxnm];
    destruct (token_eq_dec y m) as [Hym | Hynm].
  - apply real_eq_refl.
  - exfalso. exact (match Hynm (id_trans (id_sym Hxy) Hxm) with end).
  - exfalso. exact (match Hxnm (id_trans Hxy Hym) with end).
  - exact (aqt_w_congr T Ht x y Hxy).
Defined.

(* Section-1 consumption instantiation: the Q literal temperature is     *)
(* genuinely used by the upstream ams_ chain (C-grade exact assembly:   *)
(* ams_mass_rest_le / ams_l1_le at T := aqt_q2r aqt_T0)                 *)

Theorem aqt_T0_mass_rest :
  real_le (ams_M Token vocab vocab_nonempty token_eq_dec z m
             (aqt_q2r aqt_T0) aqt_T0_pos)
          (real_mult (real_of_nat (length vocab))
                     (decay_T gamma (aqt_q2r aqt_T0) aqt_T0_pos)).
Proof.
  exact (ams_mass_rest_le Token vocab vocab_nonempty token_eq_dec z m m_in_vocab
           gamma gap_le (aqt_q2r aqt_T0) aqt_T0_pos).
Defined.

Theorem aqt_T0_l1 :
  real_le
    (real_list_sum Token
       (fun x : Token =>
          real_abs (real_minus_r
             (alm_uniform Token vocab token_eq_dec m m_in_vocab x)
             (ams_w Token vocab vocab_nonempty z (aqt_q2r aqt_T0) aqt_T0_pos x)))
       vocab)
    (real_plus
       (real_mult (real_of_nat (length vocab))
                  (decay_T gamma (aqt_q2r aqt_T0) aqt_T0_pos))
       (real_mult (real_of_nat (length vocab))
                  (decay_T gamma (aqt_q2r aqt_T0) aqt_T0_pos))).
Proof.
  exact (ams_l1_le Token vocab vocab_nonempty token_eq_dec z m m_in_vocab
           gamma gap_le (aqt_q2r aqt_T0) aqt_T0_pos).
Defined.

End AqtTail.

(* Extraction port (the literal numeric anchor is computable: the       *)
(* aqt_q2r / aqt_T0 entries plus the upstream switch/count core)        *)
Extraction "attn_q18tail_q18d.ml"
  aqt_pos_nat aqt_z2r aqt_den_nat aqt_q2r aqt_T0 aqt_T0_pos_q
  ams_w ams_mswitch alm_switch alm_k count_token.

(* Set-carrier restatements of the two premise slots and their       *)
(* concrete-layer supplies.  The original two slots are Prop-shaped     *)
(* (Not (Id vocab nil) and forall a b, Or (Id a b) (Not (Id a b)));     *)
(* here they are restated as Set-layer shapes with concrete supplies:   *)
(* nonemptiness takes the witness shape sigT (fun t => InT t vocab)     *)
(* (stronger witness: a concrete element is extractable), decidable     *)
(* equality takes the sigT bool shape -- the positive branch gives an   *)
(* Id witness, the negative branch a function Id a b -> Empty_set (a    *)
(* Set-layer negative witness, extractable).  On the two-point carrier  *)
(* (bool), the nonemptiness witness comes from the InT_here constructor *)
(* directly, and decidable equality comes from the four-way constructor *)
(* split (positive branch id_refl, negative branch constructor-mismatch *)
(* elimination).  The Prop-shaped slots of the existing theorem         *)
(* signatures above are declared and unchanged.                         *)
Definition aqt_vocab_nonempty_set (X : Set) (vocab : list X) : Set :=
  sigT (fun t : X => InT t vocab).
Definition aqt_token_eq_dec_set (X : Set) : Set :=
  forall a b : X,
    sigT (fun d : bool =>
      match d with
      | true => Id a b
      | false => Id a b -> Empty_set
      end).

Theorem aqt_vocab_nonempty_supply :
  aqt_vocab_nonempty_set bool (cons true (cons false nil)).
Proof. exact (existT _ true (@InT_here bool true (cons false nil))). Defined.

Theorem aqt_token_eq_dec_supply : aqt_token_eq_dec_set bool.
Proof.
  intros a b.
  destruct a; destruct b.
  - exact (existT _ true (@id_refl bool true)).
  - refine (existT _ false _).
    intro H.
    exact (match H in Id _ y return
             match y with true => unit | false => Empty_set end with
           id_refl => tt end).
  - refine (existT _ false _).
    intro H.
    exact (match H in Id _ y return
             match y with false => unit | true => Empty_set end with
           id_refl => tt end).
  - exact (existT _ true (@id_refl bool false)).
Defined.

(* ============ Section 2: the parallel double-max minimal world ======== *)
(* (a two-token vocabulary carrier)                                      *)

(* Vocabulary: the two-token list; the logit is the constant real_one -- *)
(* the two tokens tie as parallel maxima. *)
Definition almc_vocab : list bool := true :: false :: nil.

Definition almc_z : bool -> Real := fun _ => real_one.

(* The tie certificate: both maxima carry the same value (z constant,   *)
(* definitional form) *)
Lemma almc_tie : real_eq (almc_z true) (almc_z false).
Proof.
  exact (real_eq_refl real_one).
Defined.

(* Decidable equality on the carrier (the S01 Id face, @inl/@inr        *)
(* constructors; the mismatched-constructor branches exclude via the    *)
(* J-style dependent-return clause: the motive P(y) is the empty type   *)
(* at the mismatched index and unit at the argument side, and the      *)
(* id_refl branch is discharged by tt -- the index-mismatch paradigm of *)
(* the Id eliminator).                                                  *)
Definition almc_eq_dec (a b : bool) : Or (Id a b) (Not (Id a b)).
Proof.
  destruct a as [ | ]; destruct b as [ | ].
  - exact (@inl _ _ (@id_refl bool true)).
  - (* mismatched constructors: the negative-witness slot discharges the
       impossible identity by the tree-standard index-exclusion paradigm
       (cf. abl_s01_supply), which extraction compiles to an
       unreachable-branch stub. *)
    right. intro H. inversion H.
  - (* mirrored case. *)
    right. intro H. inversion H.
  - exact (@inl _ _ (@id_refl bool false)).
Defined.

(* Nonemptiness certificate: [true; false] differs from the empty list  *)
(* (cons-versus-nil head mismatch: same tree-standard index-exclusion   *)
(* paradigm as abl_s01_supply, in term form -- the identity witness is  *)
(* applied to eq_refl and the constructor mismatch is excluded by       *)
(* eq_ind over the computable list index, which extraction compiles to  *)
(* an unreachable-branch stub instead of a magic escape).               *)
Definition almc_vocab_ne : Not (Id almc_vocab nil) :=
  fun H : Id almc_vocab nil =>
    let Hw : forall _ : @eq (list bool) nil nil, Empty_set :=
      match H in Id _ l
        return (forall _ : @eq (list bool) l nil, Empty_set)
      with
      | @id_refl _ _ =>
          fun Hx : @eq (list bool) (true :: false :: nil) nil =>
            (fun Hy : @eq (list bool) (true :: false :: nil) nil =>
               let Hf : False :=
                 @eq_ind (list bool)
                   (true :: false :: nil)
                   (fun e : list bool =>
                      match e return Prop with
                      | nil => False
                      | _ :: _ => True
                      end)
                   I nil Hy
               in False_rec Empty_set Hf) Hx
      end
    in Hw (@eq_refl (list bool) nil).

(* The copy representative m := true is in the vocabulary. *)
Definition almc_m_in : InT true almc_vocab :=
  @InT_here bool true (false :: nil).

(* The uniform-gap premise of this world, constructed at gamma := real_zero *)
(* (the non-strict tier).  The strict tier gamma > 0 would need              *)
(* real_one + gamma <= real_one, contradicting the tie certificate -- the    *)
(* tie world is the uncovered face of the strict-gap premise, so the chain   *)
(* items here can only be carried in the remaining-premise form (see the     *)
(* main-theorem section below).                                              *)
Lemma almc_gap0 : forall x : bool, Not (Id x true) ->
  real_le (real_plus (almc_z x) real_zero) (almc_z true).
Proof.
  intros x Hx. destruct x as [ | ].
  - (* case x = true: contradicts Not (Id true true) *)
    exact (match Hx (@id_refl bool true) with end).
  - (* case x = false: 1 + 0 <= 1 (add-zero identity via the eq-le decoder) *)
    exact (RealSetoid.real_eq_le (real_plus (almc_z false) real_zero)
             (almc_z true) (real_plus_zero real_one)).
Defined.

(* ============ Section 3: the T0 temperature carrier and the chain ==== *)

(* Temperature carrier: the Q literal T0 = 299/1000 *)
Definition almc_T : Real := aqt_q2r aqt_T0.

(* The positivity certificate must stay transparent (a Defined data     *)
(* face): it enters real_inv_pos / decay_T / ams_w as an argument; a    *)
(* Qed-opaque body would block conversion.                              *)
Definition almc_Tpos : real_lt real_zero almc_T := aqt_T0_pos.

(* Hard-attention weights and the copy-uniform target (tie-world instances) *)
Definition almc_w (x : bool) : Real :=
  ams_w bool almc_vocab almc_vocab_ne almc_z almc_T almc_Tpos x.

Definition almc_u (x : bool) : Real :=
  alm_uniform bool almc_vocab almc_eq_dec true almc_m_in x.

(* L1(w_T0, delta_u) := sum over the vocabulary of |u - w_T0| *)
Definition almc_l1 : Real :=
  real_list_sum bool
    (fun x : bool => real_abs (real_minus_r (almc_u x) (almc_w x)))
    almc_vocab.

(* The non-copy mass M (the tie-world instance of ams_M) *)
Definition almc_M : Real :=
  ams_M bool almc_vocab almc_vocab_ne almc_eq_dec almc_z true
    almc_T almc_Tpos.

(* The gamma = 0 decay factor and the vocabulary mass real (n = |vocab|) *)
Definition almc_decay : Real := decay_T real_zero almc_T almc_Tpos.
Definition almc_n : Real := real_of_nat (length almc_vocab).

(* Chain item one: aqt_T0_mass_rest (via ams_mass_rest_le), fully        *)
(* instantiated at the tie world, giving the mass bound M <= n*decay.   *)
Theorem almc_M_le_decay :
  real_le almc_M (real_mult almc_n almc_decay).
Proof.
  exact (aqt_T0_mass_rest bool almc_vocab almc_vocab_ne almc_eq_dec
           almc_z true almc_m_in real_zero almc_gap0).
Defined.

(* Chain item two: aqt_T0_l1 (via ams_l1_le), likewise fully            *)
(* instantiated, giving L1 <= n*decay + n*decay.                        *)
Theorem almc_l1_le_2nd :
  real_le almc_l1
    (real_plus (real_mult almc_n almc_decay)
               (real_mult almc_n almc_decay)).
Proof.
  exact (aqt_T0_l1 bool almc_vocab almc_vocab_ne almc_eq_dec
           almc_z true almc_m_in real_zero almc_gap0).
Defined.

(* ============ Section 4: the TV half-sum factor (the alm_invk tie    *)
(* world instance) and the copy count                                    *)

(* Copy count: k = alm_k = count_token true [true; false] (the copy     *)
(* multiplicity of the tie world; obtained by the actual count_token    *)
(* reduction, not a trivial step).                                      *)
Definition almc_k2 : Real :=
  real_of_nat (alm_k bool almc_vocab almc_eq_dec true).

(* Per-copy share: the alm_invk tie-world instance = 1/k = 1/2.         *)
Definition almc_inv2 : Real :=
  alm_invk bool almc_vocab almc_eq_dec true almc_m_in.

Lemma almc_inv2_pos : real_lt real_zero almc_inv2.
Proof.
  exact (real_inv_pos_pos almc_k2
           (alm_k_pos bool almc_vocab almc_eq_dec true almc_m_in)).
Defined.

(* Inverse identity: k * (1/k) == 1 (real_inv_pos_correct via alm_invk) *)
Lemma almc_k2_inv2_one : real_eq (real_mult almc_k2 almc_inv2) real_one.
Proof.
  exact (real_inv_pos_correct almc_k2
           (alm_k_pos bool almc_vocab almc_eq_dec true almc_m_in)).
Defined.

(* TV(w_T0, delta_u) := (1/k) * L1 (the half-sum form at k = 2) *)
Definition almc_tv : Real := real_mult almc_l1 almc_inv2.

(* Decomposition identity (definitional): TV == (1/k)*L1, commuted      *)
Theorem almc_tv_decomp : real_eq almc_tv (real_mult almc_inv2 almc_l1).
Proof. exact (real_mult_comm almc_l1 almc_inv2). Defined.

(* Scaling cancellation: ((k*eps)*(1/k)) == eps (commutativity /        *)
(* associativity / the inverse identity / the unit law: four steps,     *)
(* using almc_k2_inv2_one)                                              *)
Lemma almc_scale_cancel : forall e : Real,
  real_eq (real_mult (real_mult almc_k2 e) almc_inv2) e.
Proof.
  intro e.
  apply (real_eq_trans (real_mult (real_mult almc_k2 e) almc_inv2)
           (real_mult almc_inv2 (real_mult almc_k2 e)) _).
  - apply (real_mult_comm (real_mult almc_k2 e) almc_inv2).
  - apply (real_eq_trans (real_mult almc_inv2 (real_mult almc_k2 e))
             (real_mult (real_mult almc_inv2 almc_k2) e) _).
    + apply (real_mult_assoc almc_inv2 almc_k2 e).
    + apply (real_eq_trans (real_mult (real_mult almc_inv2 almc_k2) e)
               (real_mult real_one e) _).
      * apply (RealSetoid.real_eq_mult_compat
                 (real_mult almc_inv2 almc_k2) e real_one e).
        -- apply (real_eq_trans (real_mult almc_inv2 almc_k2)
                    (real_mult almc_k2 almc_inv2) _).
           ++ apply (real_mult_comm almc_inv2 almc_k2).
           ++ exact almc_k2_inv2_one.
        -- apply real_eq_refl.
      * apply (real_eq_trans (real_mult real_one e)
                 (real_mult e real_one) _).
        -- apply (real_mult_comm real_one e).
        -- apply (real_mult_one e).
Defined.

(* ============ Section 5: the main item, the TV <= eps decomposition  *)
(* upper-bound chain (remaining-premise form)                            *)
(* Explicit premise list:                                                *)
(*   (1) main premise: L1(w_T0, delta_u) <= k*eps -- the instance of the *)
(*     upstream uniform-limit theorem at the carrier temperature;        *)
(*   (2) data premise: eps > 0 (quantifier face).                        *)
(* The proof actually uses almc_inv2_pos (positivity of the half-sum     *)
(* factor); the main premise is multiplied through by the half-sum       *)
(* factor via real_le_mult_compat, and almc_scale_cancel closes the      *)
(* algebra.                                                              *)
Theorem almc_tv_split : forall eps : Real,
  real_lt real_zero eps ->
  real_le almc_l1 (real_mult almc_k2 eps) ->
  real_le almc_tv eps.
Proof.
  intros eps Heps Hslot. unfold almc_tv.
  apply (RealSetoid.real_le_id_r
           (real_mult almc_l1 almc_inv2)
           (real_mult (real_mult almc_k2 eps) almc_inv2) eps).
  - (* algebraic close: ((k*eps)*(1/k)) == eps *)
    exact (almc_scale_cancel eps).
  (* the half-sum factor multiplies in: *(1/k) <= (k*eps)*(1/k) *)
  - exact (real_le_mult_compat almc_l1 (real_mult almc_k2 eps)
             almc_inv2 almc_inv2_pos Hslot).
Defined.

(* ============ Section 6: full-chain assembly (decay bound meets TV) ===
   Chain shape: L1 <= n*decay + n*decay (almc_l1_le_2nd) yields
   TV <= eps given the remaining premise n*decay + n*decay <= k*eps
   (at the gamma = 0 tier decay does not tend to zero; this slot is the
   open gap of the main theorem, kept explicit -- once the premise is
   connected, TV <= eps follows).  Scope note: this item verifies that
   the decomposition structure is complete and machine-checked; it is
   not the closure of the main theorem itself. *)
Theorem almc_bound_decomp : forall eps : Real,
  real_lt real_zero eps ->
  real_le (real_plus (real_mult almc_n almc_decay)
                      (real_mult almc_n almc_decay))
          (real_mult almc_k2 eps) ->
  real_le almc_tv eps.
Proof.
  intros eps Heps Hbd.
  apply (almc_tv_split eps Heps).
  apply (real_le_trans almc_l1
           (real_plus (real_mult almc_n almc_decay)
                      (real_mult almc_n almc_decay))
           (real_mult almc_k2 eps)).
  - exact almc_l1_le_2nd.
  - exact Hbd.
Defined.

(* Extraction core check (one command per port).  Scope note: the world *)
(* instance faces (almc_w depends on vocab_nonempty; almc_u / M / l1 /  *)
(* tv / inv2 depend on eq_dec) carry Id-dependent eliminator values, so *)
(* extraction necessarily emits axiom placeholders for them; their      *)
(* computational cores (ams_w / alm_k / alm_uniform / alm_switch /      *)
(* count_token / aqt_q2r) are extracted zero-axiom upstream and here.   *)
(* The world instance faces stay on the theory side.                    *)
Extraction "almc_consumption"
  almc_z almc_T almc_Tpos almc_decay almc_n.

(* ================= Tail: per-item assumption audit ==================== *)
(* Every proved item prints its own line; each must report Closed under  *)
(* the global context.                                                   *)

Print Assumptions aqt_pos_nat_pos.
Print Assumptions aqt_of_nat_pos.
Print Assumptions aqt_den_pos.
Print Assumptions aqt_eq_cancel_l.
Print Assumptions aqt_inv_wd.
Print Assumptions aqt_inv_prod.
Print Assumptions aqt_inv_common.
Print Assumptions aqt_q2r_wd_core.
Print Assumptions aqt_T0_pos_q.
Print Assumptions aqt_q2r_pos.
Print Assumptions aqt_T0_pos.
Print Assumptions aqt_w_congr.
Print Assumptions aqt_switch_id.
Print Assumptions aqt_switch_congr.
Print Assumptions aqt_mswitch_congr.
Print Assumptions aqt_T0_mass_rest.
Print Assumptions aqt_T0_l1.
Print Assumptions aqt_vocab_nonempty_supply.
Print Assumptions aqt_token_eq_dec_supply.
Print Assumptions almc_tie.
Print Assumptions almc_gap0.
Print Assumptions almc_Tpos.
Print Assumptions almc_M_le_decay.
Print Assumptions almc_l1_le_2nd.
Print Assumptions almc_inv2_pos.
Print Assumptions almc_k2_inv2_one.
Print Assumptions almc_tv_decomp.
Print Assumptions almc_scale_cancel.
Print Assumptions almc_tv_split.
Print Assumptions almc_bound_decomp.
