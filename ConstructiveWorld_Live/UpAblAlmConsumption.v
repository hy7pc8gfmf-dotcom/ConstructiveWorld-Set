(* ========================================================================= *)
(* Module   : UpAblAlmConsumption                                            *)
(* Mission. The rational-literal temperature carrier and its consumption.   *)
(*           T1 transports naturals, integers and rationals into the Real  *)
(*           carrier (aqt_pos_nat/aqt_z2r/aqt_q2r) with positivity lemmas; *)
(*           T2 gives the positive-inverse well-definedness algebra        *)
(*           (cancellation, inv well-definedness, inv multiplicativity,    *)
(*           common denominators, cross-multiplication criterion); T3 pins *)
(*           aqt_T0 := 299/1000 by a decidable QltT certificate.  Section  *)
(*           AqtTail consumes the mass-split library at T := aqt_q2r aqt_T0 *)
(*           (aqt_T0_mass_rest, aqt_T0_l1); Section Almc builds the        *)
(*           two-token tied-maximizer instance almc_* with its TV chain.   *)
(* Dependencies. S01_BaseRing (Id/InT/Not/Or/NatLe), S02_CauchyComplete    *)
(*           (Qlt_bool/QltT), S03..S15 (RealSetoid/list_sum/minus_r/aid),  *)
(*           UpReqAttnUniformLimit, UpReqAttnMassSplit, AttnHardLimit218;  *)
(*           Stdlib QArith, ZArith, List, Arith, Lia, Extraction.          *)
(* References. S02_CauchyComplete.v (QltT Id+bool decider face);           *)
(*           UpReqAttnMassSplit.v, AttnHardLimit218.v (statement names     *)
(*           carried over); LW0LeibWindow.v (Id-face pin technique).       *)
(* Constructivity. Statement faces are entirely Set-carried: real_eq/      *)
(*           real_lt/real_le are Set-valued, Q-order pins use QltT and the *)
(*           nat-order face uses NatLe (Id over the leb deciders), and the *)
(*           sigT hypothesis restatements embed only Id witnesses, no      *)
(*           Prop component.  Every proof closes in                        *)
(*           Defined: the positivity witness aqt_T0_pos must stay          *)
(*           convertible inside ams_w/decay_T applications, and no        *)
(*           statement is Prop, so no Qed is licensed; Prop reasoning      *)
(*           (lia/discriminate/case splits) sits only inside proofs.       *)
(*           Zero axioms, zero classical logic, zero admits, no vm_compute. *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" UpAblAlmConsumption.v.v *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import List Arith Lia.
From Stdlib Require Import Extraction.
Require Import UpReqAttnUniformLimit.
Require Import UpReqAttnMassSplit.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import AttnHardLimit218.

(* ============================================================ *)
(* Part T1: positive-to-nat conversion and the Q/Z-to-Real transport face *)
(* ============================================================ *)

(* positive -> nat conversion kept local: the installed Pos2Nat API    *)
(* drifts (Pos2Nat.neq_0 absent), so the piece carries its own         *)
(* conversion; S is shadowed by the base library, hence Datatypes.S.   *)
Fixpoint aqt_pos_nat (p : positive) : nat :=
  match p with
  | xH => 1%nat
  | xO p => (2 * aqt_pos_nat p)%nat
  | xI p => Datatypes.S (2 * aqt_pos_nat p)%nat
  end.

Lemma aqt_pos_nat_pos : forall p : positive, NatLe 1%nat (aqt_pos_nat p).
Proof.
  induction p as [p IH | p IH | ]; cbn [aqt_pos_nat].
  - (* xI: Nat.leb 1 (S k) reduces to true *)
    unfold NatLe. cbn [Nat.leb]. apply id_refl.
  - (* xO: from the IH certificate, 1 <= 2*k *)
    assert (Hb : Nat.leb 1 (aqt_pos_nat p) = true) by (destruct IH; reflexivity).
    assert (Hk : (1 <= aqt_pos_nat p)%nat) by (apply (proj1 (Nat.leb_le 1 _)); exact Hb).
    unfold NatLe. destruct (Nat.leb 1 (2 * aqt_pos_nat p)) eqn:E.
    + apply id_refl.
    + exfalso. apply (proj1 (Nat.leb_gt 1 (2 * aqt_pos_nat p))) in E. lia.
  - (* xH: Nat.leb 1 1 reduces to true *)
    unfold NatLe. cbn [Nat.leb]. apply id_refl.
Defined.

(* strict positivity of a positive nat at the Real layer *)
Lemma aqt_of_nat_pos : forall n : nat, NatLe 1%nat n -> real_lt real_zero (real_of_nat n).
Proof.
  intros n Hn.
  assert (Hb : Nat.leb 1 n = true) by (destruct Hn; reflexivity).
  assert (Hn' : (1 <= n)%nat) by (apply (proj1 (Nat.leb_le 1 _)); exact Hb).
  destruct n as [| j].
  - exfalso. cbn in Hb. discriminate Hb.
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

(* Z -> Real: explicit three-way sign split *)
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

(* Q literal -> Real embedding: numerator/denominator direct form *)
Definition aqt_q2r (q : Q) : Real :=
  real_mult (aqt_z2r (Qnum q))
            (real_inv_pos (real_of_nat (aqt_den_nat q)) (aqt_den_pos q)).

(* ============================================================ *)
(* Part T2: well-definedness algebra of the Real layer (wd face)      *)
(* compat argument order: compat A B C D carries eq A C and eq B D,  *)
(* hence eq (A*B) (C*D) -- A/C outer pair, B/D inner pair.           *)
(* ============================================================ *)

(* left cancellation (absorbing form: cancellation by a positive factor) *)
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

(* well-definedness of inv: eq x y implies eq (inv x) (inv y) *)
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

(* inverse multiplicativity: inv(a*b) == inv a * inv b *)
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
  (* core two: Iab == 1*Iab == ((a*b)*(Ia*Ib))*Iab == Ia*Ib (absorbing close) *)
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

(* common-denominator reassociation: x*inv(d1) == (x*d2)*inv(d1*d2) *)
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
  (* step A: (x*d2)*I12 == (x*d2)*(I1*I2) *)
  apply (real_eq_trans _
           (real_mult (real_mult x d2)
              (real_mult (real_inv_pos d1 Hd1) (real_inv_pos d2 Hd2))) _).
  { apply (RealSetoid.real_eq_mult_compat (real_mult x d2)
             (real_inv_pos (real_mult d1 d2) Hd12)
             (real_mult x d2)
             (real_mult (real_inv_pos d1 Hd1) (real_inv_pos d2 Hd2))).
    - apply real_eq_refl.
    - exact (aqt_inv_prod d1 d2 Hd1 Hd2 Hd12). }
  (* step B: (x*d2)*(I1*I2) == x*(d2*(I1*I2)) *)
  apply (real_eq_trans _
           (real_mult x (real_mult d2
              (real_mult (real_inv_pos d1 Hd1) (real_inv_pos d2 Hd2)))) _).
  { apply real_eq_sym. apply real_mult_assoc. }
  (* step C: == x*((d2*I1)*I2) *)
  apply (real_eq_trans _
           (real_mult x (real_mult (real_mult d2 (real_inv_pos d1 Hd1))
              (real_inv_pos d2 Hd2))) _).
  { apply (RealSetoid.real_eq_mult_compat x
             (real_mult d2 (real_mult (real_inv_pos d1 Hd1) (real_inv_pos d2 Hd2)))
             x
             (real_mult (real_mult d2 (real_inv_pos d1 Hd1)) (real_inv_pos d2 Hd2))).
    - apply real_eq_refl.
    - apply real_mult_assoc. }
  (* step D: == x*((I1*d2)*I2) *)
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
  (* step E: == x*(I1*(d2*I2)) *)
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
  (* step F: == (x*I1)*(d2*I2) *)
  apply (real_eq_trans _
           (real_mult (real_mult x (real_inv_pos d1 Hd1))
              (real_mult d2 (real_inv_pos d2 Hd2))) _).
  { apply real_mult_assoc. }
  (* step G: == (x*I1)*1 *)
  apply (real_eq_trans _
           (real_mult (real_mult x (real_inv_pos d1 Hd1)) real_one) _).
  { apply (RealSetoid.real_eq_mult_compat
             (real_mult x (real_inv_pos d1 Hd1))
             (real_mult d2 (real_inv_pos d2 Hd2))
             (real_mult x (real_inv_pos d1 Hd1)) real_one).
    - apply real_eq_refl.
    - exact Hpd2. }
  (* step H: == x*I1 *)
  apply real_mult_one.
Defined.

(* wd core: cross-multiplication equality implies same value (common *)
(* denominator assembled twice + compat bridge)                      *)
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

(* ============================================================ *)
(* Part T3: the T0 literal carrier and its decidable numeric pin      *)
(* T0 is a strict lower bound of the canonical threshold 2/ln(801):  *)
(* 299/1000 < 2/ln(801) with margin about 1.4e-4, so the safe side   *)
(* (smaller threshold still above the window) is retained.           *)
(* ============================================================ *)

Definition aqt_T0 : Q := (299 # 1000)%Q.

(* decidable numeric certificate: QltT (Id over the Qlt_bool decider) *)
Lemma aqt_T0_pos_q : QltT 0%Q aqt_T0.
Proof.
  unfold QltT.
  destruct (Qlt_bool 0%Q aqt_T0) eqn:Eb.
  - apply id_refl.
  - discriminate Eb.
Defined.

(* strict-positivity transport: the QltT certificate entails Real-level *)
(* strict positivity (three-way numerator split)                        *)
Lemma aqt_q2r_pos : forall q : Q,
  QltT 0%Q q -> real_lt real_zero (aqt_q2r q).
Proof.
  intros q Hq. unfold aqt_q2r.
  assert (Hb : Qlt_bool 0%Q q = true)
    by (unfold QltT in Hq; destruct Hq; reflexivity).
  destruct (Qnum q) as [| p | p] eqn:Hn.
  - exfalso. unfold Qlt_bool in Hb. cbn in Hb. rewrite Hn in Hb. cbn in Hb.
    discriminate Hb.
  - apply real_mult_pos_compat.
    + apply aqt_of_nat_pos. apply aqt_pos_nat_pos.
    + apply real_inv_pos_pos.
  - exfalso. unfold Qlt_bool in Hb. cbn in Hb. rewrite Hn in Hb. cbn in Hb.
    discriminate Hb.
Defined.

(* T0 instance: the literal temperature is strictly positive *)
Lemma aqt_T0_pos : real_lt real_zero (aqt_q2r aqt_T0).
Proof. exact (aqt_q2r_pos aqt_T0 aqt_T0_pos_q). Defined.

(* ============================================================ *)
(* Part S: cross-token same-value face + the consumption instantiation *)
(* ============================================================ *)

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

(* ---------- same-value 2.1: weight same-value (id_cong z + aid_real_eq *)
(* + exp well-definedness + mult compat, four-step transport) ---------- *)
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

(* ---------- same-value 2.2: alm_switch contribution same-value (Id form) *)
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

(* alm_switch contribution same-value (real_eq form: aid_real_eq bridge) *)
Lemma aqt_switch_congr : forall (c1 c2 : Real) (x y : Token), Id x y ->
  real_eq (alm_switch Token token_eq_dec m c1 c2 x)
          (alm_switch Token token_eq_dec m c1 c2 y).
Proof.
  intros c1 c2 x y Hxy.
  exact (aid_real_eq _ _ (aqt_switch_id c1 c2 x y Hxy)).
Defined.

(* ---------- same-value 2.3: ams_mswitch contribution same-value
   (function-form switch sum helper; the same-value branch uses
   aqt_w_congr directly) ---------- *)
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

(* ---------- consumption instantiation: the Q literal temperature is   *)
(* genuinely used by the upstream ams_ chain (exact assembly of         *)
(* ams_mass_rest_le / ams_l1_le at T := aqt_q2r aqt_T0) ---------- *)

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

(* ---------- Set-layer restatement of the two library hypothesis faces -- *)
(* The upstream hypothesis faces are: vocab nonemptiness and decidable   *)
(* token equality.  This section restates both as Set-layer shapes with  *)
(* concrete supplies: nonemptiness takes the sigT witness form           *)
(* sigT (fun t => InT t vocab) (a stronger witness: a concrete element   *)
(* is extractable), and decidable equality takes a sigT bool form whose  *)
(* true branch carries the Id equality witness and whose false branch    *)
(* carries a function Id a b -> Empty_set (a Set-layer refutation,      *)
(* also extractable).  On the two-element bool carrier the nonemptiness  *)
(* witness comes from the InT_here constructor and decidable equality    *)
(* from a four-way constructor split (true branch id_refl, false branch  *)
(* an index-mismatch elimination).  The upstream hypothesis shapes of    *)
(* the theorems above are unchanged.                                     *)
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

(* ============================================================ *)
(* Section Almc, part 1: the tied two-maximizer world (bool carrier)  *)
(* ============================================================ *)

(* Vocabulary: the two-element bool list; the logit is the constant one, *)
(* so both tokens are tied maximizers.                                   *)
Definition almc_vocab : list bool := true :: false :: nil.

Definition almc_z : bool -> Real := fun _ => real_one.

(* Tie certificate: both maximizers share the same value (z constant, *)
(* definitional form).                                                *)
Lemma almc_tie : real_eq (almc_z true) (almc_z false).
Proof.
  exact (real_eq_refl real_one).
Defined.

(* Decidable list equality (S01 Id face, @inl/@inr constructors; the   *)
(* mismatched-constructor branches eliminate through a J-style         *)
(* dependent return clause: P(y) is the empty type at a mismatched     *)
(* index and unit at the parameter side, the id_refl branch is met by  *)
(* tt -- the Id-eliminator index-mismatch resolution pattern).         *)
Definition almc_eq_dec (a b : bool) : Or (Id a b) (Not (Id a b)).
Proof.
  destruct a as [ | ]; destruct b as [ | ].
  - exact (@inl _ _ (@id_refl bool true)).
  - exact (@inr (Id true false) (Not (Id true false))
             (fun H : Id true false =>
                match H in Id _ y
                  return (match y with false => Empty_set | _ => unit end) with
                | id_refl => tt
                end)).
  - exact (@inr (Id false true) (Not (Id false true))
             (fun H : Id false true =>
                match H in Id _ y
                  return (match y with true => Empty_set | _ => unit end) with
                | id_refl => tt
                end)).
  - exact (@inl _ _ (@id_refl bool false)).
Defined.

(* List nonemptiness certificate: [true; false] differs from nil *)
(* (same J-style pattern).                                       *)
Definition almc_vocab_ne : Not (Id almc_vocab nil) :=
  fun H : Id almc_vocab nil =>
    match H in Id _ y
      return (match y with nil => Empty_set | _ => unit end) with
    | id_refl => tt
    end.

(* The copy representative m := true is in the list. *)
Definition almc_m_in : InT true almc_vocab :=
  @InT_here bool true (false :: nil).

(* The uniform-gap hypothesis of this world is built with gamma :=   *)
(* real_zero, the non-strict gauge.  (The strict gauge gamma > 0     *)
(* would need real_plus real_one gamma <= real_one, which contradicts*)
(* the tie certificate: tied copies are the uncovered face of the    *)
(* strict-gap hypothesis, so the chain is carried here in explicit   *)
(* remaining-hypothesis form; see the mission header.)               *)
Lemma almc_gap0 : forall x : bool, Not (Id x true) ->
  real_le (real_plus (almc_z x) real_zero) (almc_z true).
Proof.
  intros x Hx. destruct x as [ | ].
  - (* case x = true: contradicts Not (Id true true) *)
    exact (match Hx (@id_refl bool true) with end).
  - (* case x = false: 1 + 0 <= 1 (add-zero identity via the eq-le bridge) *)
    exact (RealSetoid.real_eq_le (real_plus (almc_z false) real_zero)
             (almc_z true) (real_plus_zero real_one)).
Defined.

(* ============================================================ *)
(* Section Almc, part 2: the T0 temperature carrier and the used chain *)
(* ============================================================ *)

(* Temperature carrier: the Q literal T0 = 299/1000 (the aqt_T0 pin) *)
Definition almc_T : Real := aqt_q2r aqt_T0.

(* The positivity witness must be transparent (Defined data face): it  *)
(* enters real_inv_pos / decay_T / ams_w as a term argument, and a     *)
(* Qed-opaque witness would block conversion.                          *)
Definition almc_Tpos : real_lt real_zero almc_T := aqt_T0_pos.

(* Hard attention weight and the copy-uniform target (tied world instance) *)
Definition almc_w (x : bool) : Real :=
  ams_w bool almc_vocab almc_vocab_ne almc_z almc_T almc_Tpos x.

Definition almc_u (x : bool) : Real :=
  alm_uniform bool almc_vocab almc_eq_dec true almc_m_in x.

(* L1(w_T0, delta_u) := sum over the vocabulary of |u - w_T0| *)
Definition almc_l1 : Real :=
  real_list_sum bool
    (fun x : bool => real_abs (real_minus_r (almc_u x) (almc_w x)))
    almc_vocab.

(* Non-copy mass M (the ams_M tied-world instance) *)
Definition almc_M : Real :=
  ams_M bool almc_vocab almc_vocab_ne almc_eq_dec almc_z true
    almc_T almc_Tpos.

(* The gamma = 0 gauge decay factor and the vocabulary mass (n = |vocab|) *)
Definition almc_decay : Real := decay_T real_zero almc_T almc_Tpos.
Definition almc_n : Real := real_of_nat (length almc_vocab).

(* ---------- used lemma one: aqt_T0_mass_rest (via ams_mass_rest_le) -- *)
(* Fully explicit nine-parameter instantiation: the mass bound          *)
(* M <= n * decay_T0.                                                   *)
Theorem almc_M_le_decay :
  real_le almc_M (real_mult almc_n almc_decay).
Proof.
  exact (aqt_T0_mass_rest bool almc_vocab almc_vocab_ne almc_eq_dec
           almc_z true almc_m_in real_zero almc_gap0).
Defined.

(* ---------- used lemma two: aqt_T0_l1 (via ams_l1_le) --------------- *)
(* The same fully explicit instantiation: L1 <= n*decay + n*decay.      *)
Theorem almc_l1_le_2nd :
  real_le almc_l1
    (real_plus (real_mult almc_n almc_decay)
               (real_mult almc_n almc_decay)).
Proof.
  exact (aqt_T0_l1 bool almc_vocab almc_vocab_ne almc_eq_dec
           almc_z true almc_m_in real_zero almc_gap0).
Defined.

(* ============================================================ *)
(* Section Almc, part 3: the TV half-sum factor and the copy count     *)
(* ============================================================ *)

(* Copy count: k = count_token true [true; false] = 2 (the copy        *)
(* multiplicity of the tied world; reduced by the actual count_token). *)
Definition almc_k2 : Real :=
  real_of_nat (alm_k bool almc_vocab almc_eq_dec true).

(* Per-copy share: the alm_invk tied instance = 1/k = 1/2 (half-sum     *)
(* factor).  Note: real_eq is a sigT witness-sum form, so a reflective  *)
(* proof of n == k2 would need the Cauchy-witness reduction -- not a    *)
(* goal here and not needed later (n and k are used independently).     *)
Definition almc_inv2 : Real :=
  alm_invk bool almc_vocab almc_eq_dec true almc_m_in.

Lemma almc_inv2_pos : real_lt real_zero almc_inv2.
Proof.
  exact (real_inv_pos_pos almc_k2
           (alm_k_pos bool almc_vocab almc_eq_dec true almc_m_in)).
Defined.

(* Inverse identity: k * (1/k) == 1 (real_inv_pos_correct along alm_invk) *)
Lemma almc_k2_inv2_one : real_eq (real_mult almc_k2 almc_inv2) real_one.
Proof.
  exact (real_inv_pos_correct almc_k2
           (alm_k_pos bool almc_vocab almc_eq_dec true almc_m_in)).
Defined.

(* TV(w_T0, delta_u) := (1/k) * L1 (the half-sum form at k = 2) *)
Definition almc_tv : Real := real_mult almc_l1 almc_inv2.

(* Decomposition identity (by definition): TV == (1/k)*L1 reordered *)
Theorem almc_tv_decomp : real_eq almc_tv (real_mult almc_inv2 almc_l1).
Proof. exact (real_mult_comm almc_l1 almc_inv2). Defined.

(* Scaling cancellation: ((k*eps)*(1/k)) == eps (commutativity /        *)
(* associativity / inverse identity / unit, four steps, using          *)
(* almc_k2_inv2_one).                                                  *)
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

(* ============================================================ *)
(* Section Almc, part 4: the TV <= eps decomposition bound chain       *)
(* (remaining-hypothesis form).  Explicit hypotheses:                  *)
(*   (1) main slot: L1(w_T0, delta_u) <= k*eps;                        *)
(*   (2) data hypothesis: eps > 0.                                     *)
(* The proof uses almc_inv2_pos (half-sum factor positivity), multiplies *)
(* the main slot in by real_le_mult_compat, and closes algebraically   *)
(* with almc_scale_cancel.                                             *)
(* ============================================================ *)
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
  (* half-sum factor multiplication: L1*(1/k) <= (k*eps)*(1/k) *)
  - exact (real_le_mult_compat almc_l1 (real_mult almc_k2 eps)
             almc_inv2 almc_inv2_pos Hslot).
Defined.

(* ============================================================ *)
(* Section Almc, part 5: full-chain assembly (decay bound meets TV)    *)
(* Chain: L1 <= n*decay + n*decay (almc_l1_le_2nd)                     *)
(*        entails TV <= eps (remaining hypothesis:                     *)
(*        n*decay + n*decay <= k*eps -- at the gamma = 0 gauge decay   *)
(*        does not tend to zero, so this position is the open slot of  *)
(*        the main theorem, kept explicit; once the slot is filled,    *)
(*        TV <= eps follows).                                          *)
(* Scope note: this piece verifies that the decomposition structure is *)
(* fully checkable; it does not close the body of the main theorem.    *)
(* ============================================================ *)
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

(* ============================================================ *)
(* Extraction faces: the zero-axiom numeric cores leave as OCaml next  *)
(* to this file (the temperature, decay, vocabulary mass, and the      *)
(* z / weight / switch / count function cores).                        *)
(* ============================================================ *)

Extraction "attn_q18tail_q18d.ml"
  aqt_pos_nat aqt_z2r aqt_den_nat aqt_q2r aqt_T0 aqt_T0_pos_q
  ams_w ams_mswitch alm_switch alm_k count_token.

Extraction "almc_consumption.ml"
  almc_z almc_T almc_Tpos almc_decay almc_n.

(* ============================================================ *)
(* Closing: per-theorem assumption audit (all Closed)                  *)
(* ============================================================ *)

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
Print Assumptions almc_M_le_decay.
Print Assumptions almc_l1_le_2nd.
Print Assumptions almc_inv2_pos.
Print Assumptions almc_k2_inv2_one.
Print Assumptions almc_tv_decomp.
Print Assumptions almc_scale_cancel.
Print Assumptions almc_tv_split.
Print Assumptions almc_bound_decomp.
