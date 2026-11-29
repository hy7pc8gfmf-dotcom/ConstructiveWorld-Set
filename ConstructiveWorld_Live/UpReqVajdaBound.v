(* ========================================================================= *)
(* Module   : UpReqVajdaBound                                              *)
(* Mission.   Piecewise Vajda-type lower bound for the two-point           *)
(*            distribution: closed-form KL identity [vb_dp_kl_exact];      *)
(*            sharp zero endpoint [vb_sharp_endpoint_zero]; complement     *)
(*            identity [vb_kl2_complement]; log engine [vb_ln_engine]      *)
(*            ln-2 envelope [vb_ln2_upper_env]; Pinsker step               *)
(*            [vb_kl2_lower] (TV^2 <= KL2); piecewise assembly             *)
(*            [vb_vajda_lower] (nodes 17/20, cap 18/25); saturation        *)
(* Dependencies. Stdlib List, QArith (Qring/QArith/Qabs/Qround), Lqa,      *)
(*            Lia, Arith; S01..S15, LW0LeibWindow, UpRealLeB,              *)
(*            UpReqTVAbsEps, UpReqPinskerTransport, UpReqConstEnvelope,    *)
(*            PinskerTwoPoint, UpReqPinskerCore of this development.       *)
(* References. The ConstructiveWorld-Main baseline module                  *)
(*            UpReqVajdaBound.v (statement names carried over verbatim);   *)
(*            two-point TV-KL lower bounds (FHT 2003 style);               *)
(*            UpReqPinskerCore [pnk2_pinsker_one].                         *)
(* Constructivity. Every statement face is Set-carried: Q predicates sit   *)
(*            at [QltT]/[QleT']/[QeqT], Real predicates at the Set-valued  *)
(*            [real_lt]/[real_le]/[real_eq]/[real_le_b], branch witnesses  *)
(*            at the Set [And]/[Or]; [real_lt] embeds [QltT] in [sigT]     *)
(*            mirroring S02_CauchyComplete:582 (declared embedded-form     *)
(*            exemption). Definitions are transparent (Defined); Qed       *)
(*            closes proof-bearing lemmas only; proof bodies are           *)
(*            constructive Prop derivations (Lqa/Lia, ring/field; no       *)
(*            classical face, no Reals); vm_compute confined to the        *)
(*            numeric pin [vb_l2sum9_cap].                                 *)
(* Build.     rocq c -native-compiler no -q -Q <tree root> ""              *)
(*            UpReqVajdaBound.v (single shot; artifact header 436f7121).   *)
(* ========================================================================= *)
Set Printing Width 500.

From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround.
From Stdlib Require Import Lqa Lia.
From Stdlib Require Import Arith.Arith.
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
Require Import UpRealLeB.
Require Import UpReqTVAbsEps.
Require Import UpReqPinskerTransport.
Require Import UpReqConstEnvelope.
Require Import LW0LeibWindow.
Require Import PinskerTwoPoint.
Require Import UpReqPinskerCore.

(* ============================================================ *)
(* Section 0: carriers. The closed form of the two-point KL      *)
(* (one kl_term per bool fiber) and the rational piecewise       *)
(* Vajda value with node 17/20 (v^2 below the node, 18/25 at or  *)
(* above it; the branching test is the boolean [Qle_bool]).      *)
(* ============================================================ *)

Definition vb_kl2 (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (H1p : real_lt real_zero (real_plus real_one (real_opp p)))
  (H1q : real_lt real_zero (real_plus real_one (real_opp q))) : Real :=
  real_plus (real_kl_term p q Hp Hq)
            (real_kl_term (real_plus real_one (real_opp p))
                          (real_plus real_one (real_opp q)) H1p H1q).

Definition vb_vajda_v (v : Q) : Q :=
  if Qle_bool v (17#20) then v * v else (18#25).

Definition vb_l2hi9 : Q := c3e_l2_sum 9 + 1 / (Z.of_nat (2 * 9 + 2) # 1).

(* ============================================================ *)
(* Section 1: the closed-form KL identity. The list-free form    *)
(* [vb_kl2] is by definition the sum of the two kl_terms, so the *)
(* identity is definitional.                                     *)
(* ============================================================ *)

Theorem vb_dp_kl_exact : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (H1p : real_lt real_zero (real_plus real_one (real_opp p)))
  (H1q : real_lt real_zero (real_plus real_one (real_opp q))),
  real_eq
    (real_plus (real_kl_term p q Hp Hq)
       (real_kl_term (real_plus real_one (real_opp p))
          (real_plus real_one (real_opp q)) H1p H1q))
    (vb_kl2 p q Hp Hq H1p H1q).
Proof.
  intros p q Hp Hq H1p H1q. unfold vb_kl2. apply real_eq_refl.
Qed.

(* ============================================================ *)
(* Section 2: rational-layer gears (all statement faces carried  *)
(* by [QltT]/[QleT']/[QeqT]; the Prop-level computation between  *)
(* the bridges is constructive).                                 *)
(* ============================================================ *)

Lemma vb_q_half_lt : forall x : Q, QltT 0 x -> QltT (x/2) x.
Proof.
  intros x Hx.
  apply Qlt_to_QltT.
  assert (Hx' : Qlt 0 x) by (apply QltT_to_Qlt; exact Hx).
  assert (H2 : Qlt 0 2).
  { unfold Qlt. cbn [Qnum Qden].
    rewrite Z.mul_0_l, !Z.mul_1_r.
    exact (Pos2Z.is_pos 2%positive). }
  apply (proj1 (Qmult_lt_r (x/2) x 2 H2)).
  assert (Hd : (x/2)*2 == x) by field.
  assert (Hdd : x*2 == x + x) by ring.
  assert (Haug : Qlt (x + 0) (x + x))
    by exact (proj2 (Qplus_lt_r 0 x x) Hx').
  rewrite Qplus_0_r in Haug.
  rewrite Hd. rewrite Hdd. exact Haug.
Qed.

Lemma vb_q_half_pos : forall x : Q, QltT 0 x -> QltT 0 (x/2).
Proof.
  intros x Hx. apply Qlt_to_QltT.
  assert (Hx' : Qlt 0 x) by (apply QltT_to_Qlt; exact Hx).
  assert (H2 : Qlt 0 2) by lra.
  apply (proj1 (Qmult_lt_r 0 (x/2) 2 H2)).
  rewrite Qmult_0_l.
  assert (Hd : (x/2)*2 == x) by field.
  rewrite Hd. exact Hx'.
Qed.

Lemma vb_s_props_lo : forall t : Q, QltT 0 t -> QltT 0 ((2*t)/(2+t)).
Proof.
  intros t Ht. apply Qlt_to_QltT.
  assert (Ht' : Qlt 0 t) by (apply QltT_to_Qlt; exact Ht).
  assert (H2 : Qlt 0 2).
  { unfold Qlt. cbn [Qnum Qden].
    rewrite Z.mul_0_l, !Z.mul_1_r.
    exact (Pos2Z.is_pos 2%positive). }
  assert (Hstep : Qlt (2 + 0) (2 + t))
    by exact (proj2 (Qplus_lt_r 0 t 2) Ht').
  rewrite Qplus_0_r in Hstep.
  assert (H2p : Qlt 0 (2 + t)) by exact (Qlt_trans 0 2 (2 + t) H2 Hstep).
  assert (H2t : Qlt 0 (2 * t)) by exact (Qmult_lt_0_compat 2 t H2 Ht').
  assert (Hd : ((2*t)/(2+t)) * (2+t) == 2*t).
  { field. intros Hc. exact (Qlt_not_eq 0 (2+t) H2p (Qeq_sym _ _ Hc)). }
  apply (proj1 (Qmult_lt_r 0 ((2*t)/(2+t)) (2+t) H2p)).
  rewrite Qmult_0_l. rewrite Hd. exact H2t.
Qed.

Lemma vb_s_props_hi : forall t : Q, QltT 0 t -> QltT ((2*t)/(2+t)) 2.
Proof.
  intros t Ht. apply Qlt_to_QltT.
  assert (Ht' : Qlt 0 t) by (apply QltT_to_Qlt; exact Ht).
  assert (H2 : Qlt 0 2).
  { unfold Qlt. cbn [Qnum Qden].
    rewrite Z.mul_0_l, !Z.mul_1_r.
    exact (Pos2Z.is_pos 2%positive). }
  assert (Hstep : Qlt (2 + 0) (2 + t))
    by exact (proj2 (Qplus_lt_r 0 t 2) Ht').
  rewrite Qplus_0_r in Hstep.
  assert (H2p : Qlt 0 (2 + t)) by exact (Qlt_trans 0 2 (2 + t) H2 Hstep).
  assert (Hd : ((2*t)/(2+t)) * (2+t) == 2*t).
  { field. intros Hc. exact (Qlt_not_eq 0 (2+t) H2p (Qeq_sym _ _ Hc)). }
  apply (proj1 (Qmult_lt_r ((2*t)/(2+t)) 2 (2+t) H2p)).
  rewrite Hd.
  assert (Hring : 2 * (2 + t) == 2 * t + 4) by ring.
  rewrite Hring.
  assert (H4 : Qlt 0 4).
  { unfold Qlt. cbn [Qnum Qden].
    rewrite Z.mul_0_l, !Z.mul_1_r.
    exact (Pos2Z.is_pos 4%positive). }
  assert (Haug : Qlt (2 * t + 0) (2 * t + 4))
    by exact (proj2 (Qplus_lt_r 0 4 (2 * t)) H4).
  rewrite Qplus_0_r in Haug.
  exact Haug.
Qed.

Lemma vb_qpow8_id : forall s : Q,
  QeqT (q_pow s 8 / q_fact 8 * (1+1)) (s*s*s*s*s*s*s*s/20160).
Proof.
  intros s. apply qeq_imp_qeqT. cbn [q_pow q_fact]. field.
Qed.

(* The algebraic core of the log engine: for 0 < s < 2 the tail-charge
   margin gap := (2+s)/(2-s) - e_8(s) - s^8/20160 is strictly positive,
   because gap * ((2-s) * 40320) == s^3 * (3 s^6 + 2 s^5 + 40 s^4
   + 224 s^3 + 1008 s^2 + 3360 s + 6720) and every coefficient is
   positive on 0 < s. *)
Lemma vb_gap_pos : forall s : Q, QltT 0 s -> QltT s 2 ->
  QltT 0 ((2+s)/(2-s) - exp_partial 8 s - (s*s*s*s*s*s*s*s)/20160).
Proof.
  intros s Hs0 Hs2.
  apply Qlt_to_QltT.
  assert (Hs0' : Qlt 0 s) by (apply QltT_to_Qlt; exact Hs0).
  assert (Hs2' : Qlt s 2) by (apply QltT_to_Qlt; exact Hs2).
  assert (H8 : exp_partial 8 s ==
    1 + s + s*s/2 + s*s*s/6 + s*s*s*s/24 + s*s*s*s*s/120
        + s*s*s*s*s*s/720 + s*s*s*s*s*s*s/5040 + s*s*s*s*s*s*s*s/40320).
  { cbn [exp_partial q_pow q_fact]. field. }
  assert (Hid : ((2+s)/(2-s) - exp_partial 8 s - (s*s*s*s*s*s*s*s)/20160) * ((2-s)*40320)
            == (s*s*s) * (3*(s*s*s*s*s*s) + 2*(s*s*s*s*s) + 40*(s*s*s*s)
                          + 224*(s*s*s) + 1008*(s*s) + 3360*s + 6720)).
  { setoid_rewrite H8. field.
    intros Hc. assert (Hpos2 : Qlt 0 (2-s)) by lra.
    exact (Qlt_not_eq 0 (2-s) Hpos2 (Qeq_sym _ _ Hc)). }
  assert (Hs2p : Qlt 0 (s*s)) by nra.
  assert (Hs3p : Qlt 0 (s*s*s)).
  { apply (Qmult_lt_0_compat (s*s) s); [exact Hs2p | exact Hs0']. }
  assert (Hs4p : Qlt 0 (s*s*s*s)).
  { apply (Qmult_lt_0_compat (s*s*s) s); [exact Hs3p | exact Hs0']. }
  assert (Hs5p : Qlt 0 (s*s*s*s*s)).
  { apply (Qmult_lt_0_compat (s*s*s*s) s); [exact Hs4p | exact Hs0']. }
  assert (Hs6p : Qlt 0 (s*s*s*s*s*s)).
  { apply (Qmult_lt_0_compat (s*s*s*s*s) s); [exact Hs5p | exact Hs0']. }
  assert (Hm1 : Qlt 0 (3*(s*s*s*s*s*s))).
  { apply (Qmult_lt_0_compat 3 (s*s*s*s*s*s)).
    - apply (Qlt_le_trans 0 (1#1) 3).
      * unfold Qlt. simpl. reflexivity.
      * unfold Qle. simpl. lia.
    - exact Hs6p. }
  assert (Hm2 : Qle 0 (2*(s*s*s*s*s))).
  { apply (Qmult_le_0_compat 2 (s*s*s*s*s)).
    - unfold Qle. simpl. lia.
    - apply Qlt_le_weak. exact Hs5p. }
  assert (Hm3 : Qle 0 (40*(s*s*s*s))).
  { apply (Qmult_le_0_compat 40 (s*s*s*s)).
    - unfold Qle. simpl. lia.
    - apply Qlt_le_weak. exact Hs4p. }
  assert (Hm4 : Qle 0 (224*(s*s*s))).
  { apply (Qmult_le_0_compat 224 (s*s*s)).
    - unfold Qle. simpl. lia.
    - apply Qlt_le_weak. exact Hs3p. }
  assert (Hm5 : Qle 0 (1008*(s*s))).
  { apply (Qmult_le_0_compat 1008 (s*s)).
    - unfold Qle. simpl. lia.
    - apply Qlt_le_weak. exact Hs2p. }
  assert (Hm6 : Qle 0 (3360*s)).
  { apply (Qmult_le_0_compat 3360 s).
    - unfold Qle. simpl. lia.
    - apply Qlt_le_weak. exact Hs0'. }
  assert (HP : Qlt 0 ((s*s*s) * (3*(s*s*s*s*s*s) + 2*(s*s*s*s*s) + 40*(s*s*s*s)
                          + 224*(s*s*s) + 1008*(s*s) + 3360*s + 6720))).
  { apply (Qmult_lt_0_compat (s*s*s)
      (3*(s*s*s*s*s*s) + 2*(s*s*s*s*s) + 40*(s*s*s*s) + 224*(s*s*s) + 1008*(s*s) + 3360*s + 6720)).
    - exact Hs3p.
    - lra. }
  assert (H40320 : Qlt 0 40320) by lra.
  assert (HC : Qlt 0 ((2-s)*40320)).
  { apply (Qmult_lt_0_compat (2-s) 40320).
    - assert (Hpos2 : Qlt 0 (2-s)) by lra. exact Hpos2.
    - exact H40320. }
  destruct (Qlt_le_dec 0 ((2+s)/(2-s) - exp_partial 8 s - (s*s*s*s*s*s*s*s)/20160))
    as [Hgt | Hle].
  - exact Hgt.
  - exfalso.
    assert (Hle2 : Qle (((2+s)/(2-s) - exp_partial 8 s
                          - (s*s*s*s*s*s*s*s)/20160) * ((2-s)*40320))
                       (0 * ((2-s)*40320))).
    { apply (Qmult_le_compat_r _ 0 _ Hle). apply Qlt_le_weak. exact HC. }
    rewrite Qmult_0_l in Hle2.
    pose proof Hle2 as Hle3.
    rewrite Hid in Hle3.
    pose proof (Qlt_le_trans 0
      (s*s*s * (3*(s*s*s*s*s*s) + 2*(s*s*s*s*s) + 40*(s*s*s*s)
                + 224*(s*s*s) + 1008*(s*s) + 3360*s + 6720)) 0 HP Hle3) as Hbad.
    exact (Qlt_not_eq 0 0 Hbad (Qeq_refl 0)).
Qed.

(* Constant lifting gears: rational order facts about [real_const]. *)
Lemma vb_opp_zero : real_eq (real_opp real_zero) real_zero.
Proof.
  apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj real_zero n)).
  cbn [projT1 real_zero]. ring.
Qed.

Lemma vb_const_eq : forall c d : Q, QeqT c d -> real_eq (real_const c) (real_const d).
Proof.
  intros c d Hcd. apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_const_proj c n)).
  rewrite (qeqT_imp_qeq _ _ (real_const_proj d n)).
  rewrite (qeqT_imp_qeq _ _ Hcd). ring.
Qed.

Lemma vb_const_lt : forall c d : Q, QltT c d -> real_lt (real_const c) (real_const d).
Proof.
  intros c d Hcd.
  assert (Hdc : Qlt 0 (d - c)).
  { pose proof (QltT_to_Qlt c d Hcd) as Hlt. lra. }
  exists ((d - c) / 2)%Q. split.
  - exact (vb_q_half_pos (d - c) (Qlt_to_QltT _ _ Hdc)).
  - exists 0%nat. intros n Hn.
    apply Qlt_to_QltT.
    cbn [projT1 real_const].
    exact (QltT_to_Qlt ((d - c) / 2) (d - c)
             (vb_q_half_lt (d - c) (Qlt_to_QltT _ _ Hdc))).
Qed.

Lemma vb_const_le : forall c d : Q, QleT' c d -> real_le (real_const c) (real_const d).
Proof.
  intros c d Hcd.
  destruct (Qlt_le_dec c d) as [Hlt | Hge].
  - left. exact (vb_const_lt c d (Qlt_to_QltT _ _ Hlt)).
  - right. apply vb_const_eq.
    exact (qeq_imp_qeqT c d (Qle_antisym c d (QleT'_to_Qle _ _ Hcd) Hge)).
Qed.

(* The ln-2 numeric cap at the level-9 envelope: the partial-sum tail
   charge 1/(2*9+2) leaves the value strictly under 18/25. *)
Lemma vb_l2sum9_cap : QleT' vb_l2hi9 (18#25).
Proof.
  apply Qle_to_QleT'. apply Qle_bool_imp_le. vm_compute. reflexivity.
Qed.

(* Pointwise level cap for the ln-2 partial sums: k >= 9 confines
   s_k by the level-9 envelope (the Set-faced [c3e_l2_cert] at the
   concrete level 9). *)
Lemma vb_l2sum9_le : forall k : nat, (9 <= k)%nat -> QleT' (c3e_l2_sum k) vb_l2hi9.
Proof.
  intros k Hk9. exact (snd (c3e_l2_cert 9 k Hk9)).
Qed.

(* ============================================================ *)
(* Section 3: the log engine. For t > 0, log(1+t) >= 2t/(2+t):   *)
(* set s := 2t/(2+t) in (0,2); the partial-sum envelope of       *)
(* [cauchy_real_exp] at level 8 leaves the positive margin       *)
(* [vb_gap_pos], the geometric tail control bounds every higher  *)
(* partial sum, so e^s < 1+t with an explicit rational margin;   *)
(* the log-exp anchor log(e^s) == s and log monotonicity finish. *)
(* ============================================================ *)

Theorem vb_ln_engine : forall (t : Q) (Hw : real_lt real_zero (real_const (1+t))),
  QltT 0 t ->
  real_le_b (real_const ((2*t)/(2+t))) (real_log (real_const (1+t)) Hw).
Proof.
  intros t Hw Ht.
  pose proof (vb_s_props_lo t Ht) as Hs0.
  pose proof (vb_s_props_hi t Ht) as Hs2.
  assert (Ht' : Qlt 0 t) by (apply QltT_to_Qlt; exact Ht).
  assert (Hs1 : (2+((2*t)/(2+t)))/(2-((2*t)/(2+t))) == 1+t).
  { assert (Hnum : (2+((2*t)/(2+t))) == ((4*(1+t))/(2+t))%Q).
    { field. intros Hc. assert (H2p : Qlt 0 (2+t)) by lra.
      exact (Qlt_not_eq 0 (2+t) H2p (Qeq_sym _ _ Hc)). }
    assert (Hden : (2-((2*t)/(2+t))) == (4/(2+t))%Q).
    { field. intros Hc. assert (H2p : Qlt 0 (2+t)) by lra.
      exact (Qlt_not_eq 0 (2+t) H2p (Qeq_sym _ _ Hc)). }
    setoid_rewrite Hnum. setoid_rewrite Hden. field.
    intros Hc. assert (H2p : Qlt 0 (2+t)) by lra.
    exact (Qlt_not_eq 0 (2+t) H2p (Qeq_sym _ _ Hc)). }
  pose proof (vb_gap_pos ((2*t)/(2+t)) Hs0 Hs2) as HgapT.
  pose proof (QltT_to_Qlt _ _ HgapT) as Hgap.
  assert (Hband : forall n : nat, (8 <= n)%nat ->
    Qle (exp_partial n ((2*t)/(2+t)))
        (exp_partial 8 ((2*t)/(2+t))
         + (((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
             *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160)).
  { intros n Hn.
    pose proof (leiblw_qabs_id ((2*t)/(2+t))
                  (Qlt_le_weak 0 ((2*t)/(2+t)) (QltT_to_Qlt _ _ Hs0))) as HQsT.
    assert (HcondT : forall k : nat, NatLe 8 k ->
      QleT' ((1+1)%Q * ((2*t)/(2+t))) ((Z.of_nat (k+1))#1)).
    { intros k Hk. apply Qle_to_QleT'. apply (Qle_trans _ (4#1)).
      - assert (Hs2' : Qlt ((2*t)/(2+t)) 2) by (apply QltT_to_Qlt; exact Hs2).
        assert (Hx2 : Qle ((2*t)/(2+t)) 2) by (apply Qlt_le_weak; exact Hs2').
        assert (Hpos2 : Qlt 0 2).
        { unfold Qlt. cbn [Qnum Qden].
          rewrite Z.mul_0_l, !Z.mul_1_r.
          exact (Pos2Z.is_pos 2%positive). }
        assert (Hmul : Qle (((2*t)/(2+t)) * 2) (2 * 2))
          by exact (proj2 (Qmult_le_r ((2*t)/(2+t)) 2 2 Hpos2) Hx2).
        setoid_replace ((1+1)%Q * ((2*t)/(2+t))) with (((2*t)/(2+t)) * 2) by ring.
        setoid_replace (4#1) with ((2#1) * (2#1)) by ring.
        exact Hmul.
      - assert (Hkle : (8 <= k)%nat) by exact (NatLe_drop_le 8 k Hk).
        assert (Hsk : (8 <= k + 1)%nat).
        { rewrite Nat.add_1_r.
          apply (Nat.le_trans 8 k (Datatypes.S k));
            [exact Hkle | apply Nat.le_succ_diag_r]. }
        unfold Qle. simpl.
        rewrite Z.mul_1_r.
        apply (Z.le_trans 4 8 (Z.of_nat (k+1))).
        + exact (Znat.inj_le 4 8 (proj1 (Nat.leb_le 4 8) eq_refl)).
        + exact (Znat.inj_le 8 (k+1) Hsk). }
    pose proof (exp_tail_abs_geom2 ((2*t)/(2+t)) 8 n (qltT_leT' _ _ Hs0) HcondT
                  Hn) as Hg.
    assert (Hg2 : Qle (exp_tail_abs 8 n ((2*t)/(2+t)))
                      ((((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
                         *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160)).
    { apply (Qle_trans _ (q_pow ((2*t)/(2+t)) 8 / q_fact 8 * (1+1))).
      - exact (QleT'_to_Qle _ _ Hg).
      - exact (QleT'_to_Qle _ _
                  (qeq_leT' _ _ (vb_qpow8_id ((2*t)/(2+t))))). }
    assert (Hh : Qle (Qabs (exp_tail 8 n ((2*t)/(2+t))))
                      (exp_tail_abs 8 n (Qabs ((2*t)/(2+t)))))
      by (apply QleT'_to_Qle; apply exp_tail_abs_le).
    assert (Hab : Qle (Qabs (exp_tail 8 n ((2*t)/(2+t))))
                      ((((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
                         *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160)).
    { apply (Qle_trans _ (exp_tail_abs 8 n (Qabs ((2*t)/(2+t))))).
      - exact Hh.
      - apply (Qle_trans _ (exp_tail_abs 8 n ((2*t)/(2+t)))).
        + exact (QleT'_to_Qle _ _
                    (qeq_leT' _ _
                       (exp_tail_abs_wd 8 n (Qabs ((2*t)/(2+t)))
                          ((2*t)/(2+t)) HQsT))).
        + exact Hg2. }
    pose proof (exp_partial_diff_tail 8 n ((2*t)/(2+t)) Hn) as Hd.
    pose proof (qeqT_imp_qeq _ _ Hd) as Hdq.
    destruct (proj1 (Qabs_Qle_condition (exp_tail 8 n ((2*t)/(2+t)))
                      ((((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
                         *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160)) Hab)
      as [_ HleT].
    assert (Hrn : exp_partial n ((2*t)/(2+t)) == exp_partial 8 ((2*t)/(2+t)) + exp_tail 8 n ((2*t)/(2+t)))
      by (setoid_rewrite <- Hdq; ring).
    setoid_rewrite Hrn.
    apply (proj2 (Qplus_le_r _ _ _)). exact HleT. }
  assert (Hlt0 : real_lt (cauchy_real_exp (real_const ((2*t)/(2+t)))) (real_const (1+t))).
  { exists (((2+((2*t)/(2+t)))/(2-((2*t)/(2+t)))
             - exp_partial 8 ((2*t)/(2+t))
             - (((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
                 *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160) / 2).
    split.
    - exact (vb_q_half_pos _ (Qlt_to_QltT _ _ Hgap)).
    - exists 8%nat. intros n Hn.
      pose proof (Hband n (NatLe_drop 8 n Hn)) as Hbn.
      assert (Hpr : projT1 (real_const (1+t)) n
                    - projT1 (cauchy_real_exp (real_const ((2*t)/(2+t)))) n
                    == (1+t)%Q - exp_partial n ((2*t)/(2+t))) by reflexivity.
      assert (HB : ((2+((2*t)/(2+t)))/(2-((2*t)/(2+t))) - exp_partial 8 ((2*t)/(2+t))
                   - (((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
                      *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160)
                  == (1+t)%Q - exp_partial 8 ((2*t)/(2+t))
                   - (((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
                      *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160)
        by (setoid_rewrite Hs1; reflexivity).
      assert (Hle1 : Qle ((1+t)%Q - exp_partial 8 ((2*t)/(2+t))
                           - (((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
                              *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160)
                          ((1+t)%Q - exp_partial n ((2*t)/(2+t)))).
      { setoid_replace ((1+t)%Q - exp_partial 8 ((2*t)/(2+t))
                           - (((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
                              *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160)
           with ((1+t)%Q + (- (exp_partial 8 ((2*t)/(2+t))
                              + (((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))
                                 *((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t))*((2*t)/(2+t)))/20160))) by ring.
        setoid_replace ((1+t)%Q - exp_partial n ((2*t)/(2+t)))
           with ((1+t)%Q + (- exp_partial n ((2*t)/(2+t)))) by ring.
        apply (proj2 (Qplus_le_r _ _ _)).
        exact (Qopp_le_compat _ _ Hbn). }
      pose proof (QltT_to_Qlt _ _
                   (vb_q_half_lt _ (Qlt_to_QltT _ _ Hgap))) as HstepA.
      pose proof (QleT'_to_Qle _ _
                    (qeq_leT' _ _ (qeq_imp_qeqT _ _ HB))) as HstepB.
      pose proof (Qlt_le_trans _ _ _ HstepA HstepB) as Hmid.
      pose proof (Qle_trans _ _ _ Hle1
                    (QleT'_to_Qle _ _
                       (qeq_leT' _ _
                          (qeq_imp_qeqT _ _ (Qeq_sym _ _ Hpr))))) as Hfin.
      apply Qlt_to_QltT. exact (Qlt_le_trans _ _ _ Hmid Hfin). }
  assert (Hx0 : real_lt real_zero (cauchy_real_exp (real_const ((2*t)/(2+t))))).
  { apply (RealSetoid.real_lt_compat
             real_zero real_zero
             (cauchy_real_exp (real_opp (real_opp (real_const ((2*t)/(2+t))))))
             (cauchy_real_exp (real_const ((2*t)/(2+t))))).
    - apply real_eq_refl.
    - apply cauchy_real_exp_wd. apply real_opp_opp.
    - exact (real_exp_neg_pos (real_opp (real_const ((2*t)/(2+t))))). }
  assert (Hlogid : real_eq (real_log (cauchy_real_exp (real_const ((2*t)/(2+t)))) Hx0)
                           (real_const ((2*t)/(2+t)))).
  { assert (Heq2 : real_eq (cauchy_real_exp (real_const ((2*t)/(2+t))))
                           (cauchy_real_exp (real_opp (real_opp (real_const ((2*t)/(2+t)))))))
      by (apply (cauchy_real_exp_wd (real_const ((2*t)/(2+t)))
                                    (real_opp (real_opp (real_const ((2*t)/(2+t))))));
          apply real_eq_sym; apply real_opp_opp).
    assert (Hstep1 : real_eq (real_log (cauchy_real_exp (real_const ((2*t)/(2+t)))) Hx0)
                             (real_log (cauchy_real_exp
                                (real_opp (real_opp (real_const ((2*t)/(2+t))))))
                                (real_exp_neg_pos (real_opp (real_const ((2*t)/(2+t)))))))
      by exact (real_log_wd _ _ Hx0
                  (real_exp_neg_pos (real_opp (real_const ((2*t)/(2+t))))) Heq2).
    exact (real_eq_trans _ _ _ Hstep1
             (real_eq_trans _ _ _
                (real_log_exp_neg (real_opp (real_const ((2*t)/(2+t)))))
                (real_opp_opp _))). }
  pose proof (real_log_le_mono (cauchy_real_exp (real_const ((2*t)/(2+t))))
                               (real_const (1+t)) Hx0 Hw
                               (inl Hlt0 : real_le (cauchy_real_exp (real_const ((2*t)/(2+t))))
                                                   (real_const (1+t)))) as Hmono.
  assert (Hres : real_le (real_const ((2*t)/(2+t))) (real_log (real_const (1+t)) Hw)).
  { destruct Hmono as [Hlt' | Heq'].
    - left. apply (RealSetoid.real_lt_compat _ _ _ _ Hlogid (real_eq_refl _) Hlt').
    - right. apply (real_eq_trans _ (real_log (cauchy_real_exp (real_const ((2*t)/(2+t)))) Hx0) _).
      + apply real_eq_sym. exact Hlogid.
      + exact Heq'. }
  exact (real_le_to_le_b _ _ Hres).
Qed.

(* ============================================================ *)
(* Section 4: the complement identity KL2(p||q) == KL2(1-p||1-q) *)
(* (additive commutation plus the kl_term transport along the    *)
(* double-complement identity of each fiber), and the sharp zero *)
(* endpoint KL2(p||p) == 0 via log(u * u^-1) == 0.               *)
(* ============================================================ *)

Theorem vb_kl2_complement : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (H1p : real_lt real_zero (real_plus real_one (real_opp p)))
  (H1q : real_lt real_zero (real_plus real_one (real_opp q)))
  (Hp2 : real_lt real_zero (real_plus real_one (real_opp (real_plus real_one (real_opp p)))))
  (Hq2 : real_lt real_zero (real_plus real_one (real_opp (real_plus real_one (real_opp q))))),
  real_eq (vb_kl2 p q Hp Hq H1p H1q)
          (vb_kl2 (real_plus real_one (real_opp p))
                  (real_plus real_one (real_opp q)) H1p H1q Hp2 Hq2).
Proof.
  intros p q Hp Hq H1p H1q Hp2 Hq2. unfold vb_kl2.
  assert (Hd1 : real_eq (real_plus real_one (real_opp (real_plus real_one (real_opp p)))) p)
    by pnt_ring_eq.
  assert (Hd2 : real_eq (real_plus real_one (real_opp (real_plus real_one (real_opp q)))) q)
    by pnt_ring_eq.
  apply (real_eq_trans _
    (real_plus (real_kl_term (real_plus real_one (real_opp p))
                             (real_plus real_one (real_opp q)) H1p H1q)
               (real_kl_term p q Hp Hq)) _).
  - apply real_plus_comm.
  - apply (RealSetoid.real_eq_plus_compat _ _ _ _).
    + apply real_eq_refl.
    + apply (pnt_kl_term_transport p
               (real_plus real_one (real_opp (real_plus real_one (real_opp p)))) q
               (real_plus real_one (real_opp (real_plus real_one (real_opp q))))
               Hp Hq Hp2 Hq2 (real_eq_sym _ _ Hd1) (real_eq_sym _ _ Hd2)).
Qed.

Theorem vb_sharp_endpoint_zero : forall (p : Real) (Hp : real_lt real_zero p)
  (H1p : real_lt real_zero (real_plus real_one (real_opp p))),
  real_eq (vb_kl2 p p Hp Hp H1p H1p) real_zero.
Proof.
  intros p Hp H1p. unfold vb_kl2.
  assert (Hgen : forall (u : Real) (Hu : real_lt real_zero u),
    real_eq (real_kl_term u u Hu Hu) real_zero).
  { intros u Hu.
    assert (Hone : real_eq (real_mult u (real_inv_pos u Hu)) real_one)
      by exact (real_inv_pos_correct u Hu).
    assert (Hlog : real_eq (real_log (real_mult u (real_inv_pos u Hu))
                               (real_mult_positive u (real_inv_pos u Hu) Hu
                                  (real_inv_pos_pos u Hu)))
                           real_zero).
    { apply (real_eq_trans _ (real_log real_one real_lt_zero_one) _).
      - apply (real_log_wd _ real_one _ real_lt_zero_one Hone).
      - exact (real_log_one real_lt_zero_one). }
    unfold real_kl_term.
    apply (real_eq_trans _ (real_mult u (real_opp real_zero)) _).
    - apply (RealSetoid.real_eq_mult_compat u
        (real_opp (real_log (real_mult u (real_inv_pos u Hu))
                            (real_mult_positive u (real_inv_pos u Hu) Hu
                               (real_inv_pos_pos u Hu)))) u (real_opp real_zero)).
      + apply real_eq_refl.
      + apply RealSetoid.real_eq_opp_compat. exact Hlog.
    - apply (real_eq_trans _ (real_mult u real_zero) _).
      + apply (RealSetoid.real_eq_mult_compat u (real_opp real_zero) u real_zero).
        * apply real_eq_refl.
        * exact vb_opp_zero.
      + pnt_ring_eq. }
  pose proof (Hgen p Hp) as H2.
  pose proof (Hgen (real_plus real_one (real_opp p)) H1p) as H2'.
  apply (real_eq_trans _ (real_plus real_zero real_zero) _).
  - apply (RealSetoid.real_eq_plus_compat _ _ _ _ H2 H2').
  - pnt_ring_eq.
Qed.

(* ============================================================ *)
(* Section 5: nonnegativity of the two-point KL as the concrete  *)
(* bool-fiber instance of the Bishop Gibbs inequality.           *)
(* ============================================================ *)

Theorem vb_kl2_pos : forall (pb qb : bool -> Real)
  (Hp : forall s : bool, real_lt real_zero (pb s))
  (Hq : forall s : bool, real_lt real_zero (qb s))
  (Hnp : real_eq (real_list_sum bool pb [true; false]) real_one)
  (Hnq : real_eq (real_list_sum bool qb [true; false]) real_one),
  real_le_b real_zero
    (real_list_sum bool
       (fun s : bool => real_kl_term (pb s) (qb s) (Hp s) (Hq s)) [true; false]).
Proof.
  intros pb qb Hp Hq Hnp Hnq.
  exact (real_gibbs_inequality_B bool [true; false] pb qb Hp Hq Hnp Hnq).
Qed.

(* ============================================================ *)
(* Section 6: the constant-one Pinsker step.                     *)
(* KL2(p||q) >=_B (p-q)^2: the library unit Pinsker theorem      *)
(* [pnk2_pinsker_one] gives 1 * TV^2 <=_B KL2 and the unit factor *)
(* is welded by [pnt_mult_one_l] + [pnt_le_b_eq_l].              *)
(* ============================================================ *)

Theorem vb_kl2_lower : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (H1p : real_lt real_zero (real_plus real_one (real_opp p)))
  (H1q : real_lt real_zero (real_plus real_one (real_opp q)))
  (Hne : Or (real_lt p q) (real_lt q p)),
  real_le_b (p2_tvsq p q) (vb_kl2 p q Hp Hq H1p H1q).
Proof.
  intros p q Hp Hq H1p H1q Hne.
  apply (pnt_le_b_eq_l (real_mult real_one (p2_tvsq p q))
                       (vb_kl2 p q Hp Hq H1p H1q) (p2_tvsq p q)).
  - exact (pnt_mult_one_l (p2_tvsq p q)).
  - exact (pnk2_pinsker_one p q Hp Hq H1p H1q Hne).
Qed.

(* ============================================================ *)
(* Section 7: the piecewise assembly. The node dichotomy is a    *)
(* witness carried by the Set [Or] type [vb_node_br] (near side: *)
(* TV^2 <= 289/400, i.e. V <= 17/20; saturated side: 289/400 <=  *)
(* TV^2, i.e. V >= 17/20); the piecewise value [vb_vajda_vR] is  *)
(* indexed by that witness, and both branches are bounded by     *)
(* Section 6 with the cap chain 18/25 <= 289/400 <= TV^2 <= KL2. *)
(* ============================================================ *)

Theorem vb_vajda_sat : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (H1p : real_lt real_zero (real_plus real_one (real_opp p)))
  (H1q : real_lt real_zero (real_plus real_one (real_opp q)))
  (Hne : Or (real_lt p q) (real_lt q p))
  (Hsat : real_le (real_const (289#400)) (p2_tvsq p q)),
  real_le_b (real_const (18#25)) (vb_kl2 p q Hp Hq H1p H1q).
Proof.
  intros p q Hp Hq H1p H1q Hne Hsat.
  assert (HcapT : QleT' (18#25) (289#400))
    by (apply Qle_to_QleT'; unfold Qle; simpl; lia).
  apply (pnt_le_b_trans (real_const (18#25)) (p2_tvsq p q)
           (vb_kl2 p q Hp Hq H1p H1q)).
  - apply (pnt_le_b_trans (real_const (18#25)) (real_const (289#400))
             (p2_tvsq p q)).
    + exact (real_le_to_le_b (real_const (18#25)) (real_const (289#400))
               (vb_const_le (18#25) (289#400) HcapT)).
    + exact (real_le_to_le_b (real_const (289#400)) (p2_tvsq p q) Hsat).
  - exact (vb_kl2_lower p q Hp Hq H1p H1q Hne).
Qed.

Definition vb_node_br (p q : Real) : Set :=
  Or (real_le_b (p2_tvsq p q) (real_const (289#400)))
     (real_le (real_const (289#400)) (p2_tvsq p q)).

Definition vb_vajda_vR (p q : Real) (Hbr : vb_node_br p q) : Real :=
  match Hbr with
  | inl _ => p2_tvsq p q
  | inr _ => real_const (18#25)
  end.

Theorem vb_vajda_lower : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (H1p : real_lt real_zero (real_plus real_one (real_opp p)))
  (H1q : real_lt real_zero (real_plus real_one (real_opp q)))
  (Hne : Or (real_lt p q) (real_lt q p))
  (Hbr : vb_node_br p q),
  real_le_b (vb_vajda_vR p q Hbr) (vb_kl2 p q Hp Hq H1p H1q).
Proof.
  intros p q Hp Hq H1p H1q Hne Hbr. destruct Hbr as [Hnear | Hsat].
  - exact (vb_kl2_lower p q Hp Hq H1p H1q Hne).
  - exact (vb_vajda_sat p q Hp Hq H1p H1q Hne Hsat).
Qed.

(* ============================================================ *)
(* Section 8: the ln-2 upper envelope. For every eps > 0 the     *)
(* level-9 cap confines all partial sums beyond max N 9, so the  *)
(* Cauchy real of ln 2 is bounded by the concrete rational       *)
(* [vb_l2hi9] in the Bishop [real_le_b] sense.                   *)
(* ============================================================ *)

Lemma vb_ln2_upper_env : real_le_b c3e_ln2_real (real_const vb_l2hi9).
Proof.
  unfold real_le_b. intros eps Heps.
  unfold real_lt in Heps. destruct Heps as [d [Hd [N0 HN0]]].
  unfold real_lt. exists d. split.
  - exact Hd.
  - exists (Nat.max N0 9)%nat. intros n Hn.
    assert (Hn9 : (9 <= n)%nat)
      by (apply (Nat.le_trans 9 (Nat.max N0 9) n);
          [apply Nat.le_max_r | exact (NatLe_drop (Nat.max N0 9) n Hn)]).
    assert (HnN : NatLe N0 n)
      by (apply (RealSetoid.le_to_NatLe N0 n);
          apply (Nat.le_trans N0 (Nat.max N0 9) n);
          [ apply Nat.le_max_l | exact (NatLe_drop (Nat.max N0 9) n Hn) ]).
    pose proof (vb_l2sum9_le n Hn9) as Hcap.
    assert (Hproj : projT1 c3e_ln2_real n == c3e_l2_sum n)
      by exact (qeqT_imp_qeq _ _ (c3e_ln2_proj n)).
    assert (Hplus : projT1 (real_plus (real_const vb_l2hi9) eps) n
                    == vb_l2hi9 + projT1 eps n).
    { apply (Qeq_trans _ (projT1 (real_const vb_l2hi9) n + projT1 eps n)).
      - exact (qeqT_imp_qeq _ _ (real_plus_proj (real_const vb_l2hi9) eps n)).
      - exact (Qplus_comp (projT1 (real_const vb_l2hi9) n) vb_l2hi9
                          (qeqT_imp_qeq _ _ (real_const_proj vb_l2hi9 n))
                          (projT1 eps n) (projT1 eps n)
                          (Qeq_refl (projT1 eps n))). }
    assert (Hdlt : Qlt d (projT1 eps n)).
    { pose proof (QltT_to_Qlt d (projT1 eps n - projT1 real_zero n) (HN0 n HnN)) as H0.
      cbn [projT1 real_zero] in H0.
      setoid_replace (projT1 eps n) with (projT1 eps n - 0) by ring.
      exact H0. }
    assert (HX : projT1 (real_plus (real_const vb_l2hi9) eps) n
                 - projT1 c3e_ln2_real n
                 == vb_l2hi9 + projT1 eps n - c3e_l2_sum n).
    { exact (Qminus_comp _ _ Hplus _ _ Hproj). }
    assert (Hcap2 : Qle (c3e_l2_sum n) vb_l2hi9) by exact (QleT'_to_Qle _ _ Hcap).
    assert (Hpos : Qle 0 (vb_l2hi9 - c3e_l2_sum n)).
    { setoid_replace 0 with (vb_l2hi9 + (- vb_l2hi9)) by ring.
      setoid_replace (vb_l2hi9 - c3e_l2_sum n) with (vb_l2hi9 + (- c3e_l2_sum n)) by ring.
      apply (proj2 (Qplus_le_r _ _ _)).
      apply Qopp_le_compat. exact Hcap2. }
    assert (Hstep : Qle (projT1 eps n) (vb_l2hi9 + projT1 eps n - c3e_l2_sum n)).
    { assert (Hid : vb_l2hi9 + projT1 eps n - c3e_l2_sum n
                    == projT1 eps n + (vb_l2hi9 - c3e_l2_sum n)) by ring.
      rewrite Hid.
      pose proof (proj2 (Qplus_le_r 0 (vb_l2hi9 - c3e_l2_sum n) (projT1 eps n)) Hpos)
        as Hst.
      rewrite Qplus_0_r in Hst.
      exact Hst. }
    pose proof (Qlt_le_trans d (projT1 eps n)
                 (vb_l2hi9 + projT1 eps n - c3e_l2_sum n) Hdlt Hstep) as Hmid.
    apply Qlt_to_QltT.
    exact (Qlt_le_trans d (vb_l2hi9 + projT1 eps n - c3e_l2_sum n)
             (projT1 (real_plus (real_const vb_l2hi9) eps) n - projT1 c3e_ln2_real n)
             Hmid (QleT'_to_Qle _ _
                     (qeq_leT' _ _ (qeq_imp_qeqT _ _ (Qeq_sym _ _ HX))))).
Qed.

(* On the saturated side the cap constant 18/25 also dominates the
   Cauchy real of ln 2 (the level-9 envelope [vb_l2sum9_cap] welded
   through the two-sided [vb_ln2_upper_env]). *)
Theorem vb_vajda_sat_log2 : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (H1p : real_lt real_zero (real_plus real_one (real_opp p)))
  (H1q : real_lt real_zero (real_plus real_one (real_opp q)))
  (Hne : Or (real_lt p q) (real_lt q p))
  (Hsat : real_le (real_const (289#400)) (p2_tvsq p q)),
  And (real_le_b (real_const (18#25)) (vb_kl2 p q Hp Hq H1p H1q))
      (real_le_b c3e_ln2_real (real_const (18#25))).
Proof.
  intros p q Hp Hq H1p H1q Hne Hsat. split.
  - exact (vb_vajda_sat p q Hp Hq H1p H1q Hne Hsat).
  - apply (pnt_le_b_trans c3e_ln2_real (real_const vb_l2hi9)
             (real_const (18#25))).
    + exact vb_ln2_upper_env.
    + exact (real_le_to_le_b (real_const vb_l2hi9) (real_const (18#25))
               (vb_const_le vb_l2hi9 (18#25) vb_l2sum9_cap)).
Qed.

(* ============================================================ *)
(* Section 9: extraction probes over the conclusion faces.       *)
(* ============================================================ *)

Extraction "vb_ex_probe.ml" vb_dp_kl_exact vb_kl2_pos.
Extraction "vb_ex_probe2.ml" vb_kl2_complement vb_sharp_endpoint_zero vb_ln_engine.
Extraction "vb_ex_probe3.ml" vb_kl2_lower vb_vajda_lower vb_vajda_sat_log2 vb_ln2_upper_env.

(* ============================================================ *)
(* Section 10: assumption audit (one line per named result).     *)
(* ============================================================ *)

Print Assumptions vb_dp_kl_exact.
Print Assumptions vb_q_half_lt.
Print Assumptions vb_q_half_pos.
Print Assumptions vb_s_props_lo.
Print Assumptions vb_s_props_hi.
Print Assumptions vb_qpow8_id.
Print Assumptions vb_gap_pos.
Print Assumptions vb_opp_zero.
Print Assumptions vb_const_eq.
Print Assumptions vb_const_lt.
Print Assumptions vb_const_le.
Print Assumptions vb_l2sum9_cap.
Print Assumptions vb_l2sum9_le.
Print Assumptions vb_ln_engine.
Print Assumptions vb_kl2_complement.
Print Assumptions vb_sharp_endpoint_zero.
Print Assumptions vb_kl2_pos.
Print Assumptions vb_kl2_lower.
Print Assumptions vb_vajda_sat.
Print Assumptions vb_vajda_lower.
Print Assumptions vb_vajda_sat_log2.
Print Assumptions vb_ln2_upper_env.
