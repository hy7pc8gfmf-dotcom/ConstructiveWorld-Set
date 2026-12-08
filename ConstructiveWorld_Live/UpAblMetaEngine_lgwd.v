(* ===================================================================== *)
(* Module      : UpAblMetaEngine_lgwd                                    *)
(* Mission.    : sign extraction from off-zero certificates, per-station *)
(*               decision under rLPO, and the minimal-selector           *)
(*               inhabiting and equivalence faces (lgwd_* cluster).      *)
(* Source      : verbatim copy of ConstructiveWorld_Live/UpAblMetaEngine *)
(*               .v lines 4436-4780 (all fixes included; no statement    *)
(*               or proof edits; byte-identical body).                   *)
(* Dependencies. : S01_BaseRing through S15_TailFEPUp, then UpTVDoeblin, *)
(*               UpReqLpoEquiv, UpReqMixingTime, UpAblLogWall,           *)
(*               UpAblLogWallEq (world modules).                         *)
(* Constructivity. : axiom-free; all nine Print Assumptions faces print  *)
(*               "Closed under the global context".                      *)
(* Build.      : rocq c -native-compiler no -Q <Live-tree> "" wrapped in *)
(*               the thermal guard; gate = rc 0 + PA Closed x9 + vo      *)
(*               magic 436f7121 000160bc + extraction probe Obj.magic    *)
(*               0/0.                                                    *)
(* Custodian   : leaf seat UpAblMetaEngine_lgwd, leafification run 345, *)
(*               Dec 7 2026.                                             *)
(* ===================================================================== *)

(* ---- sign extraction from off-zero certificates, per-station decision under rLPO, and the minimal-selector inhabiting and equivalence faces ---- *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.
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
Require Import UpTVDoeblin.
Require Import UpReqLpoEquiv.
Require Import UpReqMixingTime.
Require Import UpAblLogWall.
Require Import UpAblLogWallEq.

Local Open Scope Q_scope.

Lemma lgwd_q_half_pos : Qlt 0 (1#2).
Proof.
  exact (proj2 (Qlt_alt 0 (1#2)) (@eq_refl comparison Lt)).
Qed.

Lemma lgwd_sign_of_apart : forall x : Real,
  sigT (fun c : Q =>
    And (QltT 0 c)
        (sigT (fun N : nat => forall n : nat, NatLe N n ->
          QltT c (Qabs (projT1 x n))))) ->
  Or (real_lt real_zero x) (real_lt x real_zero).
Proof.
  intros x Hap.
  destruct Hap as [c [Hc0T [Nc HNc]]].
  assert (Hc0 : Qlt 0 c) by (apply QltT_to_Qlt; exact Hc0T).
  assert (Hc2T : QltT 0 (c * (1#2))).
  { apply Qlt_to_QltT.
    assert (Hm : 0 * (1#2) < c * (1#2))
      by (apply Qmult_lt_compat_r; [exact lgwd_q_half_pos | exact Hc0]).
    rewrite Qmult_0_l in Hm. exact Hm. }
  destruct x as [u Hu].
  destruct (Hu (c * (1#2)) Hc2T) as [M HM].
  assert (HNcP : NatLe Nc (Nat.max Nc M)) by (apply NatLe_lift; lia).
  assert (HMP : NatLe M (Nat.max Nc M)) by (apply NatLe_lift; lia).
  specialize (HNc (Nat.max Nc M) HNcP).
  apply QltT_to_Qlt in HNc.
  
  destruct (Qlt_le_dec 0 (u (Nat.max Nc M))) as [Hp | Hn].
  - 
    apply inl. unfold real_lt. exists (c * (1#2)). split.
    + exact Hc2T.
    + exists (Nat.max Nc M). intros n HnPM.
      assert (HMn : NatLe M n).
      { apply NatLe_lift. apply Nat.le_trans with (Nat.max Nc M).
        - exact (NatLe_drop M (Nat.max Nc M) HMP).
        - exact (NatLe_drop (Nat.max Nc M) n HnPM). }
      specialize (HM n (Nat.max Nc M) HMn HMP).
      apply QltT_to_Qlt in HM.
      assert (HuP : u (Nat.max Nc M) == Qabs (u (Nat.max Nc M))).
      { symmetry. apply Qabs_pos. apply Qlt_le_weak. exact Hp. }
      assert (HcP : c < u (Nat.max Nc M)) by (rewrite HuP; exact HNc).
      apply Qlt_to_QltT.
      assert (Hz0 : projT1 real_zero n == 0) by reflexivity.
      rewrite Hz0.
      assert (Hm1 : u n - 0 == u n) by ring.
      rewrite Hm1.
      
      assert (Hneg1 : u (Nat.max Nc M) - u n == - (u n - u (Nat.max Nc M))) by ring.
      assert (H1 : u (Nat.max Nc M) - u n < c * (1#2)).
      { rewrite Hneg1.
        apply (Qle_lt_trans (- (u n - u (Nat.max Nc M)))
                (Qabs (u n - u (Nat.max Nc M))) (c * (1#2))).
        - rewrite <- (Qabs_opp (u n - u (Nat.max Nc M))).
          apply QleT'_to_Qle. apply lgwe_q_le_abs.
        - exact HM. }
      
      assert (H2 : c * (1#2) + (u (Nat.max Nc M) - u n) < c).
      { assert (Ht : c * (1#2) + (u (Nat.max Nc M) - u n)
                     < c * (1#2) + c * (1#2))
          by (apply (proj2 (Qplus_lt_r (u (Nat.max Nc M) - u n)
                              (c * (1#2)) (c * (1#2)))); exact H1).
        assert (Hr : c * (1#2) + c * (1#2) == c) by ring.
        rewrite Hr in Ht. exact Ht. }
      assert (H4 : c * (1#2) + (u (Nat.max Nc M) - u n) < u (Nat.max Nc M)).
      { apply (Qlt_trans _ c _ H2 HcP). }
      apply (proj1 (Qplus_lt_r (c * (1#2)) (u n) (u (Nat.max Nc M) - u n))).
      assert (H5 : (u (Nat.max Nc M) - u n) + u n == u (Nat.max Nc M)) by ring.
      rewrite H5.
      assert (H6 : (u (Nat.max Nc M) - u n) + c * (1#2)
                   == c * (1#2) + (u (Nat.max Nc M) - u n)) by ring.
      rewrite H6. exact H4.
  - 
    apply inr. unfold real_lt. exists (c * (1#2)). split.
    + exact Hc2T.
    + exists (Nat.max Nc M). intros n HnPM.
      assert (HMn : NatLe M n).
      { apply NatLe_lift. apply Nat.le_trans with (Nat.max Nc M).
        - exact (NatLe_drop M (Nat.max Nc M) HMP).
        - exact (NatLe_drop (Nat.max Nc M) n HnPM). }
      specialize (HM n (Nat.max Nc M) HMn HMP).
      apply QltT_to_Qlt in HM.
      apply Qlt_to_QltT.
      assert (HabsP : Qabs (u (Nat.max Nc M)) == - u (Nat.max Nc M))
        by (apply qeqT_imp_qeq; apply q_abs_neg_eq; exact Hn).
      rewrite HabsP in HNc.
      
      assert (HuPn : u (Nat.max Nc M) < - c).
      { apply (proj1 (Qplus_lt_r (u (Nat.max Nc M)) (- c) c)).
        assert (Hr1 : c + - c == 0) by ring.
        rewrite Hr1.
        assert (Ht : u (Nat.max Nc M) + c < u (Nat.max Nc M) + - u (Nat.max Nc M))
          by (apply (proj2 (Qplus_lt_r c (- u (Nat.max Nc M))
                              (u (Nat.max Nc M)))); exact HNc).
        assert (Hr2 : u (Nat.max Nc M) + - u (Nat.max Nc M) == 0) by ring.
        rewrite Hr2 in Ht.
        assert (Hr3 : c + u (Nat.max Nc M) == u (Nat.max Nc M) + c) by ring.
        rewrite Hr3. exact Ht. }
      
      assert (H1 : u n - u (Nat.max Nc M) < c * (1#2)).
      { apply (Qle_lt_trans (u n - u (Nat.max Nc M))
                (Qabs (u n - u (Nat.max Nc M))) (c * (1#2))).
        - apply QleT'_to_Qle. apply lgwe_q_le_abs.
        - exact HM. }
      assert (H3 : u n < u (Nat.max Nc M) + c * (1#2)).
      { assert (Ht : u (Nat.max Nc M) + (u n - u (Nat.max Nc M))
                     < u (Nat.max Nc M) + c * (1#2))
          by (apply (proj2 (Qplus_lt_r (u n - u (Nat.max Nc M))
                              (c * (1#2)) (u (Nat.max Nc M)))); exact H1).
        assert (Hr : u (Nat.max Nc M) + (u n - u (Nat.max Nc M)) == u n) by ring.
        rewrite <- Hr. exact Ht. }
      assert (H4 : u (Nat.max Nc M) + c * (1#2) < - c * (1#2)).
      { assert (Ht : c * (1#2) + u (Nat.max Nc M) < c * (1#2) + - c)
          by (apply (proj2 (Qplus_lt_r (u (Nat.max Nc M)) (- c)
                              (c * (1#2)))); exact HuPn).
        assert (Hr1 : c * (1#2) + u (Nat.max Nc M)
                      == u (Nat.max Nc M) + c * (1#2)) by ring.
        rewrite Hr1 in Ht.
        assert (Hr2 : c * (1#2) + - c == - c * (1#2)) by ring.
        rewrite Hr2 in Ht. exact Ht. }
      assert (H5 : u n < - c * (1#2)) by (exact (Qlt_trans _ _ _ H3 H4)).
      
      assert (Hz0 : projT1 real_zero n == 0) by reflexivity.
      rewrite Hz0.
      assert (H6 : c * (1#2) + u n < 0).
      { assert (Ht : c * (1#2) + u n < c * (1#2) + - c * (1#2))
          by (apply (proj2 (Qplus_lt_r (u n) (- c * (1#2)) (c * (1#2)))); exact H5).
        assert (Hr : c * (1#2) + - c * (1#2) == 0) by ring.
        rewrite Hr in Ht. exact Ht. }
      apply (proj1 (Qplus_lt_r (c * (1#2)) (0 - u n) (u n))).
      assert (Hr2 : u n + (0 - u n) == 0) by ring.
      rewrite Hr2.
      assert (Hr3 : u n + c * (1#2) == c * (1#2) + u n) by ring.
      rewrite Hr3. exact H6.
Qed.

Lemma lgwd_test_refute_of_neg :
  forall (kappa TV0 budget : Real) (j : nat),
  real_lt (lgwe_diff kappa TV0 budget j) real_zero ->
  lgw_test kappa TV0 budget j -> Empty_set.
Proof.
  intros kappa TV0 budget j Hneg Htk.
  unfold lgw_test in Htk. unfold real_lt in Htk, Hneg.
  destruct Htk as [eps0 [Heps0 [N0 HN0]]].
  destruct Hneg as [eps [Heps [N HN]]].
  assert (Hm0 : NatLe N0 (Nat.max N0 N)) by (apply NatLe_lift; lia).
  assert (Hm1 : NatLe N (Nat.max N0 N)) by (apply NatLe_lift; lia).
  specialize (HN0 _ Hm0). specialize (HN _ Hm1).
  apply QltT_to_Qlt in HN0. apply QltT_to_Qlt in HN.
  apply QltT_to_Qlt in Heps0. apply QltT_to_Qlt in Heps.
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (lgw_rpow kappa j) TV0 (Nat.max N0 N))) in HN0.
  rewrite (qeqT_imp_qeq _ _
             (lgwe_diff_proj kappa TV0 budget j (Nat.max N0 N))) in HN.
  assert (Hz0 : projT1 real_zero (Nat.max N0 N) == 0) by reflexivity.
  rewrite Hz0 in HN.
  set (X := projT1 budget (Nat.max N0 N)
            - projT1 (lgw_rpow kappa j) (Nat.max N0 N) * projT1 TV0 (Nat.max N0 N)) in *.
  
  assert (HX : X < - eps).
  { apply (proj1 (Qplus_lt_r X (- eps) eps)).
    assert (Hr1 : eps + - eps == 0) by ring.
    rewrite Hr1.
    assert (Ht : X + eps < X + (0 - X))
      by (apply (proj2 (Qplus_lt_r eps (0 - X) X)); exact HN).
    assert (Hr2 : X + (0 - X) == 0) by ring.
    rewrite Hr2 in Ht.
    assert (Hr3 : eps + X == X + eps) by ring.
    rewrite Hr3. exact Ht. }
  assert (Hcol : eps0 < - eps) by (exact (Qlt_trans _ _ _ HN0 HX)).
  assert (Hsum : eps0 + eps < 0).
  { assert (Ht : eps + eps0 < 0).
    { assert (Ht2 : eps + eps0 < eps + - eps)
        by (apply (proj2 (Qplus_lt_r eps0 (- eps) eps)); exact Hcol).
      assert (Hr1 : eps + - eps == 0) by ring.
      rewrite Hr1 in Ht2. exact Ht2. }
    assert (Hr2 : eps + eps0 == eps0 + eps) by ring.
    rewrite Hr2 in Ht. exact Ht. }
  assert (Hpos : 0 < eps0 + eps).
  { assert (Ht : 0 + 0 < eps0 + eps) by (apply Qplus_lt_compat; assumption).
    assert (Hr : 0 + 0 == 0) by ring.
    rewrite Hr in Ht. exact Ht. }
  destruct (Qlt_irrefl (eps0 + eps)
             (Qlt_trans (eps0 + eps) 0 (eps0 + eps) Hsum Hpos)).
Qed.

Theorem lgwd_station_decide :
  forall (kappa TV0 budget : Real) (j : nat),
  rLPO -> lgwe_station_dec kappa TV0 budget j.
Proof.
  intros kappa TV0 budget j Hrlpo.
  destruct (Hrlpo (lgwe_diff kappa TV0 budget j)) as [Hap | Hzero].
  - destruct (lgwd_sign_of_apart _ Hap) as [Hpos | Hneg].
    + apply inl. exact (lgwe_test_of_diff kappa TV0 budget j Hpos).
    + apply inr. exact (lgwd_test_refute_of_neg kappa TV0 budget j Hneg).
  - apply inr. exact (lgwe_test_refute_of_zero kappa TV0 budget j Hzero).
Qed.

Definition lgwd_MinSelD : Set :=
  forall kappa TV0 budget : Real,
    real_lt real_zero kappa -> real_lt kappa real_one ->
    real_lt real_zero TV0 -> real_lt real_zero budget ->
    sigT (fun k : nat => lgw_min_sel_spec kappa TV0 budget k).

Theorem lgwd_inhabited : rLPO -> lgwd_MinSelD.
Proof.
  intros Hrlpo kappa TV0 budget Hk1 Hk2 Ha Hb.
  
  assert (Hale : real_le real_zero TV0).
  { apply (RealSetoid.real_lt_le_iff_req real_zero TV0). left. exact Ha. }
  destruct (mix_k_select kappa TV0 budget Hk1 Hk2 Hale Hb) as [kp Hmix].
  
  assert (Hpass : lgw_test kappa TV0 budget kp).
  { unfold lgw_test.
    apply (real_eq_lt_lt (real_mult (lgw_rpow kappa kp) TV0)
                         (real_mult (tv_rpow kappa kp) TV0) budget).
    - apply (RealSetoid.real_eq_mult_compat (lgw_rpow kappa kp) TV0
                (tv_rpow kappa kp) TV0).
      + exact (lgwe_rpow_eq_tv kappa kp).
      + apply real_eq_refl.
    - exact Hmix. }
  
  assert (Hdec : forall j : nat, lgwe_station_dec kappa TV0 budget j).
  { intros j. exact (lgwd_station_decide kappa TV0 budget j Hrlpo). }
  
  destruct (lgwe_scan kappa TV0 budget Hdec kp) as [[k [Hk Hspec]] | Hall].
  - exists k. exact Hspec.
  - assert (Hkk : NatLe kp kp) by (apply NatLe_lift; lia).
    destruct (Hall kp Hkk Hpass).
Qed.

Lemma lgwd_half_pos : real_lt real_zero lgw_half.
Proof.
  unfold real_lt. exists (1#4). split.
  - apply Qlt_to_QltT. exact (proj2 (Qlt_alt 0 (1#4)) (@eq_refl comparison Lt)).
  - exists 0%nat. intros n Hn.
    apply Qlt_to_QltT.
    exact (proj2 (Qlt_alt (1#4) (projT1 lgw_half n - projT1 real_zero n))
             (@eq_refl comparison Lt)).
Qed.

Lemma lgwd_half_lt_one : real_lt lgw_half real_one.
Proof.
  unfold real_lt. exists (1#4). split.
  - apply Qlt_to_QltT. exact (proj2 (Qlt_alt 0 (1#4)) (@eq_refl comparison Lt)).
  - exists 0%nat. intros n Hn.
    apply Qlt_to_QltT.
    exact (proj2 (Qlt_alt (1#4) (projT1 real_one n - projT1 lgw_half n))
             (@eq_refl comparison Lt)).
Qed.

Theorem lgwd_decision : lgwd_MinSelD ->
  forall x : Real, real_lt real_zero x -> real_le x real_one ->
    Or (real_lt x real_one) (real_eq x real_one).
Proof.
  intros HselD x Hx0 Hx1.
  destruct (HselD lgw_half x lgw_half
              lgwd_half_pos lgwd_half_lt_one Hx0 lgwd_half_pos) as [k Hacc].
  destruct Hacc as [Htk Hbel].
  destruct k as [| [| m]].
  - apply inl. exact (lgw_test0_lt_one x Htk).
  - apply inl. exact (lgw_test1_lt_one x Htk).
  - assert (Href1 : lgw_test lgw_half x lgw_half 1%nat -> Empty_set).
    { intros Ht1. apply (Hbel 1%nat).
      - apply NatLe_lift. lia.
      - exact Ht1. }
    destruct Hx1 as [Hlt1 | Heq1].
    + destruct (Href1 (lgw_test1_of_lt_one x Hlt1)).
    + apply inr. exact Heq1.
Qed.

Definition lgwd_station_decD (x : Real) : Set :=
  Or (real_lt x real_one) (real_lt x real_one -> Empty_set).

Theorem lgwd_decision_dec : lgwd_MinSelD ->
  forall x : Real, real_lt real_zero x -> lgwd_station_decD x.
Proof.
  intros HselD x Hx0.
  destruct (HselD lgw_half x lgw_half
              lgwd_half_pos lgwd_half_lt_one Hx0 lgwd_half_pos) as [k Hacc].
  destruct Hacc as [Htk Hbel].
  destruct k as [| [| m]].
  - apply inl. exact (lgw_test0_lt_one x Htk).
  - apply inl. exact (lgw_test1_lt_one x Htk).
  - assert (Href1 : lgw_test lgw_half x lgw_half 1%nat -> Empty_set).
    { intros Ht1. apply (Hbel 1%nat).
      - apply NatLe_lift. lia.
      - exact Ht1. }
    apply inr. intros Hlt1.
    destruct (Href1 (lgw_test1_of_lt_one x Hlt1)).
Qed.

Definition lgwd_lpo_family : Set :=
  forall x : Real, real_lt real_zero x -> real_le x real_one ->
    Or (real_lt x real_one) (real_eq x real_one).

Theorem lgwd_equivalence : forall kappa TV0 budget : Real,
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_lt real_zero TV0 -> real_lt real_zero budget ->
  And (lgwd_MinSelD -> lgwd_lpo_family)
      (rLPO -> sigT (fun k : nat => lgw_min_sel_spec kappa TV0 budget k)).
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hb. split.
  - intros HselD x Hx0 Hx1. exact (lgwd_decision HselD x Hx0 Hx1).
  - intros Hrlpo. exact (lgwd_inhabited Hrlpo kappa TV0 budget Hk1 Hk2 Ha Hb).
Qed.

Theorem lgwd_contrast_refutable : lgw_MinSel -> Empty_set.
Proof. exact lgwe_minsel_refutable. Qed.

Print Assumptions lgwd_MinSelD.
Print Assumptions lgwd_station_decide.
Print Assumptions lgwd_inhabited.
Print Assumptions lgwd_decision.
Print Assumptions lgwd_decision_dec.
Print Assumptions lgwd_equivalence.
Print Assumptions lgwd_contrast_refutable.
Print Assumptions lgwd_sign_of_apart.
Print Assumptions lgwd_test_refute_of_neg.
