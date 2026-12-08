(* ===================================================================== *)
(* Module      : UpAblMetaEngine_loso                                    *)
(* Mission.    : oracle-based logarithmic selector over the Real layer:  *)
(*               decidable per-station probe premises (loso_sem,         *)
(*               loso_test_oracle, loso_probe), the constant-Q oracle    *)
(*               witness (loso_oracle_const), probe monotonicity,        *)
(*               selection accounts and the log-bounded k-selector       *)
(*               (loso_k_select_log, loso_k_select_log_le).              *)
(* Source      : verbatim copy of ConstructiveWorld_Live/UpAblMetaEngine *)
(*               .v lines 4782-5194 (all fixes included; byte-identical  *)
(*               body; only the file ownership and one sibling Require   *)
(*               were added).                                            *)
(* Dependencies. : S01_BaseRing through S15_TailFEPUp, then UpTVDoeblin, *)
(*               UpReqIterGeomRate, UpReqMixLogB, KLWallClosed,          *)
(*               RateTheoryAblation, UpRealLeB, G07_KLWall, plus the     *)
(*               sibling leaf UpAblMetaEngine_rap (mixb_mono).           *)
(* Constructivity. : axiom-free; all seventeen Print Assumptions faces   *)
(*               print "Closed under the global context".                *)
(* Build.      : rocq c -native-compiler no -Q <Live-tree> "" wrapped in *)
(*               the thermal guard; gate = rc 0 + PA Closed x17 + vo     *)
(*               magic 436f7121 000160bc + extraction probe Obj.magic    *)
(*               0/0.                                                    *)
(* Custodian   : leaf seat UpAblMetaEngine_loso, leafification run 345,  *)
(*               Dec 7 2026.                                             *)
(* ===================================================================== *)
(* ---- oracle Real-layer logarithmic selector: decidable per-station probe premises, monotonicity, accounts and the log-selector ---- *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.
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
Require Import UpReqIterGeomRate.
Require Import UpReqMixLogB.
Require Import KLWallClosed.
Require Import RateTheoryAblation.
Require Import UpRealLeB.
Require Import G07_KLWall.
Require Import UpAblMetaEngine_rap.

Lemma loso_le_b_compat : forall x y x' y' : Real,
  real_eq x x' -> real_eq y y' -> real_le_b x y -> real_le_b x' y'.
Proof.
  intros x y x' y' Hx Hy Hb. unfold real_le_b in *. intros eps Heps.
  apply (RealSetoid.real_lt_compat x x' (real_plus y eps) (real_plus y' eps)).
  - exact Hx.
  - exact (RealSetoid.real_eq_plus_compat y eps y' eps Hy (real_eq_refl eps)).
  - exact (Hb eps Heps).
Qed.

Definition loso_sem (kappa TV0 budget : Real) (b : bool) (k : nat) : Set :=
  And (Id b true -> real_lt (real_mult (tv_rpow kappa k) TV0) budget)
      (Id b false -> real_le budget (real_mult (tv_rpow kappa k) TV0)).

Definition loso_test_oracle (kappa TV0 budget : Real) : Set :=
  forall k : nat, sigT (fun b : bool => loso_sem kappa TV0 budget b k).

Definition loso_probe (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget) : nat -> bool :=
  fun k => projT1 (Htest k).

Lemma loso_oracle_true_lt : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget) (k : nat),
  loso_probe kappa TV0 budget Htest k = true ->
  real_lt (real_mult (tv_rpow kappa k) TV0) budget.
Proof.
  intros kappa TV0 budget Htest k H. unfold loso_probe in H.
  destruct (Htest k) as [b Hcert] eqn:EH.
  cbn [projT1] in H. subst b.
  destruct Hcert as [Hc1 Hc2]. exact (Hc1 (@id_refl bool true)).
Qed.

Lemma loso_oracle_false_le : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget) (k : nat),
  loso_probe kappa TV0 budget Htest k = false ->
  real_le budget (real_mult (tv_rpow kappa k) TV0).
Proof.
  intros kappa TV0 budget Htest k H. unfold loso_probe in H.
  destruct (Htest k) as [b Hcert] eqn:EH.
  cbn [projT1] in H. subst b.
  destruct Hcert as [Hc1 Hc2]. exact (Hc2 (@id_refl bool false)).
Qed.

Lemma loso_oracle_const : forall (a v b0 : Q),
  loso_test_oracle (real_const a) (real_const v) (real_const b0).
Proof.
  intros a v b0 k.
  pose (X := (Qmult (igr_qpow a k) v)%Q).
  assert (Heq : real_eq (real_mult (tv_rpow (real_const a) k) (real_const v))
                  (real_const X)).
  { apply (real_eq_trans
             (real_mult (tv_rpow (real_const a) k) (real_const v))
             (real_mult (real_const (igr_qpow a k)) (real_const v))
             (real_const X)).
    - exact (RealSetoid.real_eq_mult_compat (tv_rpow (real_const a) k)
               (real_const v) (real_const (igr_qpow a k)) (real_const v)
               (mixb_const_rpow_eq a k) (real_eq_refl (real_const v))).
    - exact (real_eq_sym (real_const (Qmult (igr_qpow a k) v))
               (real_mult (real_const (igr_qpow a k)) (real_const v))
               (mixb_const_mult (igr_qpow a k) v)). }
  assert (Heqs : real_eq (real_const X)
                   (real_mult (tv_rpow (real_const a) k) (real_const v))).
  { exact (real_eq_sym (real_mult (tv_rpow (real_const a) k) (real_const v))
             (real_const X) Heq). }
  destruct (Qcompare b0 X) eqn:E.
  - 
    unfold Qcompare in E.
    pose proof (proj1 (Z.compare_eq_iff (Qnum b0 * QDen X)%Z
                         (Qnum X * QDen b0)%Z) E) as Hze.
    exists false. split.
    + intro Hid. inversion Hid.
    + intro Hdead.
      exact (RealSetoid.real_le_compat (real_const b0) (real_const b0)
               (real_const X)
               (real_mult (tv_rpow (real_const a) k) (real_const v))
               (real_eq_refl (real_const b0)) Heqs
               (mixb_qle_const_le b0 X
            (QleT'_to_Qle _ _ (qeq_le b0 X (qeq_imp_qeqT b0 X Hze))))).
  - 
    unfold Qcompare in E.
    pose proof (proj1 (Z.compare_lt_iff (Qnum b0 * QDen X)%Z
                         (Qnum X * QDen b0)%Z) E) as Hzl.
    exists false. split.
    + intro Hid. inversion Hid.
    + intro Hdead.
      exact (RealSetoid.real_le_compat (real_const b0) (real_const b0)
               (real_const X)
               (real_mult (tv_rpow (real_const a) k) (real_const v))
               (real_eq_refl (real_const b0)) Heqs
               (mixb_qle_const_le b0 X (Qlt_le_weak b0 X Hzl))).
  - 
    unfold Qcompare in E.
    pose proof (proj1 (Z.compare_gt_iff (Qnum b0 * QDen X)%Z
                         (Qnum X * QDen b0)%Z) E) as Hzg.
    exists true. split.
    + intro Hdead.
      exact (RealSetoid.real_lt_compat (real_const X)
               (real_mult (tv_rpow (real_const a) k) (real_const v))
               (real_const b0) (real_const b0)
               (real_eq_sym (real_mult (tv_rpow (real_const a) k)
                                 (real_const v)) (real_const X) Heq)
               (real_eq_refl (real_const b0))
               (mixb_Qlt_const_lt X b0 Hzg)).
    + intro Hid. inversion Hid.
Qed.

Lemma loso_le_b_rpow_transport : forall (B : Real) (m n : nat),
  real_le_b (powb_pow B m) (powb_pow B n) ->
  real_le_b (tv_rpow B m) (tv_rpow B n).
Proof.
  intros B m n Hbb.
  apply (loso_le_b_compat (powb_pow B m) (powb_pow B n)).
  - exact (real_eq_sym (tv_rpow B m) (powb_pow B m) (rta_rpow_powb_eq B m)).
  - exact (real_eq_sym (tv_rpow B n) (powb_pow B n) (rta_rpow_powb_eq B n)).
  - exact Hbb.
Qed.

Lemma loso_powb_mono_b : forall (kappa : Real) (j j' : nat),
  real_le real_zero kappa -> real_le kappa real_one -> (j <= j')%nat ->
  real_le_b (tv_rpow (real_plus real_one (real_opp kappa)) j')
            (tv_rpow (real_plus real_one (real_opp kappa)) j).
Proof.
  intros kappa j j' H0 H1 Hjj.
  apply (loso_le_b_rpow_transport (real_plus real_one (real_opp kappa)) j' j).
  exact (klc_closed_powb_mono kappa j j' H0 H1 (NatLe_lift j j' Hjj)).
Qed.

Lemma loso_strict_shrink : forall (kappa : Real) (j j' : nat),
  real_le real_zero kappa -> real_lt kappa real_one -> (j <= j')%nat ->
  prod (real_lt real_zero (real_plus real_one (real_opp kappa)))
       (real_le_b (tv_rpow (real_plus real_one (real_opp kappa)) j')
                  (tv_rpow (real_plus real_one (real_opp kappa)) j)).
Proof.
  intros kappa j j' H0 Hlt Hjj.
  pose proof (rta_strict_branch_real kappa j j' H0 Hlt (NatLe_lift j j' Hjj))
    as [Hpos Hbb].
  split.
  - exact Hpos.
  - apply (loso_le_b_rpow_transport (real_plus real_one (real_opp kappa)) j' j).
    exact Hbb.
Qed.

Lemma loso_rpow_nonneg : forall (kappa : Real) (k : nat),
  real_le real_zero kappa -> real_le real_zero (tv_rpow kappa k).
Proof.
  intros kappa k H0. induction k as [| m IH].
  - exact (inl real_lt_zero_one).
  - cbn [tv_rpow].
    apply (real_le_trans real_zero (real_mult real_zero (tv_rpow kappa m))
             (real_mult kappa (tv_rpow kappa m))).
    + apply (RealSetoid.real_eq_le real_zero
               (real_mult real_zero (tv_rpow kappa m))).
      exact (real_eq_sym (real_mult real_zero (tv_rpow kappa m)) real_zero
               (real_eq_trans (real_mult real_zero (tv_rpow kappa m))
                  (real_mult (tv_rpow kappa m) real_zero) real_zero
                  (real_mult_comm real_zero (tv_rpow kappa m))
                  (real_mult_zero (tv_rpow kappa m)))).
    + exact (real_le_mult_compat_weak real_zero kappa (tv_rpow kappa m) IH H0).
Qed.

Lemma loso_rpow_step_le : forall (kappa : Real) (m : nat),
  real_le real_zero kappa -> real_le kappa real_one ->
  real_le (tv_rpow kappa (Datatypes.S m)) (tv_rpow kappa m).
Proof.
  intros kappa m H0 H1.
  pose proof (loso_rpow_nonneg kappa m H0) as Hnn.
  cbn [tv_rpow].
  apply (real_le_trans (real_mult kappa (tv_rpow kappa m))
           (real_mult real_one (tv_rpow kappa m)) (tv_rpow kappa m)).
  - exact (real_le_mult_compat_weak kappa real_one (tv_rpow kappa m) Hnn H1).
  - exact (RealSetoid.real_eq_le (real_mult real_one (tv_rpow kappa m))
             (tv_rpow kappa m)
             (real_eq_trans (real_mult real_one (tv_rpow kappa m))
                (real_mult (tv_rpow kappa m) real_one) (tv_rpow kappa m)
                (real_mult_comm real_one (tv_rpow kappa m))
                (real_mult_one (tv_rpow kappa m)))).
Qed.

Lemma loso_rpow_dec_le : forall (kappa : Real) (j j' : nat),
  real_le real_zero kappa -> real_le kappa real_one -> NatLe j j' ->
  real_le (tv_rpow kappa j') (tv_rpow kappa j).
Proof.
  intros kappa j j' H0 H1. revert j. induction j' as [| m IH]; intros j Hjj.
  - 
    destruct j as [| n].
    + exact (real_le_refl (tv_rpow kappa 0%nat)).
    + exfalso.
      unfold NatLe in Hjj.
      pose proof (@id_trans bool (Nat.leb (Datatypes.S n) 0%nat) false true
                    (@id_refl bool false) Hjj) as Hbad.
      inversion Hbad.
  - 
    destruct (Nat.leb j m) eqn:E2.
    + apply (real_le_trans (tv_rpow kappa (Datatypes.S m))
               (tv_rpow kappa m) (tv_rpow kappa j)).
      * exact (loso_rpow_step_le kappa m H0 H1).
      * apply IH. apply (NatLe_lift j m).
        exact (proj1 (Nat.leb_le j m) E2).
    + pose proof (proj1 (Nat.leb_gt j m) E2) as Hgt.
      pose proof (NatLe_drop j (Datatypes.S m) Hjj) as Hjle.
      assert (Heq : j = Datatypes.S m) by lia.
      rewrite Heq. exact (real_le_refl (tv_rpow kappa (Datatypes.S m))).
Qed.

Lemma loso_probe_mono : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget),
  real_le real_zero kappa -> real_le kappa real_one ->
  real_le real_zero TV0 ->
  mixb_mono (loso_probe kappa TV0 budget Htest).
Proof.
  intros kappa TV0 budget Htest Hk0 Hk1 Ha j j' Hjj Hj.
  pose proof (loso_rpow_dec_le kappa j j' Hk0 Hk1 (NatLe_lift j j' Hjj))
    as Hdec.
  
  assert (Hltj : real_lt (real_mult (tv_rpow kappa j) TV0) budget).
  { exact (loso_oracle_true_lt kappa TV0 budget Htest j Hj). }
  
  destruct (Htest j') as [b Hcert] eqn:Ej'.
  unfold loso_probe. rewrite Ej'. cbn [projT1].
  destruct b as [].
  - reflexivity.
  - exfalso.
    
    destruct Hcert as [Hc1 Hc2].
    pose proof (Hc2 (@id_refl bool false)) as Hlej'.
    
    assert (Hmul : real_le (real_mult (tv_rpow kappa j') TV0)
                     (real_mult (tv_rpow kappa j) TV0))
      by exact (real_le_mult_compat_weak (tv_rpow kappa j')
                  (tv_rpow kappa j) TV0 Ha Hdec).
    assert (Hbl : real_le budget (real_mult (tv_rpow kappa j) TV0))
      by exact (real_le_trans budget (real_mult (tv_rpow kappa j') TV0)
                  (real_mult (tv_rpow kappa j) TV0) Hlej' Hmul).
    unfold real_le in Hbl. destruct Hbl as [Hltb | Heqb].
    + exact (match (real_lt_irrefl (real_mult (tv_rpow kappa j) TV0)
                     (real_lt_trans (real_mult (tv_rpow kappa j) TV0) budget
                        (real_mult (tv_rpow kappa j) TV0) Hltj Hltb)) with end).
    + exact (match (real_lt_irrefl (real_mult (tv_rpow kappa j) TV0)
                     (RealSetoid.real_lt_compat
                        (real_mult (tv_rpow kappa j) TV0)
                        (real_mult (tv_rpow kappa j) TV0)
                        budget (real_mult (tv_rpow kappa j) TV0)
                        (real_eq_refl (real_mult (tv_rpow kappa j) TV0))
                        Heqb Hltj)) with end).
Qed.

Theorem loso_sel_accounts : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K r c : nat),
  (2 <= K)%nat ->
  loso_probe kappa TV0 budget Htest 0%nat = false ->
  (exists k : nat, (k <= K)%nat /\
                   loso_probe kappa TV0 budget Htest k = true) ->
  mixb_sel (loso_probe kappa TV0 budget Htest)
    (Datatypes.S (Datatypes.S (Nat.log2 K)))
    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  loso_probe kappa TV0 budget Htest r = true /\
  (forall j : nat, (j < r)%nat ->
                   loso_probe kappa TV0 budget Htest j = false) /\
  (c <= 2 * (Nat.log2 K) + 5)%nat.
Proof.
  intros kappa TV0 budget Htest Hk0 Hk1 Ha K r c HK2 Hmiss0 Hhit Hsel.
  pose proof (loso_probe_mono kappa TV0 budget Htest Hk0 Hk1 Ha) as Hmono.
  destruct Hhit as [k0 [Hk0K Hk0pass]].
  destruct (igr_k_enum (loso_probe kappa TV0 budget Htest) K) as [kmin|]
    eqn:Eenum.
  - 
    pose proof (igr_k_enum_sound _ _ _ Eenum) as Hpassmin.
    pose proof (igr_k_enum_min _ _ _ Eenum) as Hminmin.
    pose proof (mixb_enum_le _ _ _ Eenum) as HminK.
    assert (Hkmin1 : (1 <= kmin)%nat).
    { destruct kmin as [| m].
      - rewrite Hmiss0 in Hpassmin. discriminate Hpassmin.
      - exact (le_n_S 0 m (le_0_n m)). }
    destruct (mixb_sel_scale (loso_probe kappa TV0 budget Htest) K kmin r c
                Hmono Hmiss0 Hpassmin Hminmin Hkmin1 HminK HK2 Hsel)
      as [Hr Hc].
    rewrite Hr. split.
    + exact Hpassmin.
    + split.
      * exact Hminmin.
      * exact Hc.
  - 
    exfalso.
    pose proof (igr_k_enum_none (loso_probe kappa TV0 budget Htest) K Eenum
                  k0 Hk0K) as HF.
    rewrite Hk0pass in HF. discriminate HF.
Qed.

Theorem loso_sel_pass : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K r c : nat),
  (2 <= K)%nat ->
  loso_probe kappa TV0 budget Htest 0%nat = false ->
  (exists k : nat, (k <= K)%nat /\
                   loso_probe kappa TV0 budget Htest k = true) ->
  mixb_sel (loso_probe kappa TV0 budget Htest)
    (Datatypes.S (Datatypes.S (Nat.log2 K)))
    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  real_lt (real_mult (tv_rpow kappa r) TV0) budget.
Proof.
  intros kappa TV0 budget Htest Hk0 Hk1 Ha K r c HK2 Hmiss0 Hhit Hsel.
  destruct (loso_sel_accounts kappa TV0 budget Htest Hk0 Hk1 Ha K r c
               HK2 Hmiss0 Hhit Hsel) as [Hpass _].
  exact (loso_oracle_true_lt kappa TV0 budget Htest r Hpass).
Qed.

Theorem loso_sel_below_fail : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K r c : nat),
  (2 <= K)%nat ->
  loso_probe kappa TV0 budget Htest 0%nat = false ->
  (exists k : nat, (k <= K)%nat /\
                   loso_probe kappa TV0 budget Htest k = true) ->
  mixb_sel (loso_probe kappa TV0 budget Htest)
    (Datatypes.S (Datatypes.S (Nat.log2 K)))
    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  forall j : nat, (j < r)%nat ->
    real_le budget (real_mult (tv_rpow kappa j) TV0).
Proof.
  intros kappa TV0 budget Htest Hk0 Hk1 Ha K r c HK2 Hmiss0 Hhit Hsel
    j Hj.
  destruct (loso_sel_accounts kappa TV0 budget Htest Hk0 Hk1 Ha K r c
               HK2 Hmiss0 Hhit Hsel) as [Hpass Hrest].
  destruct Hrest as [Hmin _].
  exact (loso_oracle_false_le kappa TV0 budget Htest j (Hmin j Hj)).
Qed.

Definition loso_k_select_log (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K : nat) (HK2 : (2 <= K)%nat)
  (Hmiss0 : loso_probe kappa TV0 budget Htest 0%nat = false)
  (Hhit : exists k : nat, (k <= K)%nat /\
                          loso_probe kappa TV0 budget Htest k = true)
  : sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  destruct (mixb_sel (loso_probe kappa TV0 budget Htest)
              (Datatypes.S (Datatypes.S (Nat.log2 K)))
              (Datatypes.S (Datatypes.S (Nat.log2 K)))) as [r c] eqn:Hsel.
  exists r.
  exact (loso_sel_pass kappa TV0 budget Htest Hk0 Hk1 Ha K r c
           HK2 Hmiss0 Hhit Hsel).
Defined.

Definition loso_k_select_log_le (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K : nat) (HK2 : (2 <= K)%nat)
  (Hmiss0 : loso_probe kappa TV0 budget Htest 0%nat = false)
  (Hhit : exists k : nat, (k <= K)%nat /\
                          loso_probe kappa TV0 budget Htest k = true)
  : sigT (fun k : nat => real_le (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  destruct (loso_k_select_log kappa TV0 budget Htest Hk0 Hk1 Ha K HK2
              Hmiss0 Hhit) as [k Hk].
  exists k.
  exact (RealSetoid.real_lt_le_iff_req (real_mult (tv_rpow kappa k) TV0)
           budget (inl Hk)).
Defined.

Print Assumptions loso_sem.
Print Assumptions loso_test_oracle.
Print Assumptions loso_probe.
Print Assumptions loso_oracle_true_lt.
Print Assumptions loso_oracle_false_le.
Print Assumptions loso_oracle_const.
Print Assumptions loso_powb_mono_b.
Print Assumptions loso_strict_shrink.
Print Assumptions loso_rpow_nonneg.
Print Assumptions loso_rpow_step_le.
Print Assumptions loso_rpow_dec_le.
Print Assumptions loso_probe_mono.
Print Assumptions loso_sel_accounts.
Print Assumptions loso_sel_pass.
Print Assumptions loso_sel_below_fail.
Print Assumptions loso_k_select_log.
Print Assumptions loso_k_select_log_le.
