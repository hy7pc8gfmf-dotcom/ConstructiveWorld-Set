(* ========================================================================= *)
(* Module      : sb0_ucm_keh                                                *)
(* Mission.    leaf sb0_ucm_keh of the UpAblMetaEngine leafification: the   *)
(*             degenerate branch for the S10 archimedean call sites         *)
(*             (witness N := 0, sb0_arch_geom_degen / zero_merge), the      *)
(*             input Cauchy-modulus dependency module for cauchy_real_sin   *)
(*             and cauchy_real_cos at the zero and constant input faces     *)
(*             (ucm_zero_seq, ucm_input_slot_zero, ucm_input_slot_const,    *)
(*             ucm_sin_zero_cauchy, ucm_cos_zero_cauchy), and the keh       *)
(*             half-quantity eps/2 amortization and list triangle toolkit   *)
(*             (keh_split_reconst, keh_eps_half_amort, keh_half,            *)
(*             keh_half_double, keh_kv_abs_triangle_list_eps).              *)
(* Source.     ConstructiveWorld_Live/UpAblMetaEngine.v lines 1953-2348,    *)
(*             carried verbatim with all fixes; no statement or proof edits.*)
(* Dependencies. modules S01_BaseRing through S15_TailFEPUp of this         *)
(*             development; the Require face is carried verbatim in the     *)
(*             body below.                                                  *)
(* Constructivity. Print Assumptions on the six output faces reads Closed   *)
(*             under the global context.                                    *)
(* Build.      rocq c -native-compiler no -q with the development root      *)
(*             mapped empty, under the thermal-guard wrapper; .vo magic     *)
(*             436f7121 000160bc and extraction probe Obj.magic 0/0.        *)
(* Custodian.  recorded in the dispatch ledger of the decomposition run;    *)
(*             identity is kept out of the source per the comment gate.     *)
(* ========================================================================= *)
(* ---- degenerate branch for the S10 archimedean call sites: witness N := 0 under the doubled-bound nonpositive assumption ---- *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Lia.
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

Check QleT'. Check QleT'_to_Qle. Check Qle_to_QleT'.
Check NatLe. Check NatLe_drop.
Check Qle_of_nat. Check qeq_le. Check Qle_trans.
Check Qle_antisym. Check Qmult_0_r.
Check q_arch_geom.

Lemma sb0_arch_geom_degen : forall B : Q,
  QleT' (Qmult (1 + 1)%Q B) 0 ->
  sigT (fun N : nat => forall t : nat, NatLe N t ->
    QleT' (Qmult (1 + 1)%Q B) (Z.of_nat (t + 1) # 1)).
Proof.
  intros B HB.
  exists 0%nat.
  intros t Ht.
  apply Qle_to_QleT'.
  apply (Qle_trans _ 0).
  - exact (QleT'_to_Qle _ _ HB).
  - apply QleT'_to_Qle. apply (Qle_of_nat 0 (t + 1)). clear Ht. induction t as [| t IHt]. + apply le_S. apply le_n. + apply le_S. exact IHt.
Qed.

Corollary sb0_arch_geom_zero_merge : forall B : Q,
  QleT' 0 B -> QleT' B 0 ->
  sigT (fun N : nat => forall t : nat, NatLe N t ->
    QleT' (Qmult (1 + 1)%Q B) (Z.of_nat (t + 1) # 1)).
Proof.
  intros B HBpos HBneg.
  apply (sb0_arch_geom_degen B).
  apply qeq_le.
  apply qeq_imp_qeqT.
  assert (HBeq : B == 0).
  { apply Qle_antisym.
    - exact (QleT'_to_Qle _ _ HBneg).
    - exact (QleT'_to_Qle _ _ HBpos). }
  apply (Qeq_trans ((1 + 1) * B)%Q ((1 + 1) * 0)%Q 0%Q).
  - apply Qmult_comp.
    + apply Qeq_refl.
    + exact HBeq.
  - exact (Qmult_0_r (1 + 1)%Q).
Qed.

Print Assumptions sb0_arch_geom_degen.
Print Assumptions sb0_arch_geom_zero_merge.

(* ---- input Cauchy-modulus dependency module for cauchy_real_sin/cos at the zero and constant input faces ---- *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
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

Definition ucm_zero_seq : Qseq := fun _ : nat => 0%Q.

Corollary ucm_input_slot_zero : forall (eps C : Q),
  QltT 0 eps -> QltT 0 C ->
  sigT (fun N1 : nat => forall m n : nat, NatLe N1 m -> NatLe N1 n ->
    QltT (Qabs (ucm_zero_seq m - ucm_zero_seq n)) (eps / (2 * C))).
Proof.
  intros eps C Heps HC.
  exists O.
  intros m n Hm Hn.
  unfold ucm_zero_seq.
  simpl.
  apply (qltT_div_pos eps (2 * C)).
  - exact Heps.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat 2 C).
    + unfold Qlt. simpl. lia.
    + apply QltT_to_Qlt. exact HC.
Qed.

Corollary ucm_input_slot_const : forall (c eps C : Q),
  QltT 0 eps -> QltT 0 C ->
  sigT (fun N1 : nat => forall m n : nat, NatLe N1 m -> NatLe N1 n ->
    QltT (Qabs (c - c)) (eps / (2 * C))).
Proof.
  intros c eps C Heps HC.
  exists O.
  intros m n Hm Hn.
  apply (qltT_eq_compat_l 0 (Qabs (c - c))).
  - exact (qeq_imp_qeqT 0 (Qabs (c - c))
             (Qeq_sym (Qabs (c - c)) 0
                (qeqT_imp_qeq (Qabs (c - c)) 0 (q_abs_self_zero c)))).
  - apply (qltT_div_pos eps (2 * C)).
    + exact Heps.
    + apply Qlt_to_QltT.
      apply (Qmult_lt_0_compat 2 C).
      * unfold Qlt. simpl. lia.
      * apply QltT_to_Qlt. exact HC.
Qed.

Corollary ucm_sin_zero_cauchy :
  cauchy (fun n : nat => sin_partial n (projT1 real_zero n)).
Proof.
  intros eps Heps.
  exists O.
  intros m n Hm Hn.
  change (sin_partial m (projT1 real_zero m)) with (sin_partial m 0).
  change (sin_partial n (projT1 real_zero n)) with (sin_partial n 0).
  assert (Hz1 : sin_partial m 0 == 0).
  { apply qeqT_imp_qeq. apply sc_sin_partial_zero. }
  assert (Hz2 : sin_partial n 0 == 0).
  { apply qeqT_imp_qeq. apply sc_sin_partial_zero. }
  assert (H1 : sin_partial m 0 - sin_partial n 0 == 0).
  { rewrite Hz1. rewrite Hz2. ring. }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ 0 _).
  - apply QleT'_to_Qle.
    apply qeq_le.
    apply qeq_imp_qeqT.
    apply (Qabs_wd (sin_partial m 0 - sin_partial n 0) 0).
    exact H1.
  - apply QltT_to_Qlt. exact Heps.
Qed.

Corollary ucm_cos_zero_cauchy :
  cauchy (fun n : nat => cos_partial n (projT1 real_zero n)).
Proof.
  intros eps Heps.
  exists O.
  intros m n Hm Hn.
  change (cos_partial m (projT1 real_zero m)) with (cos_partial m 0).
  change (cos_partial n (projT1 real_zero n)) with (cos_partial n 0).
  assert (Hz1 : cos_partial m 0 == 1).
  { apply qeqT_imp_qeq. apply sc_cos_partial_one. }
  assert (Hz2 : cos_partial n 0 == 1).
  { apply qeqT_imp_qeq. apply sc_cos_partial_one. }
  assert (H1 : cos_partial m 0 - cos_partial n 0 == 0).
  { rewrite Hz1. rewrite Hz2. ring. }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ 0 _).
  - apply QleT'_to_Qle.
    apply qeq_le.
    apply qeq_imp_qeqT.
    apply (Qabs_wd (cos_partial m 0 - cos_partial n 0) 0).
    exact H1.
  - apply QltT_to_Qlt. exact Heps.
Qed.

Print Assumptions ucm_input_slot_zero.
Print Assumptions ucm_input_slot_const.
Print Assumptions ucm_sin_zero_cauchy.
Print Assumptions ucm_cos_zero_cauchy.

(* ---- coefficient-parameterized half-quantity reconstruction identity and the eps/2 forward-backward amortization lemma ---- *)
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

Lemma keh_plus_zero_l : forall a : Real, real_eq (real_plus real_zero a) a.
Proof.
  intro a.
  exact (real_eq_trans (real_plus real_zero a) (real_plus a real_zero) a
           (real_plus_comm real_zero a) (real_plus_zero a)).
Qed.

Lemma keh_one_mult_l : forall a : Real, real_eq (real_mult real_one a) a.
Proof.
  intro a.
  exact (real_eq_trans (real_mult real_one a) (real_mult a real_one) a
           (real_mult_comm real_one a) (real_mult_one a)).
Qed.

Lemma keh_distrib_r : forall a b c0 : Real,
  real_eq (real_mult (real_plus a b) c0)
          (real_plus (real_mult a c0) (real_mult b c0)).
Proof.
  intros a b c0.
  apply (real_eq_trans (real_mult (real_plus a b) c0)
                       (real_mult c0 (real_plus a b)) _).
  - apply real_mult_comm.
  - apply (real_eq_trans (real_mult c0 (real_plus a b))
             (real_plus (real_mult c0 a) (real_mult c0 b)) _).
    + exact (real_distrib c0 a b).
    + apply (RealSetoid.real_eq_plus_compat (real_mult c0 a) (real_mult c0 b)
               (real_mult a c0) (real_mult b c0)
               (real_mult_comm c0 a) (real_mult_comm c0 b)).
Qed.

Lemma keh_two_pos : real_lt real_zero (real_plus real_one real_one).
Proof.
  apply (RealSetoid.real_lt_id_l real_zero
           (real_plus real_zero real_zero)
           (real_plus real_one real_one)).
  - apply real_eq_sym. apply real_plus_zero.
  - apply real_lt_plus_compat; exact real_lt_zero_one.
Qed.

Lemma keh_self_two : forall t : Real,
  real_eq (real_plus t t) (real_mult (real_plus real_one real_one) t).
Proof.
  intro t.
  apply (real_eq_trans
           (real_plus t t)
           (real_plus (real_mult t real_one) (real_mult t real_one))
           (real_mult (real_plus real_one real_one) t)).
  - apply (RealSetoid.real_eq_plus_compat t t (real_mult t real_one)
             (real_mult t real_one)
             (real_eq_sym (real_mult t real_one) t (real_mult_one t))
             (real_eq_sym (real_mult t real_one) t (real_mult_one t))).
  - apply (real_eq_trans
             (real_plus (real_mult t real_one) (real_mult t real_one))
             (real_plus (real_mult real_one t) (real_mult real_one t))
             (real_mult (real_plus real_one real_one) t)).
    + apply (RealSetoid.real_eq_plus_compat (real_mult t real_one)
               (real_mult t real_one) (real_mult real_one t) (real_mult real_one t)
               (real_mult_comm t real_one) (real_mult_comm t real_one)).
    + exact (real_eq_sym _ _ (keh_distrib_r real_one real_one t)).
Qed.

Lemma keh_split_reconst : forall c eps : Real,
  real_eq (real_plus c c) real_one ->
  real_eq (real_plus (real_mult c eps) (real_mult c eps)) eps.
Proof.
  intros c eps Hcc.
  apply (real_eq_trans
           (real_plus (real_mult c eps) (real_mult c eps))
           (real_mult (real_plus c c) eps)
           eps).
  - apply real_eq_sym. apply keh_distrib_r.
  - apply (real_eq_trans
             (real_mult (real_plus c c) eps)
             (real_mult real_one eps)
             eps).
    + apply (RealSetoid.real_eq_mult_compat
               (real_plus c c) eps real_one eps
               Hcc (real_eq_refl eps)).
    + apply keh_one_mult_l.
Qed.

Lemma keh_split_pos : forall c eps : Real,
  real_lt real_zero c ->
  real_lt real_zero eps ->
  real_lt real_zero (real_mult c eps).
Proof.
  intros c eps Hc Heps. exact (real_mult_pos_compat c eps Hc Heps).
Qed.

Lemma keh_eps_half_amort : forall a b B c eps : Real,
  real_lt real_zero eps ->
  real_eq (real_plus c c) real_one ->
  real_lt real_zero c ->
  real_le (real_abs (real_plus a b))
          (real_plus (real_plus (real_abs a) (real_abs b)) (real_mult c eps)) ->
  real_le (real_abs b) (real_plus B (real_mult c eps)) ->
  real_le (real_abs (real_plus a b))
          (real_plus (real_plus (real_abs a) B) eps).
Proof.
  intros a b B c eps Heps Hcc Hc Htri Hib.
  apply (real_le_trans
           (real_abs (real_plus a b))
           (real_plus (real_plus (real_abs a) (real_abs b)) (real_mult c eps))
           (real_plus (real_plus (real_abs a) B) eps)
           Htri).
  apply (real_le_trans
           (real_plus (real_plus (real_abs a) (real_abs b)) (real_mult c eps))
           (real_plus
              (real_plus (real_abs a) (real_plus B (real_mult c eps)))
              (real_mult c eps))
           (real_plus (real_plus (real_abs a) B) eps)).
  - apply real_le_plus_compat.
    + apply real_le_plus_compat.
      * apply real_le_refl.
      * exact Hib.
    + apply real_le_refl.
  - apply (RealSetoid.real_eq_le _ _
             (real_eq_trans
                (real_plus
                   (real_plus (real_abs a) (real_plus B (real_mult c eps)))
                   (real_mult c eps))
                (real_plus
                   (real_plus (real_plus (real_abs a) B) (real_mult c eps))
                   (real_mult c eps))
                (real_plus (real_plus (real_abs a) B) eps)
                (RealSetoid.real_eq_plus_compat
                   (real_plus (real_abs a) (real_plus B (real_mult c eps)))
                   (real_mult c eps)
                   (real_plus (real_plus (real_abs a) B) (real_mult c eps))
                   (real_mult c eps)
                   (real_plus_assoc (real_abs a) B (real_mult c eps))
                   (real_eq_refl (real_mult c eps)))
                (real_eq_trans
                   (real_plus
                      (real_plus (real_plus (real_abs a) B) (real_mult c eps))
                      (real_mult c eps))
                   (real_plus
                      (real_plus (real_abs a) B)
                      (real_plus (real_mult c eps) (real_mult c eps)))
                   (real_plus (real_plus (real_abs a) B) eps)
                   (real_eq_sym _ _
                      (real_plus_assoc (real_plus (real_abs a) B)
                         (real_mult c eps) (real_mult c eps)))
                   (RealSetoid.real_eq_plus_compat
                      (real_plus (real_abs a) B)
                      (real_plus (real_mult c eps) (real_mult c eps))
                      (real_plus (real_abs a) B) eps
                      (real_eq_refl (real_plus (real_abs a) B))
                      (keh_split_reconst c eps Hcc))))).
Qed.

Definition keh_half : Real :=
  real_inv_pos (real_plus real_one real_one) keh_two_pos.

Lemma keh_half_pos : real_lt real_zero keh_half.
Proof.
  exact (real_inv_pos_pos (real_plus real_one real_one) keh_two_pos).
Qed.

Lemma keh_half_double : real_eq (real_plus keh_half keh_half) real_one.
Proof.
  apply (real_eq_trans
           (real_plus keh_half keh_half)
           (real_mult (real_plus real_one real_one) keh_half)
           real_one).
  - exact (keh_self_two keh_half).
  - exact (real_inv_pos_correct (real_plus real_one real_one) keh_two_pos).
Qed.

Lemma keh_half_share_pos : forall eps : Real,
  real_lt real_zero eps -> real_lt real_zero (real_mult keh_half eps).
Proof.
  intros eps Heps. exact (keh_split_pos keh_half eps keh_half_pos Heps).
Qed.

Lemma keh_half_share_reconst : forall eps : Real,
  real_eq (real_plus (real_mult keh_half eps) (real_mult keh_half eps)) eps.
Proof.
  intros eps. exact (keh_split_reconst keh_half eps keh_half_double).
Qed.

Corollary keh_kv_abs_triangle_list_eps : forall (X : Set) (f : X -> Real)
  (l : list X) (eps : Real),
  real_lt real_zero eps ->
  real_le (real_abs (real_list_sum X f l))
          (real_plus (real_list_sum X (fun x : X => real_abs (f x)) l) eps).
Proof.
  intros X f l. induction l as [| w rest IH]; intros eps Heps.
  - apply (real_le_trans
             (real_abs (real_list_sum X f (@nil X))) real_zero
             (real_plus real_zero eps)).
    + apply RealSetoid.real_eq_le. exact real_abs_zero_req.
    + apply real_le_from_lt_aux.
      apply (RealSetoid.real_lt_id_r real_zero eps (real_plus real_zero eps)
               (real_eq_sym _ _ (keh_plus_zero_l eps)) Heps).
  - cbn [real_list_sum].
    apply (keh_eps_half_amort (f w) (real_list_sum X f rest)
             (real_list_sum X (fun x : X => real_abs (f x)) rest)
             keh_half eps Heps keh_half_double keh_half_pos).
    + exact (real_abs_triangle_le_eps (f w) (real_list_sum X f rest)
               (real_mult keh_half eps) (keh_half_share_pos eps Heps)).
    + exact (IH (real_mult keh_half eps) (keh_half_share_pos eps Heps)).
Qed.
