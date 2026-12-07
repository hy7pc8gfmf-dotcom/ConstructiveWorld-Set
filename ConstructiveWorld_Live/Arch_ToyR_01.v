(* ========================================================================= *)
(* Mission. Statement-family collection recast on Set-carried faces: the unsat pair *)
(*   fa52_EDP_E_B_pos_unsat / fa52_EntropyDiffReal_premises_unsat (Empty_set conclusions), the *)
(*   DPO witness family fa52_dpo_* (loss inside the ln 2 envelope at the optimal policy, reward *)
(*   recovery identity), the abs identity family ali_*, the LoHi squeeze family uahlc_* at *)
(*   temperature/spread one, the Boltzmann positivity family zsf_* over the setoid interface, and *)
(*   the rational power family p12_* with the general-k parametric identity. *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp, S07_RealSetoidExpLog, *)
(*   S08_RealMainlineDPO, fa53_compat_abs, P7BoundedSoftmaxDeep, UpAblP7_LoHiSqueeze; then *)
(*   UpReqSumD, UpSigMigrate2, UpReqAttnIter, UpReqAttnGibbs, UpReqBranchPos, G12_ZPosFam; *)
(*   Stdlib QArith_base and Qring. *)
(* References. S02 (QltT/QeqT order, real_eq/real_lt/real_le Set faces, qeq bridges), S07 *)
(*   (RealSetoid compat chain, abs faces), S08 (real_pi_star/real_dpo_loss_pair/real_two_pos), *)
(*   fa53 (abs discharge), UpAblP7_LoHiSqueeze (lhs_/uahl_ supply), G12 (zpi2 positivity), *)
(*   UpReqBranchPos (branch sums). *)
(* Constructivity. Every face Set-carried: Empty_set conclusions, Set-face order premises *)
(*   (real_lt/real_eq), rational nonzero premises as Id (Qeq_bool _ 0) false, sigT-over-QeqT *)
(*   witness faces, sigT/prod/InT branch witnesses over the Set-sorted Or split. Zero axioms, *)
(*   zero admits; every proof closes Defined; vm_compute confined to the pin p12_coef_fingerprint_one. *)
(* Build. rocq c -native-compiler no -q -Q ConstructiveWorld_Live "" Arch_ToyR_01.v (Rocq 9.3); the tail block audits every theorem face. *)
(* ========================================================================= *)
From Stdlib Require Import QArith_base Qring.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import fa53_compat_abs.
Require Import P7BoundedSoftmaxDeep.
Require Import UpAblP7_LoHiSqueeze.

(* ================= section 1: the fa52 unsat pair ================= *)

Theorem fa52_EDP_E_B_pos_unsat :
  forall E_total : Real,
    (forall E : Real, real_lt real_zero E ->
       real_lt real_zero (real_plus E_total (real_opp E))) -> Empty_set.
Proof.
  intros E_total eB.
  pose proof (eB real_one real_lt_zero_one) as H1.
  assert (Hstep : real_lt (real_plus real_zero real_one)
                          (real_plus (real_plus E_total (real_opp real_one)) real_one)).
  { exact (real_lt_plus_compat_lt_le real_zero
             (real_plus E_total (real_opp real_one)) real_one real_one H1
             (real_le_refl real_one)). }
  assert (HL : real_eq (real_plus real_zero real_one) real_one).
  { apply (real_eq_trans _ (real_plus real_one real_zero)).
    - apply (real_plus_comm real_zero real_one).
    - apply (real_plus_zero real_one). }
  assert (HR : real_eq (real_plus (real_plus E_total (real_opp real_one)) real_one)
                       E_total).
  { apply (real_eq_trans _ (real_plus E_total (real_plus (real_opp real_one) real_one))).
    - apply real_eq_sym.
      apply (real_plus_assoc E_total (real_opp real_one) real_one).
    - apply (real_eq_trans _ (real_plus E_total real_zero)).
      + apply (RealSetoid.real_eq_plus_compat E_total
                 (real_plus (real_opp real_one) real_one) E_total real_zero).
        * apply (real_eq_refl E_total).
        * apply (real_eq_trans _ (real_plus real_one (real_opp real_one))).
          -- apply (real_plus_comm (real_opp real_one) real_one).
          -- apply (real_plus_opp real_one).
      + apply (real_plus_zero E_total). }
  assert (H1ET : real_lt real_one E_total).
  { exact (real_eq_lt_lt _ _ _ (real_eq_sym _ _ HL) (real_lt_eq_lt _ _ _ Hstep HR)). }
  assert (H2 : real_lt real_zero E_total).
  { exact (real_lt_le_trans real_zero real_one E_total real_lt_zero_one (inl H1ET)). }
  pose proof (real_lt_eq_lt real_zero (real_plus E_total (real_opp E_total)) real_zero
                (eB E_total H2) (real_plus_opp E_total)) as Hcon.
  exact (real_lt_irrefl real_zero Hcon).
Defined.

(* Wrapping face: the full ten-slot entropy-difference premise set is    *)
(* unsatisfiable; all slots beyond the E_B one are carried unused.       *)
Theorem fa52_EntropyDiffReal_premises_unsat :
  forall (Omega_A : forall E_A : Real, real_lt real_zero E_A -> Real)
         (Omega_B : forall E_B : Real, real_lt real_zero E_B -> Real)
         (dA : RealDifferentiable Omega_A)
         (dB : RealDifferentiable Omega_B)
         (pA : forall (E_A : Real) (H : real_lt real_zero E_A),
                real_lt real_zero (Omega_A E_A H))
         (pB : forall (E_B : Real) (H : real_lt real_zero E_B),
                real_lt real_zero (Omega_B E_B H))
         (wdB : forall (a b : Real) (Ha : real_lt real_zero a) (Hb : real_lt real_zero b),
                real_eq a b -> real_eq (Omega_B a Ha) (Omega_B b Hb))
         (E_total k_B : Real)
         (eB : forall (E_A : Real) (H : real_lt real_zero E_A),
                real_lt real_zero (real_plus E_total (real_opp E_A))),
    Empty_set.
Proof.
  intros Omega_A Omega_B dA dB pA pB wdB E_total k_B eB.
  exact (fa52_EDP_E_B_pos_unsat E_total eB).
Defined.

(* ================= section 2: the fa52_dpo_* witness family ================= *)

Definition fa52_dpo_S : Type := bool.
Definition fa52_dpo_reward : bool -> Real :=
  fun s : bool => if s then real_plus real_one real_one else real_one.
Definition fa52_dpo_pi_ref : bool -> Real := fun _ : bool => real_one.
Definition fa52_dpo_pi_ref_pos : forall s : bool, real_lt real_zero (fa52_dpo_pi_ref s) :=
  fun _ : bool => real_lt_zero_one.

Lemma fa52_one_two_lt : real_lt real_one (real_plus real_one real_one).
Proof.
  assert (HL : real_eq (real_plus real_zero real_one) real_one).
  { apply (real_eq_trans _ (real_plus real_one real_zero)).
    - apply (real_plus_comm real_zero real_one).
    - apply (real_plus_zero real_one). }
  assert (Hstep : real_lt (real_plus real_zero real_one)
                          (real_plus real_one real_one)).
  { exact (real_lt_plus_compat_lt_le real_zero real_one real_one real_one
             real_lt_zero_one (real_le_refl real_one)). }
  exact (real_eq_lt_lt _ _ _ (real_eq_sym _ _ HL) Hstep).
Defined.

Lemma fa52_dpo_reward_spread :
  real_lt (fa52_dpo_reward false) (fa52_dpo_reward true).
Proof.
  unfold fa52_dpo_reward.
  simpl.
  exact fa52_one_two_lt.
Defined.

Theorem fa52_dpo_bounded_both_concrete :
  S01_BaseRing.And
    (real_lt real_zero
       (real_dpo_loss_pair bool real_one fa52_dpo_pi_ref fa52_dpo_pi_ref_pos
          (real_pi_star bool fa52_dpo_reward real_one real_lt_zero_one
             fa52_dpo_pi_ref real_one real_lt_zero_one)
          (real_pi_star_pos bool fa52_dpo_reward real_one real_lt_zero_one
             fa52_dpo_pi_ref fa52_dpo_pi_ref_pos real_one real_lt_zero_one)
          true false))
    (real_lt
       (real_dpo_loss_pair bool real_one fa52_dpo_pi_ref fa52_dpo_pi_ref_pos
          (real_pi_star bool fa52_dpo_reward real_one real_lt_zero_one
             fa52_dpo_pi_ref real_one real_lt_zero_one)
          (real_pi_star_pos bool fa52_dpo_reward real_one real_lt_zero_one
             fa52_dpo_pi_ref fa52_dpo_pi_ref_pos real_one real_lt_zero_one)
          true false)
       (real_log (real_plus real_one real_one) real_two_pos)).
Proof.
  exact (real_dpo_loss_pi_star_bounded_both bool fa52_dpo_reward real_one
           real_lt_zero_one fa52_dpo_pi_ref fa52_dpo_pi_ref_pos
           real_one real_lt_zero_one true false fa52_dpo_reward_spread).
Defined.

Theorem fa52_dpo_reward_recovery_concrete : forall s : bool,
  real_eq
    (real_dpo_reward_explicit bool real_one fa52_dpo_pi_ref fa52_dpo_pi_ref_pos
       (real_pi_star bool fa52_dpo_reward real_one real_lt_zero_one
          fa52_dpo_pi_ref real_one real_lt_zero_one)
       (real_pi_star_pos bool fa52_dpo_reward real_one real_lt_zero_one
          fa52_dpo_pi_ref fa52_dpo_pi_ref_pos real_one real_lt_zero_one)
       s)
    (real_plus (fa52_dpo_reward s)
                (real_opp (real_mult real_one
                            (real_log real_one real_lt_zero_one)))).
Proof.
  intro s.
  exact (real_dpo_reward_recovers_up_to_baseline bool fa52_dpo_reward real_one
           real_lt_zero_one fa52_dpo_pi_ref fa52_dpo_pi_ref_pos
           real_one real_lt_zero_one s).
Defined.

(* ================= section 3: the ali_* abs identity family ================= *)
(* The slot statements mirror the fa53 discharge shapes over the abstract  *)
(* interface; the second layer instantiates them on the Cauchy Real layer. *)

Section AbsLeIdAbstract.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

Theorem ali_abs_ge_zero_id : forall a : R, le zero a -> Id (abs a) a.
Proof.
  intros a Ha.
  exact (@fa53_abs_ge_zero_id_dec RI DO a Ha).
Defined.

Theorem ali_abs_ge_zero_id_sym : forall a : R, le zero a -> Id a (abs a).
Proof.
  intros a Ha.
  exact (id_sym (ali_abs_ge_zero_id a Ha)).
Defined.

Theorem ali_abs_id_mult_l : forall a b : R, le zero a -> Id (mult (abs a) b) (mult a b).
Proof.
  intros a b Ha.
  exact (id_cong (fun w => mult w b) (ali_abs_ge_zero_id a Ha)).
Defined.

Theorem ali_abs_id_mult_r : forall a b : R, le zero b -> Id (mult a (abs b)) (mult a b).
Proof.
  intros a b Hb.
  exact (id_cong (fun w => mult a w) (ali_abs_ge_zero_id b Hb)).
Defined.

End AbsLeIdAbstract.

Theorem ali_real_abs_ge_zero_id :
  forall a : Real, real_le real_zero a -> real_eq (real_abs a) a.
Proof.
  intros a H.
  unfold real_le in H.
  destruct H as [Hlt | Heq].
  - exact (real_abs_pos_req a Hlt).
  - apply (real_eq_trans _ (real_abs real_zero)).
    + apply (RealSetoid.real_eq_abs_compat a real_zero).
      apply real_eq_sym.
      exact Heq.
    + apply (real_eq_trans _ real_zero).
      * exact real_abs_zero_req.
      * exact Heq.
Defined.

(* ================= section 4: the uahlc_* squeeze family ================= *)
(* Section arguments join the two source-module bundles with temperature    *)
(* one and spread one; the exponential family stays abstract.               *)

Section UahlCross.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

Variable expf : R -> R.
Variable expf_pos : forall x : R, lt zero (expf x).
Variable expf_zero : Id (expf zero) one.
Variable expf_mono_lt : forall a b : R, lt a b -> lt (expf a) (expf b).

Let invT := inv_pos one one_pos.
Let lo := expf (mult invT (opp one)).
Let hi := expf (mult invT one).

Theorem uahlc_lo_lt_one_hi_one : And (lt lo one) (lt one hi).
Proof.
  exact (@lhs_lo_lt_one_hi RI one one_pos one one_pos
             expf expf_pos expf_zero expf_mono_lt).
Defined.

Theorem uahlc_omd_bounded_one :
  And (lt zero (minus one (mult lo lo)))
      (lt (minus one (mult lo lo)) one).
Proof.
  exact (@lhs_omd_bounded RI DO one one_pos one one_pos
             expf expf_pos expf_zero expf_mono_lt).
Defined.

Theorem uahlc_lo_one_hi_full :
  And (lt lo one) (And (lt one hi) (lt lo hi)).
Proof.
  split.
  - exact (fst uahlc_lo_lt_one_hi_one).
  - split.
    + exact (p7d_hi_gt_one one one_pos one one_pos expf expf_pos
               expf_zero expf_mono_lt).
    + exact (@uahl_lo_lt_hi_one RI expf expf_pos expf_zero expf_mono_lt).
Defined.

End UahlCross.

(* From here the setoid-interface modules are loaded; their carrier        *)
(* abbreviation makes R name the Cauchy Real in the zsf statements.        *)
Require Import UpReqSumD.
Require Import UpSigMigrate2.
Require Import UpReqAttnIter.
Require Import UpReqAttnGibbs.
Require Import UpReqBranchPos.
Require Import G12_ZPosFam.

(* ================= section 5: the zsf_* Boltzmann positivity family ================= *)

Theorem zsf_sigmig2_Z_align_a_pos :
  forall (S : Set) (enum : list S)
         (reward : S -> R) (beta : R) (beta_pos : real_lt real_zero beta)
         (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt real_zero (pi_ref s))
         (Hne : Not (enum = nil)),
    real_lt real_zero (@UpSigMigrate2.Z_align_a_sum S (@sumd_sumf S enum)
               reward beta beta_pos pi_ref).
Proof.
  exact zpi2_sigmig2_Z_align_a_pos.
Defined.

Theorem zsf_iter_Z_thermo_i_pos :
  forall (S : Set) (enum : list S)
         (D : R) (D_pos : real_lt real_zero D) (energy : S -> R)
         (Hne : Not (enum = nil)),
    real_lt real_zero (@UpReqAttnIter.Z_thermo_i S (@sumd_sumf S enum)
               D D_pos energy).
Proof.
  exact zpi2_iter_Z_thermo_i_pos.
Defined.

Theorem zsf_gibbs_Z_thermo_r_pos :
  forall (S : Set) (enum : list S)
         (D : R) (D_pos : real_lt real_zero D) (energy : S -> R)
         (Hne : Not (enum = nil)),
    real_lt real_zero (@UpReqAttnGibbs.Z_thermo_r S (@sumd_sumf S enum)
               D D_pos energy).
Proof.
  exact zpi2_gibbs_Z_thermo_r_pos.
Defined.

(* Branch-slot face: the conclusion carrier is brp_evicted_partition_r,   *)
(* the enumerated branch sum at the concrete sumd operator.               *)
Theorem zsf_gibbs_evicted_partition_r_pos :
  forall (S : Set) (enum : list S)
         (D : R) (D_pos : real_lt real_zero D) (energy : S -> R)
         (keep : S -> Set) (keep_dec : forall s : S, Or (keep s) (Not (keep s)))
         (Hw : sigT (fun s : S => prod (InT s enum)
                (match keep_dec s with
                 | inl _ => unit
                 | inr _ => Empty_set
                 end))),
    real_lt real_zero (@UpReqBranchPos.brp_evicted_partition_r
               S enum D D_pos energy keep keep_dec).
Proof.
  intros S enum D D_pos energy keep keep_dec Hw.
  destruct Hw as [s [Hin Hk]].
  destruct (keep_dec s) as [Hks | Hkn].
  - exact (@brp_b3_evicted_partition_r_pos S enum D D_pos energy keep keep_dec
             (existT (fun s0 : S => prod (InT s0 enum) (keep s0)) s (Hin, Hks))).
  - destruct Hk.
Defined.

(* Bare-carrier reconnection face: for any sum operator carrying the      *)
(* canonical condition, the branch positivity transfers directly.         *)
Theorem zsf_restb_req_evicted_partition_pos_of_carrier :
  forall (S : Set) (enum : list S)
         (D : R) (D_pos : real_lt real_zero D) (energy : S -> R)
         (keep : S -> Set) (keep_dec : forall s : S, Or (keep s) (Not (keep s)))
         (sov : (S -> R) -> R),
    (forall g : S -> R, real_eq (sov g) (@sumd_sumf S enum g)) ->
    sigT (fun s : S => prod (InT s enum)
            (match keep_dec s with
             | inl _ => unit
             | inr _ => Empty_set
             end)) ->
    real_lt real_zero (sov (fun s : S =>
            match keep_dec s with
            | inl _ => @UpReqBranchPos.brp_kv_boltzmann_factor
                         S D D_pos energy s
            | inr _ => real_zero
            end)).
Proof.
  intros S enum D D_pos energy keep keep_dec sov Hspec Hw.
  destruct Hw as [s [Hin Hk]].
  destruct (keep_dec s) as [Hks | Hkn].
  - exact (@brp_b4_of_carrier S enum D D_pos energy keep keep_dec sov Hspec
             (existT (fun s0 : S => prod (InT s0 enum) (keep s0)) s (Hin, Hks))).
  - destruct Hk.
Defined.

(* ================= section 6: the p12_* rational-exponent family ================= *)

(* The successor constructor name is re-abbreviated following the landed  *)
(* siblings (G11_IDLFam, DTPT_Entropy), which restore it under this tree. *)
Abbreviation S := Datatypes.S.

Local Open Scope Q_scope.

Fixpoint p12_qpow (x : Q) (n : nat) : Q :=
  match n with
  | O => 1%Q
  | S m => p12_qpow x m * x
  end.

Definition p12_s (k : nat) (v : Q) : Q := (1 # 1) / p12_qpow (1 - v) k - (1 # 1).

Definition p12_bcoef (k : nat) : Q :=
  ((Z.of_nat k # 1) * ((Z.of_nat k # 1) + 1)) / ((1 + 1)%Q).

Definition p12_coef (k : nat) : Q :=
  ((Z.of_nat k # 1) + 1) / ((1 + 1)%Q * (Z.of_nat k # 1)).

Lemma p12_mul_neq0 : forall a b : Q,
  Id (Qeq_bool a 0) false -> Id (Qeq_bool b 0) false ->
  Id (Qeq_bool (a * b) 0) false.
Proof.
  intros a b Ha Hb.
  assert (Ha' : Qeq_bool a 0 = false).
  { destruct (Qeq_bool a 0) eqn:E.
    - inversion Ha.
    - reflexivity. }
  assert (Hb' : Qeq_bool b 0 = false).
  { destruct (Qeq_bool b 0) eqn:E.
    - inversion Hb.
    - reflexivity. }
  apply Qeq_bool_neq in Ha'.
  apply Qeq_bool_neq in Hb'.
  assert (Habs : Qeq_bool (a * b) 0 = false).
  { destruct (Qeq_bool (a * b) 0) eqn:Hub.
    - apply Qeq_bool_eq in Hub.
      apply Qmult_integral in Hub.
      destruct Hub as [H1 | H1].
      + elim (Ha' H1).
      + elim (Hb' H1).
    - reflexivity. }
  rewrite Habs.
  exact id_refl.
Defined.

Lemma p12_div_cancel : forall a x : Q,
  Id (Qeq_bool a 0) false -> QeqT (a * (x / a)) x.
Proof.
  intros a x Ha.
  assert (Ha' : Qeq_bool a 0 = false).
  { destruct (Qeq_bool a 0) eqn:E.
    - inversion Ha.
    - reflexivity. }
  apply Qeq_bool_neq in Ha'.
  apply qeq_imp_qeqT.
  unfold Qdiv.
  transitivity (x * (a * / a)).
  - ring.
  - rewrite Qmult_inv_r by exact Ha'.
    apply Qmult_1_r.
Defined.

Lemma p12_qpow_zero_r : forall (k : nat) (v : Q),
  QeqT v 0 -> QeqT (p12_qpow (1 - v) k) 1.
Proof.
  intros k.
  induction k as [| k IH]; intros v Hv.
  - apply qeq_imp_qeqT.
    reflexivity.
  - simpl.
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH v Hv)).
    rewrite (qeqT_imp_qeq _ _ Hv).
    ring.
Defined.

Theorem p12_param_general_k : forall (k : nat) (v : Q),
  NatLe 1 k -> Id (Qeq_bool v 0) false ->
  sigT (fun w : Q =>
    QeqT (p12_s k v)
         ((Z.of_nat k # 1) * v + p12_bcoef k * v * v + v * v * v * w)).
Proof.
  intros k v Hk Hv.
  assert (Hvn : ~ (v == 0)).
  { destruct (Qeq_bool v 0) eqn:E.
    - inversion Hv.
    - apply Qeq_bool_neq.
      exact E. }
  destruct (Qeq_dec v 0) as [Hv0 | Hvp].
  - exists 0%Q.
    assert (Hs : p12_s k v == 0).
    { unfold p12_s.
      rewrite (qeqT_imp_qeq _ _ (p12_qpow_zero_r k v (qeq_imp_qeqT v 0 Hv0))).
      reflexivity. }
    apply qeq_imp_qeqT.
    rewrite Hs.
    rewrite Hv0.
    ring.
  - exists ((p12_s k v - (Z.of_nat k # 1) * v - p12_bcoef k * v * v)
            / (v * v * v)).
    assert (Hv3 : ~ (v * v * v == 0)).
    { intros Hz.
      apply Hvn.
      apply Qmult_integral in Hz.
      destruct Hz as [H1 | H1].
      - apply Qmult_integral in H1.
        destruct H1 as [H2 | H2]; exact H2.
      - exact H1. }
    assert (Hv3id : Id (Qeq_bool (v * v * v) 0) false).
    { destruct (Qeq_bool (v * v * v) 0) eqn:E.
      - apply Qeq_bool_eq in E.
        elim (Hv3 E).
      - exact id_refl. }
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
              (p12_div_cancel (v * v * v)
                 (p12_s k v - (Z.of_nat k # 1) * v - p12_bcoef k * v * v)
                 Hv3id)).
    ring.
Defined.

Theorem p12_param_k1 : forall v : Q,
  Id (Qeq_bool v 0) false ->
  sigT (fun w : Q =>
    QeqT (p12_s 1%nat v)
         ((Z.of_nat 1 # 1) * v + p12_bcoef 1%nat * v * v + v * v * v * w)).
Proof.
  intros v Hv.
  apply (p12_param_general_k 1%nat v).
  - exact id_refl.
  - exact Hv.
Defined.

Lemma p12_coef_fingerprint_one : QltT (1 # 2) (p12_coef 1%nat).
Proof.
  vm_compute.
  reflexivity.
Defined.

(* ================= assumption audit ================= *)

Print Assumptions fa52_EDP_E_B_pos_unsat.
Print Assumptions fa52_EntropyDiffReal_premises_unsat.
Print Assumptions fa52_one_two_lt.
Print Assumptions fa52_dpo_reward_spread.
Print Assumptions fa52_dpo_bounded_both_concrete.
Print Assumptions fa52_dpo_reward_recovery_concrete.
Print Assumptions ali_abs_ge_zero_id.
Print Assumptions ali_abs_ge_zero_id_sym.
Print Assumptions ali_abs_id_mult_l.
Print Assumptions ali_abs_id_mult_r.
Print Assumptions ali_real_abs_ge_zero_id.
Print Assumptions uahlc_lo_lt_one_hi_one.
Print Assumptions uahlc_omd_bounded_one.
Print Assumptions uahlc_lo_one_hi_full.
Print Assumptions zsf_sigmig2_Z_align_a_pos.
Print Assumptions zsf_iter_Z_thermo_i_pos.
Print Assumptions zsf_gibbs_Z_thermo_r_pos.
Print Assumptions zsf_gibbs_evicted_partition_r_pos.
Print Assumptions zsf_restb_req_evicted_partition_pos_of_carrier.
Print Assumptions p12_mul_neq0.
Print Assumptions p12_div_cancel.
Print Assumptions p12_qpow_zero_r.
Print Assumptions p12_param_general_k.
Print Assumptions p12_param_k1.
Print Assumptions p12_coef_fingerprint_one.
