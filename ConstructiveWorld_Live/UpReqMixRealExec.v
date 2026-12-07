(* ========================================================================= *)
(* Module   : UpReqMixRealExec                                               *)
(* Mission.  Mixing-time execution family over the constructive reals: the   *)
(*            ring identities mix2_swap_ring/mix2_step_ring, the kappa-form  *)
(*            Bernoulli contraction mix2_bernoulli, the gate closer          *)
(*            mix2_budget_at, the k-selection theorems mix2_pow_budget and   *)
(*            mix2_k_select with mix2_mult_one_l, and the witness/           *)
(*            certificate-separated exec pair mrx_k_compute/mrx_k_spec       *)
(*            (as mrx_k_exec), the nonnegative-TV0 selector                  *)
(*            mrx_k_select_compute/mrx_k_select_spec (as mrx_k_select_exec), *)
(*            and the projT1 reduction pins mrx_projT1_exec/                 *)
(*            mrx_projT1_select_exec.                                        *)
(* Dependencies. Stdlib ZArith/Lia/QArith.Qring; S01_BaseRing through        *)
(*            S15_TailFEPUp, UpTVDoeblin, UpReqIterGeomRate, UpReqMixingTime.*)
(* References.  This development, UpReqMixingTime.v (mix_rring tactic,       *)
(*            mix_bernoulli_upper, mix_pow_budget, Part 6.5 witness/         *)
(*            certificate separation); statement faces carried verbatim.     *)
(* Constructivity. All statement faces are Set-carried (real_lt/real_le/     *)
(*            real_eq are Set over the QltT/QeqT decidable Q order); the     *)
(*            selection theorems and exec units close Defined so projT1      *)
(*            reduces to the transparent nat calculators. Qed is confined    *)
(*            to proof bridges: real_eq/real_le certificate lemmas (opaque   *)
(*            data certificates per the UpReqMixingTime Part 6.5 witness/    *)
(*            certificate separation, so no inductive certificate chain      *)
(*            enters an extracted witness) and the two nat-equality pins     *)
(*            (pure Prop faces). Zero axioms, zero assumed facts.            *)
(* Build.    coqc -native-compiler no -q -Q . "" UpReqMixRealExec.v          *)
(* ========================================================================= *)
From Stdlib Require Import ZArith.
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
Require Import UpTVDoeblin.
Require Import UpReqIterGeomRate.
Require Import UpReqMixingTime.

(* ================= Section 1: the mix2 family ================= *)
From Stdlib Require Import QArith.Qring.

Local Open Scope Q_scope.

(* Constant ring normalization tactic (following the mix_rring read face of
   UpReqMixingTime: destruct the Real carriers, reduce the point faces, then
   bridge the QeqT goal left by real_eq_of_zero_diff to Qeq for ring). *)
Ltac mix2_ring :=
  apply real_eq_of_zero_diff; intro n0;
  repeat match goal with
         | [ x : Real |- _ ] => destruct x
         end;
  cbn [projT1 real_plus real_mult real_opp real_minus_r real_one real_zero
       real_const real_of_nat mix_scale tv_omd] in *;
  apply qeq_imp_qeqT; ring.

(* ============ constant certificate family (extracts to fun _ _ _ _ => 0,
   at zero run-time cost) ============ *)

(* multiplicative swap: (w*q)*c == (w*c)*q. *)
Lemma mix2_swap_ring : forall w q c : Real,
  real_eq (real_mult (real_mult w q) c) (real_mult (real_mult w c) q).
Proof. intros w q c. mix2_ring. Qed.

(* step ring identity: kappa*(1+((1-kappa)+m)) == (1+m) - ((1-kappa)+m)*(1-kappa);
   the contraction identity of the kappa-form Bernoulli induction step. *)
Lemma mix2_step_ring : forall c m : Real,
  real_eq
    (real_mult c (real_plus real_one (real_plus (real_minus_r real_one c) m)))
    (real_minus_r (real_plus real_one m)
       (real_mult (real_plus (real_minus_r real_one c) m)
                  (real_minus_r real_one c))).
Proof. intros c m. mix2_ring. Qed.

(* ============ kappa-form Bernoulli upper form ============================
   kappa^k * (1 + k*(1-kappa)) <= 1 for 0 < kappa < 1; the power sits
   directly on kappa, no power transport.                                   *)
Lemma mix2_bernoulli : forall (kappa : Real) (k : nat),
  real_le real_zero kappa -> real_lt real_zero kappa ->
  real_le kappa real_one -> real_lt kappa real_one ->
  real_le (real_mult (tv_rpow kappa k)
                     (real_plus real_one
                        (mix_scale k (real_minus_r real_one kappa))))
          real_one.
Proof.
  intros kappa k Hk0 Hkp Hk1 Hk2. induction k as [| k IH].
  - (* k = 0: 1*(1+0) == 1 *)
    apply (RealSetoid.real_eq_le).
    apply (real_eq_trans
             (real_mult real_one
                (real_plus real_one (mix_scale 0 (real_minus_r real_one kappa))))
             (real_mult real_one real_one)).
    + apply (RealSetoid.real_eq_mult_compat real_one
               (real_plus real_one (mix_scale 0 (real_minus_r real_one kappa)))
               real_one real_one
               (real_eq_refl real_one) (real_plus_zero real_one)).
    + exact (real_mult_one real_one).
  - (* induction step: the ring identity kappa*(1+(S k)*w) == (1+k*w) - ((S k)*w)*w
       with w := 1-kappa; the subclaim bounds it by 1+k*w; multiplying by
       kappa^k connects to IH.  All constant ring normalization. *)
    assert (Hbpos : real_lt real_zero (real_minus_r real_one kappa))
      by exact (tv_omd_pos_of_lt kappa Hk2).
    assert (HPk : real_lt real_zero (tv_rpow kappa k))
      by exact (mix_rpow_pos kappa k Hkp).
    assert (HC : real_lt real_zero
              (real_mult (mix_scale (Datatypes.S k) (real_minus_r real_one kappa))
                         (real_minus_r real_one kappa)))
      by exact (real_mult_pos_compat
                  (mix_scale (Datatypes.S k) (real_minus_r real_one kappa))
                  (real_minus_r real_one kappa)
                  (mix_scale_S_pos (real_minus_r real_one kappa) k Hbpos) Hbpos).
    assert (HeqSC : real_eq
              (real_mult kappa
                 (real_plus real_one
                    (mix_scale (Datatypes.S k) (real_minus_r real_one kappa))))
              (real_minus_r (real_plus real_one
                                 (mix_scale k (real_minus_r real_one kappa)))
                 (real_mult (mix_scale (Datatypes.S k) (real_minus_r real_one kappa))
                            (real_minus_r real_one kappa))))
      by exact (mix2_step_ring kappa (mix_scale k (real_minus_r real_one kappa))).
    assert (HSC : real_le
              (real_mult kappa
                 (real_plus real_one
                    (mix_scale (Datatypes.S k) (real_minus_r real_one kappa))))
              (real_plus real_one (mix_scale k (real_minus_r real_one kappa)))).
    { apply (real_le_trans _
               (real_minus_r (real_plus real_one
                                 (mix_scale k (real_minus_r real_one kappa)))
                  (real_mult (mix_scale (Datatypes.S k)
                                             (real_minus_r real_one kappa))
                                        (real_minus_r real_one kappa)))).
      - apply (RealSetoid.real_eq_le). exact HeqSC.
      - apply (real_le_trans _
                 (real_plus (real_minus_r (real_plus real_one
                                    (mix_scale k (real_minus_r real_one kappa)))
                               (real_mult (mix_scale (Datatypes.S k)
                                             (real_minus_r real_one kappa))
                                          (real_minus_r real_one kappa)))
                            (real_mult (mix_scale (Datatypes.S k)
                                          (real_minus_r real_one kappa))
                                       (real_minus_r real_one kappa)))).
        + exact (igr_le_plus_r _ _ HC).
        + apply (RealSetoid.real_eq_le).
          exact (mix_ring_cancel _ _). }
    assert (HeqR : real_eq
              (real_mult (real_mult kappa (tv_rpow kappa k))
                         (real_plus real_one
                            (mix_scale (Datatypes.S k) (real_minus_r real_one kappa))))
              (real_mult (real_mult kappa
                            (real_plus real_one
                               (mix_scale (Datatypes.S k) (real_minus_r real_one kappa))))
                         (tv_rpow kappa k)))
      by exact (mix2_swap_ring kappa (tv_rpow kappa k)
                  (real_plus real_one
                     (mix_scale (Datatypes.S k) (real_minus_r real_one kappa)))).
    assert (IH' : real_le
              (real_mult (real_plus real_one
                            (mix_scale k (real_minus_r real_one kappa)))
                         (tv_rpow kappa k))
              real_one).
    { apply (real_le_trans _
               (real_mult (tv_rpow kappa k)
                          (real_plus real_one
                             (mix_scale k (real_minus_r real_one kappa))))).
      - apply (RealSetoid.real_eq_le). exact (real_mult_comm _ _).
      - exact IH. }
    apply (real_le_trans
             (real_mult (real_mult kappa (tv_rpow kappa k))
                   (real_plus real_one
                      (mix_scale (Datatypes.S k) (real_minus_r real_one kappa))))
             (real_mult (real_plus real_one
                          (mix_scale k (real_minus_r real_one kappa)))
                (tv_rpow kappa k))
             real_one).
    + apply (real_le_trans _
               (real_mult (real_mult kappa
                             (real_plus real_one
                                (mix_scale (Datatypes.S k)
                                           (real_minus_r real_one kappa))))
                          (tv_rpow kappa k))).
      * apply (RealSetoid.real_eq_le). exact HeqR.
      * exact (real_le_mult_compat
                 (real_mult kappa
                    (real_plus real_one
                       (mix_scale (Datatypes.S k) (real_minus_r real_one kappa))))
                 (real_plus real_one
                    (mix_scale k (real_minus_r real_one kappa)))
                 (tv_rpow kappa k) HPk HSC).
    + exact IH'.
Qed.

(* ============ route two: per-layer on-demand delivery (k given by an
   external iterator) =======================================================
   The gate certificate real_lt TV0 (budget*(1+k*(1-kappa))) is built
   layerwise on the data side; this theorem closes the layer: a true gate
   yields a sigT k with kappa^k * TV0 < budget.                              *)
Theorem mix2_budget_at : forall (kappa TV0 budget : Real) (k : nat),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_lt real_zero TV0 -> real_lt real_zero budget ->
  real_lt TV0 (real_mult budget
                 (real_plus real_one
                    (mix_scale k (real_minus_r real_one kappa)))) ->
  sigT (fun j : nat => real_lt (real_mult (tv_rpow kappa j) TV0) budget).
Proof.
  intros kappa TV0 budget k Hk1 Hk2 Ha Hbudget Hgate.
  assert (Hk0 : real_le real_zero kappa).
  { apply (RealSetoid.real_lt_le_iff_req real_zero kappa). left. exact Hk1. }
  assert (Hk1le : real_le kappa real_one).
  { apply (RealSetoid.real_lt_le_iff_req kappa real_one). left. exact Hk2. }
  assert (Hbern : real_le
              (real_mult (tv_rpow kappa k)
                 (real_plus real_one
                    (mix_scale k (real_minus_r real_one kappa))))
              real_one)
    by exact (mix2_bernoulli kappa k Hk0 Hk1 Hk1le Hk2).
  assert (HPk : real_lt real_zero (tv_rpow kappa k))
    by exact (mix_rpow_pos kappa k Hk1).
  (* budget branch: TV0*kappa^k < (budget*boost)*kappa^k --
     an lt data certificate plus a constant transposition. *)
  assert (Hstep : real_lt (real_mult TV0 (tv_rpow kappa k))
                    (real_mult (real_mult budget
                                  (real_plus real_one
                                     (mix_scale k (real_minus_r real_one kappa))))
                               (tv_rpow kappa k)))
    by exact (real_mult_lt_compat TV0
                (real_mult budget
                   (real_plus real_one
                      (mix_scale k (real_minus_r real_one kappa))))
                (tv_rpow kappa k) Hgate HPk).
  assert (E1 : real_eq (real_mult (tv_rpow kappa k) TV0)
                       (real_mult TV0 (tv_rpow kappa k)))
    by exact (real_mult_comm _ _).
  assert (Hlt1 : real_lt (real_mult (tv_rpow kappa k) TV0)
                   (real_mult (real_mult budget
                                 (real_plus real_one
                                    (mix_scale k (real_minus_r real_one kappa))))
                              (tv_rpow kappa k)))
    by exact (real_eq_lt_lt _ _ _ E1 Hstep).
  assert (E2 : real_eq
           (real_mult (real_mult budget
                         (real_plus real_one
                            (mix_scale k (real_minus_r real_one kappa))))
                      (tv_rpow kappa k))
           (real_mult budget
              (real_mult (tv_rpow kappa k)
                 (real_plus real_one
                    (mix_scale k (real_minus_r real_one kappa))))))
    by exact (real_eq_trans _ _ _
                (mix2_swap_ring budget
                   (real_plus real_one
                      (mix_scale k (real_minus_r real_one kappa)))
                (tv_rpow kappa k))
                (real_eq_sym _ _
                   (real_mult_assoc budget
                      (tv_rpow kappa k)
                      (real_plus real_one
                         (mix_scale k (real_minus_r real_one kappa)))))).
  assert (Hlt2 : real_lt (real_mult (tv_rpow kappa k) TV0)
                   (real_mult budget
                      (real_mult (tv_rpow kappa k)
                         (real_plus real_one
                            (mix_scale k (real_minus_r real_one kappa))))))
    by exact (real_lt_eq_lt _ _ _ Hlt1 E2).
  (* Bernoulli branch: budget*(kappa^k*boost) <= budget*1 <= budget. *)
  assert (Hbern' : real_le
              (real_mult budget
                 (real_mult (tv_rpow kappa k)
                    (real_plus real_one
                       (mix_scale k (real_minus_r real_one kappa)))))
              (real_mult budget real_one)).
  { apply (real_le_trans _
             (real_mult (real_mult (tv_rpow kappa k)
                          (real_plus real_one
                             (mix_scale k (real_minus_r real_one kappa))))
                        budget)).
    - apply (RealSetoid.real_eq_le).
      exact (real_mult_comm budget
               (real_mult (tv_rpow kappa k)
                  (real_plus real_one
                     (mix_scale k (real_minus_r real_one kappa))))).
    - apply (real_le_trans _ (real_mult real_one budget)).
      + exact (real_le_mult_compat
                 (real_mult (tv_rpow kappa k)
                    (real_plus real_one
                       (mix_scale k (real_minus_r real_one kappa))))
                 real_one budget Hbudget Hbern).
      + apply (RealSetoid.real_eq_le).
        exact (real_mult_comm real_one budget). }
  assert (E3 : real_eq (real_mult budget real_one) budget)
    by exact (real_eq_trans _ _ _
                (real_mult_comm budget real_one) (mix_mult_one_l budget)).
  exists k.
  exact (real_lt_le_trans _ _ _
           Hlt2
           (real_le_trans _
              (real_mult budget real_one)
              budget
              Hbern'
              (RealSetoid.real_eq_le _ _ E3))).
Defined.

(* ============ main theorem of route one: mix2_pow_budget (the arch is in
   its own form, same reading as the upstream module) ======================= *)
Theorem mix2_pow_budget : forall (kappa TV0 budget : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_lt real_zero TV0 -> real_lt real_zero budget ->
  sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hbudget.
  assert (hwp : real_lt real_zero (real_minus_r real_one kappa))
    by exact (tv_omd_pos_of_lt kappa Hk2).
  assert (Hwb : real_lt real_zero
              (real_mult (real_minus_r real_one kappa) budget))
    by exact (real_mult_pos_compat (real_minus_r real_one kappa) budget
                hwp Hbudget).
  destruct (real_arch (real_mult TV0
             (real_inv_pos (real_mult (real_minus_r real_one kappa) budget)
                Hwb))) as [N [Hge2 HN]].
  destruct N as [| N'].
  - exfalso. assert (Hge : (2 <= 0)%nat) by exact (NatLe_drop 2 0 Hge2). lia.
  - set (w := real_minus_r real_one kappa) in *.
    set (wb := real_mult w budget) in *.
    set (Ms := mix_scale (Datatypes.S N') w) in *.
    set (boost := real_plus real_one Ms) in *.
    set (mR := real_const (Z.of_nat (Datatypes.S N') # 1)).
    (* ---- budget branch: every step an O(N') data or constant face ---- *)
    assert (Hstep : real_lt (real_mult (real_mult TV0
                                   (real_inv_pos wb Hwb)) wb)
                         (real_mult mR wb))
      by exact (real_mult_lt_compat _ _ _ HN Hwb).
    assert (HeqL : real_eq (real_mult (real_mult TV0 (real_inv_pos wb Hwb)) wb)
                         TV0).
    { apply (real_eq_trans _ (real_mult wb (real_mult TV0 (real_inv_pos wb Hwb)))).
      - exact (real_mult_comm _ _).
      - exact (real_mult_div wb TV0 Hwb). }
    assert (HeqR : real_eq (real_mult mR wb) (real_mult Ms budget)).
    { apply (real_eq_trans _ (mix_scale (Datatypes.S N') wb)).
      - apply (real_eq_sym _ _ (mix_scale_eq_const (Datatypes.S N') wb)).
      - apply (real_eq_sym _ _ (mix_scale_mult_distrib (Datatypes.S N') w budget)). }
    assert (Hb0 : real_lt TV0 (real_mult Ms budget)).
    { exact (real_lt_eq_lt TV0 (real_mult mR wb) (real_mult Ms budget)
               (real_eq_lt_lt TV0
                  (real_mult (real_mult TV0 (real_inv_pos wb Hwb)) wb)
                  (real_mult mR wb) (real_eq_sym _ _ HeqL) Hstep)
               HeqR). }
    assert (HeqBud : real_eq (real_mult budget boost)
                         (real_plus budget (real_mult Ms budget))).
    { apply (real_eq_trans _
               (real_plus (real_mult budget real_one)
                  (real_mult budget Ms))).
      - exact (real_distrib budget real_one Ms).
      - apply (RealSetoid.real_eq_plus_compat (real_mult budget real_one)
                 (real_mult budget Ms) budget (real_mult Ms budget)
                 (real_mult_one budget) (real_mult_comm budget Ms)). }
    assert (Hbud : real_lt TV0 (real_mult budget boost)).
    { apply (real_lt_eq_lt TV0 (real_plus (real_mult Ms budget) budget)
               (real_mult budget boost)).
      - exact (real_lt_le_trans TV0 (real_mult Ms budget)
                 (real_plus (real_mult Ms budget) budget) Hb0
                 (igr_le_plus_r (real_mult Ms budget) budget Hbudget)).
      - exact (real_eq_trans (real_plus (real_mult Ms budget) budget)
                 (real_plus budget (real_mult Ms budget))
                 (real_mult budget boost)
                 (real_plus_comm (real_mult Ms budget) budget)
                 (real_eq_sym _ _ HeqBud)). }
    exists (Datatypes.S N').
    (* ---- main chain: kappa-form Bernoulli plus a constant bridge tail ---- *)
    assert (Hk0 : real_le real_zero kappa).
    { apply (RealSetoid.real_lt_le_iff_req real_zero kappa). left. exact Hk1. }
    assert (Hk1le : real_le kappa real_one).
    { apply (RealSetoid.real_lt_le_iff_req kappa real_one). left. exact Hk2. }
    assert (Hbern : real_le
              (real_mult (tv_rpow kappa (Datatypes.S N')) boost)
              real_one)
      by exact (mix2_bernoulli kappa (Datatypes.S N') Hk0 Hk1 Hk1le Hk2).
    assert (HPk : real_lt real_zero (tv_rpow kappa (Datatypes.S N')))
      by exact (mix_rpow_pos kappa (Datatypes.S N') Hk1).
    assert (Hstep2 : real_lt (real_mult TV0 (tv_rpow kappa (Datatypes.S N')))
                       (real_mult (real_mult budget boost)
                                  (tv_rpow kappa (Datatypes.S N'))))
      by exact (real_mult_lt_compat TV0 (real_mult budget boost)
                  (tv_rpow kappa (Datatypes.S N')) Hbud HPk).
    assert (E1 : real_eq (real_mult (tv_rpow kappa (Datatypes.S N')) TV0)
                         (real_mult TV0 (tv_rpow kappa (Datatypes.S N'))))
      by exact (real_mult_comm _ _).
    assert (Hlt1 : real_lt (real_mult (tv_rpow kappa (Datatypes.S N')) TV0)
                     (real_mult (real_mult budget boost)
                                (tv_rpow kappa (Datatypes.S N'))))
      by exact (real_eq_lt_lt _ _ _ E1 Hstep2).
    assert (E2 : real_eq (real_mult (real_mult budget boost)
                                (tv_rpow kappa (Datatypes.S N')))
                       (real_mult budget
                          (real_mult (tv_rpow kappa (Datatypes.S N')) boost)))
      by exact (real_eq_trans _ _ _
                  (mix2_swap_ring budget boost
                     (tv_rpow kappa (Datatypes.S N')))
                  (real_eq_sym _ _
                     (real_mult_assoc budget
                        (tv_rpow kappa (Datatypes.S N')) boost))).
    assert (Hlt2 : real_lt (real_mult (tv_rpow kappa (Datatypes.S N')) TV0)
                     (real_mult budget
                        (real_mult (tv_rpow kappa (Datatypes.S N')) boost)))
      by exact (real_lt_eq_lt _ _ _ Hlt1 E2).
    assert (Hbern' : real_le (real_mult budget
                                (real_mult (tv_rpow kappa (Datatypes.S N')) boost))
                       (real_mult budget real_one)).
    { apply (real_le_trans _
               (real_mult (real_mult (tv_rpow kappa (Datatypes.S N')) boost)
                          budget)).
      - apply (RealSetoid.real_eq_le).
        exact (real_mult_comm budget
                 (real_mult (tv_rpow kappa (Datatypes.S N')) boost)).
      - apply (real_le_trans _ (real_mult real_one budget)).
        + exact (real_le_mult_compat
                   (real_mult (tv_rpow kappa (Datatypes.S N')) boost)
                   real_one budget Hbudget Hbern).
        + apply (RealSetoid.real_eq_le).
          exact (real_mult_comm real_one budget). }
    assert (E3 : real_eq (real_mult budget real_one) budget)
      by exact (real_eq_trans _ _ _
                  (real_mult_comm budget real_one) (mix_mult_one_l budget)).
    exact (real_lt_le_trans _ _ _
             Hlt2
             (real_le_trans _
                (real_mult budget real_one)
                budget
                Hbern'
                (RealSetoid.real_eq_le _ _ E3))).
Defined.

Lemma mix2_mult_one_l : forall x : Real, real_eq (real_mult real_one x) x.
Proof.
  intro x.
  exact (real_eq_trans (real_mult real_one x) (real_mult x real_one) x
           (real_mult_comm real_one x) (real_mult_one x)).
Qed.

(* nonnegative-TV0 relaxation, branched on the Or coding of real_le *)
Theorem mix2_k_select : forall (kappa TV0 budget : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_le real_zero TV0 -> real_lt real_zero budget ->
  sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hbudget.
  unfold real_le in Ha.
  destruct Ha as [Ha | Haq].
  - exact (mix2_pow_budget kappa TV0 budget Hk1 Hk2 Ha Hbudget).
  - exists 0%nat.
    apply (real_eq_lt_lt (real_mult (tv_rpow kappa 0) TV0) real_zero budget).
    + apply (real_eq_trans (real_mult (tv_rpow kappa 0) TV0)
               (real_mult real_one TV0) real_zero).
      * exact (RealSetoid.real_eq_mult_compat (tv_rpow kappa 0) TV0
                 real_one TV0 (real_eq_refl real_one) (real_eq_refl TV0)).
      * exact (real_eq_trans (real_mult real_one TV0) TV0 real_zero
                 (mix2_mult_one_l TV0) (real_eq_sym _ _ Haq)).
    + exact Hbudget.
Defined.

(* ================= Section 2: the mrx_arch_n family ================= *)

(* Part 0: computation face (pure computation; extracts to a nat function). *)

(* Archimedean witness nat projection: the first sigT component of real_arch. *)
Definition mrx_arch_n (x : Real) : nat := projT1 (real_arch x).

(* k calculator: the same arch anchor station as the upstream mixing-time
   module (conservative upper reading).  The N = 0 branch is unreachable
   (real_arch keeps N >= 2); the value face uses 1 as a total-definition
   placeholder only, and the proof face mrx_k_spec excludes it via Hge2. *)
Definition mrx_k_compute (kappa TV0 budget : Real)
  (hk1 : real_lt real_zero kappa) (hk2 : real_lt kappa real_one)
  (ha : real_lt real_zero TV0) (hb : real_lt real_zero budget) : nat :=
  match mrx_arch_n (real_mult TV0
           (real_inv_pos (real_mult (real_minus_r real_one kappa) budget)
              (real_mult_pos_compat (real_minus_r real_one kappa) budget
                 (tv_omd_pos_of_lt kappa hk2) hb))) with
  | Datatypes.O => 1%nat
  | Datatypes.S m => Datatypes.S m
  end.

(* k calculator for the nonnegative-TV0 relaxation, branched like the
   upstream mix_k_select: the left branch (0 < TV0) runs the strict-form
   calculator; the right branch (TV0 == 0) closes in one shot with k := 0. *)
Definition mrx_k_select_compute (kappa TV0 budget : Real)
  (hk1 : real_lt real_zero kappa) (hk2 : real_lt kappa real_one)
  (ha : real_le real_zero TV0) (hb : real_lt real_zero budget) : nat :=
  match ha with
  | inl hlt => mrx_k_compute kappa TV0 budget hk1 hk2 hlt hb
  | inr _heq => 0%nat
  end.

(* Part 1: proof face (opaque certificates; the bodies follow the verified
   lazy form of mix2_pow_budget). *)

Lemma mrx_k_spec : forall (kappa TV0 budget : Real)
  (hk1 : real_lt real_zero kappa) (hk2 : real_lt kappa real_one)
  (ha : real_lt real_zero TV0) (hb : real_lt real_zero budget),
  real_lt (real_mult (tv_rpow kappa
            (mrx_k_compute kappa TV0 budget hk1 hk2 ha hb)) TV0) budget.
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hbudget.
  unfold mrx_k_compute, mrx_arch_n.
  destruct (real_arch (real_mult TV0
             (real_inv_pos (real_mult (real_minus_r real_one kappa) budget)
                (real_mult_pos_compat (real_minus_r real_one kappa) budget
                   (tv_omd_pos_of_lt kappa Hk2) Hbudget)))) as [N [Hge2 HN]].
  cbn [projT1].
  destruct N as [| N'].
  - exfalso. assert (Hge : (2 <= 0)%nat) by exact (NatLe_drop 2 0 Hge2). lia.
  - (* ---- the main chain of mix2_pow_budget ---- *)
    (* certificate unification: the real_inv_pos certificate is proof-relevant;
       the whole chain must use one certificate application, so the
       certificate application assembled inside HN is remembered as the
       single variable Hwb. *)
    set (w := real_minus_r real_one kappa) in *.
    set (wb := real_mult w budget) in *.
    remember (real_mult_pos_compat w budget
                (tv_omd_pos_of_lt kappa Hk2) Hbudget) as Hwb eqn:EHwb.
    set (Ms := mix_scale (Datatypes.S N') w) in *.
    set (boost := real_plus real_one Ms) in *.
    set (mR := real_const (Z.of_nat (Datatypes.S N') # 1)).
    (* ---- budget branch: TV0 < budget*boost ---- *)
    assert (Hstep : real_lt (real_mult (real_mult TV0
                                   (real_inv_pos wb Hwb)) wb)
                         (real_mult mR wb))
      by exact (real_mult_lt_compat _ _ _ HN Hwb).
    assert (HeqL : real_eq (real_mult (real_mult TV0 (real_inv_pos wb Hwb)) wb)
                         TV0).
    { apply (real_eq_trans _ (real_mult wb (real_mult TV0 (real_inv_pos wb Hwb)))).
      - exact (real_mult_comm _ _).
      - exact (real_mult_div wb TV0 Hwb). }
    assert (HeqR : real_eq (real_mult mR wb) (real_mult Ms budget)).
    { apply (real_eq_trans _ (mix_scale (Datatypes.S N') wb)).
      - apply (real_eq_sym _ _ (mix_scale_eq_const (Datatypes.S N') wb)).
      - apply (real_eq_sym _ _ (mix_scale_mult_distrib (Datatypes.S N') w budget)). }
    assert (Hb0 : real_lt TV0 (real_mult Ms budget)).
    { exact (real_lt_eq_lt TV0 (real_mult mR wb) (real_mult Ms budget)
               (real_eq_lt_lt TV0
                  (real_mult (real_mult TV0 (real_inv_pos wb Hwb)) wb)
                  (real_mult mR wb) (real_eq_sym _ _ HeqL) Hstep)
               HeqR). }
    assert (HeqBud : real_eq (real_mult budget boost)
                         (real_plus budget (real_mult Ms budget))).
    { apply (real_eq_trans _
               (real_plus (real_mult budget real_one)
                  (real_mult budget Ms))).
      - exact (real_distrib budget real_one Ms).
      - apply (RealSetoid.real_eq_plus_compat (real_mult budget real_one)
                 (real_mult budget Ms) budget (real_mult Ms budget)
                 (real_mult_one budget) (real_mult_comm budget Ms)). }
    assert (Hbud : real_lt TV0 (real_mult budget boost)).
    { apply (real_lt_eq_lt TV0 (real_plus (real_mult Ms budget) budget)
               (real_mult budget boost)).
      - exact (real_lt_le_trans TV0 (real_mult Ms budget)
                 (real_plus (real_mult Ms budget) budget) Hb0
                 (igr_le_plus_r (real_mult Ms budget) budget Hbudget)).
      - exact (real_eq_trans (real_plus (real_mult Ms budget) budget)
                 (real_plus budget (real_mult Ms budget))
                 (real_mult budget boost)
                 (real_plus_comm (real_mult Ms budget) budget)
                 (real_eq_sym _ _ HeqBud)). }
    (* ---- main chain: kappa-form Bernoulli plus a constant bridge tail ---- *)
    assert (Hk0 : real_le real_zero kappa).
    { apply (RealSetoid.real_lt_le_iff_req real_zero kappa). left.
      exact Hk1. }
    assert (Hk1le : real_le kappa real_one).
    { apply (RealSetoid.real_lt_le_iff_req kappa real_one). left.
      exact Hk2. }
    assert (Hbern : real_le
              (real_mult (tv_rpow kappa (Datatypes.S N')) boost)
              real_one)
      by exact (mix2_bernoulli kappa (Datatypes.S N') Hk0 Hk1 Hk1le Hk2).
    assert (HPk : real_lt real_zero (tv_rpow kappa (Datatypes.S N')))
      by exact (mix_rpow_pos kappa (Datatypes.S N') Hk1).
    assert (Hstep2 : real_lt (real_mult TV0 (tv_rpow kappa (Datatypes.S N')))
                       (real_mult (real_mult budget boost)
                                  (tv_rpow kappa (Datatypes.S N'))))
      by exact (real_mult_lt_compat TV0 (real_mult budget boost)
                  (tv_rpow kappa (Datatypes.S N')) Hbud HPk).
    assert (E1 : real_eq (real_mult (tv_rpow kappa (Datatypes.S N')) TV0)
                         (real_mult TV0 (tv_rpow kappa (Datatypes.S N'))))
      by exact (real_mult_comm _ _).
    assert (Hlt1 : real_lt (real_mult (tv_rpow kappa (Datatypes.S N')) TV0)
                     (real_mult (real_mult budget boost)
                                (tv_rpow kappa (Datatypes.S N'))))
      by exact (real_eq_lt_lt _ _ _ E1 Hstep2).
    assert (E2 : real_eq (real_mult (real_mult budget boost)
                                (tv_rpow kappa (Datatypes.S N')))
                       (real_mult budget
                          (real_mult (tv_rpow kappa (Datatypes.S N')) boost)))
      by exact (real_eq_trans _ _ _
                  (mix2_swap_ring budget boost
                     (tv_rpow kappa (Datatypes.S N')))
                  (real_eq_sym _ _
                     (real_mult_assoc budget
                        (tv_rpow kappa (Datatypes.S N')) boost))).
    assert (Hlt2 : real_lt (real_mult (tv_rpow kappa (Datatypes.S N')) TV0)
                     (real_mult budget
                        (real_mult (tv_rpow kappa (Datatypes.S N')) boost)))
      by exact (real_lt_eq_lt _ _ _ Hlt1 E2).
    assert (Hbern' : real_le (real_mult budget
                                (real_mult (tv_rpow kappa (Datatypes.S N')) boost))
                       (real_mult budget real_one)).
    { apply (real_le_trans _
               (real_mult (real_mult (tv_rpow kappa (Datatypes.S N')) boost)
                          budget)).
      - apply (RealSetoid.real_eq_le).
        exact (real_mult_comm budget
                 (real_mult (tv_rpow kappa (Datatypes.S N')) boost)).
      - apply (real_le_trans _ (real_mult real_one budget)).
        + exact (real_le_mult_compat
                   (real_mult (tv_rpow kappa (Datatypes.S N')) boost)
                   real_one budget Hbudget Hbern).
        + apply (RealSetoid.real_eq_le).
          exact (real_mult_comm real_one budget). }
    assert (E3 : real_eq (real_mult budget real_one) budget)
      by exact (real_eq_trans _ _ _
                  (real_mult_comm budget real_one) (mix_mult_one_l budget)).
    exact (real_lt_le_trans _ _ _
             Hlt2
             (real_le_trans _
                (real_mult budget real_one)
                budget
                Hbern'
                (RealSetoid.real_eq_le _ _ E3))).
Qed.

(* proof face of the nonnegative-TV0 relaxation, branched on the Or coding *)
Lemma mrx_k_select_spec : forall (kappa TV0 budget : Real)
  (hk1 : real_lt real_zero kappa) (hk2 : real_lt kappa real_one)
  (ha : real_le real_zero TV0) (hb : real_lt real_zero budget),
  real_lt (real_mult (tv_rpow kappa
            (mrx_k_select_compute kappa TV0 budget hk1 hk2 ha hb)) TV0) budget.
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hbudget.
  unfold mrx_k_select_compute. destruct Ha as [Hlt | Heq].
  - exact (mrx_k_spec kappa TV0 budget Hk1 Hk2 Hlt Hbudget).
  - (* TV0 == 0 branch: k := 0 closes in one shot *)
    apply (real_eq_lt_lt (real_mult (tv_rpow kappa 0) TV0) real_zero budget).
    + apply (real_eq_trans (real_mult (tv_rpow kappa 0) TV0)
               (real_mult real_one TV0) real_zero).
      * exact (RealSetoid.real_eq_mult_compat (tv_rpow kappa 0) TV0
                 real_one TV0 (real_eq_refl real_one) (real_eq_refl TV0)).
      * exact (real_eq_trans (real_mult real_one TV0) TV0 real_zero
                 (mix2_mult_one_l TV0) (real_eq_sym _ _ Heq)).
    + exact Hbudget.
Qed.

(* Part 2: packaging face (sigT assembly; the computation face and the proof
   face sit side by side under existT). *)

Definition mrx_k_exec (kappa TV0 budget : Real)
  (hk1 : real_lt real_zero kappa) (hk2 : real_lt kappa real_one)
  (ha : real_lt real_zero TV0) (hb : real_lt real_zero budget)
  : sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget) :=
  existT _ (mrx_k_compute kappa TV0 budget hk1 hk2 ha hb)
           (mrx_k_spec kappa TV0 budget hk1 hk2 ha hb).

Definition mrx_k_select_exec (kappa TV0 budget : Real)
  (hk1 : real_lt real_zero kappa) (hk2 : real_lt kappa real_one)
  (ha : real_le real_zero TV0) (hb : real_lt real_zero budget)
  : sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget) :=
  existT _ (mrx_k_select_compute kappa TV0 budget hk1 hk2 ha hb)
           (mrx_k_select_spec kappa TV0 budget hk1 hk2 ha hb).

(* The first component is decided by the transparent calculator alone and is
   independent of the second (opaque) component: opacity does not infect the
   witness. *)
Lemma mrx_projT1_exec : forall (kappa TV0 budget : Real)
  (hk1 : real_lt real_zero kappa) (hk2 : real_lt kappa real_one)
  (ha : real_lt real_zero TV0) (hb : real_lt real_zero budget),
  projT1 (mrx_k_exec kappa TV0 budget hk1 hk2 ha hb)
  = mrx_k_compute kappa TV0 budget hk1 hk2 ha hb.
Proof. intros.
  exact (@eq_refl nat (mrx_k_compute kappa TV0 budget hk1 hk2 ha hb)). Qed.

Lemma mrx_projT1_select_exec : forall (kappa TV0 budget : Real)
  (hk1 : real_lt real_zero kappa) (hk2 : real_lt kappa real_one)
  (ha : real_le real_zero TV0) (hb : real_lt real_zero budget),
  projT1 (mrx_k_select_exec kappa TV0 budget hk1 hk2 ha hb)
  = mrx_k_select_compute kappa TV0 budget hk1 hk2 ha hb.
Proof. intros.
  exact (@eq_refl nat (mrx_k_select_compute kappa TV0 budget hk1 hk2 ha hb)). Qed.

(* ============ assumption audit (all expected Closed) ============ *)
Print Assumptions mix2_swap_ring.
Print Assumptions mix2_step_ring.
Print Assumptions mix2_bernoulli.
Print Assumptions mix2_budget_at.
Print Assumptions mix2_pow_budget.
Print Assumptions mix2_mult_one_l.
Print Assumptions mix2_k_select.
Print Assumptions mrx_arch_n.
Print Assumptions mrx_k_compute.
Print Assumptions mrx_k_select_compute.
Print Assumptions mrx_k_spec.
Print Assumptions mrx_k_select_spec.
Print Assumptions mrx_k_exec.
Print Assumptions mrx_k_select_exec.
Print Assumptions mrx_projT1_exec.
Print Assumptions mrx_projT1_select_exec.
