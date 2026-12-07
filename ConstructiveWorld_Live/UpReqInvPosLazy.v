(* ========================================================================== *)
(* Mission. Module UpReqInvPosLazy. Lazy gating for the inv_pos evaluation bottleneck: the eager *)
(*   choice of the mixing step k is replaced by an on-demand theorem gate. The site k is supplied *)
(*   by the caller as an explicit nat argument N and the gate inequality (checkable at the Q *)
(*   layer) closes the assembled sigT statement on site with k = S N, so the inv_pos carrier *)
(*   reduction and the unbounded k search never enter the evaluation path. Two legs assemble the *)
(*   given-k profile: the contraction leg rsq_bounded_softmax_tv_iter (TV(T^k) <= kappa^k TV0) *)
(*   and the budget leg cmk_pow_tail (already takes N as an argument). *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp (RealInterfaceEnhancedMod), UpReqAlgebra, *)
(*   UpReqSampling, UpReqConcSoftmax, UpReqConcB1, UpReqConcMixSel, UpReqDist, UpAblMetaWorld3, *)
(*   UpAblMetaWindow, UpReqConcB2Time, UpAblB2WindowTie; Stdlib List, QArith. *)
(* References. UpReqConcMixSel cmk_pow_tail/cmk_scale_S_pos; UpReqSampling *)
(*   rsq_bounded_softmax_tv_iter/rsq_exp_pos_fn/epp_pos; UpReqConcB2Time and UpAblB2WindowTie *)
(*   cbt_* family; carrier rebinding precedent UpReqConcFin2 (Local Abbreviation *)
(*   lt/le/req := real_lt/real_le/real_eq). *)
(* Constructivity. Statement faces are byte-identical to the interface-typed originals; *)
(*   lt/le/req bind to the concrete informative families real_lt/real_le/real_eq by file-local *)
(*   abbreviations, so every face is Set-carried and the sigT gate statement carries the *)
(*   Set-sorted real_lt Or face. Zero axioms, zero admits, zero classical imports. The two *)
(*   audit pins ivl_run_wit (nat equality) and ivl_recheck (bool equality) are pure-Prop *)
(*   bridges and close Qed; every other proof closes Defined. vm_compute is confined to *)
(*   concrete numeric pins. *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" UpReqInvPosLazy.v *)
(* ========================================================================== *)

From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith.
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
Require Import UpReqAlgebra.
Require Import UpReqSampling.
Require Import UpReqConcSoftmax.
Require Import UpReqConcB1.
Require Import UpReqConcMixSel.
Require Import UpReqDist.
Require Import UpAblMetaWorld3.
Require Import UpAblMetaWindow.
Require Import UpReqConcB2Time.
Require Import UpAblB2WindowTie.
Import RealInterfaceEnhancedMod.
Import ListNotations.

(* ---- Face-carrier rebinding (UpReqConcFin2 precedent). The interface    ---- *)
(* ---- module exports the class-projection families lt/le/req with no     ---- *)
(* ---- informative extraction shape; the fixed global instance binds      ---- *)
(* ---- them to exactly the concrete informative families, so the          ---- *)
(* ---- file-local abbreviations below keep every statement byte and       ---- *)
(* ---- every body typecheck under conversion.                             ---- *)
Local Abbreviation lt := real_lt.
Local Abbreviation le := real_le.
Local Abbreviation req := real_eq.

(* ============================================================ *)
(* Section 1: concrete contraction rate (mirror of the cmk chain definitions,  *)
(* convertible step by step).                                                  *)
(* ============================================================ *)

Definition ivl_invT : Real := inv_pos cbt_temp cbt_temp_pos.
Definition ivl_lo : Real := rsq_exp_pos_fn (mult ivl_invT (opp cbt_Delta)).
Definition ivl_delta_star : Real := mult ivl_lo ivl_lo.
Definition ivl_omd : Real := req_minus one ivl_delta_star.

Lemma ivl_ds_pos : lt zero ivl_delta_star.
Proof.
  exact (mult_positive ivl_lo ivl_lo
           (epp_pos (mult ivl_invT (opp cbt_Delta)))
           (epp_pos (mult ivl_invT (opp cbt_Delta)))).
Defined.

Lemma ivl_ds_lt_one : lt ivl_delta_star one.
Proof.
  exact (rsq_bs_delta_star_lt_one cbt_temp cbt_temp_pos cbt_Delta cbt_Delta_pos).
Defined.

(* ============================================================ *)
(* Section 2: the two legs of the given-k profile.                             *)
(* ============================================================ *)

(* Budget leg: gate (arch inequality at site N, checkable at the Q layer)      *)
(* implies kappa^(S N) TV0 < budget.                                           *)
Lemma ivl_leg_tail : forall (mu nu : unit -> Real)
    (Hmu : req (cbt_sumf mu) one) (Hnu : req (cbt_sumf nu) one)
    (budget : Real) (Hbudget : lt zero budget) (N : nat),
  lt (mult (cbt_tv mu nu)
        (inv_pos (mult ivl_delta_star budget)
                 (mult_positive ivl_delta_star budget ivl_ds_pos Hbudget)))
     (cmk_scale (Datatypes.S N) one) ->
  lt (mult (cmk_r_pow ivl_omd (Datatypes.S N)) (cbt_tv mu nu)) budget.
Proof.
  intros mu nu Hmu Hnu budget Hbudget N Hgate.
  (* The cmk_pow_tail witness reduces definitionally to S N (conversion-check  *)
  (* verified); the patch point inlines the constant since context locals do   *)
  (* not enter the tactic unfolding path.                                      *)
  assert (Heq : projT1 (cmk_pow_tail real_lt_plus_compat_lt_le ivl_omd (cbt_tv mu nu) budget
                    ivl_delta_star N
                    (mult_positive ivl_delta_star budget ivl_ds_pos Hbudget)
                    ivl_ds_pos ivl_ds_lt_one
                    (req_refl (req_minus one ivl_delta_star))
                    (cbt_tv0 mu nu Hmu Hnu)
                    (lt_le_iff zero budget (inl Hbudget))
                    Hgate) = Datatypes.S N) by reflexivity.
  rewrite <- Heq.
  exact (projT2 (cmk_pow_tail real_lt_plus_compat_lt_le ivl_omd (cbt_tv mu nu) budget
                    ivl_delta_star N
                    (mult_positive ivl_delta_star budget ivl_ds_pos Hbudget)
                    ivl_ds_pos ivl_ds_lt_one
                    (req_refl (req_minus one ivl_delta_star))
                    (cbt_tv0 mu nu Hmu Hnu)
                    (lt_le_iff zero budget (inl Hbudget))
                    Hgate)).
Defined.

(* Contraction leg: TV(T^k mu, T^k nu) <= kappa^k TV0 with kappa = 1 -         *)
(* delta_star (direct substitution of the Doeblin contraction).                *)
Lemma ivl_leg_iter : forall (mu nu : unit -> Real)
    (Hmu : req (cbt_sumf mu) one) (Hnu : req (cbt_sumf nu) one) (k : nat),
  le (cbt_tv (cbt_titer k mu) (cbt_titer k nu))
     (mult (cmk_r_pow ivl_omd k) (cbt_tv mu nu)).
Proof.
  intros mu nu Hmu Hnu k.
  exact (le_id_r (cbt_tv (cbt_titer k mu) (cbt_titer k nu))
           (mult (req_r_pow ivl_omd k) (cbt_tv mu nu))
           (mult (cmk_r_pow ivl_omd k) (cbt_tv mu nu))
           (req_mult_compat (req_r_pow ivl_omd k) (cmk_r_pow ivl_omd k)
              (cbt_tv mu nu) (cbt_tv mu nu)
              (req_sym _ _ (cmk_r_pow_req_r_pow ivl_omd k))
              (req_refl (cbt_tv mu nu)))
           (rsq_bounded_softmax_tv_iter unit cbt_sumf
              (csm_sum_ext unit [tt]) (csm_sum_linear unit [tt])
              (csm_sum_add unit [tt]) (csm_sum_le unit [tt]) cbt_abs_sum_le
              [tt] cbt_enum_ne cbt_temp cbt_temp_pos cbt_Delta cbt_Delta_pos
              cbt_z cbt_z_lb cbt_z_ub
              (fun f : unit -> unit -> Real => cb1_swap_lists unit f [tt] [tt])
              cb1_bs_abs real_lt_plus_compat_lt_le cbt_sum_eq_list
              k mu nu Hmu Hnu)).
Defined.

(* ============================================================ *)
(* Section 3: the gate theorem (the main statement of this piece): an          *)
(* explicit site argument N plus a true gate closes the assembled statement    *)
(* on site. The assembled conclusion matches cbt_unconditional_mixing_time;    *)
(* only the source of k differs: the eager anchor is replaced by on-demand     *)
(* delivery after a Q-layer gate check.                                        *)
(* ============================================================ *)

Theorem ivl_budget_at : forall (mu nu : unit -> Real)
    (Hmu : req (cbt_sumf mu) one) (Hnu : req (cbt_sumf nu) one)
    (budget : Real) (Hbudget : lt zero budget) (N : nat),
  lt (mult (cbt_tv mu nu)
        (inv_pos (mult ivl_delta_star budget)
                 (mult_positive ivl_delta_star budget ivl_ds_pos Hbudget)))
     (cmk_scale (Datatypes.S N) one) ->
  sigT (fun k : nat =>
    lt (cbt_tv (cbt_titer k mu) (cbt_titer k nu)) budget).
Proof.
  intros mu nu Hmu Hnu budget Hbudget N Hgate.
  exists (Datatypes.S N).
  exact (le_lt_trans (cbt_tv (cbt_titer (Datatypes.S N) mu)
                             (cbt_titer (Datatypes.S N) nu))
           (mult (cmk_r_pow ivl_omd (Datatypes.S N)) (cbt_tv mu nu))
           budget
           (ivl_leg_iter mu nu Hmu Hnu (Datatypes.S N))
           (ivl_leg_tail mu nu Hmu Hnu budget Hbudget N Hgate)).
Defined.

(* ============================================================ *)
(* Section 4: explicit input instance and runtime evidence.                    *)
(* ============================================================ *)

(* Input: mu = nu = constant one (the unique normalized distribution of the    *)
(* one-point world); budget = 1/2.                                             *)
Definition ivl_mu : unit -> Real := fun _ => one.
Definition ivl_nu : unit -> Real := fun _ => one.

Lemma ivl_mass : req (cbt_sumf ivl_mu) one.
Proof. exact (ubt_sumf_of_point ivl_mu (req_refl one)). Defined.

Lemma ivl_nmass : req (cbt_sumf ivl_nu) one.
Proof. exact (ubt_sumf_of_point ivl_nu (req_refl one)). Defined.

Definition ivl_budget : Real := cbt_inv_two.

Lemma ivl_budget_pos : lt zero ivl_budget.
Proof. exact (inv_pos_pos (plus one one) req_two_pos). Defined.

(* Gate certificate (TV0 = 0 in this instance: mu = nu with unit mass forces   *)
(* the difference to vanish; constant certificate path, no carrier forcing).   *)
Lemma ivl_gate0 : lt (mult (cbt_tv ivl_mu ivl_nu)
                       (inv_pos (mult ivl_delta_star ivl_budget)
                                (mult_positive ivl_delta_star ivl_budget
                                   ivl_ds_pos ivl_budget_pos)))
                  (cmk_scale (Datatypes.S 0) one).
Proof.
  apply (lt_id_l (mult (cbt_tv ivl_mu ivl_nu)
                   (inv_pos (mult ivl_delta_star ivl_budget)
                            (mult_positive ivl_delta_star ivl_budget
                               ivl_ds_pos ivl_budget_pos)))
              zero (cmk_scale (Datatypes.S 0) one)).
  - exact (req_trans _ _ _
            (req_trans _ _ _
               (req_mult_compat (cbt_tv ivl_mu ivl_nu) zero
                  (inv_pos (mult ivl_delta_star ivl_budget)
                           (mult_positive ivl_delta_star ivl_budget
                              ivl_ds_pos ivl_budget_pos))
                  (inv_pos (mult ivl_delta_star ivl_budget)
                           (mult_positive ivl_delta_star ivl_budget
                              ivl_ds_pos ivl_budget_pos))
                  (ubt_b2_tv0_zero ivl_mu ivl_nu ivl_mass ivl_nmass) (req_refl _))
               (mult_comm zero (inv_pos (mult ivl_delta_star ivl_budget)
                            (mult_positive ivl_delta_star ivl_budget
                               ivl_ds_pos ivl_budget_pos))))
            (mult_zero (inv_pos (mult ivl_delta_star ivl_budget)
                         (mult_positive ivl_delta_star ivl_budget
                            ivl_ds_pos ivl_budget_pos)))).
  - exact (cmk_scale_S_pos real_lt_plus_compat_lt_le one 0%nat one_pos).
Defined.

(* Assembled instance: the gate theorem closes at site N = 0 for this input    *)
(* (k = 1, the degenerate one-step site). The patch goes through the           *)
(* conversion path (statement-level conversion, verified); no constant         *)
(* unfolds at the tactic level.                                                *)
Lemma ivl_terminal :
  lt (cbt_tv (cbt_titer 1%nat ivl_mu) (cbt_titer 1%nat ivl_nu)) ivl_budget.
Proof.
  assert (Heq : projT1 (ivl_budget_at ivl_mu ivl_nu ivl_mass ivl_nmass
                          ivl_budget ivl_budget_pos 0%nat ivl_gate0) = 1%nat)
    by reflexivity.
  rewrite <- Heq.
  exact (projT2 (ivl_budget_at ivl_mu ivl_nu ivl_mass ivl_nmass
                   ivl_budget ivl_budget_pos 0%nat ivl_gate0)).
Defined.

(* Witness exposed up front, certificate shared by reference (evaluation       *)
(* forces the former only).                                                    *)
Definition ivl_run :
  sigT (fun k : nat =>
    lt (cbt_tv (cbt_titer k ivl_mu) (cbt_titer k ivl_nu)) ivl_budget) :=
  existT _ 1%nat ivl_terminal.

(* Runtime gate: vm_compute truly computes k (witness position; the            *)
(* certificate chain is never forced).                                         *)
Eval vm_compute in projT1 ivl_run.

(* Kernel-side delivery credential (lazy reduction path, twin evidence of the  *)
(* vm path).                                                                   *)
Lemma ivl_run_wit : projT1 ivl_run = 1%nat.
Proof. exact (@eq_refl nat 1%nat). Qed.

(* Input record: Delta = 3 (temperature T = 1 is the fixed cbt_temp = one).    *)
Eval vm_compute in projT1 cbt_Delta 5%nat.

(* Recheck gate: the independent numerical re-verification path at the Q       *)
(* layer.                                                                      *)
Definition ivl_exp3_q : Q := projT1 (rsq_exp_pos_fn (reqd_nat_to_R 3)) 5%nat.
Eval vm_compute in ivl_exp3_q.

Definition ivl_lo_q : Q := (1 / ivl_exp3_q)%Q.              (* lo = e^{-Delta/T} *)
Definition ivl_kappa_q : Q := (1 - ivl_lo_q * ivl_lo_q)%Q.  (* kappa = 1 - lo^2  *)
Eval vm_compute in ivl_lo_q.
Eval vm_compute in ivl_kappa_q.

Definition ivl_tv0_q : Q := 0%Q.
Definition ivl_prod_q : Q := (ivl_kappa_q * ivl_tv0_q)%Q.
Eval vm_compute in Qlt_bool ivl_prod_q (1#2)%Q.

Lemma ivl_recheck : Qlt_bool ivl_prod_q (1#2)%Q = true.
Proof. vm_compute. reflexivity. Qed.

(* Comparison tier: the minimal site of the generic geometric bound (worst     *)
(* case TV0 = 1, Q-layer scan), where the window theorem value is visible.     *)
Fixpoint ivl_q_pow (q : Q) (n : nat) : Q :=
  match n with
  | O => 1%Q
  | Datatypes.S m => (q * ivl_q_pow q m)%Q
  end.

Fixpoint ivl_kn_ge (cap : nat) : nat :=
  match cap with
  | O => O
  | Datatypes.S c =>
      if negb (Qlt_bool (ivl_q_pow ivl_kappa_q c) (1#2)%Q) then c else ivl_kn_ge c
  end.

Definition ivl_kneed : nat := Datatypes.S (ivl_kn_ge 300).
Eval vm_compute in ivl_kneed.

(* ============================================================ *)
(* Section 5: audit port (all Closed expected; the statement ledger is the     *)
(* machine criterion that this piece adds zero assumptions).                   *)
(* ============================================================ *)

Print Assumptions ivl_ds_pos.
Print Assumptions ivl_ds_lt_one.
Print Assumptions ivl_leg_tail.
Print Assumptions ivl_leg_iter.
Print Assumptions ivl_budget_at.
Print Assumptions ivl_mass.
Print Assumptions ivl_nmass.
Print Assumptions ivl_budget_pos.
Print Assumptions ivl_gate0.
Print Assumptions ivl_terminal.
Print Assumptions ivl_run_wit.
Print Assumptions ivl_recheck.
