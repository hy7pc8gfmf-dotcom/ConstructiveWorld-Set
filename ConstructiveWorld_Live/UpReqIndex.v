(* ========================================================================= *)
(* Module   : UpReqIndex                                                     *)
(* Mission. Machine-verifiable registry of the library's .v modules as Set-  *)
(*            level data entries: each entry records a file name, a measured *)
(*            declaration/Qed count, an audit day, and a HEAD keyword or     *)
(*            note string; equation lemmas mechanically reconcile every      *)
(*            list fold against its summary literal at compile time. Faces:  *)
(*            idx_ universe registry, af_ active-face ledger, lg_ structural *)
(*            groups, ng_ new-green registration, plus summary constants.    *)
(* Dependencies. Stdlib only (Ascii, String); this index layer Requires no   *)
(*            indexed module, so it stays decoupled from the whole tree.     *)
(* References. Main source UpReqIndex.v (ConstructiveWorld-Main), washed to  *)
(*            this landing form; form follows NsepBudgetVerify.v.            *)
(* Constructivity. All statement faces are Set-carried: four Set records     *)
(*            over nat/string/bool, and eq-lemmas between nat literals and   *)
(*            list folds. The lemmas are pure Prop equality bridges closed   *)
(*            by reflexivity or structural induction, hence Qed; every       *)
(*            Definition face stays transparent term notation. Zero axioms,  *)
(*            zero admits, zero classical logic; proof bodies use only       *)
(*            unfold/change/rewrite/reflexivity/induction. Three free-text   *)
(*            metadata strings ASCII-normalized (em-dash, Greek beta).       *)
(* Build. rocq c -native-compiler no -q -Q <Live tree root> ""               *)
(*            UpReqIndex.v (single shot, this directory as workdir); the     *)
(*            tail section prints one assumption audit per lemma.            *)
(* ========================================================================= *)

From Stdlib Require Import Ascii String.

(* ---- Section 1: migration-universe registry: idx_ entries, summary ---- *)
(* ---- constants, and the reconciliation lemmas over them            ---- *)

Record ReqModule : Set := MkReqModule
  { rm_name     : string   (* indexed module file name *)
  ; rm_decl_cnt : nat      (* measured top-level declaration count *)
  ; rm_gate_day : nat      (* audit confirmation day yyyymmdd *)
  ; rm_head_kw  : string   (* HEAD keyword string, used by acceptance grep *)
  ; rm_in_uni   : bool     (* membership flag of the 734-row migration universe *)
  }.
Fixpoint cnt_mod (l : list ReqModule) : nat :=
  match l with
  | nil => 0
  | cons _ tl => S (cnt_mod tl)
  end.
Fixpoint sum_cnt (l : list ReqModule) : nat :=
  match l with
  | nil => 0
  | cons m tl => plus (rm_decl_cnt m) (sum_cnt tl)
  end.
Definition idx_UpSigMigrate : ReqModule :=
  MkReqModule "UpSigMigrate.v" 13 20260909 "req_attention_is_gibbs_temp" true.
Definition idx_UpSigMigrate2 : ReqModule :=
  MkReqModule "UpSigMigrate2.v" 49 20260909 "a_rlhf_suboptimality_gap" true.
Definition idx_UpReqAlgebra : ReqModule :=
  MkReqModule "UpReqAlgebra.v" 63 20260909 "req_plus_zero_r" true.
Definition idx_UpReqDist : ReqModule :=
  MkReqModule "UpReqDist.v" 91 20260909 "reqd_le_of_req" true.
Definition idx_UpReqTempEntropy : ReqModule :=
  MkReqModule "UpReqTempEntropy.v" 14 20260909 "req_temp_energy_dual_closed" true.
Definition idx_UpReqAlign : ReqModule :=
  MkReqModule "UpReqAlign.v" 42 20260909 "req_pi_star_pos" true.
Definition idx_UpReqAlign2 : ReqModule :=
  MkReqModule "UpReqAlign2.v" 40 20260909 "req2_boltzmann_factor_bridge" true.
Definition idx_UpReqAlign3 : ReqModule :=
  MkReqModule "UpReqAlign3.v" 76 20260909 "r2_t13_collapse" true.
Definition idx_UpReqAlignRestA : ReqModule :=
  MkReqModule "UpReqAlignRestA.v" 23 20260909 "ralt_dpo_pair_loss_at_star" true.
Definition idx_UpReqU2 : ReqModule :=
  MkReqModule "UpReqU2.v" 20 20260909 "req_u2_fixed_point_unique" true.
Definition idx_UpReqPPO : ReqModule :=
  MkReqModule "UpReqPPO.v" 26 20260910 "rppo_align_objective_decomp" true.
Definition idx_UpReqSampling : ReqModule :=
  MkReqModule "UpReqSampling.v" 43 20260909 "u_tv_contraction" true.
Definition idx_UpReqAttnGibbs : ReqModule :=
  MkReqModule "UpReqAttnGibbs.v" 65 20260910 "ag_topk_tv_identity_strict" true.
Definition idx_UpReqAttnIter : ReqModule :=
  MkReqModule "UpReqAttnIter.v" 31 20260909 "agq_iterate_converges" true.
Definition idx_UpEntropyGainReq : ReqModule :=
  MkReqModule "UpEntropyGainReq.v" 10 20260909 "req_second_law_quant" true.
Definition idx_UpEvictIdReq : ReqModule :=
  MkReqModule "UpEvictIdReq.v" 13 20260909 "req_eviction_partition_le_full_exact" true.
Definition idx_UpReqAlignRestB : ReqModule :=
  MkReqModule "UpReqAlignRestB.v" 55 20260909 "rls_kernel_norm_gen" true.
Definition idx_UpReqSLM : ReqModule :=
  MkReqModule "UpReqSLM.v" 41 20260909 "req_markov_relative" true.
Definition idx_UpReqCauchy : ReqModule :=
  MkReqModule "UpReqCauchy.v" 48 20260909 "req_attractor_converges_unique_truth" true.
Definition idx_UpReqMinPAntitone : ReqModule :=
  MkReqModule "UpReqMinPAntitone.v" 5 20260909 "req_minp_dropped_mass_p_monotone" true.
Definition idx_UpReqOrderArgmin : ReqModule :=
  MkReqModule "UpReqOrderArgmin.v" 7 20260909 "req_pick_best_is_minimal" true.
Definition idx_UpReqPCT : ReqModule :=
  MkReqModule "UpReqPCT.v" 2 20260909 "req_pct_truth_is_global_min" true.
Definition idx_UpReqDpoLoss : ReqModule :=
  MkReqModule "UpReqDpoLoss.v" 6 20260909 "rdl_dpo_total_loss_at_star" true.
Definition idx_UpFirewallReq : ReqModule :=
  MkReqModule "UpFirewallReq.v" 9 20260909 "req_recovery_entropy_gain_alt" true.
Definition idx_UpAlignIdReq : ReqModule :=
  MkReqModule "UpAlignIdReq.v" 8 20260909 "policy_gap_backward_kl_exact" true.
Definition idx_UpPredRelaxReq : ReqModule :=
  MkReqModule "UpPredRelaxReq.v" 6 20260909 "total_loss_multi_epoch_decreasing" true.
Definition idx_UpReqMisc5 : ReqModule :=
  MkReqModule "UpReqMisc5.v" 35 20260909 "req_dpo_gradient_alt" true.
Definition idx_UpReqMisc5B : ReqModule :=
  MkReqModule "UpReqMisc5B.v" 20 20260909 "req_mv_vec_diff_decomp" true.
Definition idx_UpReqRDF : ReqModule :=
  MkReqModule "UpReqRDF.v" 47 20260909 "req_rdf_mv_vec_compose" true.
Definition idx_UpReqFEPAttn : ReqModule :=
  MkReqModule "UpReqFEPAttn.v" 16 20260909 "req_free_energy_softmax_eq_neg_T_logZ" true.
Definition idx_UpDebtSqrtAbsReq : ReqModule :=
  MkReqModule "UpDebtSqrtAbsReq.v" 6 20260909 "req_sqrt_one_abstract" true.
Definition idx_UpReqPPOPlain : ReqModule :=
  MkReqModule "UpReqPPOPlain.v" 14 20260910 "rpl_ppo_clipped_improvement" true.
Definition idx_UpAuditBridge : ReqModule :=
  MkReqModule "UpAuditBridge.v" 28 20260909 "real_minp_projection_eps" false.
Definition idx_UpRealLeB : ReqModule :=
  MkReqModule "UpRealLeB.v" 30 20260909 "real_le_closure_b" false.
Definition idx_UpRealLeB2 : ReqModule :=
  MkReqModule "UpRealLeB2.v" 8 20260909 "real_db_breaking_bound_B" false.
Definition idx_UpReqMinPProjB : ReqModule :=
  MkReqModule "UpReqMinPProjB.v" 7 20260910 "real_minp_projection_eps_B" false.
Definition idx_UpRealLeB3 : ReqModule :=
  MkReqModule "UpRealLeB3.v" 8 20260910 "leb3_le_b_opp_rev" false.
Definition idx_UpReqPPOB : ReqModule :=
  MkReqModule "UpReqPPOB.v" 2 20260910 "real_ppo_conservative_B_full" false.
Definition idx_UpReqSumB : ReqModule :=
  MkReqModule "UpReqSumB.v" 3 20260910 "sumb_list_sum_le_b" false.
Definition ReqModuleList : list ReqModule :=
  cons idx_UpSigMigrate
  (cons idx_UpSigMigrate2
  (cons idx_UpReqAlgebra
  (cons idx_UpReqDist
  (cons idx_UpReqTempEntropy
  (cons idx_UpReqAlign
  (cons idx_UpReqAlign2
  (cons idx_UpReqAlign3
  (cons idx_UpReqAlignRestA
  (cons idx_UpReqU2
  (cons idx_UpReqPPO
  (cons idx_UpReqSampling
  (cons idx_UpReqAttnGibbs
  (cons idx_UpReqAttnIter
  (cons idx_UpEntropyGainReq
  (cons idx_UpEvictIdReq
  (cons idx_UpReqAlignRestB
  (cons idx_UpReqSLM
  (cons idx_UpReqCauchy
  (cons idx_UpReqMinPAntitone
  (cons idx_UpReqOrderArgmin
  (cons idx_UpReqPCT
  (cons idx_UpReqDpoLoss
  (cons idx_UpFirewallReq
  (cons idx_UpAlignIdReq
  (cons idx_UpPredRelaxReq
  (cons idx_UpAuditBridge
  (cons idx_UpRealLeB
  (cons idx_UpRealLeB2
  (cons idx_UpReqMisc5
  (cons idx_UpReqMisc5B
  (cons idx_UpReqRDF
  (cons idx_UpReqFEPAttn
  (cons idx_UpDebtSqrtAbsReq
  (cons idx_UpReqPPOPlain
  (cons idx_UpReqMinPProjB
  (cons idx_UpRealLeB3
  (cons idx_UpReqPPOB
  (cons idx_UpReqSumB nil)))))))))))))))))))))))))))))))))))))).
Definition DeliveredModules : nat := 32.
Definition ExtraModules     : nat := 7.
Definition TotalModules     : nat := 39.
Definition DeliveredItems : nat := 1030.
Definition UniverseItems  : nat := 944.
Definition UniverseTotal          : nat := 734.
Definition UniverseDeliveredRows  : nat := 670.
Definition UniverseInFlightRows   : nat := 0.
Definition UniverseFrozenRows     : nat := 64.
Definition UniverseSuspendedRows  : nat := 0.
Definition UniverseUnclaimedRows  : nat := 0.
Definition LastAuditDay           : nat := 20260910.
Lemma cnt_mod_length : forall l : list ReqModule, cnt_mod l = Datatypes.length l.
Proof.
  induction l as [| m tl IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.
Lemma minus_absorb_r : forall n m : nat, minus (plus n m) m = n.
Proof.
  intros n m. induction m as [| m IH].
  - rewrite <- (plus_n_O n). destruct n; reflexivity.
  - rewrite <- (plus_n_Sm n m). simpl. exact IH.
Qed.
Lemma TotalModules_matches : TotalModules = cnt_mod ReqModuleList.
Proof.
  unfold TotalModules.
  rewrite (cnt_mod_length ReqModuleList).
  reflexivity.
Qed.
Lemma DeliveredItems_matches : DeliveredItems = sum_cnt ReqModuleList.
Proof. reflexivity. Qed.
Lemma DeliveredModules_matches : DeliveredModules = minus TotalModules ExtraModules.
Proof.
  unfold DeliveredModules, TotalModules, ExtraModules.
  change 39 with (plus 32 7).
  rewrite (minus_absorb_r 32 7).
  reflexivity.
Qed.
Lemma UniverseItems_matches :
  UniverseItems = minus
    (minus
    (minus
    (minus
    (minus
    (minus
    (minus DeliveredItems (rm_decl_cnt idx_UpRealLeB))
           (rm_decl_cnt idx_UpAuditBridge))
    (rm_decl_cnt idx_UpRealLeB2))
    (rm_decl_cnt idx_UpReqMinPProjB))
    (rm_decl_cnt idx_UpRealLeB3))
    (rm_decl_cnt idx_UpReqPPOB))
    (rm_decl_cnt idx_UpReqSumB).
Proof.
  unfold UniverseItems.
  change (rm_decl_cnt idx_UpRealLeB) with 30.
  change (rm_decl_cnt idx_UpAuditBridge) with 28.
  change (rm_decl_cnt idx_UpRealLeB2) with 8.
  change (rm_decl_cnt idx_UpReqMinPProjB) with 7.
  change (rm_decl_cnt idx_UpRealLeB3) with 8.
  change (rm_decl_cnt idx_UpReqPPOB) with 2.
  change (rm_decl_cnt idx_UpReqSumB) with 3.
  reflexivity.
Qed.
Lemma Universe_splits : UniverseTotal
  = plus (plus (plus (plus UniverseDeliveredRows UniverseInFlightRows)
                   UniverseFrozenRows)
         UniverseSuspendedRows)
  UniverseUnclaimedRows.
Proof.
  unfold UniverseTotal, UniverseDeliveredRows, UniverseInFlightRows,
         UniverseFrozenRows, UniverseSuspendedRows, UniverseUnclaimedRows.
  repeat rewrite <- plus_n_O.
  reflexivity.
Qed.
(* ---- Section 2: active-face ledger: af_ entries and its fold lemma ---- *)

Record AttnFace : Set := MkAttnFace
  { af_name : string   (* main-face file name *)
  ; af_qed  : nat      (* token-level Qed count after comment stripping *)
  ; af_day  : nat      (* measurement day yyyymmdd *)
  }.
Fixpoint cnt_af (l : list AttnFace) : nat :=
  match l with
  | nil => 0
  | cons _ tl => S (cnt_af tl)
  end.
Fixpoint sum_af (l : list AttnFace) : nat :=
  match l with
  | nil => 0
  | cons m tl => plus (af_qed m) (sum_af tl)
  end.
Definition af_AttnDoeblin : AttnFace := MkAttnFace "AttnDoeblin.v" 42 20260911.
Definition af_AttnHardLimit : AttnFace := MkAttnFace "AttnHardLimit.v" 40 20260911.
Definition af_AttnHardLimit218 : AttnFace := MkAttnFace "AttnHardLimit218.v" 39 20260911.
Definition af_AttnSqrt : AttnFace := MkAttnFace "AttnSqrt.v" 12 20260911.
Definition af_CW220_Extensions : AttnFace := MkAttnFace "CW220_Extensions.v" 552 20260911.
Definition af_CW_ConstructiveWorld_220 : AttnFace := MkAttnFace "CW_ConstructiveWorld_220.v" 3688 20260911.
Definition af_ConstructiveWorld_215 : AttnFace := MkAttnFace "ConstructiveWorld-215.v" 2966 20260911.
Definition af_ConstructiveWorld_217 : AttnFace := MkAttnFace "ConstructiveWorld-217.v" 3056 20260911.
Definition af_ConstructiveWorld_218 : AttnFace := MkAttnFace "ConstructiveWorld-218.v" 3073 20260911.
Definition af_ConstructiveWorld_219 : AttnFace := MkAttnFace "ConstructiveWorld-219.v" 3136 20260911.
Definition af_ConstructiveWorld : AttnFace := MkAttnFace "ConstructiveWorld.v" 2966 20260911.
Definition af_UpAlignId : AttnFace := MkAttnFace "UpAlignId.v" 6 20260911.
Definition af_UpAlignIdReq : AttnFace := MkAttnFace "UpAlignIdReq.v" 8 20260911.
Definition af_UpArchAttn : AttnFace := MkAttnFace "UpArchAttn.v" 5 20260911.
Definition af_UpAuditBridge : AttnFace := MkAttnFace "UpAuditBridge.v" 28 20260911.
Definition af_UpBudgetReal : AttnFace := MkAttnFace "UpBudgetReal.v" 20 20260911.
Definition af_UpCLQuery : AttnFace := MkAttnFace "UpCLQuery.v" 22 20260911.
Definition af_UpCS : AttnFace := MkAttnFace "UpCS.v" 16 20260911.
Definition af_UpConstitution : AttnFace := MkAttnFace "UpConstitution.v" 37 20260911.
Definition af_UpDPOLip : AttnFace := MkAttnFace "UpDPOLip.v" 14 20260911.
Definition af_UpDebtDual : AttnFace := MkAttnFace "UpDebtDual.v" 10 20260911.
Definition af_UpDebtGibbsT : AttnFace := MkAttnFace "UpDebtGibbsT.v" 5 20260911.
Definition af_UpDebtSqrtAbs : AttnFace := MkAttnFace "UpDebtSqrtAbs.v" 6 20260911.
Definition af_UpDebtSqrtAbsReq : AttnFace := MkAttnFace "UpDebtSqrtAbsReq.v" 6 20260911.
Definition af_UpDissip : AttnFace := MkAttnFace "UpDissip.v" 38 20260911.
Definition af_UpEntropyGain : AttnFace := MkAttnFace "UpEntropyGain.v" 10 20260911.
Definition af_UpEntropyGainReq : AttnFace := MkAttnFace "UpEntropyGainReq.v" 10 20260911.
Definition af_UpEvictId : AttnFace := MkAttnFace "UpEvictId.v" 14 20260911.
Definition af_UpEvictIdReq : AttnFace := MkAttnFace "UpEvictIdReq.v" 13 20260911.
Definition af_UpExtras : AttnFace := MkAttnFace "UpExtras.v" 8 20260911.
Definition af_UpFEP : AttnFace := MkAttnFace "UpFEP.v" 5 20260911.
Definition af_UpFirewall : AttnFace := MkAttnFace "UpFirewall.v" 9 20260911.
Definition af_UpFirewallReq : AttnFace := MkAttnFace "UpFirewallReq.v" 9 20260911.
Definition af_UpGRPO : AttnFace := MkAttnFace "UpGRPO.v" 27 20260911.
Definition af_UpGeomB : AttnFace := MkAttnFace "UpGeomB.v" 16 20260911.
Definition af_UpHlogZ : AttnFace := MkAttnFace "UpHlogZ.v" 4 20260911.
Definition af_UpIDL : AttnFace := MkAttnFace "UpIDL.v" 64 20260911.
Definition af_UpIDL_P2 : AttnFace := MkAttnFace "UpIDL_P2.v" 63 20260911.
Definition af_UpKVDrift : AttnFace := MkAttnFace "UpKVDrift.v" 60 20260911.
Definition af_UpKVDrift_P2 : AttnFace := MkAttnFace "UpKVDrift_P2.v" 60 20260911.
Definition af_UpKVEv : AttnFace := MkAttnFace "UpKVEv.v" 11 20260911.
Definition af_UpLoeb : AttnFace := MkAttnFace "UpLoeb.v" 38 20260911.
Definition af_UpLoebD2 : AttnFace := MkAttnFace "UpLoebD2.v" 22 20260911.
Definition af_UpLogMono : AttnFace := MkAttnFace "UpLogMono.v" 4 20260911.
Definition af_UpMinP : AttnFace := MkAttnFace "UpMinP.v" 31 20260911.
Definition af_UpPLA : AttnFace := MkAttnFace "UpPLA.v" 16 20260911.
Definition af_UpPPO : AttnFace := MkAttnFace "UpPPO.v" 5 20260911.
Definition af_UpPredRelax : AttnFace := MkAttnFace "UpPredRelax.v" 6 20260911.
Definition af_UpPredRelaxReq : AttnFace := MkAttnFace "UpPredRelaxReq.v" 6 20260911.
Definition af_UpProj : AttnFace := MkAttnFace "UpProj.v" 32 20260911.
Definition af_UpProjBPC : AttnFace := MkAttnFace "UpProjBPC.v" 17 20260911.
Definition af_UpQKBound : AttnFace := MkAttnFace "UpQKBound.v" 59 20260911.
Definition af_UpRealLeB : AttnFace := MkAttnFace "UpRealLeB.v" 30 20260911.
Definition af_UpRealLeB2 : AttnFace := MkAttnFace "UpRealLeB2.v" 8 20260911.
Definition af_UpRealLeB3 : AttnFace := MkAttnFace "UpRealLeB3.v" 8 20260911.
Definition af_UpRecast : AttnFace := MkAttnFace "UpRecast.v" 50 20260911.
Definition af_UpRefuted : AttnFace := MkAttnFace "UpRefuted.v" 48 20260911.
Definition af_UpReqAlgebra : AttnFace := MkAttnFace "UpReqAlgebra.v" 63 20260911.
Definition af_UpReqAlign : AttnFace := MkAttnFace "UpReqAlign.v" 42 20260911.
Definition af_UpReqAlign2 : AttnFace := MkAttnFace "UpReqAlign2.v" 40 20260911.
Definition af_UpReqAlign3 : AttnFace := MkAttnFace "UpReqAlign3.v" 76 20260911.
Definition af_UpReqAlignRest : AttnFace := MkAttnFace "UpReqAlignRest.v" 16 20260911.
Definition af_UpReqAlignRestA : AttnFace := MkAttnFace "UpReqAlignRestA.v" 23 20260911.
Definition af_UpReqAlignRestB : AttnFace := MkAttnFace "UpReqAlignRestB.v" 55 20260911.
Definition af_UpReqAttnGibbs : AttnFace := MkAttnFace "UpReqAttnGibbs.v" 65 20260911.
Definition af_UpReqAttnIter : AttnFace := MkAttnFace "UpReqAttnIter.v" 31 20260911.
Definition af_UpReqBoltzDirect : AttnFace := MkAttnFace "UpReqBoltzDirect.v" 8 20260911.
Definition af_UpReqBranchPos : AttnFace := MkAttnFace "UpReqBranchPos.v" 8 20260911.
Definition af_UpReqCauchy : AttnFace := MkAttnFace "UpReqCauchy.v" 48 20260911.
Definition af_UpReqDist : AttnFace := MkAttnFace "UpReqDist.v" 89 20260911.
Definition af_UpReqDpoLoss : AttnFace := MkAttnFace "UpReqDpoLoss.v" 6 20260911.
Definition af_UpReqFEPAttn : AttnFace := MkAttnFace "UpReqFEPAttn.v" 16 20260911.
Definition af_UpReqGeomD : AttnFace := MkAttnFace "UpReqGeomD.v" 19 20260911.
Definition af_UpReqGeomIter : AttnFace := MkAttnFace "UpReqGeomIter.v" 16 20260911.
Definition af_UpReqGibbsE : AttnFace := MkAttnFace "UpReqGibbsE.v" 15 20260911.
Definition af_UpReqGibbsE2 : AttnFace := MkAttnFace "UpReqGibbsE2.v" 13 20260911.
Definition af_UpReqHlogZD : AttnFace := MkAttnFace "UpReqHlogZD.v" 11 20260911.
Definition af_UpReqIndex : AttnFace := MkAttnFace "UpReqIndex.v" 27 20260911.
Definition af_UpReqJensen : AttnFace := MkAttnFace "UpReqJensen.v" 12 20260911.
Definition af_UpReqKLCvx : AttnFace := MkAttnFace "UpReqKLCvx.v" 16 20260911.
Definition af_UpReqKLEnergy : AttnFace := MkAttnFace "UpReqKLEnergy.v" 14 20260911.
Definition af_UpReqKLStrict : AttnFace := MkAttnFace "UpReqKLStrict.v" 14 20260911.
Definition af_UpReqLatticeB : AttnFace := MkAttnFace "UpReqLatticeB.v" 11 20260911.
Definition af_UpReqLogCompD : AttnFace := MkAttnFace "UpReqLogCompD.v" 23 20260911.
Definition af_UpReqLogCompD2 : AttnFace := MkAttnFace "UpReqLogCompD2.v" 7 20260911.
Definition af_UpReqLogD : AttnFace := MkAttnFace "UpReqLogD.v" 10 20260911.
Definition af_UpReqLogLinD : AttnFace := MkAttnFace "UpReqLogLinD.v" 18 20260911.
Definition af_UpReqLogPrimD : AttnFace := MkAttnFace "UpReqLogPrimD.v" 18 20260911.
Definition af_UpReqLogRDF : AttnFace := MkAttnFace "UpReqLogRDF.v" 17 20260911.
Definition af_UpReqMinPAntitone : AttnFace := MkAttnFace "UpReqMinPAntitone.v" 5 20260911.
Definition af_UpReqMinPProjB : AttnFace := MkAttnFace "UpReqMinPProjB.v" 7 20260911.
Definition af_UpReqMisc5B : AttnFace := MkAttnFace "UpReqMisc5B.v" 20 20260911.
Definition af_UpReqOrderArgmin : AttnFace := MkAttnFace "UpReqOrderArgmin.v" 7 20260911.
Definition af_UpReqPCT : AttnFace := MkAttnFace "UpReqPCT.v" 2 20260911.
Definition af_UpReqPPO : AttnFace := MkAttnFace "UpReqPPO.v" 25 20260911.
Definition af_UpReqPPOB : AttnFace := MkAttnFace "UpReqPPOB.v" 4 20260911.
Definition af_UpReqPPOGapB : AttnFace := MkAttnFace "UpReqPPOGapB.v" 8 20260911.
Definition af_UpReqPPOPlain : AttnFace := MkAttnFace "UpReqPPOPlain.v" 14 20260911.
Definition af_UpReqPowB : AttnFace := MkAttnFace "UpReqPowB.v" 10 20260911.
Definition af_UpReqRDF : AttnFace := MkAttnFace "UpReqRDF.v" 47 20260911.
Definition af_UpReqRealFEP : AttnFace := MkAttnFace "UpReqRealFEP.v" 11 20260911.
Definition af_UpReqSLM : AttnFace := MkAttnFace "UpReqSLM.v" 41 20260911.
Definition af_UpReqSampling : AttnFace := MkAttnFace "UpReqSampling.v" 43 20260911.
Definition af_UpReqSqPos : AttnFace := MkAttnFace "UpReqSqPos.v" 5 20260911.
Definition af_UpReqSqrtF : AttnFace := MkAttnFace "UpReqSqrtF.v" 27 20260911.
Definition af_UpReqSumB : AttnFace := MkAttnFace "UpReqSumB.v" 3 20260911.
Definition af_UpReqSumD : AttnFace := MkAttnFace "UpReqSumD.v" 27 20260911.
Definition af_UpReqTempEntropy : AttnFace := MkAttnFace "UpReqTempEntropy.v" 14 20260911.
Definition af_UpReqTempInterp : AttnFace := MkAttnFace "UpReqTempInterp.v" 11 20260911.
Definition af_UpReqU2 : AttnFace := MkAttnFace "UpReqU2.v" 20 20260911.
Definition af_UpReqZAuto : AttnFace := MkAttnFace "UpReqZAuto.v" 8 20260911.
Definition af_UpReqZPosD : AttnFace := MkAttnFace "UpReqZPosD.v" 6 20260911.
Definition af_UpReqZPosFinal : AttnFace := MkAttnFace "UpReqZPosFinal.v" 9 20260911.
Definition af_UpReqZPosI : AttnFace := MkAttnFace "UpReqZPosI.v" 6 20260911.
Definition af_UpReqZPosI2 : AttnFace := MkAttnFace "UpReqZPosI2.v" 15 20260911.
Definition af_UpSLM : AttnFace := MkAttnFace "UpSLM.v" 55 20260911.
Definition af_UpSigMigrate : AttnFace := MkAttnFace "UpSigMigrate.v" 13 20260911.
Definition af_UpSigMigrate2 : AttnFace := MkAttnFace "UpSigMigrate2.v" 49 20260911.
Definition af_UpStepKL : AttnFace := MkAttnFace "UpStepKL.v" 32 20260911.
Definition af_UpStepKLM3 : AttnFace := MkAttnFace "UpStepKLM3.v" 18 20260911.
Definition af_UpStopTime : AttnFace := MkAttnFace "UpStopTime.v" 45 20260911.
Definition af_UpTVDoeblin : AttnFace := MkAttnFace "UpTVDoeblin.v" 58 20260911.
Definition af_UpTVReal : AttnFace := MkAttnFace "UpTVReal.v" 33 20260911.
Definition af_UpTempWindow : AttnFace := MkAttnFace "UpTempWindow.v" 69 20260911.
Definition AttnFaceList : list AttnFace :=
  cons af_AttnDoeblin
  (cons af_AttnHardLimit
  (cons af_AttnHardLimit218
  (cons af_AttnSqrt
  (cons af_CW220_Extensions
  (cons af_CW_ConstructiveWorld_220
  (cons af_ConstructiveWorld_215
  (cons af_ConstructiveWorld_217
  (cons af_ConstructiveWorld_218
  (cons af_ConstructiveWorld_219
  (cons af_ConstructiveWorld
  (cons af_UpAlignId
  (cons af_UpAlignIdReq
  (cons af_UpArchAttn
  (cons af_UpAuditBridge
  (cons af_UpBudgetReal
  (cons af_UpCLQuery
  (cons af_UpCS
  (cons af_UpConstitution
  (cons af_UpDPOLip
  (cons af_UpDebtDual
  (cons af_UpDebtGibbsT
  (cons af_UpDebtSqrtAbs
  (cons af_UpDebtSqrtAbsReq
  (cons af_UpDissip
  (cons af_UpEntropyGain
  (cons af_UpEntropyGainReq
  (cons af_UpEvictId
  (cons af_UpEvictIdReq
  (cons af_UpExtras
  (cons af_UpFEP
  (cons af_UpFirewall
  (cons af_UpFirewallReq
  (cons af_UpGRPO
  (cons af_UpGeomB
  (cons af_UpHlogZ
  (cons af_UpIDL
  (cons af_UpIDL_P2
  (cons af_UpKVDrift
  (cons af_UpKVDrift_P2
  (cons af_UpKVEv
  (cons af_UpLoeb
  (cons af_UpLoebD2
  (cons af_UpLogMono
  (cons af_UpMinP
  (cons af_UpPLA
  (cons af_UpPPO
  (cons af_UpPredRelax
  (cons af_UpPredRelaxReq
  (cons af_UpProj
  (cons af_UpProjBPC
  (cons af_UpQKBound
  (cons af_UpRealLeB
  (cons af_UpRealLeB2
  (cons af_UpRealLeB3
  (cons af_UpRecast
  (cons af_UpRefuted
  (cons af_UpReqAlgebra
  (cons af_UpReqAlign
  (cons af_UpReqAlign2
  (cons af_UpReqAlign3
  (cons af_UpReqAlignRest
  (cons af_UpReqAlignRestA
  (cons af_UpReqAlignRestB
  (cons af_UpReqAttnGibbs
  (cons af_UpReqAttnIter
  (cons af_UpReqBoltzDirect
  (cons af_UpReqBranchPos
  (cons af_UpReqCauchy
  (cons af_UpReqDist
  (cons af_UpReqDpoLoss
  (cons af_UpReqFEPAttn
  (cons af_UpReqGeomD
  (cons af_UpReqGeomIter
  (cons af_UpReqGibbsE
  (cons af_UpReqGibbsE2
  (cons af_UpReqHlogZD
  (cons af_UpReqIndex
  (cons af_UpReqJensen
  (cons af_UpReqKLCvx
  (cons af_UpReqKLEnergy
  (cons af_UpReqKLStrict
  (cons af_UpReqLatticeB
  (cons af_UpReqLogCompD
  (cons af_UpReqLogCompD2
  (cons af_UpReqLogD
  (cons af_UpReqLogLinD
  (cons af_UpReqLogPrimD
  (cons af_UpReqLogRDF
  (cons af_UpReqMinPAntitone
  (cons af_UpReqMinPProjB
  (cons af_UpReqMisc5B
  (cons af_UpReqOrderArgmin
  (cons af_UpReqPCT
  (cons af_UpReqPPO
  (cons af_UpReqPPOB
  (cons af_UpReqPPOGapB
  (cons af_UpReqPPOPlain
  (cons af_UpReqPowB
  (cons af_UpReqRDF
  (cons af_UpReqRealFEP
  (cons af_UpReqSLM
  (cons af_UpReqSampling
  (cons af_UpReqSqPos
  (cons af_UpReqSqrtF
  (cons af_UpReqSumB
  (cons af_UpReqSumD
  (cons af_UpReqTempEntropy
  (cons af_UpReqTempInterp
  (cons af_UpReqU2
  (cons af_UpReqZAuto
  (cons af_UpReqZPosD
  (cons af_UpReqZPosFinal
  (cons af_UpReqZPosI
  (cons af_UpReqZPosI2
  (cons af_UpSLM
  (cons af_UpSigMigrate
  (cons af_UpSigMigrate2
  (cons af_UpStepKL
  (cons af_UpStepKLM3
  (cons af_UpStopTime
  (cons af_UpTVDoeblin
  (cons af_UpTVReal
  (cons af_UpTempWindow nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Definition AttnFaceModules : nat := 124.
Definition AttnFaceItems   : nat := 22168.
Lemma AttnFaceModules_matches : AttnFaceModules = cnt_af AttnFaceList.
Proof. reflexivity. Qed.
Lemma AttnFaceItems_matches : AttnFaceItems = sum_af AttnFaceList.
Proof. reflexivity. Qed.
(* ---- Section 3: structural grouping ledger: lg_ entries and the ---- *)
(* ---- structural invariant lemmas                               ---- *)

Record LiveGroup : Set := MkLiveGroup
  { lg_name    : string   (* group / file / retired-piece name *)
  ; lg_kind    : nat      (* 1 = S-series split group, 2 = G-series merged *)
                          (* group, 3 = aggregate shell or extension, 0 = retired *)
  ; lg_members : nat      (* member Qed count (S) or legacy member count (G) *)
  ; lg_note    : string   (* topic / member name list / disposition note *)
  }.
Fixpoint cnt_lg (l : list LiveGroup) : nat :=
  match l with
  | nil => 0
  | cons _ tl => S (cnt_lg tl)
  end.
Fixpoint sum_lg (l : list LiveGroup) : nat :=
  match l with
  | nil => 0
  | cons g tl => plus (lg_members g) (sum_lg tl)
  end.
Definition lg_S01BaseRing : LiveGroup := MkLiveGroup "S01_BaseRing.v" 1 99 "BaseRing / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S02CauchyComplete : LiveGroup := MkLiveGroup "S02_CauchyComplete.v" 1 138 "CauchyComplete / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S03QExp : LiveGroup := MkLiveGroup "S03_QExp.v" 1 223 "QExp / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S04RealExpLogConv : LiveGroup := MkLiveGroup "S04_RealExpLogConv.v" 1 113 "RealExpLogConv / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S05AlignmentGRPO : LiveGroup := MkLiveGroup "S05_AlignmentGRPO.v" 1 141 "AlignmentGRPO / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S06DiffSamplingGibbs : LiveGroup := MkLiveGroup "S06_DiffSamplingGibbs.v" 1 240 "DiffSamplingGibbs / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S07RealSetoidExpLog : LiveGroup := MkLiveGroup "S07_RealSetoidExpLog.v" 1 275 "RealSetoidExpLog / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S08RealMainlineDPO : LiveGroup := MkLiveGroup "S08_RealMainlineDPO.v" 1 117 "RealMainlineDPO / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S09EntropyReal : LiveGroup := MkLiveGroup "S09_EntropyReal.v" 1 94 "EntropyReal / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S10KVQuantTrig : LiveGroup := MkLiveGroup "S10_KVQuantTrig.v" 1 432 "KVQuantTrig / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S11TP3B5 : LiveGroup := MkLiveGroup "S11_TP3B5.v" 1 410 "TP3B5 / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S12B5RecycleSF : LiveGroup := MkLiveGroup "S12_B5RecycleSF.v" 1 331 "B5RecycleSF / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S13NLiveAudit : LiveGroup := MkLiveGroup "S13_NLiveAudit.v" 1 192 "NLiveAudit / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S14B5BatchBlock : LiveGroup := MkLiveGroup "S14_B5BatchBlock.v" 1 259 "B5BatchBlock / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_S15TailFEPUp : LiveGroup := MkLiveGroup "S15_TailFEPUp.v" 1 73 "TailFEPUp / 219 split group; member cnt = stripped-comment Qed tokens".
Definition lg_G01 : LiveGroup := MkLiveGroup "G01_CoreMicro.v" 2 5 "members: UpHlogZ,UpExtras,UpFEP,UpLogMono,UpPPO".
Definition lg_G02 : LiveGroup := MkLiveGroup "G02_Debt.v" 2 3 "members: UpDebtSqrtAbs,UpDebtDual,UpDebtGibbsT".
Definition lg_G04 : LiveGroup := MkLiveGroup "G04_ProjFam.v" 2 4 "members: UpPLA,UpPredRelax,UpProj,UpProjBPC".
Definition lg_G05 : LiveGroup := MkLiveGroup "G05_LogSmall.v" 2 3 "members: UpReqLogD,UpReqLogLinD,UpReqLogPrimD".
Definition lg_G06 : LiveGroup := MkLiveGroup "G06_BForm.v" 2 4 "members: UpReqPPOB,UpReqSumB,UpReqMinPProjB,UpReqLatticeB".
Definition lg_G07 : LiveGroup := MkLiveGroup "G07_KLWall.v" 2 5 "members: UpReqKLCvx,UpReqPowB,UpReqJensen,UpReqKLStrict,UpReqKLEnergy".
Definition lg_G08 : LiveGroup := MkLiveGroup "G08_Gibbs.v" 2 3 "members: UpReqHlogZD,UpReqGibbsD,UpReqGibbsE2".
Definition lg_G09 : LiveGroup := MkLiveGroup "G09_MiscSmall.v" 2 4 "members: UpReqPCT,UpReqBoltzDirect,UpReqSqPos,UpReqOrderArgmin".
Definition lg_G10 : LiveGroup := MkLiveGroup "G10_LoebFam.v" 2 4 "members: UpLoeb,UpLoebD2,UpRefuted,UpQKBound".
Definition lg_G11 : LiveGroup := MkLiveGroup "G11_IDLFam.v" 2 2 "members: UpCLQuery,UpIDL".
Definition lg_G12 : LiveGroup := MkLiveGroup "G12_ZPosFam.v" 2 5 "members: UpReqZPosD,UpReqZPosI,UpReqZPosI2,UpReqZAuto,UpReqZPosFinal".
Definition lg_G13 : LiveGroup := MkLiveGroup "G13_EvictFam.v" 2 2 "members: UpEvictId,UpEvictIdReq".
Definition lg_CW220Ext : LiveGroup := MkLiveGroup "CW220_Extensions.v" 3 1 "CW220 extensions piece; stripped-comment Qed 552".
Definition lg_Ret214 : LiveGroup := MkLiveGroup "ConstructiveWorld-214" 0 0 "retired: CW214 name-level check 219 covers 214, 3943/3943 hit; dependents re-Require shell 219".
Definition lg_RetUpTVReal : LiveGroup := MkLiveGroup "UpTVReal" 0 0 "retired: absent in Live_X; attn legacy 33 Qed, not migrated".
Definition lg_RetProbeReexSig : LiveGroup := MkLiveGroup "ProbeReexSig" 0 0 "retired probe: absent in Live_X; attn legacy ProbeReexSig/ProbeReexSig2".
Definition SLiveList : list LiveGroup :=
  cons lg_S01BaseRing
  (cons lg_S02CauchyComplete
  (cons lg_S03QExp
  (cons lg_S04RealExpLogConv
  (cons lg_S05AlignmentGRPO
  (cons lg_S06DiffSamplingGibbs
  (cons lg_S07RealSetoidExpLog
  (cons lg_S08RealMainlineDPO
  (cons lg_S09EntropyReal
  (cons lg_S10KVQuantTrig
  (cons lg_S11TP3B5
  (cons lg_S12B5RecycleSF
  (cons lg_S13NLiveAudit
  (cons lg_S14B5BatchBlock
  (cons lg_S15TailFEPUp nil)))))))))))))).
Definition GLiveList : list LiveGroup :=
  cons lg_G01
  (cons lg_G02
  (cons lg_G04
  (cons lg_G05
  (cons lg_G06
  (cons lg_G07
  (cons lg_G08
  (cons lg_G09
  (cons lg_G10
  (cons lg_G11
  (cons lg_G12
  (cons lg_G13 nil))))))))))).
Definition SLiveGroups : nat := 15.
Definition SFaceQed     : nat := 3137.
Lemma SLiveGroups_matches : SLiveGroups = cnt_lg SLiveList.
Proof. reflexivity. Qed.
Lemma SFaceQed_matches : SFaceQed = sum_lg SLiveList.
Proof. reflexivity. Qed.
Definition GMergeGroups  : nat := 12.
Definition GMergeMembers : nat := 44.
Definition GMergeQed     : nat := 625.
Definition gqed_G01 : nat := 26.
Definition gqed_G02 : nat := 21.
Definition gqed_G04 : nat := 71.
Definition gqed_G05 : nat := 46.
Definition gqed_G06 : nat := 25.
Definition gqed_G07 : nat := 66.
Definition gqed_G08 : nat := 24.
Definition gqed_G09 : nat := 22.
Definition gqed_G10 : nat := 167.
Definition gqed_G11 : nat := 86.
Definition gqed_G12 : nat := 44.
Definition gqed_G13 : nat := 27.
Lemma GMergeGroups_matches : GMergeGroups = cnt_lg GLiveList.
Proof. reflexivity. Qed.
Lemma GMergeMembers_matches : GMergeMembers = sum_lg GLiveList.
Proof. reflexivity. Qed.
Lemma GMergeQed_matches : GMergeQed = plus gqed_G01 (plus gqed_G02 (plus gqed_G04 (plus gqed_G05 (plus gqed_G06 (plus gqed_G07 (plus gqed_G08 (plus gqed_G09 (plus gqed_G10 (plus gqed_G11 (plus gqed_G12 (gqed_G13))))))))))).
Proof. reflexivity. Qed.
Lemma G01_merge_lossless : gqed_G01 = plus (af_qed af_UpHlogZ) (plus (af_qed af_UpExtras) (plus (af_qed af_UpFEP) (plus (af_qed af_UpLogMono) (af_qed af_UpPPO)))).
Proof. reflexivity. Qed.
Lemma G02_merge_lossless : gqed_G02 = plus (af_qed af_UpDebtSqrtAbs) (plus (af_qed af_UpDebtDual) (af_qed af_UpDebtGibbsT)).
Proof. reflexivity. Qed.
Lemma G04_merge_lossless : gqed_G04 = plus (af_qed af_UpPLA) (plus (af_qed af_UpPredRelax) (plus (af_qed af_UpProj) (af_qed af_UpProjBPC))).
Proof. reflexivity. Qed.
Lemma G05_merge_lossless : gqed_G05 = plus (af_qed af_UpReqLogD) (plus (af_qed af_UpReqLogLinD) (af_qed af_UpReqLogPrimD)).
Proof. reflexivity. Qed.
Lemma G06_merge_lossless : gqed_G06 = plus (af_qed af_UpReqPPOB) (plus (af_qed af_UpReqSumB) (plus (af_qed af_UpReqMinPProjB) (af_qed af_UpReqLatticeB))).
Proof. reflexivity. Qed.
Lemma G07_merge_lossless : gqed_G07 = plus (af_qed af_UpReqKLCvx) (plus (af_qed af_UpReqPowB) (plus (af_qed af_UpReqJensen) (plus (af_qed af_UpReqKLStrict) (af_qed af_UpReqKLEnergy)))).
Proof. reflexivity. Qed.
Lemma G08_merge_lossless : gqed_G08 = plus (af_qed af_UpReqHlogZD) (af_qed af_UpReqGibbsE2).
Proof. reflexivity. Qed.
Lemma G09_merge_lossless : gqed_G09 = plus (af_qed af_UpReqPCT) (plus (af_qed af_UpReqBoltzDirect) (plus (af_qed af_UpReqSqPos) (af_qed af_UpReqOrderArgmin))).
Proof. reflexivity. Qed.
Lemma G10_merge_lossless : gqed_G10 = plus (af_qed af_UpLoeb) (plus (af_qed af_UpLoebD2) (plus (af_qed af_UpRefuted) (af_qed af_UpQKBound))).
Proof. reflexivity. Qed.
Lemma G11_merge_lossless : gqed_G11 = plus (af_qed af_UpCLQuery) (af_qed af_UpIDL).
Proof. reflexivity. Qed.
Lemma G12_merge_lossless : gqed_G12 = plus (af_qed af_UpReqZPosD) (plus (af_qed af_UpReqZPosI) (plus (af_qed af_UpReqZPosI2) (plus (af_qed af_UpReqZAuto) (af_qed af_UpReqZPosFinal)))).
Proof. reflexivity. Qed.
Lemma G13_merge_lossless : gqed_G13 = plus (af_qed af_UpEvictId) (af_qed af_UpEvictIdReq).
Proof. reflexivity. Qed.
Definition LiveXFiles    : nat := 99.
Definition LiveXIndFiles : nat := 70.
Lemma LiveXSplits : LiveXFiles = plus (plus SLiveGroups GMergeGroups) (plus 2 LiveXIndFiles).
Proof. reflexivity. Qed.
(* ---- Section 4: new-green registration face: ng_ entries, versioned -- *)
(* ---- registration lists, and the fold reconciliation lemmas         -- *)

Record NewGreenFace : Set := MkNewGreenFace
  { ng_name  : string   (* registered piece file name *)
  ; ng_lines : nat      (* measured wc -l line count *)
  ; ng_qed   : nat      (* Qed closure count *)
  ; ng_day   : nat      (* registration day yyyymmdd *)
  ; ng_note  : string   (* one-sentence placement note *)
  ; ng_meta : string   (* authoritative anchor "L<lines>:m<md5 first 6>", *)
                       (* snapshot at registration time *)
  }.
Fixpoint cnt_ng (l : list NewGreenFace) : nat :=
  match l with
  | nil => 0
  | cons _ tl => S (cnt_ng tl)
  end.
Fixpoint sum_ng_qed (l : list NewGreenFace) : nat :=
  match l with
  | nil => 0
  | cons m tl => plus (ng_qed m) (sum_ng_qed tl)
  end.
Fixpoint sum_ng_lines (l : list NewGreenFace) : nat :=
  match l with
  | nil => 0
  | cons m tl => plus (ng_lines m) (sum_ng_lines tl)
  end.
Definition ng_UpReqKLSTangent : NewGreenFace :=
  MkNewGreenFace "UpReqKLSTangent.v" 205 6 20260911 "KL strict tangent chain, six pieces" "L226:m99ceee".
Definition ng_UpReqSteadyThermo : NewGreenFace :=
  MkNewGreenFace "UpReqSteadyThermo.v" 129 1 20260911 "4.9 steady-state thermo replica" "L138:m5a7ba5".
Definition ng_UpReqMpDomain : NewGreenFace :=
  MkNewGreenFace "UpReqMpDomain.v" 859 23 20260911 "mp domain engine, 12 pieces all cleared" "L1074:ma5ddde".
Definition ng_UpReqTempDefs : NewGreenFace :=
  MkNewGreenFace "UpReqTempDefs.v" 459 7 20260911 "temperature family definition piece" "L468:mcf8eee".
Definition ng_UpReqEntropyDeficitTemp : NewGreenFace :=
  MkNewGreenFace "UpReqEntropyDeficitTemp.v" 582 8 20260911 "4.6a entropy deficit under temperature" "L600:mbf3580".
Definition ng_UpReqTrainingEquiv : NewGreenFace :=
  MkNewGreenFace "UpReqTrainingEquiv.v" 489 8 20260911 "4.10 training equivalence assembly" "L509:mc6b676".
Definition ng_UpReqTVAbsEps : NewGreenFace :=
  MkNewGreenFace "UpReqTVAbsEps.v" 180 6 20260911 "5.10 total-variation abs eps adjoint piece" "L189:m8d62a7".
Definition ng_UpReqPowMonoBridge : NewGreenFace :=
  MkNewGreenFace "UpReqPowMonoBridge.v" 337 6 20260911 "I4 pow-monotone bridge synthesizer" "L346:mbbb4d5".
Definition ng_UpReqAlign4 : NewGreenFace :=
  MkNewGreenFace "UpReqAlign4.v" 1431 28 20260911 "KLCvx batch A+B: two-slot supply and redemption demo" "L1432:mb9ca2c".
Definition NewGreenList : list NewGreenFace :=
  cons ng_UpReqKLSTangent
  (cons ng_UpReqSteadyThermo
  (cons ng_UpReqMpDomain
  (cons ng_UpReqTempDefs
  (cons ng_UpReqEntropyDeficitTemp
  (cons ng_UpReqTrainingEquiv
  (cons ng_UpReqTVAbsEps
  (cons ng_UpReqPowMonoBridge
  (cons ng_UpReqAlign4 nil)))))))).
Definition NewGreenPieces  : nat := 9.
Definition NewGreenLineSum : nat := 4671.
Definition NewGreenQedSum  : nat := 93.
Lemma NewGreenPieces_matches : NewGreenPieces = cnt_ng NewGreenList.
Proof. reflexivity. Qed.
Lemma NewGreenLineSum_matches : NewGreenLineSum = sum_ng_lines NewGreenList.
Proof. reflexivity. Qed.
Lemma NewGreenQedSum_matches : NewGreenQedSum = sum_ng_qed NewGreenList.
Proof. reflexivity. Qed.
Definition ng_UpReqEntropyMaxTemp : NewGreenFace :=
  MkNewGreenFace "UpReqEntropyMaxTemp.v" 407 5 20260911 "4.6b max-entropy boltzmann temperature order gate" "L424:m0ad698".
Definition ng_UpReqMinUniqueTight : NewGreenFace :=
  MkNewGreenFace "UpReqMinUniqueTight.v" 532 8 20260911 "4.5 free-energy min unique reachable form" "L541:ma4b37a".
Definition NewGreenListV22 : list NewGreenFace :=
  cons ng_UpReqEntropyMaxTemp
  (cons ng_UpReqMinUniqueTight
  nil).
Definition NewGreenV22Pieces  : nat := 2.
Definition NewGreenV22LineSum : nat := 939.
Definition NewGreenV22QedSum  : nat := 13.
Lemma NewGreenV22Pieces_matches : NewGreenV22Pieces = cnt_ng NewGreenListV22.
Proof. reflexivity. Qed.
Lemma NewGreenV22LineSum_matches : NewGreenV22LineSum = sum_ng_lines NewGreenListV22.
Proof. reflexivity. Qed.
Lemma NewGreenV22QedSum_matches : NewGreenV22QedSum = sum_ng_qed NewGreenListV22.
Proof. reflexivity. Qed.
Definition ng_UpReqTempDual : NewGreenFace :=
  MkNewGreenFace "UpReqTempDual.v" 417 8 20260911 "4.6d sigT dual closure under temperature" "L434:m7959b5".
Definition NewGreenListV23 : list NewGreenFace :=
  cons ng_UpReqTempDual nil.
Definition NewGreenV23Pieces  : nat := 1.
Definition NewGreenV23LineSum : nat := 417.
Definition NewGreenV23QedSum  : nat := 8.
Lemma NewGreenV23Pieces_matches : NewGreenV23Pieces = cnt_ng NewGreenListV23.
Proof. reflexivity. Qed.
Lemma NewGreenV23LineSum_matches : NewGreenV23LineSum = sum_ng_lines NewGreenListV23.
Proof. reflexivity. Qed.
Lemma NewGreenV23QedSum_matches : NewGreenV23QedSum = sum_ng_qed NewGreenListV23.
Proof. reflexivity. Qed.
Definition ng_UpReqNegFactorB : NewGreenFace :=
  MkNewGreenFace "UpReqNegFactorB.v" 183 5 20260911 "leB multiplication contravariant face, nonpositive right factor" "L199:m50d3fb".
Definition ng_UpReqEntropyUniqueNeg : NewGreenFace :=
  MkNewGreenFace "UpReqEntropyUniqueNeg.v" 568 9 20260911 "4.6c entropy max unique contrapositive form" "L581:m90e318".
Definition NewGreenListV24 : list NewGreenFace :=
  cons ng_UpReqNegFactorB
  (cons ng_UpReqEntropyUniqueNeg nil).
Definition NewGreenV24Pieces  : nat := 2.
Definition NewGreenV24LineSum : nat := 751.
Definition NewGreenV24QedSum  : nat := 14.
Lemma NewGreenV24Pieces_matches : NewGreenV24Pieces = cnt_ng NewGreenListV24.
Proof. reflexivity. Qed.
Lemma NewGreenV24LineSum_matches : NewGreenV24LineSum = sum_ng_lines NewGreenListV24.
Proof. reflexivity. Qed.
Lemma NewGreenV24QedSum_matches : NewGreenV24QedSum = sum_ng_qed NewGreenListV24.
Proof. reflexivity. Qed.
Lemma Align4AmendLines : 1431 = plus 968 463.
Proof. reflexivity. Qed.
Lemma Align4AmendQed : 28 = plus 18 10.
Proof. reflexivity. Qed.
Lemma Align4AmendLineSum : NewGreenLineSum = plus 4251 420.
Proof. reflexivity. Qed.
Lemma Align4AmendQedSum : NewGreenQedSum = plus 84 9.
Proof. reflexivity. Qed.
Definition ng_UpReqKLStrictB : NewGreenFace :=
  MkNewGreenFace "UpReqKLStrictB.v" 296 10 20260911 "KL strict family Bishop-form closure, verdict C delivery" "L305:m92cb93".
Definition ng_UpReqLatbMaxList : NewGreenFace :=
  MkNewGreenFace "UpReqLatbMaxList.v" 238 8 20260911 "B-form max-side list lattice combinator" "L262:m470895".
Definition ng_UpReqMinPKLChain : NewGreenFace :=
  MkNewGreenFace "UpReqMinPKLChain.v" 1038 27 20260911 "minP-full KL chain one-step assembly, paper2 s10.2 item 6" "L1045:m57c28a".
Definition ng_UpReqTempDualList : NewGreenFace :=
  MkNewGreenFace "UpReqTempDualList.v" 507 8 20260911 "4.6d sigT dual closure over generic list carrier" "L602:md8be77".
Definition ng_UpReqI4Witness : NewGreenFace :=
  MkNewGreenFace "UpReqI4Witness.v" 391 12 20260911 "verdict I4 certificate slot, internal Or-form KL certificate" "L400:m107880".
Definition NewGreenListV25 : list NewGreenFace :=
  cons ng_UpReqKLStrictB
  (cons ng_UpReqLatbMaxList
  (cons ng_UpReqMinPKLChain
  (cons ng_UpReqTempDualList
  (cons ng_UpReqI4Witness nil)))).
Definition NewGreenV25Pieces  : nat := 5.
Definition NewGreenV25LineSum : nat := 2470.
Definition NewGreenV25QedSum  : nat := 65.
Lemma NewGreenV25Pieces_matches : NewGreenV25Pieces = cnt_ng NewGreenListV25.
Proof. reflexivity. Qed.
Lemma NewGreenV25LineSum_matches : NewGreenV25LineSum = sum_ng_lines NewGreenListV25.
Proof. reflexivity. Qed.
Lemma NewGreenV25QedSum_matches : NewGreenV25QedSum = sum_ng_qed NewGreenListV25.
Proof. reflexivity. Qed.
Definition ng_UpReqExpPos : NewGreenFace :=
  MkNewGreenFace "UpReqExpPos.v" 165 5 20260911 "constructive positivity of exp over all reals, five pieces" "L174:m5f99af".
Definition NewGreenListV26 : list NewGreenFace :=
  cons ng_UpReqExpPos nil.
Definition NewGreenV26Pieces  : nat := 1.
Definition NewGreenV26LineSum : nat := 165.
Definition NewGreenV26QedSum  : nat := 5.
Lemma NewGreenV26Pieces_matches : NewGreenV26Pieces = cnt_ng NewGreenListV26.
Proof. reflexivity. Qed.
Lemma NewGreenV26LineSum_matches : NewGreenV26LineSum = sum_ng_lines NewGreenListV26.
Proof. reflexivity. Qed.
Lemma NewGreenV26QedSum_matches : NewGreenV26QedSum = sum_ng_qed NewGreenListV26.
Proof. reflexivity. Qed.
Definition ng_UpReqRealHalf : NewGreenFace :=
  MkNewGreenFace "UpReqRealHalf.v" 192 6 20260912 "Real-layer halving base for exp chain step 3, equality face" "L201:m2efea6".
Definition NewGreenListV27 : list NewGreenFace :=
  cons ng_UpReqRealHalf nil.
Definition NewGreenV27Pieces  : nat := 1.
Definition NewGreenV27LineSum : nat := 192.
Definition NewGreenV27QedSum  : nat := 6.
Lemma NewGreenV27Pieces_matches : NewGreenV27Pieces = cnt_ng NewGreenListV27.
Proof. reflexivity. Qed.
Lemma NewGreenV27LineSum_matches : NewGreenV27LineSum = sum_ng_lines NewGreenListV27.
Proof. reflexivity. Qed.
Lemma NewGreenV27QedSum_matches : NewGreenV27QedSum = sum_ng_qed NewGreenListV27.
Proof. reflexivity. Qed.
Definition ng_UpReqBanachProd : NewGreenFace :=
  MkNewGreenFace "UpReqBanachProd.v" 413 12 20260912 "Cauchy product square identity and bsum engine, thirteen pieces" "L413:m225eee".
Definition ng_UpReqBanachDouble : NewGreenFace :=
  MkNewGreenFace "UpReqBanachDouble.v" 318 13 20260912 "double sum transpose, triangular equals diagonal blocks, sixteen pieces" "L318:m23d86c".
Definition ng_UpReqBanachExpBasic : NewGreenFace :=
  MkNewGreenFace "UpReqBanachExpBasic.v" 258 7 20260912 "exp at zero equals one, Banach equality face with Cauchy certificate" "L265:mc99766".
Definition ng_UpReqBanachExpDef : NewGreenFace :=
  MkNewGreenFace "UpReqBanachExpDef.v" 178 7 20260912 "exp element via completeness field witness pair, route A" "L196:m561fb2".
Definition ng_UpReqBanachProd2 : NewGreenFace :=
  MkNewGreenFace "UpReqBanachProd2.v" 222 7 20260912 "B-class transplants: div pullout, choose divide fact, term split" "L222:mbfeb79".
Definition ng_UpReqPadeSign : NewGreenFace :=
  MkNewGreenFace "UpReqPadeSign.v" 133 9 20260912 "Pade denominator positivity at n zero and n one" "L141:mf17112".
Definition ng_UpReqQExpTail : NewGreenFace :=
  MkNewGreenFace "UpReqQExpTail.v" 757 31 20260912 "Q factorial tail sums with explicit constructive Cauchy modulus" "L769:m8a4054".
Definition NewGreenListV28 : list NewGreenFace :=
  cons ng_UpReqBanachProd
  (cons ng_UpReqBanachDouble
  (cons ng_UpReqBanachExpBasic
  (cons ng_UpReqBanachExpDef
  ((cons ng_UpReqBanachProd2
  (cons ng_UpReqPadeSign
  (cons ng_UpReqQExpTail nil))))))).
Definition NewGreenV28Pieces : nat := 7.
Definition NewGreenV28LineSum : nat := 2279.
Definition NewGreenV28QedSum : nat := 86.
Lemma NewGreenV28Pieces_matches : NewGreenV28Pieces = cnt_ng NewGreenListV28.
Proof. reflexivity. Qed.
Lemma NewGreenV28LineSum_matches : NewGreenV28LineSum = sum_ng_lines NewGreenListV28.
Proof. reflexivity. Qed.
Lemma NewGreenV28QedSum_matches : NewGreenV28QedSum = sum_ng_qed NewGreenListV28.
Proof. reflexivity. Qed.
Definition ng_UpReqBanachExpAdd : NewGreenFace :=
  MkNewGreenFace "UpReqBanachExpAdd.v" 452 14 20260913 "exp addition e^a*e^b=e^(a+b) via limit product continuity bxadd_bmult_lim" "L456:mb274b2".
Definition ng_UpReqBanachClassExt : NewGreenFace :=
  MkNewGreenFace "UpReqBanachClassExt.v" 206 5 20260913 "BanachAlg class extension prototype with Q-addition coefficient fields bxce_coef_plus/wd" "L206:m76a4db".
Definition ng_UpReqBanachLimUniq : NewGreenFace :=
  MkNewGreenFace "UpReqBanachLimUniq.v" 225 10 20260913 "limit uniqueness bxuq_lim_uniq realized from separability field bxce_sep" "L227:mf6c311".
Definition ng_UpReqBanachBinomBridge : NewGreenFace :=
  MkNewGreenFace "UpReqBanachBinomBridge.v" 166 10 20260913 "binomial coefficient bridge bpa_binom Pascal recursion iff q_choose factorial form" "L182:md2604d".
Definition ng_UpReqBanachInst : NewGreenFace :=
  MkNewGreenFace "UpReqBanachInst.v" 336 12 20260913 "first concrete BanachAlg instance landed, in-class positive piece" "L349:m0c7540".
Definition NewGreenListV29 : list NewGreenFace :=
  cons ng_UpReqBanachExpAdd
  (cons ng_UpReqBanachClassExt
  (cons ng_UpReqBanachLimUniq
  (cons ng_UpReqBanachBinomBridge
  (cons ng_UpReqBanachInst nil)))).
Definition NewGreenV29Pieces  : nat := 5.
Definition NewGreenV29LineSum : nat := 1385.
Definition NewGreenV29QedSum  : nat := 51.
Lemma NewGreenV29Pieces_matches : NewGreenV29Pieces = cnt_ng NewGreenListV29.
Proof. reflexivity. Qed.
Lemma NewGreenV29LineSum_matches : NewGreenV29LineSum = sum_ng_lines NewGreenListV29.
Proof. reflexivity. Qed.
Lemma NewGreenV29QedSum_matches : NewGreenV29QedSum = sum_ng_qed NewGreenListV29.
Proof. reflexivity. Qed.
Definition ng_UpReqPadeTailPos : NewGreenFace :=
  MkNewGreenFace "UpReqPadeTailPos.v" 179 19 20260914 "Pade tail term identity at n=1/2 fixed-point evaluation ptp_beta_pos" "L690:m73e362".
Definition ng_UpReqPadeLower : NewGreenFace :=
  MkNewGreenFace "UpReqPadeLower.v" 385 24 20260914 "lower error bound cpl_lower_even for the even convergent partial fraction" "L405:m1cae6f".
Definition NewGreenListV30 : list NewGreenFace :=
  (cons ng_UpReqPadeTailPos
  (cons ng_UpReqPadeLower
  nil)).
Definition NewGreenV30Pieces : nat := 2.
Definition NewGreenV30LineSum : nat := 564.
Definition NewGreenV30QedSum : nat := 43.
Lemma NewGreenV30Pieces_matches : NewGreenV30Pieces = cnt_ng NewGreenListV30.
Proof. reflexivity. Qed.
Lemma NewGreenV30LineSum_matches : NewGreenV30LineSum = sum_ng_lines NewGreenListV30.
Proof. reflexivity. Qed.
Lemma NewGreenV30QedSum_matches : NewGreenV30QedSum = sum_ng_qed NewGreenListV30.
Proof. reflexivity. Qed.
Definition ng_QTailBridge : NewGreenFace :=
  MkNewGreenFace "QTailBridge.v" 131 5 20260915 "bridge identity qtail_sum closing UpReqQExpTail ledger note against S03 exp_tail" "L131:m1451ac".
Definition ng_PadeDenPosB12 : NewGreenFace :=
  MkNewGreenFace "PadeDenPosB12.v" 206 9 20260915 "Pade n over n denominator positivity on interval (1,2), third-party replica of ledger note b" "L206:m85a540".
Definition ng_BanachNoHyp : NewGreenFace :=
  MkNewGreenFace "BanachNoHyp.v" 581 7 20260915 "explicit hplus hwd assumption family removal closing BanachAlg interface gap ledger note" "L581:me97cf4".
Definition ng_BanachNoHypNorm : NewGreenFace :=
  MkNewGreenFace "BanachNoHypNorm.v" 123 2 20260915 "remaining INSTB ledger fields bnorm_plus bnorm_mult subadditive submultiplicative" "L123:m5de8fa".
Definition ng_RealEnergyTempMono : NewGreenFace :=
  MkNewGreenFace "RealEnergyTempMono.v" 486 9 20260915 "real_energy_exp_temp_mono identity tier Real layer counterpart of S04 energy_exp_temp_mono" "L486:mf38d08".
Definition ng_PowRealCompat : NewGreenFace :=
  MkNewGreenFace "PowRealCompat.v" 177 8 20260915 "G07 powb_pow to CW220 real_pow shape transfer adapter for consumers" "L197:md7d4f2".
Definition ng_AlignIdUnclosed : NewGreenFace :=
  MkNewGreenFace "AlignIdUnclosed.v" 374 3 20260915 "UpAlignIdReq piece 6 unconditional assembly of backward KL recurrence exact identity" "L380:mb21783".
Definition ng_UpReqBanachNormOpp : NewGreenFace :=
  MkNewGreenFace "UpReqBanachNormOpp.v" 237 14 20260915 "qred_unique key plus bnorm Opp face for B5 unit one" "L459:m2b5d49".
Definition ng_UpReqB4TwoStage : NewGreenFace :=
  MkNewGreenFace "UpReqB4TwoStage.v" 351 19 20260915 "B4 two stage downgrade closure of Pade remainder coefficient identity and witness eps transfer" "L360:ma4aebf".
Definition ng_UpReqLpoEquiv : NewGreenFace :=
  MkNewGreenFace "UpReqLpoEquiv.v" 434 12 20260915 "square nonneg forall iff bounded LPO two way reduction theorem, zero axioms" "L443:m54b91c".
Definition ng_UpReqBanachInstReal : NewGreenFace :=
  MkNewGreenFace "UpReqBanachInstReal.v" 774 49 20260915 "S02 Real carrier assembled into bxin_BanachAlgPre all field instance" "L856:m70e6f2".
Definition NewGreenListV32 : list NewGreenFace :=
  cons ng_QTailBridge
  (cons ng_PadeDenPosB12
  (cons ng_BanachNoHyp
  (cons ng_BanachNoHypNorm
  (cons ng_RealEnergyTempMono
  (cons ng_PowRealCompat
  (cons ng_AlignIdUnclosed
  (cons ng_UpReqBanachNormOpp
  (cons ng_UpReqB4TwoStage
  ((cons ng_UpReqLpoEquiv
  (cons ng_UpReqBanachInstReal nil))))))))))).
Definition NewGreenV32Pieces : nat := 11.
Definition NewGreenV32LineSum : nat := 3874.
Definition NewGreenV32QedSum : nat := 137.
Lemma NewGreenV32Pieces_matches : NewGreenV32Pieces = cnt_ng NewGreenListV32.
Proof. reflexivity. Qed.
Lemma NewGreenV32LineSum_matches : NewGreenV32LineSum = sum_ng_lines NewGreenListV32.
Proof. reflexivity. Qed.
Lemma NewGreenV32QedSum_matches : NewGreenV32QedSum = sum_ng_qed NewGreenListV32.
Proof. reflexivity. Qed.
Definition idx_DTPT : ReqModule :=
  MkReqModule "DTPT.v" 272 20260915 "C_sorted_min_adj" false.
Definition idx_DTPT_Entropy : ReqModule :=
  MkReqModule "DTPT_Entropy.v" 218 20260915 "H_adj_P0_min" false.
Definition idx_DTPT_Truth : ReqModule :=
  MkReqModule "DTPT_Truth.v" 89 20260915 "level_le_refl" false.
Definition idx_DTPT_DigTheory : ReqModule :=
  MkReqModule "DTPT_DigTheory.v" 88 20260915 "dig_inj_dCode" false.
Definition idx_DTPT_Extract : ReqModule :=
  MkReqModule "DTPT_Extract.v" 30 20260915 "u12_gate_pass_t1_h0" false.
Definition idx_DTPT_Rotation : ReqModule :=
  MkReqModule "DTPT_Rotation.v" 143 20260915 "rotc_class_sharp_ub" false.
Definition idx_DTPT_Bridge : ReqModule :=
  MkReqModule "DTPT_Bridge.v" 37 20260915 "H_chain_set" false.
Definition idx_DTPT_Bridge_Dig : ReqModule :=
  MkReqModule "DTPT_Bridge_Dig.v" 19 20260915 "dig_size_le_dec" false.
Definition idx_DTPT_Bridge_Rot : ReqModule :=
  MkReqModule "DTPT_Bridge_Rot.v" 24 20260915 "rotc_class_sharp_ub_set" false.
Definition ng_UpReqRealLtShiftBridge : NewGreenFace :=
  MkNewGreenFace "UpReqRealLtShiftBridge.v" 138 6 20260916 "strict-step lt discharge trio, weak-slot Or-lift" "L138:me491ac".
Definition ng_UpReqStrictStepGen : NewGreenFace :=
  MkNewGreenFace "UpReqStrictStepGen.v" 212 13 20260916 "eps-split generator family, master lemma half+quarter" "L225:mc0a061".
Definition ng_UpReqCStarDef : NewGreenFace :=
  MkNewGreenFace "UpReqCStarDef.v" 758 27 20260916 "C*-algebra definition face, involution laws, positive elements" "L758:m3319e7".
Definition ng_UpReqGibbsWallEquiv : NewGreenFace :=
  MkNewGreenFace "UpReqGibbsWallEquiv.v" 340 12 20260916 "gibbs plain-le wall iff restricted LPO, wall two" "L340:m7d19a7".
Definition ng_UpReqPinWallEquiv : NewGreenFace :=
  MkNewGreenFace "UpReqPinWallEquiv.v" 243 9 20260916 "pin wall iff restricted LPO, wall three" "L256:m07e279".
Definition ng_UpReqTBNCBridge : NewGreenFace :=
  MkNewGreenFace "UpReqTBNCBridge.v" 250 6 20260916 "TBNC explicit-hypothesis diagonal corner-term bridge" "L260:m16e149".
Definition ng_FreeEnergyKLGap : NewGreenFace :=
  MkNewGreenFace "FreeEnergyKLGap.v" 578 14 20260916 "free-energy KL gap decomposition on RealKL decomp face" "L682:mdb5635".
Definition ng_ArctanGeomTail : NewGreenFace :=
  MkNewGreenFace "ArctanGeomTail.v" 311 10 20260916 "arctan geometric tail bound, Q-layer chain" "L311:m4ae2dc".
Definition ng_StopTimeConservation : NewGreenFace :=
  MkNewGreenFace "StopTimeConservation.v" 280 10 20260916 "stop-time conservation, budget-constitutional axis" "L294:m499cde".
Definition ng_TempSoftmaxInstantiation : NewGreenFace :=
  MkNewGreenFace "TempSoftmaxInstantiation.v" 411 6 20260916 "temperature softmax instantiation on attn-gibbs face" "L413:mb27349".
Definition ng_SecondLawQuantified : NewGreenFace :=
  MkNewGreenFace "SecondLawQuantified.v" 561 16 20260916 "second law quantified, entropy-deficit inequality, follows TempSoftmax" "L646:m46ab80".
Definition ng_EpsOptimalReach : NewGreenFace :=
  MkNewGreenFace "EpsOptimalReach.v" 213 8 20260916 "eps-optimal reachability via argmin engine" "L220:m120147".
Definition ng_VandermondePartial : NewGreenFace :=
  MkNewGreenFace "VandermondePartial.v" 671 38 20260916 "Vandermonde partial-sum identity, Q combinatorics" "L676:m91a02a".
Definition ng_TempUnimodalMax : NewGreenFace :=
  MkNewGreenFace "TempUnimodalMax.v" 341 7 20260916 "temperature unimodal maximum on energy-temp-mono face" "L341:m91c855".
Definition ng_ExpOneEnvelope : NewGreenFace :=
  MkNewGreenFace "ExpOneEnvelope.v" 505 29 20260916 "exp(+/-x) one-sided envelopes, Q rounding ladder" "L531:m365f05".
Definition ng_AttnLogSumExpBound : NewGreenFace :=
  MkNewGreenFace "AttnLogSumExpBound.v" 529 13 20260916 "attention log-sum-exp upper bound, S04 conv face" "L538:m946606".
Definition ng_QstepConvergenceBound : NewGreenFace :=
  MkNewGreenFace "QstepConvergenceBound.v" 656 27 20260916 "Q-step convergence bound, B5-recycle + N-live audit" "L656:mb700cf".
Definition ng_CurriculumOptTemp : NewGreenFace :=
  MkNewGreenFace "CurriculumOptTemp.v" 184 5 20260916 "curriculum optimal temperature, thin-shell CW219 import" "L184:mfa1c7a".
Definition ng_GibbsAttractor : NewGreenFace :=
  MkNewGreenFace "GibbsAttractor.v" 285 4 20260916 "gibbs attractor: boltzmann pi stationary under TV kernel, titer propagation" "L344:m4fda37".
Definition ng_PiEnvelope : NewGreenFace :=
  MkNewGreenFace "PiEnvelope.v" 933 53 20260916 "pi rational envelope, leibniz series two-sided squeeze with explicit modulus, cauchy_real_pi_leibniz bridge" "L933:m66405b".
Definition ng_PinskerTwoPoint : NewGreenFace :=
  MkNewGreenFace "PinskerTwoPoint.v" 443 9 20260916 "two-point pinsker-type TV-KL lower bound with explicit closed-form constant, real layer" "L454:mdc43ab".
Definition ng_fa53_compat_abs : NewGreenFace :=
  MkNewGreenFace "fa53_compat_abs.v" 173 8 20260917 "compat abs lemma, ablation harvest wave1" "L189:ma1e616".
Definition ng_AbsLeId : NewGreenFace :=
  MkNewGreenFace "AbsLeId.v" 114 5 20260917 "abs le id small-face" "L114:m6f39a3".
Definition ng_fa51_sumpos_id : NewGreenFace :=
  MkNewGreenFace "fa51_sumpos_id.v" 234 10 20260917 "sum position identity, ablation harvest wave1" "L245:me53fed".
Definition ng_fa56_id_carrier : NewGreenFace :=
  MkNewGreenFace "fa56_id_carrier.v" 266 13 20260917 "id carrier, ablation harvest wave1" "L324:m973f7b".
Definition ng_fa56b_ext : NewGreenFace :=
  MkNewGreenFace "fa56b_ext.v" 271 12 20260917 "fa56 extension b, ablation harvest wave1 (contra extraction exemption documented)" "L281:md08878".
Definition ng_fa56c_ext : NewGreenFace :=
  MkNewGreenFace "fa56c_ext.v" 291 13 20260917 "fa56 extension c, ablation harvest wave1" "L363:m3f591f".
Definition ng_fa52_dpo_witness : NewGreenFace :=
  MkNewGreenFace "fa52_dpo_witness.v" 94 4 20260917 "dpo witness, ablation harvest wave1" "L102:md38cbf".
Definition ng_EntropyUnsatMark : NewGreenFace :=
  MkNewGreenFace "EntropyUnsatMark.v" 131 3 20260917 "entropy unsat mark, ablation harvest wave1" "L131:m9c751c".
Definition ng_IdSlotTranslate : NewGreenFace :=
  MkNewGreenFace "IdSlotTranslate.v" 174 7 20260917 "id slot translate, ablation harvest wave1" "L188:mad0517".
Definition ng_SumEqListFeed : NewGreenFace :=
  MkNewGreenFace "SumEqListFeed.v" 172 8 20260917 "list sum eq feed, ablation harvest wave1" "L187:m2b1285".
Definition ng_SumEqListMark : NewGreenFace :=
  MkNewGreenFace "SumEqListMark.v" 93 4 20260917 "list sum eq mark, ablation harvest wave1" "L172:m5cca95".
Definition ng_RMaxSwap : NewGreenFace :=
  MkNewGreenFace "RMaxSwap.v" 95 4 20260917 "rmax swap small-face" "L95:m234eb8".
Definition ng_NatLenPos : NewGreenFace :=
  MkNewGreenFace "NatLenPos.v" 111 4 20260917 "nat len pos small-face" "L124:m2b2192".
Definition ng_InvPosLtCompat : NewGreenFace :=
  MkNewGreenFace "InvPosLtCompat.v" 138 5 20260917 "inv pos lt compat small-face" "L138:mb9993b".
Definition ng_GibbsAssembly : NewGreenFace :=
  MkNewGreenFace "GibbsAssembly.v" 454 4 20260917 "gibbs assembly" "L468:mcb6784".
Definition ng_BanachS3Chain : NewGreenFace :=
  MkNewGreenFace "BanachS3Chain.v" 176 6 20260917 "banach S3 chain composition" "L176:mb1daeb".
Definition ng_UpReqIrrationalCriterion : NewGreenFace :=
  MkNewGreenFace "UpReqIrrationalCriterion.v" 769 28 20260917 "liouville irrationality criterion via master theorem, e-instance, C2R2 line" "L779:m916add".
Definition ng_UpReqKLCocycle : NewGreenFace :=
  MkNewGreenFace "UpReqKLCocycle.v" 367 6 20260917 "KL cocycle identity face" "L377:m2bae30".
Definition ng_UpReqScTrigEps : NewGreenFace :=
  MkNewGreenFace "UpReqScTrigEps.v" 537 21 20260917 "sc trig eps family" "L537:m78ba74".
Definition ng_UpReqSqrtOptimal : NewGreenFace :=
  MkNewGreenFace "UpReqSqrtOptimal.v" 414 22 20260917 "sqrt d-optimality face" "L414:m68e32f".
Definition ng_UpReqG05WallClass : NewGreenFace :=
  MkNewGreenFace "UpReqG05WallClass.v" 392 13 20260917 "G05 full-base bridge wall class, rLPO spectrum" "L421:me3cde3".
Definition ng_UpReqSquareWallEquiv : NewGreenFace :=
  MkNewGreenFace "UpReqSquareWallEquiv.v" 201 7 20260917 "square wall b_lift iff rLPO, wall family" "L201:mfc7075".
Definition ng_UpReqResidWallEquiv : NewGreenFace :=
  MkNewGreenFace "UpReqResidWallEquiv.v" 452 7 20260917 "residual wall three-segment taxonomy, wall family" "L464:m0a31a2".
Definition ng_UpReqStepKLEtaInst : NewGreenFace :=
  MkNewGreenFace "UpReqStepKLEtaInst.v" 1071 36 20260917 "step_kl_eta_bound interface instance resolution, GEOM-A" "L1091:m3c3f88".
Definition ng_UpReqIterGeomRate : NewGreenFace :=
  MkNewGreenFace "UpReqIterGeomRate.v" 1632 29 20260917 "iteration geometric rate with sigT witness, GEOM-B" "L1641:m7d91a0".
Definition ng_UpReqMixingTime : NewGreenFace :=
  MkNewGreenFace "UpReqMixingTime.v" 666 19 20260917 "mixing time explicit face" "L741:m7ba70f".
Definition ng_UpReqDoeblinEntropy : NewGreenFace :=
  MkNewGreenFace "UpReqDoeblinEntropy.v" 1064 26 20260917 "doeblin entropy production face" "L1070:m954cba".
Definition ng_UpReqPinskerTransport : NewGreenFace :=
  MkNewGreenFace "UpReqPinskerTransport.v" 1385 39 20260917 "two-point pinsker transport dp_two_point, full-distribution" "L1385:m00f6f7".
Definition ng_UpReqWeakTriangle : NewGreenFace :=
  MkNewGreenFace "UpReqWeakTriangle.v" 537 6 20260917 "constructive weak triangle with certificate c=min(r/q), EXP-D3B" "L537:m2c22cc".
Definition ng_UpReqPadeConstUnify : NewGreenFace :=
  MkNewGreenFace "UpReqPadeConstUnify.v" 271 21 20260917 "pade constant unify" "L271:m704ce0".
Definition ng_UpReqConstEnvelope : NewGreenFace :=
  MkNewGreenFace "UpReqConstEnvelope.v" 678 21 20260917 "constant envelope" "L690:m707ebe".
Definition ng_UpReqEntropyMonoSplit : NewGreenFace :=
  MkNewGreenFace "UpReqEntropyMonoSplit.v" 687 5 20260917 "entropy monotonicity split" "L702:m15322a".
Definition ng_UpReqSymplecticBridge : NewGreenFace :=
  MkNewGreenFace "UpReqSymplecticBridge.v" 413 18 20260917 "symplectic bridge" "L413:m7d8247".
Definition ng_UpReqAlignClose : NewGreenFace :=
  MkNewGreenFace "UpReqAlignClose.v" 588 6 20260917 "align close" "L601:m254842".
Definition ng_DenPosGeneralClose : NewGreenFace :=
  MkNewGreenFace "DenPosGeneralClose.v" 122 3 20260917 "den pos general close, VER52 gap-closer" "L122:m98b434".
Definition ng_UpReqUMixSelect : NewGreenFace :=
  MkNewGreenFace "UpReqUMixSelect.v" 615 24 20260918 "interface-layer mixing-time selector: bernoulli upper wall fully ported + archimedean le-form k-selection (ums_scale (S N) one witness), RealInterface generalization of UpReqMixingTime, AT1" "L651:mcbf1ab".
Definition ng_UpReqAttnMixTime : NewGreenFace :=
  MkNewGreenFace "UpReqAttnMixTime.v" 223 7 20260918 "attention mixing time closure theorem: amt_attention_mixing_time (+le) consumes ums_k_select with kappa=minus one delta_star, two-side TV stitching via le_lt_trans, degenerate-end delta*<1 strict; paper7 sec6.3 open item 1 closed, AT2 standby + AT3 final swap" "L223:m019238".
Definition ng_UpReqPinskerCore : NewGreenFace :=
  MkNewGreenFace "UpReqPinskerCore.v" 3606 57 20260919 "pinsker constant ladder core, rung-one pnk2_pinsker_one (1*TV^2<=KL) + R8 wound repair, R9/PNSK; R10-PNK2B bridge harvest, pure-append 591 on 3015, pnk2_pinsker_trunc5/_mirror" "L3608:mb2ae28".
Definition ng_UpReqEnvelopeDual : NewGreenFace :=
  MkNewGreenFace "UpReqEnvelopeDual.v" 811 17 20260918 "constant envelope dual, cascade rebuild on repaired core, R9" "L810:m242061".
Definition ng_UpReqDyadicLog : NewGreenFace :=
  MkNewGreenFace "UpReqDyadicLog.v" 589 24 20260918 "dyadic log envelopes, axis rate via c3e engine, W1B/W1C line" "L608:mdc9319".
Definition ng_fa57_ext : NewGreenFace :=
  MkNewGreenFace "fa57_ext.v" 239 11 20260918 "fa57 extension direct compile, VER52 wave-3 handover" "L240:ma5d56f".
Definition ng_UpReqRatioTail : NewGreenFace :=
  MkNewGreenFace "UpReqRatioTail.v" 919 42 20260918 "ratio tail Q/Real faces, R9/R9B" "L935:mce23d3".
Definition ng_UpReqAttnUniformLimit : NewGreenFace :=
  MkNewGreenFace "UpReqAttnUniformLimit.v" 618 15 20260918 "attn uniform limit + switch_gen family, R9B/SWG" "L1839:m7ddcdd".
Definition ng_UpReqAttnMassSplit : NewGreenFace :=
  MkNewGreenFace "UpReqAttnMassSplit.v" 891 12 20260918 "Q18 mass-split chain ams_, Q18C" "L885:m643ab3".
Definition ng_UpReqAttnQ18Tail : NewGreenFace :=
  MkNewGreenFace "UpReqAttnQ18Tail.v" 519 17 20260918 "Q18 tail: T0 rationalized 299#1000 + cross-token congruence, Q18D" "L512:meefaf2".
Definition ng_FepIdentClass : NewGreenFace :=
  MkNewGreenFace "FepIdentClass.v" 578 5 20260918 "FEP identification class, ablation harvest 23-03" "L578:me4945b".
Definition ng_G04ProjHook : NewGreenFace :=
  MkNewGreenFace "G04ProjHook.v" 222 12 20260918 "G04 proj hook, ablation harvest 23-03" "L241:mac9fc2".
Definition ng_LMCarrierExt : NewGreenFace :=
  MkNewGreenFace "LMCarrierExt.v" 306 15 20260918 "LM carrier extension, ablation harvest 23-03" "L343:m6945e4".
Definition ng_Paper1Ablation : NewGreenFace :=
  MkNewGreenFace "Paper1Ablation.v" 521 5 20260918 "paper1 ablation sample, harvest 23-03" "L521:m6d3847".
Definition ng_Paper7Ablation : NewGreenFace :=
  MkNewGreenFace "Paper7Ablation.v" 191 7 20260918 "paper7 ablation, harvest 23-03" "L191:m9081cf".
Definition ng_PhysPredAblation : NewGreenFace :=
  MkNewGreenFace "PhysPredAblation.v" 279 13 20260918 "physics prediction ablation, harvest 23-03" "L292:m984e7f".
Definition ng_RateTheoryAblation : NewGreenFace :=
  MkNewGreenFace "RateTheoryAblation.v" 215 5 20260918 "rate theory ablation, harvest 23-03" "L222:m414c81".
Definition ng_p4a_GradSignQDec : NewGreenFace :=
  MkNewGreenFace "p4a_GradSignQDec.v" 257 13 20260918 "paper4-a grad sign Q-decidable, extraction magic 0, harvest 23-03" "L271:m4a3e3a".
Definition ng_UpReqConcSoftmax : NewGreenFace :=
  MkNewGreenFace "UpReqConcSoftmax.v" 264 12 20260918 "concrete-layer softmax supply: sumf slot eight properties unconditional (five delegated to sumd_ family + per-eps triangle abs_sum_le core), AT5" "L335:m6f4fd5".
Definition ng_UpReqConcMixSel : NewGreenFace :=
  MkNewGreenFace "UpReqConcMixSel.v" 940 37 20260918 "req-face mirror of mixing selector and closure: cmk_k_select (+le) bernoulli wall fully re-proved + cmk_attention_mixing_time (+le) consuming rsq rate 25-arg, AT6" "L940:md8fd1e".
Definition ng_UpReqConcB1 : NewGreenFace :=
  MkNewGreenFace "UpReqConcB1.v" 394 18 20260918 "B1 unconditional assembly: csm_b1_unconditional_mixing_time (+le) zero interface premises zero arch premises zero certificate params (1-element kernel bypass + Htv0 mass resolution + real_arch re-shape via cb1_scale_const), AT7" "L394:m196b83".
Definition ng_UpReqConcB2 : NewGreenFace :=
  MkNewGreenFace "UpReqConcB2.v" 627 31 20260918 "B2 substantial-kernel machine: cb2_dot finite dot product + cb2_list_max_abs cap + cb2_z logit kernel with cb2_Delta (=core+1 unit slack, constructive gap certificate) double bounds, AT8" "L664:m668b57".
Definition ng_UpReqConcB2Time : NewGreenFace :=
  MkNewGreenFace "UpReqConcB2Time.v" 339 17 20260918 "B2 unconditional closure: cbt_unconditional_mixing_time (+le) on the concrete logit kernel -- zero interface premises zero arch premises zero certificate params (Htv0 mass resolution + arch re-shape via cb1_scale_const), honest notes: +1 slack conservatism and 1-element TV0 tier, multi-element recipe'd, AT9" "L381:m51cfe4".
Definition ng_UpReqTailResidual : NewGreenFace :=
  MkNewGreenFace "UpReqTailResidual.v" 1527 44 20260918 "tail residual engine: Q kernel uniform bound + log two-branch pair + trunc5 bridge, W2/W2B/W2C line" "L1527:mbd09b8".
Definition ng_UpReqVajdaBound : NewGreenFace :=
  MkNewGreenFace "UpReqVajdaBound.v" 843 33 20260918 "two-point Vajda pieces: kl2 closed form + ln engine + piecewise lower bound, WB/WC/WC2/W2D line" "L843:m6f20b0".
Definition ng_UpReqIrrationalInstances : NewGreenFace :=
  MkNewGreenFace "UpReqIrrationalInstances.v" 1303 50 20260918 "sqrt2 irrational instance via lic mother criterion exact assembly, IR2/IR3 line" "L1318:m627f02".
Definition ng_UpReqEqbComplete : NewGreenFace :=
  MkNewGreenFace "UpReqEqbComplete.v" 277 13 20260918 "eqb judicator completeness direction generic mother + dual instance forwarding, Q19S" "L277:m35f2de".
Definition ng_UpReqSentinelMother : NewGreenFace :=
  MkNewGreenFace "UpReqSentinelMother.v" 320 16 20260918 "unreachable sentinel mother pair: domination + domain-bound, with G10 dmin bridge, Q24S" "L346:me9fe59".
Definition ng_UpReqLn2Irrational : NewGreenFace :=
  MkNewGreenFace "UpReqLn2Irrational.v" 370 21 20260918 "ln2 irrational conditional-form assembly truly via mother criterion, escape window honestly open, IR4" "L379:m989ebf".
Definition ng_UpReqSqrt3Irrational : NewGreenFace :=
  MkNewGreenFace "UpReqSqrt3Irrational.v" 2365 73 20260928
  "sqrt3 irrational third instance (IR5): mod-3 descent + 4/11 escape window re-parameterization; in-tree legacy piece first registered via R75P co-enrollment, hard-required by enrolled abl_W9_slice57_10; Require face all registered, zero new dark pieces, zero in-registry consumers; ledger refreshed from stale snapshot L1141:mba9a54 day 20260918, AB9 base 2365 lines 77 Qed md5 e957f0; md5 e957f0" "L2365:me957f0".
Definition ng_UpReqMixLogE : NewGreenFace :=
  MkNewGreenFace "UpReqMixLogE.v" 792 48 20260918 "closed-form cap theorems for bernoulli-family selectors, sharpened F1/F2/F3, pure Q-layer zero CW-base dependency, race E first finisher" "L792:m12d039".
Definition ng_UpReqMixLogA : NewGreenFace :=
  MkNewGreenFace "UpReqMixLogA.v" 1304 57 20260919 "rational-reduction + Q-decidable bisection log-scale k selector (mixa_ family), zero new axioms Print Assumptions closed, race A" "L1315:mc38cac".
Definition ng_UpReqMixLogB : NewGreenFace :=
  MkNewGreenFace "UpReqMixLogB.v" 1311 65 20260919 "galloping search + terminal bisection log-scale k selector (mixb_ family), compare count bounded 2*log2 K+5, zero new axioms Print Assumptions closed, race B" "L1335:m395a8d".
Definition ng_UpReqConcFin2 : NewGreenFace :=
  MkNewGreenFace "UpReqConcFin2.v" 1569 25 20260919 "Fin-2 non-degeneracy concrete instance (cf2_ family), TV non-triviality demo + T5b iteration closure on arbitration base a3833710, zero new axioms Print Assumptions closed" "L1648:m42c627".
Definition ng_UpReqMixLogD : NewGreenFace :=
  MkNewGreenFace "UpReqMixLogD.v" 1725 66 20260919 "squared-ladder + binary-composition log-scale k selector (mixd_ family), certificate direct-return with cost bound 5*d+2, zero new axioms Print Assumptions closed, race D" "L1730:ma38e8a".
Definition ng_UpAblD1PPO_UpReqPPOPlain : NewGreenFace :=
  MkNewGreenFace "UpAblD1PPO_UpReqPPOPlain.v" 117 2 20260919 "FA-D1PPO in-flight batch (source landed Live_X, batch report pending at enrollment time; enrolled from current bytes, re-sync at wave if revised); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L115:ma1fb2a".
Definition ng_UpAblD1S10_UpReqConcMixSel : NewGreenFace :=
  MkNewGreenFace "UpAblD1S10_UpReqConcMixSel.v" 124 1 20260919 "FA-D1S10 in-flight batch (source landed Live_X, batch report pending at enrollment time; enrolled from current bytes, re-sync at wave if revised); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L124:me22e2c".
Definition ng_UpAblD1S10_UpReqPPOPlain : NewGreenFace :=
  MkNewGreenFace "UpAblD1S10_UpReqPPOPlain.v" 120 2 20260919 "FA-D1S10 in-flight batch (source landed Live_X, batch report pending at enrollment time; enrolled from current bytes, re-sync at wave if revised); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L120:mc3c689".
Definition ng_UpAblD1S11_UpReqPPOPlain : NewGreenFace :=
  MkNewGreenFace "UpAblD1S11_UpReqPPOPlain.v" 126 2 20260919 "FA-D1S11 in-flight batch (source landed Live_X, batch report pending at enrollment time; enrolled from current bytes, re-sync at wave if revised; note: sibling UpAblD1S11_UpReqCauchy quarantined, unterminated comment); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L126:m50f67f".
Definition ng_UpAblD1S2_e752_UpReqAttnIter : NewGreenFace :=
  MkNewGreenFace "UpAblD1S2_e752_UpReqAttnIter.v" 92 2 20260919 "FA-D1S2, 12 net-new slots N1 log-bridge, four-gate green (_tfad1s2_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L92:m747e7d".
Definition ng_UpAblD1S2_reqlog_UpReqCauchy : NewGreenFace :=
  MkNewGreenFace "UpAblD1S2_reqlog_UpReqCauchy.v" 48 1 20260919 "FA-D1S2, 12 net-new slots N1 log-bridge, four-gate green (_tfad1s2_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L48:m7bf6ba".
Definition ng_UpAblD1S3_fep_UpReqAttnGibbs : NewGreenFace :=
  MkNewGreenFace "UpAblD1S3_fep_UpReqAttnGibbs.v" 69 1 20260919 "FA-D1S3, slots N1 (17 batch), four-gate green (_tfad1s3_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L69:m3abace".
Definition ng_UpAblD1S3_fep_UpReqSteadyThermo : NewGreenFace :=
  MkNewGreenFace "UpAblD1S3_fep_UpReqSteadyThermo.v" 155 5 20260919 "FA-D1S3, slots N1 (17 batch), four-gate green (_tfad1s3_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L167:m15bebd".
Definition ng_UpAblD1S3_sum_pos_AlignIdUnclosed : NewGreenFace :=
  MkNewGreenFace "UpAblD1S3_sum_pos_AlignIdUnclosed.v" 53 1 20260919 "FA-D1S3, slots N1 (17 batch), four-gate green (_tfad1s3_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L53:m437045".
Definition ng_UpAblD1S3_sum_pos_SecondLawQuantified : NewGreenFace :=
  MkNewGreenFace "UpAblD1S3_sum_pos_SecondLawQuantified.v" 43 1 20260919 "FA-D1S3, slots N1 (17 batch), four-gate green (_tfad1s3_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L43:md95a37".
Definition ng_UpAblD1S3_sum_pos_UpReqEntropyMaxTemp : NewGreenFace :=
  MkNewGreenFace "UpAblD1S3_sum_pos_UpReqEntropyMaxTemp.v" 43 1 20260919 "FA-D1S3, slots N1 (17 batch), four-gate green (_tfad1s3_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L43:maef005".
Definition ng_UpAblD1S3_sum_pos_UpReqEntropyUniqueNeg : NewGreenFace :=
  MkNewGreenFace "UpAblD1S3_sum_pos_UpReqEntropyUniqueNeg.v" 43 1 20260919 "FA-D1S3, slots N1 (17 batch), four-gate green (_tfad1s3_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L43:m950571".
Definition ng_UpAblD1S4_UpReqStepKLEtaInst : NewGreenFace :=
  MkNewGreenFace "UpAblD1S4_UpReqStepKLEtaInst.v" 137 5 20260919 "FA-D1S4, T-supply level (SKE 12 + TopKTV 18, census-N honestly downgraded), four-gate green (_tfad1s4_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L111:m720e91".
Definition ng_UpAblD1S4_UpReqTopKTVChain : NewGreenFace :=
  MkNewGreenFace "UpAblD1S4_UpReqTopKTVChain.v" 128 2 20260919 "FA-D1S4, T-supply level (SKE 12 + TopKTV 18, census-N honestly downgraded), four-gate green (_tfad1s4_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L128:m7c2d15".
Definition ng_UpAblD1S5_UpReqDoeblinEntropy : NewGreenFace :=
  MkNewGreenFace "UpAblD1S5_UpReqDoeblinEntropy.v" 624 13 20260919 "FA-D1S5, N-supply 18 + 12, +4 T-prune declared, four-gate green (_tfad1s5_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L609:m129927".
Definition ng_UpAblD1S5_UpReqEntropyMonoSplit : NewGreenFace :=
  MkNewGreenFace "UpAblD1S5_UpReqEntropyMonoSplit.v" 596 8 20260919 "FA-D1S5, N-supply 18 + 12, +4 T-prune declared, four-gate green (_tfad1s5_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L596:m2cc121".
Definition ng_UpAblD1S6_SecondLawQuantified : NewGreenFace :=
  MkNewGreenFace "UpAblD1S6_SecondLawQuantified.v" 69 1 20260919 "FA-D1S6, T-supply (34 batch) + MPK:52 N empty-type certificate + MPK:49 W register, four-gate green (_tfad1s6_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L72:m226112".
Definition ng_UpAblD1S6_UpReqMinPKLChain : NewGreenFace :=
  MkNewGreenFace "UpAblD1S6_UpReqMinPKLChain.v" 99 3 20260919 "FA-D1S6, T-supply (34 batch) + MPK:52 N empty-type certificate + MPK:49 W register, four-gate green (_tfad1s6_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L99:m3ad85e".
Definition ng_UpAblD1S6_UpReqRealFEP : NewGreenFace :=
  MkNewGreenFace "UpAblD1S6_UpReqRealFEP.v" 71 1 20260919 "FA-D1S6, T-supply (34 batch) + MPK:52 N empty-type certificate + MPK:49 W register, four-gate green (_tfad1s6_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L73:mb7314f".
Definition ng_UpAblD1S6_UpReqSteadyThermo : NewGreenFace :=
  MkNewGreenFace "UpAblD1S6_UpReqSteadyThermo.v" 74 1 20260919 "FA-D1S6, T-supply (34 batch) + MPK:52 N empty-type certificate + MPK:49 W register, four-gate green (_tfad1s6_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L76:m66e6cf".
Definition ng_UpAblD1S7_UpReqEntropyDeficitTemp : NewGreenFace :=
  MkNewGreenFace "UpAblD1S7_UpReqEntropyDeficitTemp.v" 75 1 20260919 "FA-D1S7, T-supply x37 batch (S3 duplicate 4 disclosed), four-gate green (_tfad1s7_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L76:m13af8c".
Definition ng_UpAblD1S7_UpReqEntropyMaxTemp : NewGreenFace :=
  MkNewGreenFace "UpAblD1S7_UpReqEntropyMaxTemp.v" 81 1 20260919 "FA-D1S7, T-supply x37 batch (S3 duplicate 4 disclosed), four-gate green (_tfad1s7_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L80:mf67260".
Definition ng_UpAblD1S7_UpReqEntropyUniqueNeg : NewGreenFace :=
  MkNewGreenFace "UpAblD1S7_UpReqEntropyUniqueNeg.v" 75 1 20260919 "FA-D1S7, T-supply x37 batch (S3 duplicate 4 disclosed), four-gate green (_tfad1s7_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L76:m3b33e1".
Definition ng_UpAblD1S7_UpReqEntropyUniqueTemp : NewGreenFace :=
  MkNewGreenFace "UpAblD1S7_UpReqEntropyUniqueTemp.v" 75 1 20260919 "FA-D1S7, T-supply x37 batch (S3 duplicate 4 disclosed), four-gate green (_tfad1s7_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L76:m6be901".
Definition ng_UpAblD1S8_TempSoftmaxInstantiation : NewGreenFace :=
  MkNewGreenFace "UpAblD1S8_TempSoftmaxInstantiation.v" 90 1 20260919 "FA-D1S8, T-supply x39 batch all merged, four-gate green (_tfad1s8_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L86:ma4d8d5".
Definition ng_UpAblD1S8_UpReqPPOPlain : NewGreenFace :=
  MkNewGreenFace "UpAblD1S8_UpReqPPOPlain.v" 173 3 20260919 "FA-D1S8, T-supply x39 batch all merged, four-gate green (_tfad1s8_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L173:m7041dd".
Definition ng_UpAblD1S8_UpReqTempDefs : NewGreenFace :=
  MkNewGreenFace "UpAblD1S8_UpReqTempDefs.v" 79 1 20260919 "FA-D1S8, T-supply x39 batch all merged, four-gate green (_tfad1s8_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L80:m329919".
Definition ng_UpAblD1S9_UpReqAttnIter : NewGreenFace :=
  MkNewGreenFace "UpAblD1S9_UpReqAttnIter.v" 233 4 20260919 "FA-D1S9, T x21 + W x1, four-gate green (_tfad1s9_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L209:mf549db".
Definition ng_UpAblD1_expf_pack : NewGreenFace :=
  MkNewGreenFace "UpAblD1_expf_pack.v" 98 1 20260919 "FA-D1S1, expf bundle N1 (C13 three-way grade conflict counted N per ledger), four-gate green (_tfad1s1_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L98:mae2830".
Definition ng_UpAblD1_fa53_lpc_broadcast : NewGreenFace :=
  MkNewGreenFace "UpAblD1_fa53_lpc_broadcast.v" 201 9 20260919 "FA-D1S1, fa53 lpc broadcast N1, four-gate green (_tfad1s1_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L201:m91e4c1".
Definition ng_UpAblD2_AbsLeId_RI_DO : NewGreenFace :=
  MkNewGreenFace "UpAblD2_AbsLeId_RI_DO.v" 136 5 20260919 "FA-D2S1, N3 x2 supply-pair + N1 x2 RI-face + T x1 (W register DO carrier noted), four-gate green (_tfad2s1_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L136:mb8d671".
Definition ng_UpAblP1_SqrtfCauchy_four_slots : NewGreenFace :=
  MkNewGreenFace "UpAblP1_SqrtfCauchy_four_slots.v" 89 0 20260919 "FA-P1S1 batch, 9 slots all N1 (SqrtfCauchy 5 + SLQ 4), four-gate green (_tfap1s1_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L89:m4a0b0c".
Definition ng_UpAblP2_SecondLawConsume_sumdis : NewGreenFace :=
  MkNewGreenFace "UpAblP2_SecondLawConsume_sumdis.v" 179 6 20260919 "FA-P2S1 three-pack, batch split N8 + N3 supply3 + T7 merged + 1 pruned, four-gate green (_tfap2s1_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L179:m1901c0".
Definition ng_UpAblT10_S04RealExpLogConv : NewGreenFace :=
  MkNewGreenFace "UpAblT10_S04RealExpLogConv.v" 85 4 20260919 "v1 T10 batch (T10a), N1 x1 + N2 x3, four-gate green (_tt10a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L85:m2e0cd9".
Definition ng_UpAblT11_S11_TP3B5 : NewGreenFace :=
  MkNewGreenFace "UpAblT11_S11_TP3B5.v" 139 8 20260919 "v1 T11 batch (T11a), N1 x2 + N2 x6, four-gate green (_tt11a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L139:m013518".
Definition ng_UpAblT12_G13 : NewGreenFace :=
  MkNewGreenFace "UpAblT12_G13.v" 78 3 20260919 "v1 T12 batch (T12a), N1 x4 + N2 x1, four-gate green (_tt12a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L98:m7e565f".
Definition ng_UpAblT12_UpRealLeB2 : NewGreenFace :=
  MkNewGreenFace "UpAblT12_UpRealLeB2.v" 159 3 20260919 "v1 T12 batch (T12a), N1 x4 + N2 x1, four-gate green (_tt12a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L159:m0b03dc".
Definition ng_UpAblT12_UpReqAlignRestA : NewGreenFace :=
  MkNewGreenFace "UpAblT12_UpReqAlignRestA.v" 49 1 20260919 "v1 T12 batch (T12a), N1 x4 + N2 x1, four-gate green (_tt12a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L49:m218ee5".
Definition ng_UpAblT13_UpEntropyGainReq : NewGreenFace :=
  MkNewGreenFace "UpAblT13_UpEntropyGainReq.v" 43 1 20260919 "v1 T13a batch, N x8, four-gate green (_tt13a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L43:m637407".
Definition ng_UpAblT13_UpSigMigrate2 : NewGreenFace :=
  MkNewGreenFace "UpAblT13_UpSigMigrate2.v" 45 1 20260919 "v1 T13a batch, N x8, four-gate green (_tt13a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L45:m3d3f78".
Definition ng_UpAblT13b_G06_BForm : NewGreenFace :=
  MkNewGreenFace "UpAblT13b_G06_BForm.v" 113 7 20260919 "v1 T13b batch, N x19, four-gate green (_tt13b_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L185:mb9d88c".
Definition ng_UpAblT13b_UpTVDoeblin : NewGreenFace :=
  MkNewGreenFace "UpAblT13b_UpTVDoeblin.v" 39 1 20260919 "v1 T13b batch, N x19, four-gate green (_tt13b_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L39:mceb0e2".
Definition ng_UpAblT13c_G13 : NewGreenFace :=
  MkNewGreenFace "UpAblT13c_G13.v" 271 11 20260919 "T13c batch9, N3 x8 + conditional discharge x3, four-gate green (_tt13c_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L327:m127dd7".
Definition ng_UpAblT13c_UpReqDist : NewGreenFace :=
  MkNewGreenFace "UpAblT13c_UpReqDist.v" 119 4 20260919 "T13c batch9, N3 x8 + conditional discharge x3, four-gate green (_tt13c_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L119:mca9cee".
Definition ng_UpAblT1_UpFirewallReq : NewGreenFace :=
  MkNewGreenFace "UpAblT1_UpFirewallReq.v" 97 5 20260919 "v1 T1 batch (T1a), N1x25 across 3 files, four-gate green (_tt1a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L97:mc00df6".
Definition ng_UpAblT1_UpReqDist : NewGreenFace :=
  MkNewGreenFace "UpAblT1_UpReqDist.v" 237 14 20260919 "v1 T1 batch (T1a), N1x25 across 3 files, four-gate green (_tt1a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L363:m606d79".
Definition ng_UpAblT1_UpReqTempEntropy : NewGreenFace :=
  MkNewGreenFace "UpAblT1_UpReqTempEntropy.v" 112 6 20260919 "v1 T1 batch (T1a), N1x25 across 3 files, four-gate green (_tt1a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L112:m758692".
Definition ng_UpAblT1b_AttnDoeblin : NewGreenFace :=
  MkNewGreenFace "UpAblT1b_AttnDoeblin.v" 172 8 20260919 "v1 T1b batch, N1x7+N2x3 across 3 files, four-gate green (_tt1a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L172:m139121".
Definition ng_UpAblT1b_S06_DiffSamplingGibbs : NewGreenFace :=
  MkNewGreenFace "UpAblT1b_S06_DiffSamplingGibbs.v" 148 6 20260919 "v1 T1b batch, N1x7+N2x3 across 3 files, four-gate green (_tt1a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L158:m8b1e3b".
Definition ng_UpAblT1b_S13_NLiveAudit : NewGreenFace :=
  MkNewGreenFace "UpAblT1b_S13_NLiveAudit.v" 166 8 20260919 "v1 T1b batch, N1x7+N2x3 across 3 files, four-gate green (_tt1a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L166:m813da1".
Definition ng_UpAblT1c_UpFirewallReq : NewGreenFace :=
  MkNewGreenFace "UpAblT1c_UpFirewallReq.v" 236 6 20260919 "v1 T1c batch, N x5 firewall five-bridge, four-gate green (_tt1a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L236:md5fc79".
Definition ng_UpAblT2a_UpFirewallReq : NewGreenFace :=
  MkNewGreenFace "UpAblT2a_UpFirewallReq.v" 32 1 20260919 "v1 T2a batch, N1 x21 log triple-face 10 modules, four-gate green (_tt2a_ per v1 LEDGER); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L32:m962b43".
Definition ng_UpAblT2a_UpReqAlignRestA : NewGreenFace :=
  MkNewGreenFace "UpAblT2a_UpReqAlignRestA.v" 30 1 20260919 "v1 T2a batch, N1 x21 log triple-face 10 modules, four-gate green (_tt2a_ per v1 LEDGER); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L30:m933719".
Definition ng_UpAblT2a_UpReqPPO : NewGreenFace :=
  MkNewGreenFace "UpAblT2a_UpReqPPO.v" 29 1 20260919 "v1 T2a batch, N1 x21 log triple-face 10 modules, four-gate green (_tt2a_ per v1 LEDGER); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L29:m6615c4".
Definition ng_UpAblT2a_UpReqTempEntropy : NewGreenFace :=
  MkNewGreenFace "UpAblT2a_UpReqTempEntropy.v" 41 2 20260919 "v1 T2a batch, N1 x21 log triple-face 10 modules, four-gate green (_tt2a_ per v1 LEDGER); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L41:m7ed002".
Definition ng_UpAblT2b_PredRelax5 : NewGreenFace :=
  MkNewGreenFace "UpAblT2b_PredRelax5.v" 440 17 20260919 "v1 T2b batch, N1 x19 + N2 x8 item-level, four-gate green (_tt2b_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L456:m8d1dba".
Definition ng_UpAblT2b_fa53_lpc_broadcast : NewGreenFace :=
  MkNewGreenFace "UpAblT2b_fa53_lpc_broadcast.v" 165 11 20260919 "v1 T2b batch, N1 x19 + N2 x8 item-level, four-gate green (_tt2b_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L208:mc39494".
Definition ng_UpAblT3_UpReqAlign : NewGreenFace :=
  MkNewGreenFace "UpAblT3_UpReqAlign.v" 228 13 20260919 "v1 T3 batch (T3a), N1 x25, four-gate green (_tt3a_ per v1 LEDGER); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L405:m8d1bda".
Definition ng_UpAblT3_UpReqFEPAttn : NewGreenFace :=
  MkNewGreenFace "UpAblT3_UpReqFEPAttn.v" 210 12 20260919 "v1 T3 batch (T3a), N1 x25, four-gate green (_tt3a_ per v1 LEDGER); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L210:m419e22".
Definition ng_UpAblT4_RLHFkl : NewGreenFace :=
  MkNewGreenFace "UpAblT4_RLHFkl.v" 123 2 20260919 "v1 T4 batch (T4a), N3 x1 pack + N2 x5 + T bridge x3 merged, four-gate green (_tt4a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L114:m353c3f".
Definition ng_UpAblT4_SumCarrier : NewGreenFace :=
  MkNewGreenFace "UpAblT4_SumCarrier.v" 156 4 20260919 "v1 T4 batch (T4a), N3 x1 pack + N2 x5 + T bridge x3 merged, four-gate green (_tt4a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L156:m146015".
Definition ng_UpAblT5_S04_RealExpLogConv : NewGreenFace :=
  MkNewGreenFace "UpAblT5_S04_RealExpLogConv.v" 86 3 20260919 "v1 T5 batch (T5a), N1 x4 + N3 x6, four-gate green (_tt5a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L86:mfebc57".
Definition ng_UpAblT5_S05_AlignmentGRPO : NewGreenFace :=
  MkNewGreenFace "UpAblT5_S05_AlignmentGRPO.v" 60 2 20260919 "v1 T5 batch (T5a), N1 x4 + N3 x6, four-gate green (_tt5a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L60:m2b5923".
Definition ng_UpAblT5_S06_DiffSamplingGibbs : NewGreenFace :=
  MkNewGreenFace "UpAblT5_S06_DiffSamplingGibbs.v" 43 1 20260919 "v1 T5 batch (T5a), N1 x4 + N3 x6, four-gate green (_tt5a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L43:maf74e2".
Definition ng_UpAblT5_S12_B5RecycleSF : NewGreenFace :=
  MkNewGreenFace "UpAblT5_S12_B5RecycleSF.v" 29 1 20260919 "v1 T5 batch (T5a), N1 x4 + N3 x6, four-gate green (_tt5a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L29:m1bb424".
Definition ng_UpAblT5_UpFirewall : NewGreenFace :=
  MkNewGreenFace "UpAblT5_UpFirewall.v" 44 1 20260919 "v1 T5 batch (T5a), N1 x4 + N3 x6, four-gate green (_tt5a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L44:m8bf205".
Definition ng_UpAblT5_UpReqAlgebra : NewGreenFace :=
  MkNewGreenFace "UpAblT5_UpReqAlgebra.v" 45 2 20260919 "v1 T5 batch (T5a), N1 x4 + N3 x6, four-gate green (_tt5a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L45:m478662".
Definition ng_UpAblT6_UpReqAlign2 : NewGreenFace :=
  MkNewGreenFace "UpAblT6_UpReqAlign2.v" 89 4 20260919 "v1 T6 batch (T6a), N1 x24, four-gate green (_tt6a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L89:m2f4d7b".
Definition ng_UpAblT6_UpReqPPO : NewGreenFace :=
  MkNewGreenFace "UpAblT6_UpReqPPO.v" 77 3 20260919 "v1 T6 batch (T6a), N1 x24, four-gate green (_tt6a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L97:m8f74af".
Definition ng_UpAblT6_UpReqSampling : NewGreenFace :=
  MkNewGreenFace "UpAblT6_UpReqSampling.v" 194 11 20260919 "v1 T6 batch (T6a), N1 x24, four-gate green (_tt6a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L358:m573cca".
Definition ng_UpAblT6_UpSigMigrate : NewGreenFace :=
  MkNewGreenFace "UpAblT6_UpSigMigrate.v" 73 3 20260919 "v1 T6 batch (T6a), N1 x24, four-gate green (_tt6a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L93:m957ce6".
Definition ng_UpAblT6_UpSigMigrate2 : NewGreenFace :=
  MkNewGreenFace "UpAblT6_UpSigMigrate2.v" 73 3 20260919 "v1 T6 batch (T6a), N1 x24, four-gate green (_tt6a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L93:mb81dbc".
Definition ng_UpAblT7_two_point_pack : NewGreenFace :=
  MkNewGreenFace "UpAblT7_two_point_pack.v" 217 13 20260919 "v1 T7 batch (T7a) coverage-pack, N1 x23 + N2 x101 + N3 x13 + T x394 (7a coverage basis 531), four-gate green (_tt7a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L233:mb03c18".
Definition ng_UpAblT7b_real_two_point_pack : NewGreenFace :=
  MkNewGreenFace "UpAblT7b_real_two_point_pack.v" 347 21 20260919 "v1 T7b batch, N x61, four-gate green (_tt7b_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L384:mbb15a0".
Definition ng_UpAblT9_G09_MiscSmall : NewGreenFace :=
  MkNewGreenFace "UpAblT9_G09_MiscSmall.v" 42 2 20260919 "v1 T9 batch (T9a), N1 x21 + T x1 (G09:72 downgrade), four-gate green (_tt9a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L42:m5d6b2f".
Definition ng_UpAblT9_UpReqDist : NewGreenFace :=
  MkNewGreenFace "UpAblT9_UpReqDist.v" 64 3 20260919 "v1 T9 batch (T9a), N1 x21 + T x1 (G09:72 downgrade), four-gate green (_tt9a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L63:m9247aa".
Definition ng_UpAblT9_UpReqFEPAttn : NewGreenFace :=
  MkNewGreenFace "UpAblT9_UpReqFEPAttn.v" 61 3 20260919 "v1 T9 batch (T9a), N1 x21 + T x1 (G09:72 downgrade), four-gate green (_tt9a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L61:mc43870".
Definition ng_UpAblT9_UpReqSampling : NewGreenFace :=
  MkNewGreenFace "UpAblT9_UpReqSampling.v" 77 4 20260919 "v1 T9 batch (T9a), N1 x21 + T x1 (G09:72 downgrade), four-gate green (_tt9a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L77:m0ccd2f".
Definition ng_UpAblT9_UpSigMigrate : NewGreenFace :=
  MkNewGreenFace "UpAblT9_UpSigMigrate.v" 34 1 20260919 "v1 T9 batch (T9a), N1 x21 + T x1 (G09:72 downgrade), four-gate green (_tt9a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L34:m831da3".
Definition ng_UpAblT9_UpTVDoeblin : NewGreenFace :=
  MkNewGreenFace "UpAblT9_UpTVDoeblin.v" 49 2 20260919 "v1 T9 batch (T9a), N1 x21 + T x1 (G09:72 downgrade), four-gate green (_tt9a_); enrolled R91ENROLL option-B full wave, zero new assumptions, PA closed" "L49:m9073b3".
Definition ng_Ln2Bridge : NewGreenFace :=
  MkNewGreenFace "Ln2Bridge.v" 719 23 20260919 "R93 colleague afternoon increment (ln2-chain core family), four-gate green (_tr93aud_); born-in-place verified in vo tree, zero new assumptions" "L729:mb8a646".
Definition ng_PintPosGrid : NewGreenFace :=
  MkNewGreenFace "PintPosGrid.v" 179 8 20260919 "R93 colleague afternoon increment (ln2-chain core family), four-gate green (_tr93aud_); born-in-place verified in vo tree, zero new assumptions" "L179:mb4d650".
Definition ng_BeukersIdentity : NewGreenFace :=
  MkNewGreenFace "BeukersIdentity.v" 265 15 20260919 "R93 colleague afternoon increment (ln2-chain core family), four-gate green (_tr93aud_); born-in-place verified in vo tree, zero new assumptions" "L265:mb2a825".
Definition ng_BeukersVariant : NewGreenFace :=
  MkNewGreenFace "BeukersVariant.v" 522 30 20260919 "R93 colleague afternoon increment (ln2-chain core family), four-gate green (_tr93aud_); born-in-place verified in vo tree, zero new assumptions" "L536:m8c7d7d".
Definition ng_Hanson3Pow : NewGreenFace :=
  MkNewGreenFace "Hanson3Pow.v" 292 16 20260919 "R93 colleague afternoon increment (ln2-chain core family), four-gate green (_tr93aud_); born-in-place verified in vo tree, zero new assumptions" "L292:m73e017".
Definition ng_Ln2Integrality : NewGreenFace :=
  MkNewGreenFace "Ln2Integrality.v" 484 27 20260919 "R93 colleague afternoon increment (ln2-chain core family), four-gate green (_tr93aud_); born-in-place verified in vo tree, zero new assumptions" "L497:mcd89cc".
Definition ng_TrueNumerator : NewGreenFace :=
  MkNewGreenFace "TrueNumerator.v" 274 29 20260919 "R93 colleague afternoon increment (ln2-chain core family), four-gate green (_tr93aud_); born-in-place verified in vo tree, zero new assumptions" "L284:mb4f37c".
Definition ng_RealIdentity : NewGreenFace :=
  MkNewGreenFace "RealIdentity.v" 359 22 20260919 "R93 colleague afternoon increment (ln2-chain core family), four-gate green (_tr93aud_); born-in-place verified in vo tree, zero new assumptions" "L377:m421f75".
Definition ng_SupplyAssembly : NewGreenFace :=
  MkNewGreenFace "SupplyAssembly.v" 325 21 20260919 "R93 colleague afternoon increment (ln2-chain core family), four-gate green (_tr93aud_); born-in-place verified in vo tree, zero new assumptions" "L338:m6efde4".
Definition ng_BetaLower : NewGreenFace :=
  MkNewGreenFace "BetaLower.v" 498 31 20260919 "R94 red-file repaired (AUD beta1 bracket + 7 latent, R93FIX), four-gate green, zero statement-face change; born-in-place verified in vo tree" "L501:m1ee440".
Definition ng_UpAblZpos : NewGreenFace :=
  MkNewGreenFace "UpAblZpos.v" 107 3 20260920 "R95 paper-1 ablation (AB1): Z_align_pos abstract-layer packing-form discharge + unconditional nonneg companion, four-gate green; born-in-place verified in vo tree" "L117:m05487d".
Definition ng_UpAblZposReal : NewGreenFace :=
  MkNewGreenFace "UpAblZposReal.v" 138 3 20260920 "R95 paper-1 ablation (AB2): Z_align_pos Real-layer unconditional discharge + finite-sum positivity carrier, three theorems all N-grade, four-gate green" "L139:m8b5e5c".
Definition ng_UpAblEps49RKDBase : NewGreenFace :=
  MkNewGreenFace "UpAblEps49RKDBase.v" 912 11 20260920 "R95 paper-1 ablation (AB3 companion): RKD private-byte-snapshot base for 4.9 slot alignment, content-identical to RealKLDecomp body, four-gate green; parallel replica coexists per merge-replica discipline" "L914:m7e643f".
Definition ng_UpAblEps49List : NewGreenFace :=
  MkNewGreenFace "UpAblEps49List.v" 237 7 20260920 "R95 paper-1 ablation (e49l): 4.9 slot list-carrier true-premise-shape complete discharge, zero gap with S08 global form, four-gate green" "L237:me2b034".
Definition ng_UpAblEps49Body : NewGreenFace :=
  MkNewGreenFace "UpAblEps49Body.v" 264 1 20260920 "R95 paper-1 ablation (X1): theorem 4.9 body list-carrier downstream direct-config, both honest slots swapped, zero residual premises, four-gate green" "L264:mbbb4e6".
Definition ng_UpAblEps66Sum : NewGreenFace :=
  MkNewGreenFace "UpAblEps66Sum.v" 141 6 20260920 "R95 paper-1 ablation (AB5): 6.6 sum-interface family three slots discharge (enum + bool flagship closed forms), four-gate green" "L164:m95e361".
Definition ng_UpAblEps66Body : NewGreenFace :=
  MkNewGreenFace "UpAblEps66Body.v" 213 3 20260920 "R95 paper-1 ablation (X2): theorem 6.6 body 11-slot swap, flag_closed zero-honest-interface version, four-gate green" "L213:m678c4c".
Definition ng_UpAblP7_LoHiSqueeze : NewGreenFace :=
  MkNewGreenFace "UpAblP7_LoHiSqueeze.v" 360 11 20261006
  "LoHiSqueeze ablation family: lhs/uahl bounds (lo<1<hi, delta-star and omd bounded)" "L360:mcf0f1729".
Definition ng_UpAblP7_Package : NewGreenFace :=
  MkNewGreenFace "UpAblP7_Package.v" 237 4 20260920 "colleague PA7: package assembly consuming six sibling pieces, four-gate green" "L237:m64f3fe".
Definition ng_UpAblP7_UMixSelect : NewGreenFace :=
  MkNewGreenFace "UpAblP7_UMixSelect.v" 190 6 20260920 "colleague PA7: UMixSelect W-wall verdict + discharge surrogate + kappa=1/2 Closed witness, four-gate green" "L198:mcfd30d".
Definition ng_UpAblP7_WallEpsChain_A : NewGreenFace :=
  MkNewGreenFace "UpAblP7_WallEpsChain_A.v" 305 5 20260920 "colleague PA7: wall W1 eps-form leg-A, four-gate green" "L305:md76e5a".
Definition ng_UpAblP7_WallEpsChain_B : NewGreenFace :=
  MkNewGreenFace "UpAblP7_WallEpsChain_B.v" 468 11 20260920 "colleague PA7: wall W2 chain-B, four-gate green" "L468:m40973b".
Definition ng_UpAblP2FeedSum : NewGreenFace :=
  MkNewGreenFace "UpAblP2FeedSum.v" 314 16 20260920 "Z2a seat (paper-2 sum-face donor direct-config): paper-1 finisher donors (AB8 spd_ series + AB2 zabr series) interfaced to paper-2 sum face, four-gate green (_tz2a_); born-in-place verified in vo tree" "L346:mc18fc2".
Definition ng_UpAblAlmConsumption : NewGreenFace :=
  MkNewGreenFace "UpAblAlmConsumption.v" 294 10 20260920 "Z1b seat (alm-chain remaining-antecedent-form consumption demonstrator): minimal parallel-replica dual-max world (binary vocabulary [true; false], constant logit), consumes only registered chain pieces, zero-admit purely constructive, four-gate green (_tz1b_); born-in-place verified in vo tree" "L294:mdb2a7c".
Definition ng_UpAblP2FeedSumLe : NewGreenFace :=
  MkNewGreenFace "UpAblP2FeedSumLe.v" 283 8 20260920 "F1 seat (paper-2 le-face native folding transport): p2fl_lsum_app append additivity + p2fl_le_transport sumd-to-native le two-world transport + p2fl_abs_split_eps single-residual triangle closure, four-gate green (_tf1_); born-in-place verified in vo tree" "L283:m8405d0".
Definition ng_UpAblP2T1_Cert : NewGreenFace :=
  MkNewGreenFace "UpAblP2T1_Cert.v" 596 12 20260920 "A1 seat (T-cluster certificate supply): paper-2 T-cluster ablation certificate supply piece, 33 PA positions all Closed (_tg2_ final audit), four-gate green (_ta1_); born-in-place verified in vo tree" "L628:maa0c81".
Definition ng_UpAblP2WByPass : NewGreenFace :=
  MkNewGreenFace "UpAblP2WByPass.v" 428 12 20260920 "A2 seat (S06 dual-wall bypass): S06 dual-wall bypass demonstrator piece, 20 PA positions all Closed (_tg2_ final audit), four-gate green (_ta2_); born-in-place verified in vo tree" "L437:mf9e5f9".
Definition ng_UpAblA2_LoInflation : NewGreenFace :=
  MkNewGreenFace "UpAblA2_LoInflation.v" 528 12 20260920 "A2 seat (k vs lo^-2 inflation law): loi_ub2_quad exact quadruple law Id-form + loi_lo_inflation flagship + antitone, four-gate (_ta2_)" "L528:m51a7cc".
Definition ng_UpAblAbsSumLeB : NewGreenFace :=
  MkNewGreenFace "UpAblAbsSumLeB.v" 341 11 20260920 "H1 seat (abs abstract-slot B-form): uabS4 pair + list-folding closure chain, bool/list dual carriers, four-gate (_th1_)" "L374:mc77a6b".
Definition ng_UpAblAbsSumLeB2 : NewGreenFace :=
  MkNewGreenFace "UpAblAbsSumLeB2.v" 443 20 20260920 "abs-family B2: weighted cons-glue triangle + double-margin contrapositive closure, PA final-audited (_tm2_)" "L443:me5f509".
Definition ng_UpAblAbsSumLeB3 : NewGreenFace :=
  MkNewGreenFace "UpAblAbsSumLeB3.v" 594 19 20260920 "abs-family B3 deep chain: abs list-sum B/eps full family + slot forms, J4 re-verified (_tj4_)" "L594:md6d184".
Definition ng_UpAblAbsFeed : NewGreenFace :=
  MkNewGreenFace "UpAblAbsFeed.v" 107 3 20260920 "abs-family feed piece consuming B/B2/Eps, four-gate (_tm4r_/_tm3_)" "L107:mba3fb2".
Definition ng_UpAblB2_G13 : NewGreenFace :=
  MkNewGreenFace "UpAblB2_G13.v" 321 11 20260920 "B2 seat: b_gibbs obstacle-channel pieces + W4 carrier stratification verdict (log-eq concrete carrier instantiable via t34), four-gate (_tb2_)" "L305:mc36b95".
Definition ng_UpAblD1S14_UpReqCauchy : NewGreenFace :=
  MkNewGreenFace "UpAblD1S14_UpReqCauchy.v" 266 8 20260920 "FA-D1S14 seat: Cauchy residual 8 incl. lim_metric_approx N-level semantic chain, four-gate (_tfad1s14_)" "L266:m0dddd2".
Definition ng_UpAblD1S15_GibbsAssembly : NewGreenFace :=
  MkNewGreenFace "UpAblD1S15_GibbsAssembly.v" 535 5 20260920 "FA-D1S15 seat: GibbsAssembly 18-slot pack + log_req_compat joint accounting, four-gate (_tfad1s15_)" "L535:m29f668".
Definition ng_UpAblD1S15_UpReqAlign3 : NewGreenFace :=
  MkNewGreenFace "UpAblD1S15_UpReqAlign3.v" 144 2 20260920 "FA-D1S15 seat: Align3 residual 16 T-supply, four-gate (_tfad1s15_)" "L144:mfaf069".
Definition ng_UpAblD1S16_UpReqMixTime : NewGreenFace :=
  MkNewGreenFace "UpAblD1S16_UpReqMixTime.v" 148 3 20260920 "FA-D1S16 seat: AttnMixTime residual 12 T-pack (9 data + 3 interface-conditional supply forms), four-gate (_tfad1s16_)" "L148:m6d90f1".
Definition ng_UpAblD1S17_UpReqAttnGibbs : NewGreenFace :=
  MkNewGreenFace "UpAblD1S17_UpReqAttnGibbs.v" 162 2 20260920 "FA-D1S17 seat: Gibbs pack18 + exp_neg_geo_break T-N1 direct-feed downgraded declaration, four-gate (_tfad1s17_)" "L162:m9b124d".
Definition ng_UpAblD1S17_UpReqDpoLoss : NewGreenFace :=
  MkNewGreenFace "UpAblD1S17_UpReqDpoLoss.v" 110 2 20260920 "FA-D1S17 seat: DpoLoss pack13 supply, four-gate (_tfad1s17_)" "L110:m1238b8".
Definition ng_UpAblP2T1_CertC : NewGreenFace :=
  MkNewGreenFace "UpAblP2T1_CertC.v" 227 3 20260920 "G-seat batch-2: T-cluster certificate C-variant consuming CertB, final-audited (_tg1_/_tg2_)" "L227:mca06fc".
Definition ng_UpAblAbsQFeed : NewGreenFace :=
  MkNewGreenFace "UpAblAbsQFeed.v" 158 7 20260920 "N4R seat (Q-world Qabs slot x9 direct-fit): self-sufficient Q-layer supply for six S10_KVQuantTrig slots + three S08 Qabs slots (8 real consumption points + 1 lineage note per the N4R verdict table) - seven uaq_ pieces (triangle plus/minus/reverse A.1/A.2/A.3 and nonneg C.2 at adaptation-consumption level, honestly marked; double-layer Qabs closure B.1, its strict variant B.2, and the Qfloor Archimedean certificate through the Qabs gate C.1 as real implementations), genuinely consuming the S4B Qfloor lineage donor UpAblAbsSumLeB2; four-gate green (_tn4r_); born-in-place pending in vo tree" "L158:m1cb875".
Definition ng_UpAblS06AbsFeed : NewGreenFace :=
  MkNewGreenFace "UpAblS06AbsFeed.v" 265 6 20260920 "S06 abs feed piece consuming AbsSumLeB3 (abs-family line), four-gate" "L265:m4ecc5d".
Definition ng_UpAblArchGeomBatch : NewGreenFace :=
  MkNewGreenFace "UpAblArchGeomBatch.v" 111 4 20260920 "Arch geometry batch piece consuming QeqBridge (_tq1_ line), four-gate" "L111:m4440f3".
Definition ng_UpAblHalfPowFeed : NewGreenFace :=
  MkNewGreenFace "UpAblHalfPowFeed.v" 229 5 20260920 "HalfPow feed piece consuming HalfPow (TP3 line), four-gate" "L229:m544809".
Definition ng_UpAblP6_TempDefs : NewGreenFace :=
  MkNewGreenFace "UpAblP6_TempDefs.v" 391 11 20260920 "PA6-02: TempDefs ablation 11 pieces (T212)" "L404:m5cd38a".
Definition ng_UpAblP6_ZPosLowRef : NewGreenFace :=
  MkNewGreenFace "UpAblP6_ZPosLowRef.v" 246 12 20260920 "PA6-06: ZPos/LowRef wire-feed face 12 positions (T216; comment G1 direct-fix)" "L255:mb85065".
Definition ng_UpAblP6_ConcMixSelFeed : NewGreenFace :=
  MkNewGreenFace "UpAblP6_ConcMixSelFeed.v" 221 16 20260920 "PA6-07: ConcMixSel feed 16 positions (T217)" "L221:m542dac".
Definition ng_UpAblP6_SecondLaw_two_state : NewGreenFace :=
  MkNewGreenFace "UpAblP6_SecondLaw_two_state.v" 376 14 20260920 "PA6-23: SecondLaw whole-section two_state instantiation 14 pieces (T231)" "L414:m4d4da6".
Definition ng_UpAblP6_StateSpace_inst : NewGreenFace :=
  MkNewGreenFace "UpAblP6_StateSpace_inst.v" 509 23 20260920 "StateSpace non-trivial instantiation first piece 23 theorems" "L550:m0d7d55".
Definition ng_UpAblP6_EntropyMonoSplit_A : NewGreenFace :=
  MkNewGreenFace "UpAblP6_EntropyMonoSplit_A.v" 175 6 20260920 "PA6-03: EntropyMonoSplit leg-A 6 pieces (T213)" "L175:m70fc0a".
Definition ng_UpAblP6_EntropyMonoSplit_B : NewGreenFace :=
  MkNewGreenFace "UpAblP6_EntropyMonoSplit_B.v" 264 7 20260920 "PA6-04: EntropyMonoSplit leg-B 7 pieces (T214)" "L264:m0bddea".
Definition ng_UpAblP6_EntropyMonoSplit_C : NewGreenFace :=
  MkNewGreenFace "UpAblP6_EntropyMonoSplit_C.v" 394 15 20260920 "PA6-08: EMS consolidation verification 11/11 zero-gap 15 pieces consuming A/B (T218)" "L457:m6f3e3c".
Definition ng_UpAblP6_Package : NewGreenFace :=
  MkNewGreenFace "UpAblP6_Package.v" 804 20 20260920 "PA6-13: v2 closing consolidation nine-branch supply closure 20 pieces consuming 10 (T221b)" "L804:mdd5945".
Definition ng_UpAblLogWall : NewGreenFace :=
  MkNewGreenFace "UpAblLogWall.v" 298 11 20260920 "paper-7 update line: LogWall wall-theoremization 11 pieces" "L309:m34d8df".
Definition ng_UpAblLogWallEq : NewGreenFace :=
  MkNewGreenFace "UpAblLogWallEq.v" 382 12 20260920 "paper-7 update line: LogWallEq bidirectional equivalence 12 pieces consuming LogWall (_tl3_)" "L382:md20088".
Definition ng_UpAblMetaEngine : NewGreenFace :=
  MkNewGreenFace "UpAblMetaEngine.v" 830 22 20260920 "paper-7 update line: MetaEngine engine 22 pieces (_tn series)" "L830:m9a9fa9".
Definition ng_UpAblMetaWorld3 : NewGreenFace :=
  MkNewGreenFace "UpAblMetaWorld3.v" 753 34 20260921 "N4 seat: non-degenerate kernel world machine face (TV operator, point-mass pair, exact power law + budget lower bound legs, 34 pieces)" "L833:m5ce18d".
Definition ng_UpAblMetaWindow : NewGreenFace :=
  MkNewGreenFace "UpAblMetaWindow.v" 207 8 20260921 "M4 seat: two-sided mixing window theorem (generic collapse leg new proof + World3 existence-side two legs conjunction, 8 pieces, Axioms none)" "L226:m066a30".
Definition ng_UpReqMixRealExec : NewGreenFace :=
  MkNewGreenFace "UpReqMixRealExec.v" 272 4 20260922 "R1EXE seat: Real-layer selector executification (R1 witness/proof separation + R3 lazy chain, mrx_ seven faces PA Closed, native k=15 at 173ms)" "L272:mf31fc2".
Definition ng_UpAblMetaTemp : NewGreenFace :=
  MkNewGreenFace "UpAblMetaTemp.v" 642 12 20260922 "M2R2 relay seat: temperature-modulus divergence (mtp_ twelve faces PA Closed, anchor divergence zero axioms)" "L642:m9816ce".
Definition ng_UpAblMetaDivThm : NewGreenFace :=
  MkNewGreenFace "UpAblMetaDivThm.v" 1931 26 20261002
  "meta-division proposition family collection and instantiation host: nine mtdc theorems over the bare lt le plus binding face with the ConjBridge first-field slot carried by the in-piece definition mtdc_lpc_supply resolved at real_lt_plus_compat_lt_le, twenty-six Qed in total" "L1931:m67d1fd".
Definition ng_PsQReindex : NewGreenFace :=
  MkNewGreenFace "PsQReindex.v" 579 19 20260922 "rx_-prefixed pair: psQ <-> bk_psd reindex lemmas + cross-decay chain first provable piece, 19 decls" "L594:m07533f".
Definition ng_UpAblB2WindowTie : NewGreenFace :=
  MkNewGreenFace "UpAblB2WindowTie.v" 276 15 20260922 "B2UP seat: window-tie executable witness family (Qed 0/Defined 15, statement ledger PA 10/10; env ledger 3 stdlib classical passengers disclosed per B2UP)" "L276:m118fce".
Definition ng_UpReqInvPosLazy : NewGreenFace :=
  MkNewGreenFace "UpReqInvPosLazy.v" 280 12 20260922 "InvPos seat: lazy inv-pos budget gate ivl_budget_at (PA 9/9, coqchk Axioms none, k=1 explicit-entry run; 12 exits incl. 5 inline one-line proofs)" "L280:m883b18".
Definition ng_UpQKTVCompose : NewGreenFace :=
  MkNewGreenFace "UpQKTVCompose.v" 245 2 20260922 "P2COMP seat: QK-to-TV one-step composition, constructive strictification +1 margin (qktv_abs_lt_two_side/qk_tv_iter_contraction PA Closed, G4 3-pass)" "L245:me1efd5".
Definition ng_UpAblMetaPackage : NewGreenFace :=
  MkNewGreenFace "UpAblMetaPackage.v" 150 2 20260922 "W3PKG seat: meta-package mpk_ -- cross-world triptych + world3 tv1-half (both Defined-terminated) + 7 re-export aliases over three green suppliers (PA 14, G3 self-face magic=0)" "L150:ma9c4fe".
Definition ng_P7BoundedSoftmaxDeep : NewGreenFace :=
  MkNewGreenFace "P7BoundedSoftmaxDeep.v" 471 15 20260922
  "R112 six-row topo fix enrollment (7aeac35, order L496 over 578-line baseline, md5 4614b0b2); 18 decls / 15 traced exits all Closed; born-in-place three-gate green" "L490:mf2a25e".
Definition ng_LoHiSqueeze : NewGreenFace :=
  MkNewGreenFace "LoHiSqueeze.v" 190 4 20260922
  "R112 topo fix enrollment (7aeac35, order L497/578-line baseline, md5 345b5868); dependency-adjacent placement verified; 4/4 exits Closed; three-gate green" "L190:m345b58".
Definition ng_GibbsFamilyExt : NewGreenFace :=
  MkNewGreenFace "GibbsFamilyExt.v" 443 13 20260922
  "R112 topo fix enrollment (7aeac35, order L552/578-line baseline, md5 d6750177); cascade face cleared (base stub 631B, no S-series edge); 13/13 exits Closed; three-gate green" "L417:m89b225".
Definition ng_PA_AttnSqrt : NewGreenFace :=
  MkNewGreenFace "PA_AttnSqrt.v" 276 12 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 c05b40, L276); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L276:mc05b40".
Definition ng_PA_CW220_Extensions : NewGreenFace :=
  MkNewGreenFace "PA_CW220_Extensions.v" 1677 42 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 5ad943, L1677); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L1677:m5ad943".
Definition ng_PA_DTPT_Bridge_Dep : NewGreenFace :=
  MkNewGreenFace "PA_DTPT_Bridge_Dep.v" 317 0 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 124ee5, L317); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L323:mfbb269".
Definition ng_PA_ExpOneEnvelope : NewGreenFace :=
  MkNewGreenFace "PA_ExpOneEnvelope.v" 527 29 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 e2cbe6, L527); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L491:m97cd65".
Definition ng_PA_FirewallReqDischarge : NewGreenFace :=
  MkNewGreenFace "PA_FirewallReqDischarge.v" 296 5 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 4c1bac, L296); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L296:m4c1bac".
Definition ng_PA_PolyIntegral : NewGreenFace :=
  MkNewGreenFace "PA_PolyIntegral.v" 357 17 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 6ba7f6, L357); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L357:m6ba7f6".
Definition ng_PA_TempMonoW2Mark : NewGreenFace :=
  MkNewGreenFace "PA_TempMonoW2Mark.v" 277 5 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 1b8f64, L277); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L204:mca2410".
Definition ng_PA_TempSoftmaxInstantiation : NewGreenFace :=
  MkNewGreenFace "PA_TempSoftmaxInstantiation.v" 420 6 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 349ea1, L420); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L386:m98bc57".
Definition ng_PA_ToyR_IdSlotTranslate : NewGreenFace :=
  MkNewGreenFace "PA_ToyR_IdSlotTranslate.v" 195 7 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 3f064f, L195); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L151:m603a36".
Definition ng_PA_ToyR_SecondLawConsume : NewGreenFace :=
  MkNewGreenFace "PA_ToyR_SecondLawConsume.v" 389 9 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 2e8c46, L389); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L409:mc6abd2".
Definition ng_PA_ToyR_SupplyAssembly : NewGreenFace :=
  MkNewGreenFace "PA_ToyR_SupplyAssembly.v" 347 21 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 5fcbe3, L347); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L347:m5fcbe3".
Definition ng_PA_ToyR_fa57_ext : NewGreenFace :=
  MkNewGreenFace "PA_ToyR_fa57_ext.v" 248 11 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 1286ae, L248); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L248:m1286ae".
Definition ng_PA_UpAblAbsSumLeB : NewGreenFace :=
  MkNewGreenFace "PA_UpAblAbsSumLeB.v" 364 11 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 9a7fdb, L364); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L383:mfcafa7".
Definition ng_PA_UpAblD1S3_fep_UpReqSteadyThermo : NewGreenFace :=
  MkNewGreenFace "PA_UpAblD1S3_fep_UpReqSteadyThermo.v" 165 5 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 6b64c1, L165); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L182:m6843c3".
Definition ng_PA_UpAblD1S4_UpReqStepKLEtaInst : NewGreenFace :=
  MkNewGreenFace "PA_UpAblD1S4_UpReqStepKLEtaInst.v" 118 5 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 b7106e, L118); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L138:m895f40".
Definition ng_PA_UpAblD2_AbsLeId_RI_DO : NewGreenFace :=
  MkNewGreenFace "PA_UpAblD2_AbsLeId_RI_DO.v" 157 5 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 7e3991, L157); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L162:mb47060".
Definition ng_PA_UpAblMetaWindow : NewGreenFace :=
  MkNewGreenFace "PA_UpAblMetaWindow.v" 229 0 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 c0901e, L229); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L229:mc0901e".
Definition ng_PA_UpAblT1_UpFirewallReq : NewGreenFace :=
  MkNewGreenFace "PA_UpAblT1_UpFirewallReq.v" 118 5 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 206e3b, L118); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L136:m0cceb9".
Definition ng_PA_UpDissip : NewGreenFace :=
  MkNewGreenFace "PA_UpDissip.v" 803 38 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 0660de, L803); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L803:m0660de".
Definition ng_PA_UpStepKLM3 : NewGreenFace :=
  MkNewGreenFace "PA_UpStepKLM3.v" 665 18 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 494c15, L665); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L641:m9d5cd3".
Definition ng_ToyR_BeukersLists : NewGreenFace :=
  MkNewGreenFace "ToyR_BeukersLists.v" 576 29 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 c483b4, L576); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L576:mc483b4".
Definition ng_ToyR_BeukersVariant : NewGreenFace :=
  MkNewGreenFace "ToyR_BeukersVariant.v" 547 30 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 3d42c9, L547); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L547:m3d42c9".
Definition ng_ToyR_EntropyMonoSplitInst : NewGreenFace :=
  MkNewGreenFace "ToyR_EntropyMonoSplitInst.v" 298 8 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 40f3d9, L298); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L943:m01b7c3".
Definition ng_ToyR_GibbsFamilyExt : NewGreenFace :=
  MkNewGreenFace "ToyR_GibbsFamilyExt.v" 454 13 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 d3b3d8, L454); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L454:md3b3d8".
Definition ng_ToyR_Ln2Integrality : NewGreenFace :=
  MkNewGreenFace "ToyR_Ln2Integrality.v" 508 27 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 871ae3, L508); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L508:m871ae3".
Definition ng_ToyR_NatLenPos : NewGreenFace :=
  MkNewGreenFace "ToyR_NatLenPos.v" 128 4 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 475527, L128); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L128:m475527".
Definition ng_ToyR_RateTheoryAblation : NewGreenFace :=
  MkNewGreenFace "ToyR_RateTheoryAblation.v" 233 5 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 7d324c, L233); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L233:m7d324c".
Definition ng_ToyR_SecondLawConsume : NewGreenFace :=
  MkNewGreenFace "ToyR_SecondLawConsume.v" 393 9 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 9e3e16, L393); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L393:m9e3e16".
Definition ng_ToyR_SumEqListFeed : NewGreenFace :=
  MkNewGreenFace "ToyR_SumEqListFeed.v" 198 8 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 39fb1a, L198); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L198:m39fb1a".
Definition ng_ToyR_SupplyAssembly : NewGreenFace :=
  MkNewGreenFace "ToyR_SupplyAssembly.v" 351 21 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 8e7e36, L351); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L298:mdb72cc".
Definition ng_ToyR_UpAblP6_GibbsFamilyExt : NewGreenFace :=
  MkNewGreenFace "ToyR_UpAblP6_GibbsFamilyExt.v" 184 5 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 6a07fd, L184); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L184:m6a07fd".
Definition ng_ToyR_UpAblP6_UniformLimit : NewGreenFace :=
  MkNewGreenFace "ToyR_UpAblP6_UniformLimit.v" 182 3 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 6cb954, L182); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L182:m6cb954".
Definition ng_ToyR_UpAblP7_AbsNonNeg : NewGreenFace :=
  MkNewGreenFace "ToyR_UpAblP7_AbsNonNeg.v" 374 13 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 6d95b2, L374); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L354:mbedc67".
Definition ng_ToyR_UpAblP7_LoHiCross : NewGreenFace :=
  MkNewGreenFace "ToyR_UpAblP7_LoHiCross.v" 126 3 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 6164aa, L126); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L139:mb04f9d".
Definition ng_ToyR_UpAblP7_LoHiSqueeze : NewGreenFace :=
  MkNewGreenFace "ToyR_UpAblP7_LoHiSqueeze.v" 287 7 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 d8d6c8, L287); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L439:m10caa0".
Definition ng_ToyR_UpAblP7_Paper7Ablation_S1inst : NewGreenFace :=
  MkNewGreenFace "ToyR_UpAblP7_Paper7Ablation_S1inst.v" 292 6 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 bdfade, L292); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L260:mfe2c8f".
Definition ng_ToyR_UpAblP7_UMixSelect : NewGreenFace :=
  MkNewGreenFace "ToyR_UpAblP7_UMixSelect.v" 209 4 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 e31c5b, L209); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L221:mdfa24d".
Definition ng_ToyR_fa56b_ext : NewGreenFace :=
  MkNewGreenFace "ToyR_fa56b_ext.v" 292 12 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 5d4f38, L292); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L381:mb23975".
Definition ng_ToyR_fa57_ext : NewGreenFace :=
  MkNewGreenFace "ToyR_fa57_ext.v" 251 11 20260923
  "R116 piece-A tail-insert wave (VET8A C-pure-new; tree md5 809125, L251); zero interdependency, deps order/stdlib-resolved; four-gate executed R116b" "L251:m809125".
Definition ng_UpAblDeltaStarGeneral : NewGreenFace :=
  MkNewGreenFace "UpAblDeltaStarGeneral.v" 577 40 20260923
  "DSNR seat: dsgen_ generalization family (PA 4-route Closed: dsgen_main/rowstoch/feasible/optimal_ge3; G3 separate-extraction Obj.magic=0; G4 Axioms none; ng_qed token-level re-measured 40 (PREP 33 was line-start grep face, VERIFY [N-1] corrected); requires UpAblDeltaStarSuboptimal same-wave registration; WangWW self-trap lexicon exemption noted)" "L704:m0ba7d2".
Definition ng_uabl_attn_full_instance : NewGreenFace :=
  MkNewGreenFace "uabl_attn_full_instance.v" 135 2 20260924
  "R124 single-entry supply module: BoundedSoftmax 19-field Fin2 default instance as uabl_-prefixed named rows; one Require Import line exposes full namespace via six Require Export; Part A-C rows verbatim-identical to upstream faces (zero face-conversion tax); PA Closed x4 (bs_abs_id/bs_lpc_id/expf_pos/bs_abs); G3 Separate Extraction Obj.magic=0 (ml 10f2d638 / mli 6afe7ea0 anchors); born-in-place four-gate green 20260924; sandbox/Live/vo triple md5 c40c13a1 pinned; fa53_compat_abs required internally unchanged" "L149:m70bfa8".
Definition ng_BBDBridgeSupply : NewGreenFace :=
  MkNewGreenFace "BBDBridgeSupply.v" 146 5 20260924
  "Batch-2 Type-A tail-insert first companion piece (Boltzmann free-energy bridge sum-interface supply: three csm_-based theorems + two bridges); born-in-place four-gate 20260924 by seat EB2: G2 EXIT=0 PA 5/5 Closed vo magic 436f712100015ff4; G3 self-scope 0 (R19-F1 extraction evidence gap cured by EB2 probe in _teb2_g3out, Separate Extraction of the three theorems, BBD.ml zero magic); G4 coqchk Axioms none; deps all in-tree current, leaf at order L644 anchor R124-988a53 sha1-6" "L159:m7c8e63".
Definition ng_UpReqSamplingFeed : NewGreenFace :=
  MkNewGreenFace "UpReqSamplingFeed.v" 293 22 20260924
  "Batch-2/3 companion supply piece (usrq_ 22 supply theorems for ReqUContraction two-section sum honest-premise interfaces); born-in-place four-gate 20260924 by seat EB2: G2 EXIT=0 PA 22/22 Closed vo magic 436f712100015ff4; G3 self-scope 10 DECLARED residuals (6 D-form abs-twin abstract-le destructive reads X1-#30-slot-frozen class, 2 B-form sum_pos sigT/InT witness boxing p2wb class, 2 abstract-relation Coq_inl boxings z-twin; zero E/L/T sites so fix-3 not applicable; same class as in-tree mtdc/p2wb declared residuals, P2 deferred; W23 ledger L99 declared no probe, EB2 re-verify declares on its behalf); G4 coqchk Axioms none; deps all in-tree current, leaf at order L645 anchor R124-7ccbe2 sha1-6" "L306:m94fb98".
Definition ng_UpReqCf2TvGenSupply : NewGreenFace :=
  MkNewGreenFace "UpReqCf2TvGenSupply.v" 192 3 20260925
  "P7FIN2 piece-1+2 supply: cf2-TV nonneg strong+normalized forms and reverse true-equivalence (plain-form restoration, in-piece normalization, both directions machine-checked; V-C1 upgraded); PA 3/3 Closed; G3 single-command three-constant extraction Obj.magic=0; G4 coqchk 3 transitive axioms CONTAINMENT-EQUAL zero-new; born-in-place four-gate green 20260925; triple md5 bcac27f1" "L467:maf4a9a".
Definition ng_UpAblBYUpperTight : NewGreenFace :=
  MkNewGreenFace "UpAblBYUpperTight.v" 189 5 20260925
  "BY upper-tightening: btight_ half-fuel tight bound, five theorems, requires UpAblBYLowerBound (intra-set topo order); four-gate green on current HEAD 20260925, extraction Obj.magic=0, coqchk Axioms none; md5 4f4990 (J7-identical)" "L423:mc9a025".
Definition ng_UpAblD1S12_UpReqAttnUniformLimit : NewGreenFace :=
  MkNewGreenFace "UpAblD1S12_UpReqAttnUniformLimit.v" 90 4 20260925
  "FA-D1S12 supply pack 1: AlmUniform 7 data slots as bool finite-set instances (uabd1s12_ul_), zero Require on mother P3S1, slot reconciliation PASS; four-gate green 20260925, extraction Obj.magic=0, coqchk Axioms none; md5 042868" "L103:m0a601c".
Definition ng_UpAblD1S12_UpReqAttnMassSplit : NewGreenFace :=
  MkNewGreenFace "UpAblD1S12_UpReqAttnMassSplit.v" 86 4 20260925
  "FA-D1S12 supply pack 2: AmsMassSplit 8 data slots bool instances (uabd1s12_ams_), zero Require on mother, slot reconciliation PASS; four-gate green 20260925, extraction Obj.magic=0, coqchk Axioms none; md5 b9a01d" "L98:me560a7".
Definition ng_UpAblD1S12_UpReqAttnQ18Tail : NewGreenFace :=
  MkNewGreenFace "UpAblD1S12_UpReqAttnQ18Tail.v" 86 4 20260925
  "FA-D1S12 supply pack 3: AqtTail 8 data slots bool instances (uabd1s12_aqt_), zero Require on mother, slot reconciliation PASS; four-gate green 20260925, extraction Obj.magic=0, coqchk Axioms none; md5 03a40f" "L98:m3ce6ec".
Definition ng_UpAblD1S13_UpReqAlignClose : NewGreenFace :=
  MkNewGreenFace "UpAblD1S13_UpReqAlignClose.v" 154 2 20260925
  "FA-D1S13 supply pack 1: UacClose residual 16 slots (uabd1s13_), zero Require on mother, slot reconciliation PASS; four-gate green 20260925, extraction own ml Obj.magic=0 (closure 71 on documented S07 artifact trail), coqchk Axioms none; md5 dd1670" "L168:ma2a261".
Definition ng_UpAblD1S13_AlignIdUnclosed : NewGreenFace :=
  MkNewGreenFace "UpAblD1S13_AlignIdUnclosed.v" 117 2 20260925
  "FA-D1S13 supply pack 2: AiuBackwardKL residual 14 slots (S2/S3-claimed slots excluded per header ledger), zero Require on mother, slot reconciliation PASS; four-gate green 20260925, extraction own ml Obj.magic=0 (closure 71 documented S07 trail), coqchk Axioms none; md5 45d9ae" "L126:me099dc".
Definition ng_UpReqPaperAnchor : NewGreenFace :=
  MkNewGreenFace "UpReqPaperAnchor.v" 244 14 20260925
  "R114 ANCHOR-A paper-reference anchor mechanism: pan_anchor_list named anchors + pan_find_* retrievers + triple invariants (sym/file/md5_len/day), pure Ascii/String zero project deps, never-in-tree verified by git archaeology; four-gate green 20260925, extraction Obj.magic=0, coqchk Axioms none; md5 b49e12" "L235:m4a7890".
Definition ng_p2a_AttnClimClose : NewGreenFace :=
  MkNewGreenFace "p2a_AttnClimClose.v" 164 4 20260926
  "Ablation drop piece, eng-package AD tier2 batch-2: original text kept verbatim, only p2a_attn_tv_seq_clim_zero (orig L112) proof body swapped to toy proof (2 sentences, definition-layer controlled unfolding); declarations and references unchanged, zero new Require; R15 candidate trio, EX-BOX ruled patched-but-unregistered, compile after EX-REG enrollment; md5 5dc9d1" "L302:m579621".
Definition ng_p3a_TempDualBoolSlots : NewGreenFace :=
  MkNewGreenFace "p3a_TempDualBoolSlots.v" 169 6 20260926
  "Ablation drop piece B-ablatable: original text kept verbatim, only p3a_bsum_ext (orig L51, 7-clause blade body; L828 Theorem 10.13 four-sum slots = open pool S05 three slots) proof body swapped to toy proof; declarations and references unchanged, zero new Require; R15 candidate trio, EX-BOX ruled patched-but-unregistered, compile after EX-REG enrollment; md5 658d14" "L183:ma9da9c".
Definition ng_AbsLeIdReal53 : NewGreenFace :=
  MkNewGreenFace "AbsLeIdReal53.v" 134 6 20260926
  "Real concrete-layer le-version absolute-value identity lemma family: main r53_real_abs_ge_zero_id (le zero a -> Id (abs a) a, Real-layer standalone), plus strict/eq/le shift extensions and multiplicative compat r53_real_abs_mult_id; independent of abstract fa53 piece, Require-reuse only; all Qed closed, zero admit literals, no classical logic, Set-layer statements zero Prop leak, Print Assumptions all Closed; R15 candidate trio; md5 b69e18" "L134:mb69e18".
Definition ng_abl_W9_slice57_10 : NewGreenFace :=
  MkNewGreenFace "abl_W9_slice57_10.v" 236 1 20260928
  "Ablation drop piece: S10/S12 zero-consumer nine-slot 800-line window re-audit verdict (true-zero 5 + erratum 4 + Context 2 no-delete) + SFRicciBlock whole-section unit retirement plan + fisher numeric instance discharge (SqWall iff rLPO equivalence wall verdict); R2'' 3a PASS Closed=20 three-ledger zero diff; hard-requires UpReqSqrt3Irrational (R75P co-enrollment, order L424); md5 0d7105" "L236:m0d7105".
Definition ng_abl_Hqarch_bernoulli_04 : NewGreenFace :=
  MkNewGreenFace "abl_Hqarch_bernoulli_04.v" 370 22 20260928
  "Ablation drop piece: Q-layer Bernoulli lower bound (1+q)^n >= 1+n*q independent reproof + Hqarch site-shape interface lemma (closure slice 1/2); zero Require self-contained; verdict chain R1' PASS -> R2'' maintained; four-gate green, PA Closed, extraction Obj.magic=0, coqchk Axioms none; md5 bedb9d" "L370:mbedb9d".
Definition ng_abl_Hqarch_bridge_06 : NewGreenFace :=
  MkNewGreenFace "abl_Hqarch_bridge_06.v" 176 5 20260928
  "Ablation drop piece: Q-layer Archimedean nat witness core (Z_lt_le_dec two-branch construction) + last-predecessor n witness production + Hqarch full-site closure (bridge 2/2, consumes piece 04); R1' PASS -> R2'' maintained; md5 c2f617" "L170:m9782a5".
Definition ng_abl_arctan_diff_16 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_diff_16.v" 443 7 20260928
  "Ablation drop piece: workorder 9a-yi first slice - HasIncr eps-linear approximation predicate + sum-difference rules true construction + b3rr interior wiring; main theorem abl9_atan_diff_formula breakpoint registered (first slice, continuation in piece 19); ruled into final state per verdict 3; md5 26c082" "L443:m26c082".
Definition ng_abl_arctan_diff_19 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_diff_19.v" 489 6 20260928
  "Ablation drop piece: workorder 9a-yi continuation slice - breakpoint-1 interior-consistency delta closure (conditional step-bound lemma + Region-relativized consistency instance, delta independent of u) + breakpoint-2 chained-rule Q core four pieces; main formula still open (breakpoints 2/3/4 registered); R-round independent review pending next wave (loud note); md5 bc3f9b" "L489:mbc3f9b".
Definition ng_abl_R2Bishop_unfinished_01 : NewGreenFace :=
  MkNewGreenFace "abl_R2Bishop_unfinished_01.v" 148 2 20260928
  "Ablation drop piece: resolves two R2BishopLogSel header open items - rb_le_b_mult_r (le_B right-multiplication order preservation, strict branch via e' := eps * real_inv_pos c true construction) and rb_valid_up (upward lineage / valid-site upward closure); R1' WITH-NOTES -> R2'' maintained; md5 803538" "L148:m803538".
Definition ng_abl_MixLogAB_htv_free_02 : NewGreenFace :=
  MkNewGreenFace "abl_MixLogAB_htv_free_02.v" 167 0 20260928
  "Ablation drop piece: Htv-slot elimination ablation for MixLogA/MixLogB k_select (caller certificate internalizes real_arch -> Qmake(Z.of_nat Nv) 1 -> inl, domain strictly enlarged); X17 ghost-written ledger (three-link authorization chain) -> R2'' check-1 PASS + anti-forgery re-audit maintained; md5 67a768" "L167:m67a768".
Definition ng_abl_Ln2_native_escape_03 : NewGreenFace :=
  MkNewGreenFace "abl_Ln2_native_escape_03.v" 315 11 20260928
  "Ablation drop piece: ln2 native escape window - d_n recursion mother line as true Fixpoint + explicit quotient witness + Z-layer scaling chain; cannot-fit negative certificate + conditional escape interface (honest B-class, no A-grade impersonation); after nine fixes R2'' check-2 independent reproduction PASS (Closed=5, Obj.magic=0, extraction output byte-SAME with legacy) maintained; md5 fef3da" "L308:m1a4a01".
Definition ng_abl_SupplyRemRefuted_07 : NewGreenFace :=
  MkNewGreenFace "abl_SupplyRemRefuted_07.v" 187 3 20260928
  "Ablation drop piece: machine-checked refutation of sa_supply_rem, t0_supply_rem_refuted : sa_supply_rem -> False (spec-level result, Print Assumptions Closed under the global context; holds under library fixed gears sa_A / sa_theta=1/2 / sa_clo=lne_B); R1' PASS -> R2'' maintained; md5 a44e66" "L187:ma44e66".
Definition ng_abl_W9_Afamily_08 : NewGreenFace :=
  MkNewGreenFace "abl_W9_Afamily_08.v" 401 34 20260928
  "Ablation drop piece: S10 A-family numeric index-bound 34-slot batch instantiation discharge (workorder 3.1 A36 gauge remainder 2 slots honestly registered, not force-closed; original proof bodies carried verbatim incl. 93-line representative piece); R1' WITH-NOTES -> R2'' maintained; md5 09536b" "L401:m09536b".
Definition ng_abl_W9_slice34_09 : NewGreenFace :=
  MkNewGreenFace "abl_W9_slice34_09.v" 254 5 20260928
  "Ablation drop piece: S11 dead-spec disposal - 4 slots registered retired + dead-spec shape constructively landed in two subdomains via witness bridge; arctan-prime live-slot consumption face precisely measured (W-A 21-consumption corrected to 1 direct + 1 transitive) + assessment registered; R1' PASS -> R2'' maintained; md5 d2bfb9" "L254:md2bfb9".
Definition ng_abl_SecondLaw_inst_11 : NewGreenFace :=
  MkNewGreenFace "abl_SecondLaw_inst_11.v" 226 7 20260928
  "Ablation drop piece: SecondLawQuantified five-section hypothesis list-sum instantiation discharge (sumpos independent construction chain + sumext/sumlinear/sumadd library closure + T_pos:=2 numeric discharge + five section-shape machine anchors + five filler pieces); covered by R2'' final-state pre-check matrix (honest note); md5 8fc051" "L226:m8fc051".
Definition ng_abl_W9_pi_widen_13 : NewGreenFace :=
  MkNewGreenFace "abl_W9_pi_widen_13.v" 897 26 20260928
  "Ablation drop piece: cos_pi_half_unique widened-domain widened2 (3/2 < w < 7/2 with cos w == 0 implies w == cos_pi_half) + math kernel trio (tail-even pairing induction / S4 anchor / eps assembly two branches); R2'' check-3b PASS (source anchors 7/7, S4 anchor numeric independent verification bit-exact) -> anti-forgery re-audit maintained; md5 c246d6" "L897:mc246d6".
Definition ng_abl_arctan_smallincr_15 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_smallincr_15.v" 175 1 20260928
  "Ablation drop piece: workorder 9a-jia small-increment refinement abl_atan_small_incr (b3rr basepoint r:=0 instantiation + zero-transfer five steps; S12 cone-exit verdict executed) - step-4 supply ready; covered by R2'' final-state pre-check matrix (honest note); md5 ed8aa2" "L175:med8aa2".
Definition ng_PAReanchor643 : NewGreenFace :=
  MkNewGreenFace "PAReanchor643.v" 1617 0 20260928
  "K1 joint re-anchor data module: 1533 anchors retested on the 643 tree; 468 current tree governed by K-calibration supplement (CalSnap468); zero Require (Stdlib String only), zero consumers, lightest topology; bundled cross-machine .vo not trusted, born-in-place recompile for evidence; md5 96bc6e" "L1617:m96bc6e".
Definition ng_DeletedLineage643 : NewGreenFace :=
  MkNewGreenFace "DeletedLineage643.v" 391 0 20260928
  "K2 deletion-lineage data module: 48 deleted pieces, 216 declarations four-way classified; zero Require, zero consumers; md5 e2a34e" "L391:me2a34e".
Definition ng_CertSnap643 : NewGreenFace :=
  MkNewGreenFace "CertSnap643.v" 810 0 20260928
  "K3 certification snapshot data module: 643 tree fingerprint; 468 current tree governed by CalSnap468; zero Require, zero consumers; bundled cross-machine .vo not trusted; md5 826593" "L810:m826593".
Definition ng_CalSnap468 : NewGreenFace :=
  MkNewGreenFace "CalSnap468.v" 154 0 20260928
  "K-calibration data module: delete-193 add-18 dual-list counts verified against the 468 tree, 10 spot checks all hit; zero Require, zero consumers; distinct tree gauge from CertSnap643 (468 vs 643), header self-declared, do not conflate; md5 10533a" "L154:m10533a".
Definition ng_abl_arctan_diff_20 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_diff_20.v" 675 17 20260930
  "arctan difference formula continuation piece: composite slope exact identity abl9_slope_id, small-span constancy criterion abl9_const_crit with pointwise tail bound abl9_real_tail_bnd, plus seven pure-addition lemmas (abl9_q_path_den, abl9_Qabs_le_self, abl9_arctan_wd_real, abl9_arctan_zero_pt, abl9_q_abs_two_sided_le etc.; joint prerequisite of pieces 40/45); main theorem abl9_atan_diff_formula registered as open; requires S01-S11 and abl_arctan_diff_19, 12 code consumers as of 20261002 fresh scan (abl_arctan_diff_40, abl_arctan_diff_41, abl_arctan_diff_45, abl_arctan_diff_47, abl_arctan_diff_51, abl_arctan_diff_60, abl9_atan_diff_a2_56, abl9b_ext_chain_54, abl9b_int_prep_57, abl9b_rho_chain_53, abl9b_rhs_chain_59, ablt9_rhscc_scinst); md5 33437d" "L675:m33437d".
Definition ng_abl9b_rho_chain_53 : NewGreenFace :=
  MkNewGreenFace "abl9b_rho_chain_53.v" 1066 41 20260930
  "A2B3 batch layer-1 three groups: rho-parameterized telescope over the piece-51 engine (signature-preserving), scaled-domain certificate, clamp-3/4 representative on the w side; supply construction for the interior-point main-formula chain; zero batch-internal dependencies; 41 closures verified Closed; md5 6eff3e" "L1066:m1d5855".
Definition ng_abl9b_ext_chain_54 : NewGreenFace :=
  MkNewGreenFace "abl9b_ext_chain_54.v" 1499 32 20260930
  "A2B3 batch layer-2 LHS-half assembly: four Q-side blocks, Hconv parameter-slot supply construction, real_eq <-> (M1,M2) translation wrappers; zero batch-internal dependencies; 32 closures verified Closed (plus 9 Definitions); md5 cb7ca7" "L1499:ma0a7c3".
Definition ng_abl9b_int_prep_57 : NewGreenFace :=
  MkNewGreenFace "abl9b_int_prep_57.v" 507 12 20260930
  "A2B3 batch integration-preparation three blocks, twelve pieces: piece-52 bridge retirement migration, assembly-chain clamp alignment, 9b-4 skeleton (interface face incl. A2_formula); 12 closures verified Closed; md5 ea81b8" "L507:mea81b8".
Definition ng_abl9b_rhs_chain_59 : NewGreenFace :=
  MkNewGreenFace "abl9b_rhs_chain_59.v" 463 16 20260930
  "A2B3 batch layer-2 leg-c four blocks: clamp 1-Lipschitz, arctan sequence term-level congruence, Qinv continuity auxiliaries, RHS_m -> RHS closure skeleton; 16 closures verified Closed; md5 04a02a" "L463:ma16c30".
Definition ng_abl9_atan_diff_a2_56 : NewGreenFace :=
  MkNewGreenFace "abl9_atan_diff_a2_56.v" 2420 29 20260930
  "A2B3 batch main-formula A2-shape closure final form (quantifier order x Hx leading, Hd proof-term verbatim, abstract-skeleton front-slot docking; proved result abl9_atan_diff_formula); 29 closures verified (29=29=29 triple-equal); md5 6572a2" "L2420:m6cc63c".
Definition ng_abl9b_land_58 : NewGreenFace :=
  MkNewGreenFace "abl9b_land_58.v" 322 6 20260930
  "A2B3 batch 9b-4 landing two blocks: five equivalence-carrier pieces, six inhabitation pieces (A2-shape interface proxy carriers); 6 closures verified Closed (plus 7 Definitions and 1 Record); md5 0546df" "L322:m0546df".
Definition ng_abl9b_skeleton_30 : NewGreenFace :=
  MkNewGreenFace "abl9b_skeleton_30.v" 853 12 20260930
  "9b-1 assembly skeleton: domain bound abl9b_dom_pos, w bound abl9b_w_bounds (|w| <= (4/3)|h|, Hw certificate material), and the main assembly skeleton carrying the 9a-yi difference-formula slot as explicit hypothesis Hdiff with the (1/2) contraction factor in the delta recipe; zero batch-internal dependencies; 12 closures verified Closed; md5 22df62" "L853:me06698".
Definition ng_abl_arctan_cert_bridge_21 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_cert_bridge_21.v" 690 14 20260930
  "X24' real-layer certificate bridge precast: w real construction abl9_brg_w_real, pointwise asymptotic projection abl9_brg_w_proj, certificate-independent alignment abl9_brg_w_ext, one-plus-w-squared identity bridges in division and kernel shapes, w-increment identity bridges in division and kernel shapes, and the |w|<1 all-n domain certificate (8/15 bound); zero batch-internal dependencies; 14 closures verified Closed; md5 4a4470" "L690:m4a4470".
Definition ng_abl_arctan_diff_40 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_diff_40.v" 382 4 20260930
  "real lifting of the chain-rule composite slope identity abl9_slope_id_real: the piece-20 Q-layer identity raised to real_eq via the pointwise asymptotic-equality closer abl9_brg_pt_eq and the real_inv_proj projection chain, plus the D1-route domain certificates abl9_wpath_pt_bnd and abl9_brg_wpath_dom at the new-generation abl9_q_path_den use site; 4 closures verified Closed; md5 fc1821" "L382:m3bf2ae".
Definition ng_abl_arctan_diff_41 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_diff_41.v" 384 12 20260930
  "9a-yi part-3 N equal-step chain: Q-layer subdivision arithmetic (qs recurrence, positivity qs_pos, Z bridge qs_Z, eps/(2N) budget positivity abl9_eps_2N_pos), real-layer subdivision topology, and chain composition pieces abl9_walk, abl9_nchain_eq, abl9_nchain_walk, abl9_nchain_crit raising a uniform single-step increment estimate to the N-step chain real_eq; 12 closures verified Closed; md5 b1735c" "L384:m121006".
Definition ng_abl_arctan_diff_45 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_diff_45.v" 192 3 20260930
  "9a-yi main-formula closure advance: arctan argument well-definedness abl9_arctan_arg_wd, legacy item-1 real-layer single-shot wrapper abl9_Hcert_real, and the quantitative chain engine abl9_const_chain with N chosen by eps and remainder sum (8/3)|h|^2/N tending to zero; 3 closures verified Closed; md5 9eb679" "L192:m8d491e".
Definition ng_abl_arctan_diff_47 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_diff_47.v" 1057 18 20260930
  "9a-yi main-theorem assembly advance: assembly joining of piece-40 (real bridge) and piece-41 (N equal-step chain), yielding the assembly-form main theorem abl9_atan_diff_formula_asem and the inv form abl9_atan_diff_formula_inv (piece-20 B use site), with the assembly domain Hh4 tightened to pointwise |h_n| <= 1/4 for all n; 18 closures verified Closed; md5 2055f8" "L1057:m2055f8".
Definition ng_abl_arctan_diff_51 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_diff_51.v" 269 3 20260930
  "9a-yi main-formula closure continuation: the real_le pointwise projector abl9_real_le_proj_sl, a self-built quantitative telescope (the piece-41/45 chain engines used purely compositionally, witnesses chosen by eps with eps relaxation propagated layer by layer), and the remainder verdict (single step |delta phi| <= c|s| plus remainder (8/3)|s|^2; N equal steps cannot be omitted); 3 closures verified Closed; md5 dabb92" "L269:ma6419d".
Definition ng_abl_arctan_diff_60 : NewGreenFace :=
  MkNewGreenFace "abl_arctan_diff_60.v" 616 9 20260930
  "9a-yi main-formula continuation (X60 shape): bridge closure plus the GAP verdict piece group (GAP-1 first verdict: the draft RHS slot domain certificate is unsatisfiable under the draft hypotheses, coupled with the draft hypothesis revision decision); 9 closures verified Closed; md5 391b62" "L616:m391b62".
Definition ng_LW0LeibWindow : NewGreenFace :=
  MkNewGreenFace "LW0LeibWindow.v" 1896 115 20261003
  "Leibniz window family: alternating-series limit separation, escape obstacles and family separation; in-place, registration only" "L1896:me425ae".
Definition ng_LW3ETranscendental : NewGreenFace :=
  MkNewGreenFace "LW3ETranscendental.v" 1174 58 20261001
  "M3-C1 chief: transcendence of e as explicit nonzero separation witness, four Set-level premises; PA=45 all Closed" "L1174:m68c059".
Definition ng_LW3KnzValue : NewGreenFace :=
  MkNewGreenFace "LW3KnzValue.v" 83 3 20261001
  "K-face nonzero witness anchor (p372): lam/Kinst/lc three pins via lw3_Kinst_spec bridge" "L83:mbfe3a8".
Definition ng_LW3CountEBound : NewGreenFace :=
  MkNewGreenFace "LW3CountEBound.v" 134 3 20261001
  "count*E<1 anchor instantiation (p374, N=1, m=3, E=lw3_decay_E 3) with transparent value pins" "L134:m04069f".
Definition ng_LW3KLegProbe : NewGreenFace :=
  MkNewGreenFace "LW3KLegProbe.v" 92 1 20261001
  "K-leg general-shape falsification: witness-type empties on zero-example polynomial; material-grade, registered not installed (CANDZERO)" "L92:m8e6cb0".
Definition ng_LW3FamScale : NewGreenFace :=
  MkNewGreenFace "LW3FamScale.v" 276 10 20261001
  "family-scale fbuild variant with factorial scaling and two-scale reversal verdicts on variant family (anchor)" "L276:m11df37".
Definition ng_LW3VarTSumBound : NewGreenFace :=
  MkNewGreenFace "LW3VarTSumBound.v" 138 6 20261001
  "variable-T triangle-sum bound family: per-node lambda upper bound, abs-sum triangle kernel, const/scale linears" "L138:m0ed2ef".
Definition ng_LW3JointFill : NewGreenFace :=
  MkNewGreenFace "LW3JointFill.v" 351 15 20261001
  "joint two-scale sigT fill for the anchor family target with per-node total-sum bound witnesses (case-A reshaped)" "L351:mc58b54".
Definition ng_LW3DualBridge : NewGreenFace :=
  MkNewGreenFace "LW3DualBridge.v" 245 6 20261001
  "variant-line dual lemma and scaled-family bridge over replicated family-scale surface (case-A reshaped)" "L245:mae43bb".
Definition ng_LW3ESlot : NewGreenFace :=
  MkNewGreenFace "LW3ESlot.v" 314 11 20261001
  "E-slot real-half closing: strict main theorem via realconst/realexp projections and geometric bound chain; kills slot explicit premise" "L314:m4cd525".
Definition ng_LW3P2Prod : NewGreenFace :=
  MkNewGreenFace "LW3P2Prod.v" 113 3 20261001
  "endpoint functional evaluation bridge (229 renamed per decision point 10); cross-line read-only consumption upstream of P2Carrier" "L113:mfb6d8c".
Definition ng_LW3P2Carrier : NewGreenFace :=
  MkNewGreenFace "LW3P2Carrier.v" 129 4 20261001
  "p-square carrier conditional form with Q transport; Real half carried as explicit GAPASUME premise slot (condition (c) permanent)" "L129:m097ddc".
Definition ng_LW3Kills : NewGreenFace :=
  MkNewGreenFace "LW3Kills.v" 133 3 20261001
  "ring-6 kills lemma body: explicit-M-threshold sigT witness for geometric bound, carrier-gap and anchor discharges" "L133:md1b906".
Definition ng_LW3CarrierFull : NewGreenFace :=
  MkNewGreenFace "LW3CarrierFull.v" 140 4 20261001
  "Real-half full-clear carrier: premise-free main theorem with explicit eps pick via cauchy_real_exp_pos projection" "L140:m1a35ac".
Definition ng_LW3ExpNegLB : NewGreenFace :=
  MkNewGreenFace "LW3ExpNegLB.v" 174 4 20261001
  "explicit positive rational lower bound for exp(-node): r=1/(4C) with uniform series bound; GAPASUME slot-3 supply closure" "L174:m582e6b".
Definition ng_LW3GenFill : NewGreenFace :=
  MkNewGreenFace "LW3GenFill.v" 292 13 20261001
  "general-p joint_target fill (391), hard Require upstream of CondSep; consumes famscale/dual/fill/vtsum surfaces" "L292:m1a14a9".
Definition ng_LW3CondSep : NewGreenFace :=
  MkNewGreenFace "LW3CondSep.v" 134 2 20261001
  "case-C conditional separation assembly: C2 lambda<1 condition and C4 full composition with explicit anchor growth pin" "L134:m1fccda".
Definition ng_LW0LicAdapt : NewGreenFace :=
  MkNewGreenFace "LW0LicAdapt.v" 135 3 20261001
  "single-premise export piece: conditional lic instantiation of pi and escape-at-condition with pack congruence; slot-3 merge of the alpha chain, annotation-cleaned, in-place registration only" "L135:mfe82af".
Definition ng_LW6CosZeroQuant : NewGreenFace :=
  MkNewGreenFace "LW6CosZeroQuant.v" 238 4 20261001
  "quantitative simplicity of the cos zero point: nondegenerate zero pack with explicit inverse-bound constant two and a separation modulus corollary; erratum-re-cast, annotation-cleaned, in-place registration only" "L238:m5c4cb7".
Definition ng_abl_tail_deep_slots : NewGreenFace :=
  MkNewGreenFace "abl_tail_deep_slots.v" 236 10 20261001
  "deep misc slots after survey: two exp_neg bridge closed forms, six one-instantiation positivity certificates for RI and P7D slots, two RL direct-supply pieces, one non-constructive negative adjudication registered" "L236:mbd35d7".
Definition ng_abl_tail_def_instance : NewGreenFace :=
  MkNewGreenFace "abl_tail_def_instance.v" 161 4 20261001
  "unified definitional instantiation family for partition interface assumptions with named closed forms for reachable slots; bare Z_temp route judged unreachable and honestly registered" "L161:m34c7dc".
Definition ng_abl_tail_novel_supply : NewGreenFace :=
  MkNewGreenFace "abl_tail_novel_supply.v" 230 7 20261001
  "first-closure companion theorems for world-data slots: StateSpace pointwise square law on the unit world and KVEv uniform-kernel minimal-world positivity and majorization closed forms" "L230:m3d40a5".
Definition ng_abl_tail_pos_certs : NewGreenFace :=
  MkNewGreenFace "abl_tail_pos_certs.v" 316 14 20261001
  "positivity certificate package: lt-face T/T_star/D/Z one-instantiation closed forms with G3 zeroing translation slots across Real, RI, temperature, partition and stepsize families" "L316:m6ebb70".
Definition ng_abl_tail_slot_upgrade : NewGreenFace :=
  MkNewGreenFace "abl_tail_slot_upgrade.v" 397 12 20261001
  "partial-supply to full-slot upgrade pieces over six selected slots by four upgrade recipes plus three user-side feed forms; Set-face membership machine-checked" "L397:m496458".
Definition ng_abl_tail_sum_pos_bridge : NewGreenFace :=
  MkNewGreenFace "abl_tail_sum_pos_bridge.v" 194 4 20261001
  "slot-passing extension of the 64-piece sumd sigT-witness bridge engine: abstract operator, EMS, TSI and slc readings in four theorem faces with zero restatement" "L194:m35e2ff".
Definition ng_abl_tail_world_certs : NewGreenFace :=
  MkNewGreenFace "abl_tail_world_certs.v" 347 12 20261001
  "world certificate layer: KVEv exit-kernel four-slot minimal-world closure plus eight lt-face certificate one-instantiation closed forms for RL and P7D temperature slots" "L347:m81cc07".
Definition ng_LW2SepTransport : NewGreenFace :=
  MkNewGreenFace "LW2SepTransport.v" 140 5 20261002
  "universal separation transport kernel: transports real_lt along real_eq consuming any bridge as a black-box modulus source at an explicit budget, with k-factor arithmetic kernel lw2t_qinv_pos and lw2t_k_inv2_le; the k factor is bridge-internal and stays out of the statement face; auxiliary statement lw2t_k_inv2_le concludes in stdlib Qle (Prop), consumed proof-internally only at L64, declared here" "L140:m68170f".
Definition ng_LW5SepComplexity : NewGreenFace :=
  MkNewGreenFace "LW5SepComplexity.v" 1083 58 20261002
  "separation complexity layer: rational envelope window family of pi (eps_n := 1/(n+1), M_n := 2*pie_modulus(eps_n/2)+1) carrying bool separation decider lw5n_sep_dec and minimal window rank lw5n_nsep via structurally recursive bounded search lw5n_find and explicit budget lw5n_bnd with minimality characterized by lw5n_nsep_minimal; window legality, near-boundary correctness and search machinery included; growth-law three-tier statements stay in annotations with closed proofs as future work; four conclusion-position nat-order bounds (nsep_bound, nsep_least upper bounds plus shape_lower/shape_band lower order m < 8*n0+9) honestly declared per the module header annotation as pending-verification ledger, auxiliary Qle/Qlt statements scaffolding only" "L1083:m063c27".
Definition ng_abl_tail_supply_65 : NewGreenFace :=
  MkNewGreenFace "abl_tail_supply_65.v" 301 11 20261002
  "sum-six-properties piece: instance closed forms for the F1 six-property 28 slots as six supply theorems plus consumer slot feed forms across the tmw, frd, tsi, slc, PA_04 and sumL families, with F9 inv_one_inv two slots, F12 fold two equations and a PA audit section" "L301:m604c99".
Definition ng_abl_tail_supply_66 : NewGreenFace :=
  MkNewGreenFace "abl_tail_supply_66.v" 130 2 20261002
  "closing piece for the Arch_PA_04 line-deduction trio: the remaining third slot req_exp_neg_ext supplied as a Real-specialization closed form in one exact stroke via req_opp_compat lifting plus cauchy_real_exp_wd, with a simplified full-parameter feed form keeping the two positivity slots as explicit premises" "L129:m659bf4".
Definition ng_abl_tail_supply_67 : NewGreenFace :=
  MkNewGreenFace "abl_tail_supply_67.v" 188 9 20261002
  "F4 exponential family 17-slot triage piece: eight real-face slots (six lt-class plus two le-class) supplied as Real-specialization closed forms through the expf_pack unpacking via one function instance, five projection transcriptions and four per-section consumer closures, five Id-pinned slots fed zero and four parameter slots left unconstructed" "L188:mddfea4".
Definition ng_abl_tail_supply_68 : NewGreenFace :=
  MkNewGreenFace "abl_tail_supply_68.v" 198 6 20261002
  "four sum_eq_list slots supplied as SO-instance closed forms over the minimal single-point state-space instance world with singleton enumeration: one canonical bs_list_sum form plus the verbatim slot closure, landed as four named supplies across P7BoundedSoftmaxDeep sections two, three and seven and UpAblP2WByPass UabP3AmtSwap" "L198:md03f2f".
Definition ng_abl_tail_supply_69 : NewGreenFace :=
  MkNewGreenFace "abl_tail_supply_69.v" 134 2 20261002
  "loud W-class registration piece: the two DO-free supply theorems bs_abs and bs_lpc are machine-checked unprovable at the abstract interface layer via a contrast experiment and the two slots are reclassified as genuine premises; the module ships two machine-adjudicated boundary forms instead of fake supplies, per the fail-loud clause" "L134:m8c99ef".
Definition ng_abl_tail_supply_70 : NewGreenFace :=
  MkNewGreenFace "abl_tail_supply_70.v" 203 6 20261002
  "Arch_Up_01 Z_align_pos slot fed via identity renaming (the S05 section constant Z_align equals the UpAblZpos resolved body after unfolding) plus two sum_over_S_pos instance closed forms landed at AlignIdWorld and FirewallLoop; the two slots re-judged alongside supply_69 keep hypothesis identity with zero Require on supply_69" "L203:mcb6c1f".
Definition ng_abl_attn_doeblin_supply : NewGreenFace :=
  MkNewGreenFace "abl_attn_doeblin_supply.v" 384 11 20261002
  "AT1 AttnDoeblin pilot supply: Doeblin contraction data-slot witnesses and smoothing-kernel construction family for thirty-seven slots with per-slot fast adjudication; external born-in-place piece, upstream bodies untouched" "L384:m3ebd1e".
Definition ng_abl_s01_supply : NewGreenFace :=
  MkNewGreenFace "abl_s01_supply.v" 307 14 20261002
  "S01_BaseRing gap first assault: fourteen reachable physical-world interface slots supplied as named closed forms from an external frozen-domain piece; the S01 body stays byte-identical, consumption is via Require plus named supply theorems" "L307:mbf8148".
Definition ng_abl_tail_logbridge : NewGreenFace :=
  MkNewGreenFace "abl_tail_logbridge.v" 223 6 20261002
  "log bridge split piece: unified supply bridge of Real-specialized closed forms for the lower-volume log bridge family with six in-piece supplies; host-free generic bridge, downstream consumption via Require" "L223:m2262a3".
Definition ng_abl_tail_pos_supply_sum : NewGreenFace :=
  MkNewGreenFace "abl_tail_pos_supply_sum.v" 483 26 20261002
  "F1 sum family six-property slot-group feed-form supply: SumDCarrierFeed slot-group extension placed host by host across seven hosts; target host files stay byte-identical with zero Require" "L483:mf26eca".
Definition ng_abl_tail_sum_readbridge : NewGreenFace :=
  MkNewGreenFace "abl_tail_sum_readbridge.v" 239 10 20261002
  "summation reading bridge: unified supply bridge giving the csm_sumf implemented reading to forty-six slots across twelve hosts, with four summation properties and per-term zeroing; fully parameterized out-of-section generic bridge" "L239:ma28df2".
Definition ng_abl_tbase_expf_bs_feed : NewGreenFace :=
  MkNewGreenFace "abl_tbase_expf_bs_feed.v" 215 11 20261002
  "expf B-type feed piece: B-form expf feeds plus three RSQ bs slots consuming cms by direct reference and a T1b sum_eq_list bridge; non-propagating inner-scope import recorded, upstream requirements read-only" "L215:mc7efaa".
Definition ng_abl_tbase_expf_spec : NewGreenFace :=
  MkNewGreenFace "abl_tbase_expf_spec.v" 216 11 20261002
  "F7 expf family Real-specialized closed-form A-shape direct supply for five hosts (S13, AttnDoeblin, S15, G01, UpReqFEPAttn) with eleven mandatory slots; read-only reference into UpAblD1_expf_pack including the AttnDoeblin composition" "L216:m28a769".
Definition ng_abl_tbase_klcx_rppo_sum : NewGreenFace :=
  MkNewGreenFace "abl_tbase_klcx_rppo_sum.v" 254 11 20261002
  "reachable-slot aggregation req-face summation interface feed: UpReqAlign4 three-section sum six-slot groups plus Arch_UpReq_10 ReqPPOAdvantage five slots across two hosts and twenty-three slots; W and doubtful and frozen slots untouched" "L254:m139465".
Definition ng_abl_tbase_lcsum_feed : NewGreenFace :=
  MkNewGreenFace "abl_tbase_lcsum_feed.v" 292 11 20261002
  "finite-sum ltsum Type-lifted feed piece: tblc_ family ten supply theorems plus one internal shuffle lemma, seven slots across three host sections in two host files, self-built S:Type fully generic finite-sum machine ltsum root, double-arm G3 zero-strong criterion; bare generic name ltsum renamed tblc_ltsum by the registration dup-gate with forty-five references intact" "L292:m809e84".
Definition ng_abl_tbase_logbridge : NewGreenFace :=
  MkNewGreenFace "abl_tbase_logbridge.v" 316 20 20261002
  "F6 log bridge family four-form root feed: compat, exp_neg, inv_one_inv and log_inv_exp_neg_req forms across eight hosts and twenty slots; read-only reference into three root supply pieces" "L316:m3aac04".
Definition ng_abl_tbase_logrest : NewGreenFace :=
  MkNewGreenFace "abl_tbase_logrest.v" 174 6 20261002
  "F6 log bridge family remainder closeout: inv_one_inv remaining two slots, compat remaining single slot, tsup family two slots and the S12 log monotone slot across six hosts; read-only reference into G01 mono root and G05 root" "L174:m96faaf".
Definition ng_abl_tbase_sumpos_spp : NewGreenFace :=
  MkNewGreenFace "abl_tbase_sumpos_spp.v" 277 10 20261002
  "F8 summation positivity spp-family feed supply: tbsp_ ten supplies for cons-head ten slots across six hosts with fa51_sumd_pos_cons root direct reference" "L277:m8ff8d8".
Definition ng_abl_tbase_t1c_expneg_feed : NewGreenFace :=
  MkNewGreenFace "abl_tbase_t1c_expneg_feed.v" 100 1 20261002
  "T1C exp_neg slot fill closeout piece: single tbne_ theorem filling the T1C slot by exact reference to the G05 root logd_log_exp_neg_real as a pure pointer alias; double-arm G3 equal at one, zero new Obj.magic on the statement face" "L100:mcbb7a7".
Definition ng_abl_tbase_tempsum : NewGreenFace :=
  MkNewGreenFace "abl_tbase_tempsum.v" 195 5 20261002
  "F1 sum family Real-face abstract summation interface feed, temperature-family first assault: tspt_ five supplies closing forty-eight slots across thirteen sections in ten files plus same-form host incidental coverage; host files byte-identical with zero Require" "L195:m53b027".
Definition ng_abl_tbase_zapfeed : NewGreenFace :=
  MkNewGreenFace "abl_tbase_zapfeed.v" 321 11 20261002
  "F10 Z_align_pos family feed supply: thirteen partition-function positivity slots closed by eleven supplies; host files read-only with zero Require and byte-identical bodies" "L321:m571b8d".
Definition ng_LW3ExclusionCalc : NewGreenFace :=
  MkNewGreenFace "LW3ExclusionCalc.v" 299 11 20261002
  "exclusion calculator: three Defined computable kernels lw3x_sideb, lw3x_env_lo and lw3x_env_hi over the Leibniz window envelope, sealed by lw3x_seal into a six-layer sigT Set face, with the incompatibility band theorem lw3x_band_excl consuming all four supply witnesses via per-eps three-modulus max assembly and Qabs sign branches, and main statement lw3x_calc carrying premise parameter c so that a rational q with witnesses yields the exclusion band as executable code" "L284:mc79f54".
Definition ng_LW4EPiContrast : NewGreenFace :=
  MkNewGreenFace "LW4EPiContrast.v" 457 28 20261003
  "e versus pi modulus contrast layer: the e side carries an unconditional escape supply lw4c_e_escape_supply built on the lic witness over exp_series and 1/q_fact, while the pi side yields escapes only conditionally on the lic face lw4c_pi_lic_face via lw4c_pi_escape_of_lic, so the paired contrast face lw4c_contrast_face assembled by lw4c_contrast_param keeps the pi side zero-forged with no unconditional pi escape supply" "L457:mbc5feb".
Definition ng_LW1PiMeasure : NewGreenFace :=
  MkNewGreenFace "LW1PiMeasure.v" 834 46 20261004
  "pi distance-rate translation layer: lw1m_dist_pt and lw1m_dist_face carry the point and face distances, lw1m_dist_order decides the three-way distance order through the rate-tier to window-width link at the ceiling of one over the threshold, lw1m_dom_face supplies the domain face, and lw1m_measure_main assembles the two-premise measure face from lw1m_b_cert_face and lw1m_dom_face with mu0=2 and C=2 selected explicitly" "L834:m16657a".
Definition ng_LW0PiIrrational : NewGreenFace :=
  MkNewGreenFace "LW0PiIrrational.v" 13955 583 20261004
  "constructive proof that pi is irrational by the Niven route: q-polynomial differential algebra, trigonometric endpoint values at pi, integrality of the endpoint functionals, and an explicit positive separation witness for every rational approximation" "L13955:m40656c".
Definition ng_LW2TrigBridge : NewGreenFace :=
  MkNewGreenFace "LW2TrigBridge.v" 254 12 20261004
  "interchange between the two constructive representations of pi, the geometric zero representation and the Leibniz series sum, over the trigonometric endpoint values: transcription of the endpoint values across the two representations, the real-level double-angle identities for sine and cosine, and a single zero-premise statement linking the half-angle zero, the arctangent of one, and the Leibniz value of pi" "L254:m1b84e1".
Definition ng_LW0LeibSeparation : NewGreenFace :=
  MkNewGreenFace "LW0LeibSeparation.v" 5723 108 20261006
  "constructive rational-layer separation bounds for the Leibniz series of pi: shore bounds with the half-quantity arsenal, the kernel gate carrier lemma taking explicit endpoint caps s and t as premises together with concrete P1 and P2 endpoint forms, assembling the two-sided separation certificate by direct argument passing into the contradiction lemma, and the terminal unconditional forms leibsep_pi_rational_unconditional with leibsep_q_kernel giving the premise-free explicit positive-distance separation witness for every rational" "L5723:meb42d3".
Definition ng_LW2Binom : NewGreenFace :=
  MkNewGreenFace "LW2Binom.v" 171 11 20261004
  "nat-level binomial coefficient tools with a Z bridge: the Pascal-recursion coefficient lw2_binom characterized by three definitional equations, with nonnegativity, positivity, zero branches, the factorial characterization, and Z-side sign-factor and coefficient equations" "L171:mc34892".
Definition ng_ablt9_rhscc_scinst : NewGreenFace :=
  MkNewGreenFace "ablt9_rhscc_scinst.v" 190 4 20261002
  "B5 gap supply for the abl9 domain: Q-side scaling constant bridge ablt9_rhscc_km_ksc merges the ksc and ext_km coordinate families, per-point bridge ablt9_rhscc_ws_pt_eq equates the rhs_ws and ext_ws tails, the B-type full-application feed ablt9_rhscc_sc_close_feed adapts the Hconv slot through the explicit Hpt premise, and the companion ablt9_rhscc_ext_close closes the named instance of abl9b_rhs_close over the ext scaling family; three hosts untouched with zero Require delta" "L190:m0facf4bb".
Definition ng_ablt9_s06abs_sum_feed : NewGreenFace :=
  MkNewGreenFace "ablt9_s06abs_sum_feed.v" 177 4 20261002
  "three discharge certificates for the uabS4c sum slots of UpAblS06AbsFeed over the generic finite-sum carrier csm_sumf: s6f9_sum_ext_csm and s6f9_sum_add_csm convert the cms_sum_ext and cms_sum_add faces to real_eq and real_plus form through the RealEnhancedReal instance projection, s6f9_sum_le_B_csm is newly built with no same-root piece in the tree via eps bisection induction folding with per-head lt addition monotonicity, plus the reordering helper s6f9_eps_split_move, four Qed in total, host signature read-only" "L177:m6bf0caca".
Definition ng_abl_tail_expf_iface_inst : NewGreenFace :=
  MkNewGreenFace "abl_tail_expf_iface_inst.v" 261 11 20261002
  "the sole new supply piece of the C1 phase-one LoHi unlock: Part A names the six expf family slots over the uabd1x root with the concrete-layer lpc provider, Part B aliases the cf2 world data, Part 0 restates the p7a_lo_lt_one and p7d_hi_gt_one mirrors on the req face with the expf_zero slot at real_eq and a one-step direct proof for the hi-side mirror, and Part C instantiates the nine migrated LoHi theorems of both hosts at the canonical RealEnhancedReal instance with the lpc argument supplied at the three omd witnesses, eleven Qed in total, one-way require over the migrated hosts whose p7a and p7d upstream consumption is inlined with the Part 0 bodies" "L257:mbfef29".
Definition ng_abl_dte_core3 : NewGreenFace :=
  MkNewGreenFace "abl_dte_core3.v" 450 37 20261005
  "[abl_dte_core3.v: DTPT_Entropy.v preface discharge supply card 3]" "L450:m9880aa87".
Definition ng_abl_dte_core4 : NewGreenFace :=
  MkNewGreenFace "abl_dte_core4.v" 902 57 20261005
  "[abl_dte_core4.v: DTPT_Entropy.v preface discharge supply card 4]" "L902:mbe905a70".
Definition ng_abl_dte_core1 : NewGreenFace :=
  MkNewGreenFace "abl_dte_core1.v" 459 40 20261005
  "[abl_dte_core1.v: DTPT_Entropy.v preface discharge supply card 1]" "L459:m6cac57d2".
Definition ng_abl_dtr_core3 : NewGreenFace :=
  MkNewGreenFace "abl_dtr_core3.v" 411 32 20261005
  "[abl_dtr_core3.v: DTPT_Rotation.v registration sequence card 3]" "L411:m687e42d0".
Definition ng_abl_dte_core2 : NewGreenFace :=
  MkNewGreenFace "abl_dte_core2.v" 659 47 20261005
  "[abl_dte_core2.v: DTPT_Entropy.v preface discharge supply card 2]" "L659:m5a9e04c4".
Definition ng_abl_dtd_core3 : NewGreenFace :=
  MkNewGreenFace "abl_dtd_core3.v" 502 38 20261005
  "[abl_dtd_core3.v: DTPT.v registration sequence card 3]" "L502:m4bbe455a".
Definition ng_abl_dtr_core2 : NewGreenFace :=
  MkNewGreenFace "abl_dtr_core2.v" 544 41 20261005
  "[abl_dtr_core2.v: DTPT_Rotation.v registration sequence card 2]" "L544:mfdda085f".
Definition ng_abl_dtr_core1 : NewGreenFace :=
  MkNewGreenFace "abl_dtr_core1.v" 718 44 20261005
  "[abl_dtr_core1.v: DTPT_Rotation.v registration sequence card 1]" "L718:m45663a01".
Definition ng_abl_dtd_core4 : NewGreenFace :=
  MkNewGreenFace "abl_dtd_core4.v" 603 40 20261005
  "[abl_dtd_core4.v: DTPT.v registration sequence card 4]" "L603:me760825a".
Definition ng_abl_dtd_core1 : NewGreenFace :=
  MkNewGreenFace "abl_dtd_core1.v" 637 35 20261005
  "[abl_dtd_core1.v: DTPT.v registration sequence card 1]" "L637:m5caba4d7".
Definition ng_abl_dtd_core2 : NewGreenFace :=
  MkNewGreenFace "abl_dtd_core2.v" 495 37 20261005
  "[abl_dtd_core2.v: DTPT.v registration sequence card 2]" "L495:m96422d63".
Definition ng_abl_dtb_bridge : NewGreenFace :=
  MkNewGreenFace "abl_dtb_bridge.v" 551 32 20261005
  "[abl_dtb_bridge.v: DTPT_Bridge 21 statements with premises over 26 parameters]" "L551:m7ecdc4c1".
Definition ng_abl_tbase_tempsum_feed : NewGreenFace :=
  MkNewGreenFace "abl_tbase_tempsum_feed.v" 271 17 20261005
  "[abl_tbase_tempsum_feed.v: Real mask names supply for four thermal-family hosts]" "L271:m8a6de302".
Definition ng_abl_tbe_invpos : NewGreenFace :=
  MkNewGreenFace "abl_tbe_invpos.v" 151 7 20261005
  "[abl_tbe_invpos.v: six anti-positivity premises across two hosts]" "L151:mbad97475".
Definition ng_abl_c1_lohi : NewGreenFace :=
  MkNewGreenFace "abl_c1_lohi.v" 354 41 20261005
  "[abl_c1_lohi.v: UpAblP7_LoHiSqueeze keyed 23 pending parameters discharged one by one]" "L354:me5247e56".
Definition ng_abl_Pr_core_01 : NewGreenFace :=
  MkNewGreenFace "abl_Pr_core_01.v" 326 26 20261006
  "[abl_Pr_core_01.v: primality test, least prime factor and factorization existence over nat]" "L326:m6a49be7b".
Definition ng_abl_qpoly_divmod : NewGreenFace :=
  MkNewGreenFace "abl_qpoly_divmod.v" 355 42 20261006
  "[abl_qpoly_divmod.v: linear synthetic division engine for dense-list polynomials over Q]" "L355:mf812c657".
Definition ng_abl_Pr_enum_02 : NewGreenFace :=
  MkNewGreenFace "abl_Pr_enum_02.v" 596 40 20261006
  "[abl_Pr_enum_02.v: prime enumeration face]" "L596:m3c37509f".
Definition ng_abl_Pr_euclid_03 : NewGreenFace :=
  MkNewGreenFace "abl_Pr_euclid_03.v" 196 21 20261006
  "[abl_Pr_euclid_03.v: Euclid-type statements]" "L196:mf0bae6da".
Definition ng_abl_redischarge_pr01_sb : NewGreenFace :=
  MkNewGreenFace "abl_redischarge_pr01_sb.v" 107 12 20261006
  "[abl_redischarge_pr01_sb.v: redischarge bridge consuming Pr_core_01]" "L107:m1fa589b4".
Definition ng_abl_qpoly_divmod_gen : NewGreenFace :=
  MkNewGreenFace "abl_qpoly_divmod_gen.v" 683 56 20261006
  "[abl_qpoly_divmod_gen.v: general division interface for Q polynomials with linear bridge]" "L683:m8a78d5fa".
Definition ng_abl_Pr_lcmdecomp_04 : NewGreenFace :=
  MkNewGreenFace "abl_Pr_lcmdecomp_04.v" 566 38 20261006
  "[abl_Pr_lcmdecomp_04.v: lcm decomposition]" "L566:mf2a41e78".
Definition ng_abl_Pr_lcm_eq : NewGreenFace :=
  MkNewGreenFace "abl_Pr_lcm_eq.v" 450 17 20261006
  "[abl_Pr_lcm_eq.v: lcm equation layer]" "L450:mdd53fd8b".
Definition ng_abl_sumd_strict : NewGreenFace :=
  MkNewGreenFace "abl_sumd_strict.v" 111 6 20261006
  "[abl_sumd_strict.v: strict sum-of-distance inequalities]" "L111:m4b284b24".
Definition ng_abl_prop_carrier : NewGreenFace :=
  MkNewGreenFace "abl_prop_carrier.v" 272 19 20261006
  "[abl_prop_carrier.v: proposition joining layer for the prime domain]" "L272:m5a5e6709".
Definition ng_abl_redischarge_sumd_inst : NewGreenFace :=
  MkNewGreenFace "abl_redischarge_sumd_inst.v" 107 8 20261006
  "[abl_redischarge_sumd_inst.v: sumd instance redischarge]" "L107:mca157cfa".
Definition ng_abl_div_chisq_twopoint : NewGreenFace :=
  MkNewGreenFace "abl_div_chisq_twopoint.v" 822 22 20261005
  "[abl_div_chisq_twopoint.v: two-point chi-square divergence]" "L822:m0a02a371".
Definition ng_abl_div_kl_chisq_twopoint : NewGreenFace :=
  MkNewGreenFace "abl_div_kl_chisq_twopoint.v" 796 14 20261006
  "[abl_div_kl_chisq_twopoint.v: KL versus chi-square relation]" "L796:m12652899".
Definition ng_abl_div_hellinger_twopoint : NewGreenFace :=
  MkNewGreenFace "abl_div_hellinger_twopoint.v" 1104 16 20261006
  "[abl_div_hellinger_twopoint.v: Hellinger divergence relations]" "L1104:m845d14a6".
Definition ng_abl_div_tv_kl_channel : NewGreenFace :=
  MkNewGreenFace "abl_div_tv_kl_channel.v" 330 16 20261006
  "[abl_div_tv_kl_channel.v: total variation to KL channel inequality]" "L330:md237e7a2".
Definition ng_abl_div_fdiv2_skeleton : NewGreenFace :=
  MkNewGreenFace "abl_div_fdiv2_skeleton.v" 1962 64 20261006
  "[abl_div_fdiv2_skeleton.v: f-divergence skeleton]" "L1962:m49e36ddd".
Definition ng_abl_redischarge_fdiv2_half : NewGreenFace :=
  MkNewGreenFace "abl_redischarge_fdiv2_half.v" 349 17 20261006
  "[abl_redischarge_fdiv2_half.v: f-divergence half-bound redischarge]" "L349:mf9a95cdd".
Definition ng_abl_kv_sat_drift : NewGreenFace :=
  MkNewGreenFace "abl_kv_sat_drift.v" 1522 48 20261006
  "[abl_kv_sat_drift.v: KV saturation drift]" "L1522:mad3ca3b8".
Definition ng_abl_redischarge_kv_bool2 : NewGreenFace :=
  MkNewGreenFace "abl_redischarge_kv_bool2.v" 261 18 20261006
  "[abl_redischarge_kv_bool2.v: KV bool2 redischarge]" "L261:m21cace78".
Definition ng_abl_attn_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_attn_step_calc.v" 605 56 20261006
  "[abl_attn_step_calc.v: attention step calculator]" "L605:me0d94ee0".
Definition ng_abl_concmix_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_concmix_step_calc.v" 712 70 20261006
  "[abl_concmix_step_calc.v: concmix step calculator]" "L712:m39eab8b4".
Definition ng_abl_dyn_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_dyn_step_calc.v" 518 49 20261006
  "[abl_dyn_step_calc.v: dyn step calculator]" "L518:mbeb6bc91".
Definition ng_abl_mixlog_switch : NewGreenFace :=
  MkNewGreenFace "abl_mixlog_switch.v" 335 28 20261006
  "[abl_mixlog_switch.v: mixlog switch face]" "L335:m96ced02a".
Definition ng_abl_anneal_mono : NewGreenFace :=
  MkNewGreenFace "abl_anneal_mono.v" 381 50 20261006
  "[abl_anneal_mono.v: annealing monotonicity]" "L381:me7c91310".
Definition ng_abl_archpa04_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_archpa04_step_calc.v" 822 37 20261006
  "[abl_archpa04_step_calc.v: archpa04 step calculator]" "L822:m053094b6".
Definition ng_abl_attniter_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_attniter_step_calc.v" 682 59 20261006
  "[abl_attniter_step_calc.v: attention-iteration step calculator]" "L682:mce514227".
Definition ng_abl_concfin_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_concfin_step_calc.v" 971 33 20261005
  "[abl_concfin_step_calc.v: concfin step calculator]" "L971:m5eba68a3".
Definition ng_abl_cw220_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_cw220_step_calc.v" 731 35 20261006
  "[abl_cw220_step_calc.v: cw220 step calculator]" "L731:m4ca9d9bb".
Definition ng_abl_mixchain_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_mixchain_step_calc.v" 811 60 20261006
  "[abl_mixchain_step_calc.v: mixchain step calculator]" "L811:m11515481".
Definition ng_abl_p2a_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_p2a_step_calc.v" 824 38 20261006
  "[abl_p2a_step_calc.v: p2a step calculator]" "L824:me27ca2a6".
Definition ng_abl_tvd_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_tvd_step_calc.v" 1463 87 20261005
  "[abl_tvd_step_calc.v: TVD step calculator]" "L1463:mf007d0fe".
Definition ng_abl_dtpt_dep_supply : NewGreenFace :=
  MkNewGreenFace "abl_dtpt_dep_supply.v" 149 2 20261006
  "[abl_dtpt_dep_supply.v: named dependency supply for DTPT]" "L149:mfa3c034f".
Definition ng_abl_dtpt_dig_supply : NewGreenFace :=
  MkNewGreenFace "abl_dtpt_dig_supply.v" 289 22 20261006
  "[abl_dtpt_dig_supply.v: named digit supply for DTPT]" "L289:m24e8a71e".
Definition ng_abl_dtpt_bridge_dig_supply : NewGreenFace :=
  MkNewGreenFace "abl_dtpt_bridge_dig_supply.v" 227 10 20261006
  "[abl_dtpt_bridge_dig_supply.v: named bridge-digit supply for DTPT]" "L227:me1fda2c6".
Definition ng_abl_dtpt_rot_bridge_supply : NewGreenFace :=
  MkNewGreenFace "abl_dtpt_rot_bridge_supply.v" 245 12 20261006
  "[abl_dtpt_rot_bridge_supply.v: named rotation-bridge supply for DTPT]" "L245:m8e3cf5e2".
Definition ng_abl_dtpt_truth_supply : NewGreenFace :=
  MkNewGreenFace "abl_dtpt_truth_supply.v" 311 24 20261006
  "[abl_dtpt_truth_supply.v: named truth supply for DTPT]" "L311:m43af8ee5".
Definition ng_abl_dtpt_yellow_supply : NewGreenFace :=
  MkNewGreenFace "abl_dtpt_yellow_supply.v" 161 5 20261006
  "[abl_dtpt_yellow_supply.v: named yellow supply for DTPT]" "L161:m23196fe4".
Definition ng_abl_ln2_numer_int : NewGreenFace :=
  MkNewGreenFace "abl_ln2_numer_int.v" 583 32 20261006
  "[abl_ln2_numer_int.v: numerical integral face for ln 2]" "L583:mc57c4869".
Definition ng_abl_ln2_tail_bound : NewGreenFace :=
  MkNewGreenFace "abl_ln2_tail_bound.v" 757 33 20261006
  "[abl_ln2_tail_bound.v: tail bound for ln 2]" "L757:m796ba11a".
Definition ng_abl_ln2_ireal : NewGreenFace :=
  MkNewGreenFace "abl_ln2_ireal.v" 745 42 20261006
  "[abl_ln2_ireal.v: real-view integration for ln 2]" "L745:m5fbfc134".
Definition ng_abl_ln2_sharp_weight : NewGreenFace :=
  MkNewGreenFace "abl_ln2_sharp_weight.v" 431 23 20261006
  "[abl_ln2_sharp_weight.v: sharp weights for ln 2]" "L431:ma31c4599".
Definition ng_abl_ln2_assembly : NewGreenFace :=
  MkNewGreenFace "abl_ln2_assembly.v" 323 22 20261006
  "[abl_ln2_assembly.v: assembly face for ln 2]" "L323:m46807cba".
Definition ng_abl_ln2_qpoly_consume : NewGreenFace :=
  MkNewGreenFace "abl_ln2_qpoly_consume.v" 531 62 20261006
  "[abl_ln2_qpoly_consume.v: polynomial-chain consumer for ln 2]" "L531:me66ff6a1".
Definition ng_abl_diffbridge_incr : NewGreenFace :=
  MkNewGreenFace "abl_diffbridge_incr.v" 408 13 20261006
  "[abl_diffbridge_incr.v: difference-bridge increments]" "L408:m92d43265".
Definition ng_abl_diffreal_family : NewGreenFace :=
  MkNewGreenFace "abl_diffreal_family.v" 480 6 20261006
  "[abl_diffreal_family.v: difference real family]" "L480:m36230cee".
Definition ng_abl_pint_realview : NewGreenFace :=
  MkNewGreenFace "abl_pint_realview.v" 167 6 20261006
  "[abl_pint_realview.v: pint real view]" "L167:m18255b8d".
Definition ng_abl_normconv_real : NewGreenFace :=
  MkNewGreenFace "abl_normconv_real.v" 651 35 20261006
  "[abl_normconv_real.v: norm convergence over reals]" "L651:mfd9c50a2".
Definition ng_abl_tvd_stationary : NewGreenFace :=
  MkNewGreenFace "abl_tvd_stationary.v" 1250 50 20261005
  "[abl_tvd_stationary.v: TVD stationary distribution]" "L1250:m45f47a5b".
Definition ng_abl_sqrtf_tail : NewGreenFace :=
  MkNewGreenFace "abl_sqrtf_tail.v" 1024 80 20261006
  "[abl_sqrtf_tail.v: square-root tail bound]" "L1024:m07034a50".
Definition ng_abl_p7_lower_band : NewGreenFace :=
  MkNewGreenFace "abl_p7_lower_band.v" 130 22 20261006
  "[abl_p7_lower_band.v: P7 lower band]" "L130:mf235bdf6".
Definition ng_abl_mixrational_wide : NewGreenFace :=
  MkNewGreenFace "abl_mixrational_wide.v" 140 2 20261006
  "[abl_mixrational_wide.v: wide rational mixing]" "L140:m3255daf4".
Definition ng_abl_audit_base_v1 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v1.v" 193 4 20261006
  "[abl_audit_base_v1.v: audit base v1]" "L193:m95b18218".
Definition ng_abl_audit_base_v2 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v2.v" 200 32 20261006
  "[abl_audit_base_v2.v: audit base v2]" "L200:m230d6659".
Definition ng_abl_audit_base_v3 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v3.v" 124 4 20261006
  "[abl_audit_base_v3.v: audit base v3]" "L124:m86195041".
Definition ng_abl_audit_base_v4 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v4.v" 242 31 20261006
  "[abl_audit_base_v4.v: audit base v4]" "L242:mbf9fd047".
Definition ng_abl_audit_base_v5 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v5.v" 268 10 20261006
  "[abl_audit_base_v5.v: audit base v5]" "L268:m13c18f7a".
Definition ng_abl_audit_base_v6 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v6.v" 230 8 20261006
  "[abl_audit_base_v6.v: audit base v6]" "L230:m5fb57283".
Definition ng_abl_Pr_bertrand : NewGreenFace :=
  MkNewGreenFace "abl_Pr_bertrand.v" 386 8 20261006
  "[abl_Pr_bertrand.v: constructive witness forms of Bertrand's postulate]" "L386:m95b1e92e".
Definition ng_abl_audit_base_v5b : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v5b.v" 380 8 20261006
  "[abl_audit_base_v5b.v: audit v5b, direct closure of the S12 remainder-mining face]" "L380:m897af9bc".
Definition ng_abl_audit_base_v7 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v7.v" 232 5 20261006
  "[abl_audit_base_v7.v: audit v7, direct audit of the G10 provability self-reliance face]" "L232:m5f098369".
Definition ng_abl_audit_base_v8 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v8.v" 306 6 20261006
  "[abl_audit_base_v8.v: audit v8, G05_LogSmall isolated-island log engine face]" "L306:mbf84b4a5".
Definition ng_abl_hermite_setface : NewGreenFace :=
  MkNewGreenFace "abl_hermite_setface.v" 448 22 20261006
  "[abl_hermite_setface.v: LW2Hermite core identity face, Set-carrier restatement]" "L448:m6d497226".
Definition ng_abl_lipschitz_bridge : NewGreenFace :=
  MkNewGreenFace "abl_lipschitz_bridge.v" 1335 50 20261006
  "[abl_lipschitz_bridge.v: Lipschitz bridge for the diff-sampling line]" "L1335:m202f6cd6".
Definition ng_abl_ln2_qpoly_gen : NewGreenFace :=
  MkNewGreenFace "abl_ln2_qpoly_gen.v" 544 30 20261006
  "[abl_ln2_qpoly_gen.v: general-n three-limb generalization on the ln2 line]" "L544:m39c89abc".
Definition ng_abl_ln2_reorder : NewGreenFace :=
  MkNewGreenFace "abl_ln2_reorder.v" 404 18 20261006
  "[abl_ln2_reorder.v: finite-M reordering identity for the ln2 chain]" "L404:ma37a1a79".
Definition ng_abl_ln2_theta_upper : NewGreenFace :=
  MkNewGreenFace "abl_ln2_theta_upper.v" 653 20 20261006
  "[abl_ln2_theta_upper.v: Q-layer quadratic decay core for the theta 4/5 upper limb]" "L653:m21a34f63".
Definition ng_abl_loeb_d3 : NewGreenFace :=
  MkNewGreenFace "abl_loeb_d3.v" 499 15 20261006
  "[abl_loeb_d3.v: constructive formalization of the HBL derived conditions for Loeb D3]" "L499:mf491bcc3".
Definition ng_abl_niven_hermite_skeleton : NewGreenFace :=
  MkNewGreenFace "abl_niven_hermite_skeleton.v" 241 6 20261006
  "[abl_niven_hermite_skeleton.v: generic five-segment skeleton of the Niven-Hermite irrationality proofs]" "L241:m1b123e65".
Definition ng_abl_qpoly_lwbridge : NewGreenFace :=
  MkNewGreenFace "abl_qpoly_lwbridge.v" 215 6 20261006
  "[abl_qpoly_lwbridge.v: bridge from LW0QPoly to the local qpd division line]" "L215:ma5267978".
Definition ng_abl_s06_step_calc : NewGreenFace :=
  MkNewGreenFace "abl_s06_step_calc.v" 726 24 20261006
  "[abl_s06_step_calc.v: S06 step calculations]" "L726:m671e8166".
Definition ng_abl_ln2_qpoly_gen_fix : NewGreenFace :=
  MkNewGreenFace "abl_ln2_qpoly_gen_fix.v" 142 3 20261006
  "[abl_ln2_qpoly_gen_fix.v: magic-zero resolution for the qpoly_gen piece via a bool decider]" "L142:m5ed794ba".
Definition ng_abl_ln2_reorder_assembly : NewGreenFace :=
  MkNewGreenFace "abl_ln2_reorder_assembly.v" 468 12 20261006
  "[abl_ln2_reorder_assembly.v: Ireal correction assembly for the ln2 chain]" "L468:m784c48cc".
Definition ng_abl_ln2_theta_rehook : NewGreenFace :=
  MkNewGreenFace "abl_ln2_theta_rehook.v" 445 12 20261006
  "[abl_ln2_theta_rehook.v: theta 4/5 upper-limb rehook and constant update assembly]" "L445:m7997ddf8".
Definition ng_abl_loeb_d3_ext : NewGreenFace :=
  MkNewGreenFace "abl_loeb_d3_ext.v" 469 18 20261006
  "[abl_loeb_d3_ext.v: Loeb D3 layer 2, formula coding round-trip, diagonal assembly, box-blindness bound]" "L469:m107fe70e".
Definition ng_abl_ln2_bsum_cauchy : NewGreenFace :=
  MkNewGreenFace "abl_ln2_bsum_cauchy.v" 656 15 20261006
  "[abl_ln2_bsum_cauchy.v: closure of the lns_bsum Cauchy witness Cb slot]" "L656:m9084eb03".
Definition ng_abl_ln2_assembly2 : NewGreenFace :=
  MkNewGreenFace "abl_ln2_assembly2.v" 435 11 20261006
  "[abl_ln2_assembly2.v: second-stage assembly rehook for the ln2 chain]" "L435:m20585eed".
Definition ng_abl_loeb_d3_prf2 : NewGreenFace :=
  MkNewGreenFace "abl_loeb_d3_prf2.v" 227 7 20261006
  "[abl_loeb_d3_prf2.v: Formula2 certificate layer 1, Prf2 induction system and gnPrf2 coding]" "L227:m3db7766b".
Definition ng_abl_loeb_d3_prf2b : NewGreenFace :=
  MkNewGreenFace "abl_loeb_d3_prf2b.v" 631 18 20261006
  "[abl_loeb_d3_prf2b.v: Formula2 certificate layer 2, dPrf2 decoder and code-level replay]" "L631:m48291590".
Definition ng_abl_audit_base_v9 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v9.v" 230 4 20261006
  "[abl_audit_base_v9.v: audit v9, direct sampling audit of the LW0PiIrrational pi tower]" "L230:mbb54ea31".
Definition ng_abl_audit_base_v10 : NewGreenFace :=
  MkNewGreenFace "abl_audit_base_v10.v" 252 5 20261006
  "[abl_audit_base_v10.v: audit v10, direct closure audit of S04_RealExpLogConv]" "L252:md9806baa".
Definition ng_abl_e_irrational2 : NewGreenFace :=
  MkNewGreenFace "abl_e_irrational2.v" 489 24 20261006
  "[abl_e_irrational2.v: irrationality of e stage 2, layers 1 and 2 joint first installation]" "L489:mda3b0d28".
Definition ng_abl_ln2_integmachine_bridge : NewGreenFace :=
  MkNewGreenFace "abl_ln2_integmachine_bridge.v" 222 8 20261006
  "[abl_ln2_integmachine_bridge.v: bridge from LW2IntegMachine to ln2 route 4]" "L222:m7eb320bd".
Definition ng_abl_Pr_erdos_core : NewGreenFace :=
  MkNewGreenFace "abl_Pr_erdos_core.v" 828 38 20261006
  "[abl_Pr_erdos_core.v: prime domain piece 8, core lemmas of the Erdos route first stage]" "L828:md9c76597".
Definition ng_abl_Pr_erdos_theta : NewGreenFace :=
  MkNewGreenFace "abl_Pr_erdos_theta.v" 249 12 20261006
  "[abl_Pr_erdos_theta.v: prime domain piece 9, bridge of the Erdos route second stage]" "L249:m9d324e33".
Definition ng_abl_Pr_recip_sum : NewGreenFace :=
  MkNewGreenFace "abl_Pr_recip_sum.v" 349 10 20261006
  "[abl_Pr_recip_sum.v: divergence of the sum of prime reciprocals, Euler route layer 1 closure]" "L349:m23d38468".
Definition ng_abl_niven_isomorphism : NewGreenFace :=
  MkNewGreenFace "abl_niven_isomorphism.v" 558 9 20261006
  "[abl_niven_isomorphism.v: three-tower isomorphism, Niven-Hermite five-segment abstract machine with two instantiations]" "L558:m3dee4878".
Definition ng_abl_ln2_growth_budget : NewGreenFace :=
  MkNewGreenFace "abl_ln2_growth_budget.v" 319 15 20261006
  "[abl_ln2_growth_budget.v: growth budget supply module for the ln2 chain, L_n bounds]" "L319:m71f5c62a".
Definition ng_abl_ln2_transfer_limb : NewGreenFace :=
  MkNewGreenFace "abl_ln2_transfer_limb.v" 346 14 20261006
  "[abl_ln2_transfer_limb.v: pointwise-to-integral transfer and alternating split limb]" "L346:m18fd7a14".
Definition ng_abl_ln2_theta_total : NewGreenFace :=
  MkNewGreenFace "abl_ln2_theta_total.v" 874 24 20261006
  "[abl_ln2_theta_total.v: theta-to-the-n terminal bound assembly for the ln2 chain]" "L874:m223b0905".
Definition ng_abl_Pr_factgrowth_bridge : NewGreenFace :=
  MkNewGreenFace "abl_Pr_factgrowth_bridge.v" 216 9 20261006
  "[abl_Pr_factgrowth_bridge.v: bridge to LW0FactGrowth for the prime domain line]" "L216:m4f902bed".
Definition ng_abl_loeb_d3_nofix : NewGreenFace :=
  MkNewGreenFace "abl_loeb_d3_nofix.v" 529 28 20261006
  "[abl_loeb_d3_nofix.v: fixed-point non-existence for the box predicate in provability algebra]" "L529:m6723b2c0".
Definition ng_abl_loeb_d3_spec : NewGreenFace :=
  MkNewGreenFace "abl_loeb_d3_spec.v" 463 18 20261006
  "[abl_loeb_d3_spec.v: nu-2 spectral band classifier over the Box2 certificate layer]" "L463:mee10c439".
Definition ng_uabd_supply_S05_Z_align_pos : NewGreenFace :=
  MkNewGreenFace "uabd_supply_S05_Z_align_pos.v" 38 1 20261006
  "Z_align positivity from sum positivity, general interface form" "L38:m37fa372a".
Definition ng_uabd_supply_S05_Z_align_pos_unit : NewGreenFace :=
  MkNewGreenFace "uabd_supply_S05_Z_align_pos_unit.v" 53 2 20261006
  "unit-instance closed Z_align positivity pair" "L53:m5643b71b".
Definition ng_uabd_supply_UpReqDist_group_size_pos : NewGreenFace :=
  MkNewGreenFace "uabd_supply_UpReqDist_group_size_pos.v" 76 2 20261006
  "req-domain group size positivity and InT cover witness" "L76:mea5ad18c".
Definition ng_uabd_supply_S08_kl_term_equiv : NewGreenFace :=
  MkNewGreenFace "uabd_supply_S08_kl_term_equiv.v" 41 1 20261006
  "KL term equivalence symmetry" "L41:m29bcb887".
Definition ng_uabd_supply_S13_expf_plus : NewGreenFace :=
  MkNewGreenFace "uabd_supply_S13_expf_plus.v" 36 1 20261006
  "expf additivity at c1_expf instance" "L36:m7f4eca65".
Definition ng_uabd_supply_S13_expf_mono_le : NewGreenFace :=
  MkNewGreenFace "uabd_supply_S13_expf_mono_le.v" 38 1 20261006
  "expf weak monotonicity at c1_expf instance" "L38:m70f60862".
Definition ng_uabda_g13_evict_discharge : NewGreenFace :=
  MkNewGreenFace "uabda_g13_evict_discharge.v" 101 4 20261006
  "G13 eviction-family instance-world discharge, four theorems" "L101:m0c733f4d".
Definition ng_uabda_up01_discharge : NewGreenFace :=
  MkNewGreenFace "uabda_up01_discharge.v" 111 4 20261006
  "Arch_Up_01 assumption discharge cross-check, four theorems" "L111:m87030a62".
Definition ng_Arch_Up_02 : NewGreenFace :=
  MkNewGreenFace "Arch_Up_02.v" 2127 123 20261006
  "m3 third-order Markov family: states, KL list, kappa, rpow, pi sequence and geometric steps" "L2127:meb45818e".
Definition ng_Arch_PA_03 : NewGreenFace :=
  MkNewGreenFace "Arch_PA_03.v" 2360 73 20261006
  "DTPT bridge dep set family: rotation supersession, monotonicity and coverage set lemmas" "L2360:m8f508d10".
Definition ng_Arch_PA_01 : NewGreenFace :=
  MkNewGreenFace "Arch_PA_01.v" 624 32 20261006
  "UabT1 firewall sum extensions and uabd1s4 discretization family" "L624:m918053ed".
Definition ng_Arch_SumEqL_01 : NewGreenFace :=
  MkNewGreenFace "Arch_SumEqL_01.v" 236 16 20261006
  "sem_sum_eq_list semantic slots and slot write-off family (eight names shared with Arch_ToyR_03)" "L236:m67ff3326".
Definition ng_Arch_UpAbl_02 : NewGreenFace :=
  MkNewGreenFace "Arch_UpAbl_02.v" 155 7 20261006
  "UabT2a compatibility slots and firewall inv-pos lt-compat supply" "L155:ma5724b39".
Definition ng_Arch_ToyR_01 : NewGreenFace :=
  MkNewGreenFace "Arch_ToyR_01.v" 507 24 20261006
  "fa52 DPO concrete instance family: EDP/entropy-difference premises unsat and reward spread" "L507:mfe49b7f1".
Definition ng_Arch_ToyR_03 : NewGreenFace :=
  MkNewGreenFace "Arch_ToyR_03.v" 1488 61 20261006
  "sem_sum_eq_list full slot family and Uahl independent re-proofs with fa56b transport" "L1488:mda9a2fa2".
Definition ng_LW0MLicBridge : NewGreenFace :=
  MkNewGreenFace "LW0MLicBridge.v" 87 3 20261006
  "three-slot supply piece adapting the M0+ master-criterion interfaces: the tail slot lw0m_tail_bounded_pi instantiates lic_tail_bounded, the vanish slot lw0m_vanish_pi instantiates lic_vanish, and lw0m_metric_congr carries the real_metric congruence, with the shared uniform window lw0m_e n = 5 * pie_mag n and the sample point lw0m_xL n = lp_four * lp_odd n" "L87:mc214b9".
Definition ng_UacmPiStrongSepCombo : NewGreenFace :=
  MkNewGreenFace "uacm_pi_strong_sep_combo.v" 265 5 20261006
  "explicit positive-distance separation of pi_geom from every rational with nonzero denominator: the lw5n window-family boolean out-of-window decider and the minimal separation index are composed with the guarded separation theorem at the rational layer through conversion lemmas (envelope sample point contained in the window and uniform window vanish), yielding a sigT separation witness under a computable gate hypothesis, with a vm_compute sample instance at q = 3" "L265:m9820f2".
Definition ng_U4aBudgetFlip : NewGreenFace :=
  MkNewGreenFace "u4a_budget_flip.v" 408 10 20261006
  "eps/4 budget variant family of the cosine-zero uniqueness theorem: under the refined window premise 31/20 < w < 2, two-level inverse bounds with explicit amplification factors 60/31 and 120/61 close the uniqueness proof with the final budget 60*eps/61 < eps, grounded in the thirteen-term Leibniz partial-sum lower bound 31/10 < pi_leibniz, with the vertex instantiation w_leibniz == cos_pi_half at pi_leibniz/2" "L408:ma776f3".
Definition ng_U6aDammrozeQuant : NewGreenFace :=
  MkNewGreenFace "u6a_dammroze_quant.v" 228 2 20261006
  "per-index positive-distance separation for the Gregory-Leibniz partial-sum family: an explicit positive rational certificate 4/((2n+1)(2n+3)) for every index n, the two wings certifying c_n < |pi - G_n| for all n together with the side information of which side of pi each partial sum lies on, with the two-step-difference bridge entering the generator lemmas as an exact equality hypothesis" "L228:md2d929".
Definition ng_U5cBridge : NewGreenFace :=
  MkNewGreenFace "u5c_bridge.v" 147 2 20261006
  "generic separation layer for the constructive irrationality criterion with an explicit escape point: when a one-parameter family x/e carries the tail bound, the escape window and the window vanishing at once, every rational q escaping the window e(n0) at some index n0 >= 1 admits a positive rational separation constant c = (|q - x(n0)| - e(n0))/2 toward the limit, and the existential window witness of the master criterion is recovered losslessly as an explicit-point assembly" "L147:mb1aeba".
Definition ng_U5cInstSqrt2 : NewGreenFace :=
  MkNewGreenFace "u5c_inst_sqrt2.v" 42 1 20261006
  "explicit escape-point assembly of the irrationality separation for the square root of two: the window witness is destructed into an explicit escape point and the generic separation lemma yields the positive rational separation constant, with the conclusion shape matching the in-tree criterion word for word" "L42:mc234f6".
Definition ng_U5cInstSqrt3 : NewGreenFace :=
  MkNewGreenFace "u5c_inst_sqrt3.v" 42 1 20261006
  "explicit escape-point assembly of the irrationality separation for the square root of three: the window witness is destructed into an explicit escape point and the generic separation lemma yields the positive rational separation constant, with the conclusion shape matching the in-tree criterion word for word" "L42:m2b5a6c".
Definition ng_U5cInstE : NewGreenFace :=
  MkNewGreenFace "u5c_inst_e.v" 44 1 20261006
  "explicit escape-point assembly of the irrationality separation for e: the factorial-scale window witness is destructed into an explicit escape point and the generic separation lemma yields the positive rational separation constant, checking that the explicit-point entry applies to the exponential-type instance" "L44:m31b911".
Definition ng_UcrealBridge : NewGreenFace :=
  MkNewGreenFace "ucreal_bridge.v" 515 4 20261006
  "adapter layer from the library constructive reals to the standard library ConstructiveCauchyReals.CReal: the pointwise conversion transports the Cauchy property through a monotone modulus envelope with absolute-value index sampling and builds the uniform bound via Qbound_ltabs_ZExp2, equality compatibility is delivered as a Set-layer uniform closeness statement, real_lt transports to CRealLt, and the pi irrational separation theorem is restated with a CRealLt conclusion under the same four premises" "L515:m9e24e8".
Definition ng_ALn2ConvCore : NewGreenFace :=
  MkNewGreenFace "abl_ln2_conv_core.v" 666 13 20261006
  "arithmetic convolution infrastructure for the ln2 approximation chain: an explicit separation core for distinct rationals, a closed-form Bernoulli window with index n0 = 8*floor(v), and a two-case convolution engine that under four explicit premises delivers, via a decidable case split, a positive separation constant c and an eventual index K with c <= |u/v - x_k| for all k >= K, both constants closed rational terms" "L666:m561a19".
Definition ng_ALn2ConvMesh : NewGreenFace :=
  MkNewGreenFace "abl_ln2_conv_mesh.v" 233 11 20261006
  "full-shape assembly joining the convolution kernel with the ln2 base sequence: the unconditional growth estimate n! <= n^n, budget estimates, positivity of the normalized numerator pair together with definitional identity of the line object, a supply-carrier statement carrying three inequality limbs and a single outstanding item, a terminal separation-constant piece delegating to the two-case engine, a pure-projection supply adapter, and a numeric anchor group" "L233:mc53845".
Definition ng_ALn2Final : NewGreenFace :=
  MkNewGreenFace "abl_ln2_final.v" 473 16 20261006
  "final assembly for ln2: the uniform separation theorem normalizes the separation constant against the numerator family, and the terminal Set-layer statement certifies that ln2 differs from every rational, with supply-conditional forms carrying zero newly suspended assumptions" "L473:mbde319".
Definition ng_APrEulerProd : NewGreenFace :=
  MkNewGreenFace "abl_Pr_euler_prod.v" 982 15 20261006
  "full closure of the finite Euler product formula in the prime domain: the upper squeeze bounding sigma(L) times the product of (p-1) by L times the product of primes, the Euler-Harmonic transfer certifying that the product of (p-1) dominates the harmonic number, an extractable Set-layer gap witness, and machine-verified numerals for n = 1..12 through the extraction face" "L982:md43580".
Definition ng_AblEIrrational : NewGreenFace :=
  MkNewGreenFace "abl_e_irrational.v" 1371 5 20261006
  "constructive irrationality of e via the exponential series: for every rational q an explicit index and a positive rational eps keep all partial sums from that index at distance above eps (Fourier numerator witness over Z with a decidable three-way split), with an explicit Cauchy modulus and boolean no-equality companions as Set-level sigT statements" "L1371:m69dd8e".
Definition ng_AblPrSigmaMul : NewGreenFace :=
  MkNewGreenFace "abl_Pr_sigma_mul.v" 656 7 20261006
  "multiplicativity of the divisor-sum function over coprime factors in both orientations: a divisor of the product splits into factors dividing each part via minimal-prime descent and a gcd criterion, with divisor-index cancellation and finite-sum truncation companions, all carried on nat with extractable bounded sums" "L656:me73fe4".
Definition ng_AblPrValInj : NewGreenFace :=
  MkNewGreenFace "abl_Pr_val_inj.v" 291 11 20261006
  "injectivity certificate for prime exponent vectors: a prime power divides a product of distinct prime powers only if the prime occurs in the list with at least that exponent, with a coprime gaussian elimination core and list-membership transport companions" "L291:m8874ae".
Definition ng_AblZ2Pointwise : NewGreenFace :=
  MkNewGreenFace "abl_z2_pointwise.v" 738 31 20261006
  "pointwise exponential control face for the Beukers 1979 double-integral integrand family of zeta(2): on the closed unit square the family N = x(1-x)y(1-y) satisfies 10N <= 1-xy, 4N <= (1-xy)^2 and the composed decay 4*10^n*N^(n+1) <= (1-xy)^(n+2), delivered with a self-standing Set-layer order structure (zb2_id/zb2_qle) and explicit square-decomposition certificates without automation tactics" "L738:mc0b163".
Definition ng_AblZ2Truncfam : NewGreenFace :=
  MkNewGreenFace "abl_z2_truncfam.v" 319 8 20261006
  "Taylor truncation family for the Beukers zeta(2) integral: partial-sum master identities over geometric series and binomial coefficients (zb2_ps/zb2_psu/zb2_pq) with the Pascal step, shift identity, master identity, nonnegativity bounds and the unit-point check zb2_ps_anchor1, giving explicit rational certificates for the truncation expansion" "L319:me8382a".
Definition ng_AblZ2ItgCarrier : NewGreenFace :=
  MkNewGreenFace "abl_z2_itg_carrier.v" 219 5 20261006
  "iterated-integral carrier machine for the Beukers zeta(2) family: the segment list zb2_segl evaluated by two single integrations reduces to the rational term table zb2_Isum, with segment evaluation (zb2_beval_segl), length conversion (zb2_di_l_segl), term positivity (zb2_term_pos) and integral-sum positivity (zb2_Isum_pos)" "L219:m01942f".
Definition ng_AblZ2Decay : NewGreenFace :=
  MkNewGreenFace "abl_z2_decay.v" 438 16 20261006
  "pointwise decay and competition verdict face: the carrier decays as (1/4)(1/10)^m and the explicit separator zb2_dc_sep_small yields d^2 * I < 1 for all m >= 8 under the integrality and integral-bridge premises carried explicitly, with no excluded middle anywhere" "L438:m441d88".
Definition ng_AblZ2Dub3 : NewGreenFace :=
  MkNewGreenFace "abl_z2_dub3.v" 235 11 20261006
  "Sylvester-sequence foundation segment of the Hanson 1972 route for lcm(1..n) <= 3^n: the dense floor inequality 1 + sum_j floor(s/a_{j+1}) <= s holds for all k and all s >= 1 (z2d_sylv_floor_t), proved by the multiplicative amplification certificate with explicit computable sequence machines" "L235:mb8c78c".
Definition ng_AblZ2Valbridge : NewGreenFace :=
  MkNewGreenFace "abl_z2_valbridge.v" 710 29 20261006
  "valuation bridge B(n) | C(n) of the Hanson chain: for C(n) := n!/prod_i floor(n/a_i)! the Legendre-sum identity, nested division and layer-wise comparison prove lcm(1..n) divides C(n) in both the Prop face (z2v_lcm_dvd_C) and the Set face (z2v_lcm_dvd_C_t), with executable valuation machines z2v_leg/z2v_cnt/z2v_pc/z2v_den/z2v_lsum/z2v_C" "L710:me81cc9".
Definition ng_NsepFindGeneric : NewGreenFace :=
  MkNewGreenFace "NsepFindGeneric.v" 216 7 20261007
  "decoder-parameterized generic minimal separation-index search: nsep_find probes dec from n upward under fuel returning the budget endpoint, with the ub/hit/min characteristic theorem triple and the budgeted runner nsep_first giving bound/hit/least/minimal corollaries valid for any boolean separation decider and any budget; pi-side instance lw5n_sep_dec and a sqrt(2) Newton instance built in" "L216:ma226ef".
Definition ng_AblZ2sPs : NewGreenFace :=
  MkNewGreenFace "abl_z2s_ps.v" 1338 86 20261007
  "zeta(2) partial-sum series carrier, third generation: the second-generation series face retained verbatim (term 1/(k+1)^2, partial-sum family z2s_ps, telescoping identity, decreasing invariant, geometric tail bound, boundedness, explicit-rate Cauchy modulus z2s_half_idx, anchor 1/8, zero-weight Beta identity and the t:=xy truncated-expansion instance), extended by the Beukers 1979 double-integral assembly: the integrality carrier z2i_allZq indexed by Z remainders with lcm scaling and power-sum tables, the pointwise-to-integral-sum transition z2t_Isum_le_weight consuming the explicit decay premise (1/4)(1/10)^m, the separation corollary z2t_sep_small_core, and the monotone-integral step carried as an explicit premise in z2t_di_l_le; numerical anchors 59/1200 and 439/176400" "L1338:ma16c44".
Definition ng_AblLntTruncfam : NewGreenFace :=
  MkNewGreenFace "abl_lnt_truncfam.v" 1046 52 20261007
  "ln2 witness brick integration and decay faces: truncation-family remainder carried by an explicit upper-bound constant, with decay carried by the closed-form constant c(n)=1/((2n+1)*C(2n,n)); fifteen main statements appended with the prior 674-line generation preserved verbatim" "L1046:m69cc1dd5".
Definition ng_NsepFirstSufficiency : NewGreenFace :=
  MkNewGreenFace "NsepFirstSufficiency.v" 243 11 20261007
  "budget-sufficiency general theorem: the output of the budgeted minimal separation-index search nsep_first relates sufficiently to the actual first-hit step, parameterized over any boolean decider and any budget, with false-face extraction lemmas and the exhausted-stop characterization" "L243:m852e49".
Definition ng_Lw4cPiLicGate : NewGreenFace :=
  MkNewGreenFace "Lw4cPiLicGate.v" 241 4 20261007
  "pi gate supply carrier: escape-window supply with the gate-data (n, c0) extraction and window-width conversion, one-step promotion to the lic face via lw4p_pi_lic_face_of_gate, and the licdec_true decision lemma" "L241:md82636".
Definition ng_Lw0LeibEscapeAt : NewGreenFace :=
  MkNewGreenFace "Lw0LeibEscapeAt.v" 64 1 20261007
  "escape-window-at first brick: an independent lemma consuming the Local LW0LeibSeparation kernel, closing the case-three lic interface via the q-kernel positive distance and the vanish face at an explicit confluence index" "L64:mdf5141".
Definition ng_EpiOrFaces : NewGreenFace :=
  MkNewGreenFace "EpiOrFaces.v" 439 19 20261007
  "gate-face spectrum low-form carrier: sections 7, 11 and 12 with the AA23 four-piece slot-registration set; the three gap slots are carried explicitly per the explicit-assumption craft with the terminal-form statement face frozen verbatim" "L439:m1323e3".
Definition ng_Lw4cPiLicFaceNonempty : NewGreenFace :=
  MkNewGreenFace "Lw4cPiLicFaceNonempty.v" 74 2 20261007
  "unconditional nonemptiness of the pi lic contrast face: a witness constructed from the escape-window-at brick via the gate supply and the one-step promotion, giving the face an unconditional witness on the pi side" "L74:m292c85".
Definition ng_U5cInstSqrt5 : NewGreenFace :=
  MkNewGreenFace "u5c_inst_sqrt5.v" 1305 31 20261007
  "explicit escape-point assembly for the irrationality of sqrt(5): the is5 series window witness is5_escape is destructed into an explicit escape point n0 and the generic separation lemma u5c_escape_to_dist delivers a positive Q-layer separation constant in one step, with the conclusion shaped verbatim as the in-tree lic criterion and the main statement u5c_sqrt5_criterion_escape_pt in closed quantitative form; same family as the sqrt2/sqrt3/e instances after UpReqSqrt3Irrational" "L1305:m264688".
Definition ng_MachFoldQ : NewGreenFace :=
  MkNewGreenFace "mach_fold_q.v" 296 3 20261007
  "Q-layer closed-fraction verification and assembly definitions for the Machin representation of pi/4: the difference-angle kernel (5/12-1/239)/(1+(5/12)*(1/239)) = 1183/2873 and the sum-angle kernel (5/12+1183/2873)/(1-(5/12)*(1183/2873)) = 1 verified by computation, the double-angle form 2*(1/5)/(1-(1/5)^2) = 5/12, midpoint fraction checks, QltT range certificates 0 < 1/239 < 5/12 < 1 with w < 1 and u*w < 1, the decomposition 28561 = 13^4, pointwise bound lemmas on the unit domain, and the real-layer assembly mach_pi_quarter = 4*arctan(1/5) - arctan(1/239)" "L296:mfd4994".
Definition ng_MachAtanAddsub : NewGreenFace :=
  MkNewGreenFace "mach_atan_addsub.v" 1626 2 20261007
  "real-layer arctan subtraction and addition lemmas: for 0 < v < u < 1, arctan u - arctan v equals arctan of the difference-angle quotient, and for u, v in the open unit interval satisfying the fifth premise u+v+u*v <= 1 (exactly admitting a boundary quotient of one), arctan u + arctan v equals arctan of the sum-angle quotient; premises are carried as QltT/QleT' Set-form certificates via pointwise bounds, with Q-arithmetic companions and a sine-zero uniqueness squeeze lemma" "L1626:md7a10f".
Definition ng_MachFoldChain : NewGreenFace :=
  MkNewGreenFace "mach_fold_chain.v" 288 2 20261007
  "Machin folding theorem and the Leibniz value bridge: mach_fold_chain proves 4*arctan(1/5) - arctan(1/239) = arctan(1) via three arctan-lemma instantiations (doubling, difference and sum) assembled as a five-step chain with Q-layer shape conversions, arctan_one_real serving as the intermediate value connector, and mach_edge_one lifts the identity to real equality between 4*mach_pi_quarter and the Leibniz vertex cauchy_real_pi_leibniz" "L288:m0fadc2".
Definition ng_Tlw1448Rebase : NewGreenFace :=
  MkNewGreenFace "tlw1448_rebase.v" 91 3 20261008
  "explicit budget re-basing family for the bounded linear search: the budget base tlw1448_bexp ck q = S(pie_modulus (ck q / 2)) is generated by an arbitrary explicit Q-function ck, the re-based searcher tlw1448_nsep_rebase ck q = lw5n_find q 0 (tlw1448_bexp ck q) reuses the shared search machinery lw5n_find, and the re-based upper-bound, first-hit and no-overshoot theorems hold for every budget parameter" "L91:m204537".
Definition ng_Tlw1448Transfer : NewGreenFace :=
  MkNewGreenFace "tlw1448_transfer.v" 84 3 20261008
  "kernel-to-distance-point conversion supply: the one-line QltT-to-QltT' bridge, the margin transfer giving for every q a sigT witness c with QltT 0 c and lw1m_dist_pt q c, the explicit budget base tlw1448_Bexp q = S(pie_modulus (tlw1448_ck q / 2)) with tlw1448_ck q = projT1 (leibsep_q_kernel q), and the kernel-distance coherence theorem tlw1448_kernel_dist_ck" "L84:mb5cb6c".
Definition ng_Tlw1448L2Escape : NewGreenFace :=
  MkNewGreenFace "tlw1448_l2escape.v" 103 1 20261008
  "tier-two main theorem: under QltT' 0 c and the distance witness lw1m_dist_pt q c the budgeted decider lw5n_sep_dec q (S (pie_modulus (c / 2))) hits true, proved by the explicit Q-arithmetic bridge 1/(P+2) < 4/(2P+1) from the modulus bound (cross-multiplication 2P+1 < 4(P+2) always true), c / 2 < c, Qlt_trans and lw1m_dist_outwin, with the companion order face tlw1448_l2_order" "L103:m243fbc".
Definition ng_Tlw1459Fold : NewGreenFace :=
  MkNewGreenFace "tlw1459_fold.v" 114 3 20261008
  "growth-law closure: tlw1459_fold_closed gives for every q a sigT witness n0 with lw5n_sep_dec q n0 hitting true and n0 <= tlw1448_Bexp q, in both Id and leiblw_Id forms via the twin tlw1459_fold_closed_leiblw, and the band theorem tlw1459_band bounds the hitting index of every q inside the cell interval by the band S m <= 8 * n0 + 9 with tlw1448_nsep_rebase tlw1448_ck q <= n0 <= tlw1448_Bexp q" "L114:m34c459".
Definition ng_U5cAuxNatpow : NewGreenFace :=
  MkNewGreenFace "u5c_aux_natpow.v" 178 10 20261012
  "nat-power auxiliary lemmas for the closed-form measure family" "L178:mc12e12".
Definition ng_U5cDmEMeasureQcore : NewGreenFace :=
  MkNewGreenFace "u5c_dm_e_measure_qcore.v" 1114 42 20261012
  "e-family closed-form measure q-core with explicit separation constant" "L1114:md9be3e".
Definition ng_U5cDmEscapeToDistAny : NewGreenFace :=
  MkNewGreenFace "u5c_dm_escape_to_dist_any.v" 132 1 20261012
  "escape-point to arbitrary-distance conversion face" "L132:m9ef95b".
Definition ng_U5cDmEscapeWindow : NewGreenFace :=
  MkNewGreenFace "u5c_dm_escape_window.v" 409 9 20261012
  "escape-window supply with explicit Q-layer bounds dmew_e_bnd, dmew_Qinv_1p and dmew_delta_pow_inv" "L409:m002e06".
Definition ng_U5cLn2Gap1Convbinom : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_gap1_convbinom.v" 974 76 20261012
  "ln2 gap-one closed binomial conversion face" "L974:m7d84c0".
Definition ng_U5cLn2Gap2Bridge : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_gap2_bridge.v" 194 7 20261012
  "ln2 gap-two bridge face" "L194:mef33e0".
Definition ng_U5cZeta2GapB : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_gapB.v" 409 20 20261012
  "zeta(2) gap-B face; gap-A excluded from the first batch by adjudication" "L409:m9a5feb".
Definition ng_U5cAuxNatpowDischarge : NewGreenFace :=
  MkNewGreenFace "u5c_aux_natpow_discharge.v" 73 2 20261012
  "discharge face for the nat-power auxiliary family" "L73:m76a784".
Definition ng_U5cDmEscapeDischarge : NewGreenFace :=
  MkNewGreenFace "u5c_dm_escape_discharge.v" 74 0 20261012
  "escape discharge face with two transparent Defined closings" "L74:me2dd5f".
Definition ng_U5cDmInstanceDischarge : NewGreenFace :=
  MkNewGreenFace "u5c_dm_instance_discharge.v" 81 2 20261012
  "instance discharge face forward-adapted to the current escape-window statement face" "L81:m8300a9".
Definition ng_U5cSqrt2ClosedMeasure : NewGreenFace :=
  MkNewGreenFace "u5c_sqrt2_closed_measure.v" 407 5 20261012
  "sqrt(2) closed-form measure with separation constant one over twelve b squared" "L407:ma9b383".
Definition ng_U5cSqrt3ClosedMeasure : NewGreenFace :=
  MkNewGreenFace "u5c_sqrt3_closed_measure.v" 931 22 20261012
  "sqrt(3) closed-form measure face" "L931:m6a84e1".
Definition ng_U5cSqrt5ClosedMeasure : NewGreenFace :=
  MkNewGreenFace "u5c_sqrt5_closed_measure.v" 1066 26 20261012
  "sqrt(5) closed-form measure with separation constant one over sixteen b squared" "L1066:mb529ce".
Definition ng_U5cLn2Assembly : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_assembly.v" 179 4 20261012
  "ln2 line assembly face" "L179:m8619ca".
Definition ng_U5cLn2Seam4 : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_seam4.v" 180 6 20261012
  "ln2 line seam-four closure face" "L180:m0449d8".
Definition ng_U5cPrBertrandClose : NewGreenFace :=
  MkNewGreenFace "u5c_pr_bertrand_close.v" 2679 133 20261012
  "full-strength Bertrand postulate closure with master statement u5c_bertrand_full" "L2679:m47b294".
Definition ng_U5cPrMertensNat : NewGreenFace :=
  MkNewGreenFace "u5c_pr_mertens_nat.v" 901 37 20261012
  "Mertens-type reciprocal prime divergence certificate on nat" "L901:m163307".
Definition ng_U5cPrLcmAbsorb : NewGreenFace :=
  MkNewGreenFace "u5c_pr_lcm_absorb.v" 724 33 20261012
  "lcm absorption face plw_maxpow with embedded Separate Extraction" "L724:mff4017".
Definition ng_U5cPrLcmDivide : NewGreenFace :=
  MkNewGreenFace "u5c_pr_lcm_divide.v" 1270 63 20261012
  "lcm divide face plw_ispw with embedded Separate Extraction" "L1270:maa9c56".
Definition ng_U5cExt : NewGreenFace :=
  MkNewGreenFace "u5c_ext.v" 16 0 20261012
  "extraction driver: axiom audit of u5c_pr_bertrand_close via four Print Assumptions plus Separate Extraction of u5c_bertrand_full; zero statements" "L16:m17652a".
Definition ng_ZzU5cExtract : NewGreenFace :=
  MkNewGreenFace "zz_u5c_extract.v" 13 0 20261012
  "pure extraction driver for the mertens master statement; zero statements" "L13:me1acda".
Definition ng_ZzPrrunExtMert : NewGreenFace :=
  MkNewGreenFace "zz_prrun_ext_mert.v" 18 0 20261012
  "RunAlive extraction driver for the mertens line; zero statements" "L18:med2bbc".
Definition ng_ZzPrrunExtLcm : NewGreenFace :=
  MkNewGreenFace "zz_prrun_ext_lcm.v" 20 0 20261012
  "RunAlive extraction driver for the lcm line; zero statements" "L20:m2a01e7".
Definition NewGreenListV33 : list NewGreenFace :=
  cons ng_U5cAuxNatpow
  (cons ng_U5cDmEMeasureQcore
  (cons ng_U5cDmEscapeToDistAny
  (cons ng_U5cDmEscapeWindow
  (cons ng_U5cLn2Gap1Convbinom
  (cons ng_U5cLn2Gap2Bridge
  (cons ng_U5cZeta2GapB
  (cons ng_U5cAuxNatpowDischarge
  (cons ng_U5cDmEscapeDischarge
  (cons ng_U5cDmInstanceDischarge
  (cons ng_U5cSqrt2ClosedMeasure
  (cons ng_U5cSqrt3ClosedMeasure
  (cons ng_U5cSqrt5ClosedMeasure
  (cons ng_U5cLn2Assembly
  (cons ng_U5cLn2Seam4
  (cons ng_U5cPrBertrandClose
  (cons ng_U5cPrMertensNat
  (cons ng_U5cPrLcmAbsorb
  (cons ng_U5cPrLcmDivide
  (cons ng_U5cExt
  (cons ng_ZzU5cExtract
  (cons ng_ZzPrrunExtMert
  (cons ng_ZzPrrunExtLcm
  nil)))))))))))))))))))))).
Definition NewGreenV33Pieces  : nat := 23.
Definition NewGreenV33LineSum : nat := 12042.
Definition NewGreenV33QedSum  : nat := 498.
Lemma NewGreenV33Pieces_matches : NewGreenV33Pieces = cnt_ng NewGreenListV33.
Proof. reflexivity. Qed.
Lemma NewGreenV33LineSum_matches : NewGreenV33LineSum = sum_ng_lines NewGreenListV33.
Proof. reflexivity. Qed.
Lemma NewGreenV33QedSum_matches : NewGreenV33QedSum = sum_ng_qed NewGreenListV33.
Proof. reflexivity. Qed.
Definition ng_LeibsepNselHCoupling : NewGreenFace :=
  MkNewGreenFace "leibsep_nsel_h_coupling.v" 145 12 20261013
  "closed form of the Niven selection index n_sel against rational height h: n_sel = 20h+23 and 2n_sel+2 = 40h+48, with Qden monotonicity limb and the exact table for h = 2..12" "L145:m897d13".
Definition ng_LeibsepBandDomain : NewGreenFace :=
  MkNewGreenFace "leibsep_band_domain.v" 254 12 20261013
  "band domain face of the kernel gate first false branch: band predicate 35/12 < q < 41/12, membership core carried by explicit premise slots, valve interfaces valve_R1 and valve_closed connected through translation identities, and the Qred relocation limb" "L254:m3ae384".
Definition ng_LeibsepBandCkAssembly : NewGreenFace :=
  MkNewGreenFace "leibsep_band_ck_assembly.v" 586 17 20261013
  "band-consistent pointwise assembly of the margin chain: witness lower bound 1/((h+1)*(2n_sel+2)!) <= wit_i under band and valve premises with the four certificate premises, the height-coordinate master theorem via 2n_sel+2 = 40h+48, and the tlw1448_ck interface limb" "L586:mdb477f".
Definition ng_Piu1886Kbounds : NewGreenFace :=
  MkNewGreenFace "piu1886_kbounds.v" 465 31 20261013
  "closed Q-layer bounds kappa1 and kappa0 of the Niven alternating-sum polynomial F and its derivative at the endpoint q, given as finite sums of termwise absolute endpoint values, with positivity and monotone finite-sum lifting limbs" "L465:m97857c".
Definition ng_Piu1890CarrierRecast : NewGreenFace :=
  MkNewGreenFace "piu1890_carrier_recast.v" 294 11 20261013
  "explicit recast of the kernel gate carrier inner chain: admission limb for the composite upper bound of K into K <= Kcap, gate-true branch witness with the chain lower bound 1/den <= c in the statement face, and closed forms of the alternating sum at the q endpoint" "L294:m17183b".
Definition ng_Piu1879GaplitRelease : NewGreenFace :=
  MkNewGreenFace "piu1879_gaplit_release.v" 143 4 20261013
  "literal release of the kernel certificate bounds e3 = 1/100 and el = 1/60 from the S10 real_pi_leibniz faces, with the cert bearing limb 4/((h+1)*q_fact(40h+48)) <= 1/60 covering both parameter positions" "L143:m80e545".
Definition ng_Piu1880ValveQchain : NewGreenFace :=
  MkNewGreenFace "piu1880_valve_qchain.v" 245 12 20261013
  "Q-layer conversion chain of the valve denominator (h+1)*(2n_sel+2)! in height coordinates (h+1)*(40h+48)!: successor form, factorial Q-lift, both monotonicity limbs, positivity, and the K-cap admission interface" "L245:ma27e1c".
Definition ng_Piu1880EgelRelease : NewGreenFace :=
  MkNewGreenFace "piu1880_egel_release.v" 142 4 20261013
  "explicit release of the eg and el slots of the kernel eps1-min chain: closed selection eg = el = WING/(2K) under the band premise, with the valve transport limb and the four-branch admission of the eps1-min arm" "L142:m584ccd".
Definition ng_Piu1891EggeomRelease : NewGreenFace :=
  MkNewGreenFace "piu1891_eggeom_release.v" 174 5 20261013
  "explicit literal witness separating cos_pi_half from 5/3 with uniform bound C = 8, window stage N = 10 and eps = 1/3200, lifted to the real_pi_geom separation of pi from 10/3" "L174:m8ac9ea".
Definition ng_Piu1887PiLUniformWindow : NewGreenFace :=
  MkNewGreenFace "piu1887_piL_uniform_window.v" 130 5 20261013
  "uniform escape window of the pi_L projection sequence xL with the explicit computable window stage n0 = max Nk (pie_modulus (eps*(1/10))), instantiated from the kernel window premise" "L130:m2ae5d1".
Definition ng_Piu1901LeibsepQKernelClosed : NewGreenFace :=
  MkNewGreenFace "piu1901_leibsep_q_kernel_closed.v" 490 4 20261013
  "statement-face closure of the Leibniz pi_L separation kernel certificate: the sigT witness of the tdm225 master statement in its pi_L correspondence, with the eps2 chain pinned by the kernel definition chain and the window-stage composition" "L490:m67a45c".
Definition ng_Piu1904Mu2Certificate : NewGreenFace :=
  MkNewGreenFace "piu1904_mu2_certificate.v" 163 5 20261013
  "numeric certificate wrapper of the pi power measure framework: per-q closure witness filling the lw1m_b_cert_face interface, joining the uniform escape window with the kernel closure witness, with the measure mu = 2/C = 2 selected explicitly" "L163:m449297".
Definition ng_Piu1888GrowthQuantLemma : NewGreenFace :=
  MkNewGreenFace "piu1888_growth_quant_lemma.v" 335 19 20261013
  "quantitative core of the pi separation kernel load scale T0 = (2n)!/n!: the step equidistribution identity qfact(2*(S n))*qfact n = 2*(2n+1)*qfact(2*n)*qfact(S n), with the doubling monotonicity 2*T0 n <= T0 (S n), positivity kit and division transfer lemma" "L335:m3b31c8".
Definition NewGreenListV34 : list NewGreenFace :=
  cons ng_LeibsepNselHCoupling
  (cons ng_LeibsepBandDomain
  (cons ng_LeibsepBandCkAssembly
  (cons ng_Piu1886Kbounds
  (cons ng_Piu1890CarrierRecast
  (cons ng_Piu1879GaplitRelease
  (cons ng_Piu1880ValveQchain
  (cons ng_Piu1880EgelRelease
  (cons ng_Piu1891EggeomRelease
  (cons ng_Piu1887PiLUniformWindow
  (cons ng_Piu1901LeibsepQKernelClosed
  (cons ng_Piu1904Mu2Certificate
  (cons ng_Piu1888GrowthQuantLemma
  nil)))))))))))).
Definition NewGreenV34Pieces  : nat := 13.
Definition NewGreenV34LineSum : nat := 3566.
Definition NewGreenV34QedSum  : nat := 141.
Lemma NewGreenV34Pieces_matches : NewGreenV34Pieces = cnt_ng NewGreenListV34.
Proof. reflexivity. Qed.
Lemma NewGreenV34LineSum_matches : NewGreenV34LineSum = sum_ng_lines NewGreenListV34.
Proof. reflexivity. Qed.
Lemma NewGreenV34QedSum_matches : NewGreenV34QedSum = sum_ng_qed NewGreenListV34.
Proof. reflexivity. Qed.
Definition ng_Piu1905SoddLower : NewGreenFace :=
  MkNewGreenFace "piu1905_sodd_lower.v" 955 39 20261013
  "non-vanishing lower bound of the odd-coordinate alternating sum: Sodd >= (62125/82944)*T0 over the band 35/12 <= q <= 41/12 with n >= 3, via adjacent odd-term decrease and the alternating-sum non-vanishing floor" "L955:m2ca4b2".
Definition ng_Piu1909KAssembly : NewGreenFace :=
  MkNewGreenFace "piu1909_K_assembly.v" 204 5 20261013
  "coordinate assembly of the separation kernel load K: Kmodel = |b^n*sev_full|*C1 + |b^n*sodd_full|*C2 + 1/8 with C1 = 105410/1341 and C2 = 9664/447, and the lower bound C2*(62125/82944)*(b^n*T0 n) <= Kmodel" "L204:m2f123e".
Definition ng_Piu1909SallUpper : NewGreenFace :=
  MkNewGreenFace "piu1909_sall_upper.v" 1269 37 20261013
  "forward truncated-sum upper limb: sall(q,n,n), the sum of T(q,n,m) over m = 0..n, is at most (337697/6048)*T0 n over the band 35/12 <= q <= 41/12 with n >= 3" "L1269:m5de989".
Definition NewGreenListV35 : list NewGreenFace :=
  cons ng_Piu1905SoddLower
  (cons ng_Piu1909KAssembly
  (cons ng_Piu1909SallUpper
  nil)).
Definition NewGreenV35Pieces  : nat := 3.
Definition NewGreenV35LineSum : nat := 2428.
Definition NewGreenV35QedSum  : nat := 81.
Lemma NewGreenV35Pieces_matches : NewGreenV35Pieces = cnt_ng NewGreenListV35.
Proof. reflexivity. Qed.
Lemma NewGreenV35LineSum_matches : NewGreenV35LineSum = sum_ng_lines NewGreenListV35.
Proof. reflexivity. Qed.
Lemma NewGreenV35QedSum_matches : NewGreenV35QedSum = sum_ng_qed NewGreenListV35.
Proof. reflexivity. Qed.
Definition ng_AblDmw2PointwiseSharp : NewGreenFace :=
  MkNewGreenFace "abl_dmw2_pointwise_sharp.v" 696 32 20261014
  "pointwise linear control sharpened to 11N <= 1-xy with composite face" "L696:m1eeea6".
Definition ng_B1KernelPointwise : NewGreenFace :=
  MkNewGreenFace "b1_kernel_pointwise.v" 331 24 20261014
  "pointwise decay kernel with rational short certificates at theta 1/4 and 5/24" "L331:ma3791b".
Definition ng_B1TruncMaster : NewGreenFace :=
  MkNewGreenFace "b1_trunc_master.v" 345 21 20261014
  "truncation master identity unconditional in t with arctan retuned instance" "L345:m8a59ac".
Definition ng_AblDmw2SharpenDecay : NewGreenFace :=
  MkNewGreenFace "abl_dmw2_sharpen_decay.v" 478 21 20261014
  "sharpened weight family bound (1/4)(1/11)^m with competition verdict at m >= 5" "L478:m76f5a9".
Definition ng_AblZ3ItgCarrier : NewGreenFace :=
  MkNewGreenFace "abl_z3_itg_carrier.v" 263 9 20261014
  "triple-integral carrier with closed-form segment values" "L263:m761528".
Definition ng_AblZ3Pointwise : NewGreenFace :=
  MkNewGreenFace "abl_z3_pointwise.v" 312 7 20261014
  "three-variable pointwise decay on the Beukers integrand family" "L312:m53afa6".
Definition ng_AblZ3Decay : NewGreenFace :=
  MkNewGreenFace "abl_z3_decay.v" 541 18 20261014
  "cubic integrality separation with competition verdict at m >= 5" "L541:m622a8c".
Definition ng_B1CarrierBeta : NewGreenFace :=
  MkNewGreenFace "b1_carrier_beta.v" 216 13 20261014
  "iterated carrier with single-integral Beta closed form and decay limb" "L216:mcad0a6".
Definition ng_B1DenomControl : NewGreenFace :=
  MkNewGreenFace "b1_denom_control.v" 141 9 20261014
  "odd-clearing denominator control with extractable sigT multiplier witness" "L141:m24f12b".
Definition ng_B1LinformMachine : NewGreenFace :=
  MkNewGreenFace "b1_linform_machine.v" 444 33 20261014
  "integer linear form machine on Euler arctan continued-fraction convergents" "L444:md7d28a".
Definition ng_B1Extract : NewGreenFace :=
  MkNewGreenFace "b1_extract.v" 20 0 20261014
  "extraction driver for the four spine pieces; zero statements" "L20:m620cbb".
Definition ng_B1Extract4 : NewGreenFace :=
  MkNewGreenFace "b1_extract4.v" 15 0 20261014
  "extraction driver for the linear form machine; zero statements" "L15:md67bff".
Definition ng_A1Mu0General : NewGreenFace :=
  MkNewGreenFace "a1_mu0_general.v" 173 6 20261014
  "mu0-general measure face with three zero-migration regression bridges and closed-certificate interface" "L173:m4eefa5".
Definition NewGreenListV36 : list NewGreenFace :=
  cons ng_AblDmw2PointwiseSharp
  (cons ng_B1KernelPointwise
  (cons ng_B1TruncMaster
  (cons ng_AblDmw2SharpenDecay
  (cons ng_AblZ3ItgCarrier
  (cons ng_AblZ3Pointwise
  (cons ng_AblZ3Decay
  (cons ng_B1CarrierBeta
  (cons ng_B1DenomControl
  (cons ng_B1LinformMachine
  (cons ng_B1Extract
  (cons ng_B1Extract4
  (cons ng_A1Mu0General
  nil)))))))))))).
Definition NewGreenV36Pieces  : nat := 13.
Definition NewGreenV36LineSum : nat := 3975.
Definition NewGreenV36QedSum  : nat := 193.
Lemma NewGreenV36Pieces_matches : NewGreenV36Pieces = cnt_ng NewGreenListV36.
Proof. reflexivity. Qed.
Lemma NewGreenV36LineSum_matches : NewGreenV36LineSum = sum_ng_lines NewGreenListV36.
Proof. reflexivity. Qed.
Lemma NewGreenV36QedSum_matches : NewGreenV36QedSum = sum_ng_qed NewGreenListV36.
Proof. reflexivity. Qed.
Definition ng_DigMachine : NewGreenFace :=
  MkNewGreenFace "dig_machine.v" 788 21 20261014
  "double-integral group machine with sup certificate, composite pointwise decay, family bound and competition verdict at m >= 4" "L788:md322f4".
Definition ng_GclCoefficient : NewGreenFace :=
  MkNewGreenFace "gcl_coefficient.v" 484 25 20261014
  "group-theoretic coefficient layer with V4 symmetrization and tight pointwise improvement certificate N/Tavg <= 1/12" "L484:m1d7c8d".
Definition ng_U5cZeta2A1Sign11 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_a1_sign11.v" 308 12 20261014
  "zeta(2) prefix-bound machine at the 1/11 parameter tier with explicitly named premise pointwise cap certificate" "L308:mf1c724".
Definition ng_U5cLn2S4fill : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_s4fill.v" 274 10 20261014
  "ln2 seam-4 content fill turning the Hid parameter slot into a theorem by canonical witness with weld-chain acceptance" "L274:m97770a".
Definition ng_U5cDmE2MeasureQcore : NewGreenFace :=
  MkNewGreenFace "u5c_dm_e2_measure_qcore.v" 1112 43 20261014
  "measure-instance piece for exp(2) with CaseB closed-form branch, conditional measure, and in-machine negative certificate for the CaseA window" "L1112:m51f012".
Definition NewGreenListV37 : list NewGreenFace :=
  cons ng_DigMachine
  (cons ng_GclCoefficient
  (cons ng_U5cZeta2A1Sign11
  (cons ng_U5cLn2S4fill
  (cons ng_U5cDmE2MeasureQcore
  nil)))).
Definition NewGreenV37Pieces  : nat := 5.
Definition NewGreenV37LineSum : nat := 2966.
Definition NewGreenV37QedSum  : nat := 111.
Lemma NewGreenV37Pieces_matches : NewGreenV37Pieces = cnt_ng NewGreenListV37.
Proof. reflexivity. Qed.
Lemma NewGreenV37LineSum_matches : NewGreenV37LineSum = sum_ng_lines NewGreenListV37.
Proof. reflexivity. Qed.
Lemma NewGreenV37QedSum_matches : NewGreenV37QedSum = sum_ng_qed NewGreenListV37.
Proof. reflexivity. Qed.
Definition ng_U5cZeta2GapA : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_gapA.v" 507 18 20261014
  "zeta(2) gap-piece ratio infrastructure with prefix sum cap at the threshold window and docking instance entry" "L507:meae140".
Definition ng_U5cZeta2A1Sign : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_a1_sign.v" 314 12 20261014
  "zeta(2) monotonicity sign face with explicitly named premise pointwise cap certificate" "L314:mdbc4d1".
Definition ng_U5cZeta2A2Tail : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_a2_tail.v" 415 8 20261014
  "zeta(2) convergent tail machine at the 1/10 tier with DOCK final clause instance for all M" "L415:mbc0fa3".
Definition ng_U5cZeta2Sup : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_sup.v" 499 15 20261014
  "zeta(2) sup base with in-row right-edge fall chain and pointwise cap to whole-window reduction" "L499:m8b0845".
Definition ng_U5cZeta2Sup2 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_sup2.v" 494 28 20261014
  "zeta(2) unconditional whole-window closure at m=8 with band family certificate machine and Z-binary numeric pieces" "L494:m587270".
Definition ng_U5cZeta2Band : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_band.v" 359 7 20261014
  "zeta(2) window-free Hpw final bound via row-ratio identity, same-k transfer and cap-chain closure at the 1/10 tier" "L359:ma3fb9b".
Definition ng_U5cZeta2A2Tail11 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_a2_tail11.v" 404 8 20261014
  "zeta(2) tail DOCK final clause recast at the 1/11 tier with budget conversion to 2/11" "L404:m7f6277".
Definition ng_U5cZeta2Assembly11 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta2_assembly11.v" 203 5 20261014
  "zeta(2) supply-chain full assembly at the 1/11 tier with sigT witness filling and sharpened separation limb" "L203:m7f6439".
Definition ng_AblZ3Tail : NewGreenFace :=
  MkNewGreenFace "abl_z3_tail.v" 649 16 20261014
  "zeta(3) cubic convergent tail machine with cubic ratio law, cross step, prefix bound and docking final clause at 1/40" "L649:m1bdf48".
Definition ng_U5cZeta3Assembly : NewGreenFace :=
  MkNewGreenFace "u5c_zeta3_assembly.v" 206 7 20261014
  "zeta(3) supply-chain full assembly with witness inhabitance and transparent Defined denominator embedding" "L206:mc66852".
Definition ng_AblZ3Hws : NewGreenFace :=
  MkNewGreenFace "abl_z3_hws.v" 175 7 20261014
  "independent resolution of the Hws telescoping step identity with single-residue premise-II form and peak engine pieces" "L175:md7035d".
Definition ng_U5cZeta3Assembly2 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta3_assembly2.v" 73 0 20261014
  "zeta(3) assembly slot contraction from four premises to three with the Hws slot permanently released" "L73:m9370e4".
Definition NewGreenListV38 : list NewGreenFace :=
  cons ng_U5cZeta2GapA
  (cons ng_U5cZeta2A1Sign
  (cons ng_U5cZeta2A2Tail
  (cons ng_U5cZeta2Sup
  (cons ng_U5cZeta2Sup2
  (cons ng_U5cZeta2Band
  (cons ng_U5cZeta2A2Tail11
  (cons ng_U5cZeta2Assembly11
  (cons ng_AblZ3Tail
  (cons ng_U5cZeta3Assembly
  (cons ng_AblZ3Hws
  (cons ng_U5cZeta3Assembly2
  nil))))))))))).
Definition NewGreenV38Pieces  : nat := 12.
Definition NewGreenV38LineSum : nat := 4298.
Definition NewGreenV38QedSum  : nat := 131.
Lemma NewGreenV38Pieces_matches : NewGreenV38Pieces = cnt_ng NewGreenListV38.
Proof. reflexivity. Qed.
Lemma NewGreenV38LineSum_matches : NewGreenV38LineSum = sum_ng_lines NewGreenListV38.
Proof. reflexivity. Qed.
Lemma NewGreenV38QedSum_matches : NewGreenV38QedSum = sum_ng_qed NewGreenListV38.
Proof. reflexivity. Qed.
Definition ng_GclFamsym : NewGreenFace :=
  MkNewGreenFace "gcl_famsym.v" 615 22 20261014
  "symmetric truncated family carrier with both slot premises discharged in-machine and unconditional separation instance" "L615:m9e61f7".
Definition ng_GclIsumsym : NewGreenFace :=
  MkNewGreenFace "gcl_isumsym.v" 716 39 20261014
  "integral value sequence with closed-form Beta sum coincidence and Hanson denominator supply-chain assembly" "L716:m9f6a64".
Definition NewGreenListV39 : list NewGreenFace :=
  cons ng_GclFamsym
  (cons ng_GclIsumsym
  nil).
Definition NewGreenV39Pieces  : nat := 2.
Definition NewGreenV39LineSum : nat := 1331.
Definition NewGreenV39QedSum  : nat := 61.
Lemma NewGreenV39Pieces_matches : NewGreenV39Pieces = cnt_ng NewGreenListV39.
Proof. reflexivity. Qed.
Lemma NewGreenV39LineSum_matches : NewGreenV39LineSum = sum_ng_lines NewGreenListV39.
Proof. reflexivity. Qed.
Lemma NewGreenV39QedSum_matches : NewGreenV39QedSum = sum_ng_qed NewGreenListV39.
Proof. reflexivity. Qed.
Definition ng_U5cLn2ThetaSlot : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_theta_slot.v" 329 18 20261014
  "ln2 theta slot piece feeding the supply chain premise row" "L329:m6af0c3".
Definition ng_U5cLn2Witness : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_witness.v" 240 7 20261014
  "ln2 witness carrier with explicit premise row for the supply face" "L240:ma18778".
Definition ng_U5cN54OtSpectrum : NewGreenFace :=
  MkNewGreenFace "u5c_n54_ot_spectrum.v" 364 7 20261014
  "three-state spectrum of the unified escape-window winning predicate UWin with pinning anchor" "L364:mcb0683".
Definition ng_U5cLn2S5cSupply : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_s5c_supply.v" 502 12 20261014
  "five-layer supply-face condition inhabited with six-limb filling under two explicit gap premises" "L502:mb5f365".
Definition ng_U5cLn2S5dShape : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_s5d_shape.v" 161 5 20261014
  "ln2 instance shaping with frozen bq definition row" "L161:mda1a90".
Definition ng_U5cLn2S5eHbint : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_s5e_hbint.v" 592 4 20261014
  "hbint integrality limb flagship with QeqT construction chain verdict" "L592:m4008b9".
Definition ng_U5cLn2S6Confluence : NewGreenFace :=
  MkNewGreenFace "u5c_ln2_s6_confluence.v" 142 4 20261014
  "six-limb confluence strengthened canonical instance with constructed Bz witness family" "L142:mb5248b".
Definition ng_FibMachine : NewGreenFace :=
  MkNewGreenFace "fib_machine.v" 337 15 20261014
  "fibonacci family machine with positivity carrier and zero-premise separation certificate" "L337:m3695ac".
Definition ng_FibNormGap : NewGreenFace :=
  MkNewGreenFace "fib_norm_gap.v" 255 13 20261014
  "sqrt5 norm-gap universal piece with alternating bracket of the golden-ratio limit" "L255:m0b8eae".
Definition ng_FibQdomain : NewGreenFace :=
  MkNewGreenFace "fib_qdomain.v" 312 21 20261014
  "rational-domain assembly with three zero-premise main statements" "L312:mc12b9b".
Definition ng_U5cZ3M2pLedger : NewGreenFace :=
  MkNewGreenFace "u5c_z3_m2p_ledger.v" 550 19 20261014
  "M2-prime ledger with anchor equation flagship and base closure on the reachable segment" "L550:mabb9ae".
Definition ng_U5cZeta3Assembly3 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta3_assembly3.v" 109 3 20261014
  "assembly slot 4-to-2 collapse by one-shot M2 substitution with segmented base closure" "L109:m6177fd".
Definition ng_B5Machine : NewGreenFace :=
  MkNewGreenFace "b5_machine.v" 1056 14 20261014
  "sqrt2 non-half gap machine with in-file zero-premise terminal form b5_sqrt2_nonhalf" "L1056:mfac709".
Definition ng_U5cN54rPellTower : NewGreenFace :=
  MkNewGreenFace "u5c_n54r_pell_tower.v" 948 16 20261014
  "pell tower with double-sided loglog terminal shape and runalive differential anchors" "L948:mc5ce16".
Definition NewGreenListV40 : list NewGreenFace :=
  cons ng_U5cLn2ThetaSlot
  (cons ng_U5cLn2Witness
  (cons ng_U5cN54OtSpectrum
  (cons ng_U5cLn2S5cSupply
  (cons ng_U5cLn2S5dShape
  (cons ng_U5cLn2S5eHbint
  (cons ng_U5cLn2S6Confluence
  (cons ng_FibMachine
  (cons ng_FibNormGap
  (cons ng_FibQdomain
  (cons ng_U5cZ3M2pLedger
  (cons ng_U5cZeta3Assembly3
  (cons ng_B5Machine
  (cons ng_U5cN54rPellTower
  nil))))))))))))).
Definition NewGreenV40Pieces  : nat := 14.
Definition NewGreenV40LineSum : nat := 5897.
Definition NewGreenV40QedSum  : nat := 158.
Lemma NewGreenV40Pieces_matches : NewGreenV40Pieces = cnt_ng NewGreenListV40.
Proof. reflexivity. Qed.
Lemma NewGreenV40LineSum_matches : NewGreenV40LineSum = sum_ng_lines NewGreenListV40.
Proof. reflexivity. Qed.
Lemma NewGreenV40QedSum_matches : NewGreenV40QedSum = sum_ng_qed NewGreenListV40.
Proof. reflexivity. Qed.
Definition ng_Piu1932TightBoundInstantiated : NewGreenFace :=
  MkNewGreenFace "piu1932_tight_bound_instantiated.v" 195 9 20261014
  "instanced closing of the uniform-type tight upper bound: the power-law depth kernel margin family ck_alpha(C0,alpha,q) = C0/h(q)^alpha fills the four certificate premises of the conditional uniform closing piece via margin reshaping, and the l2_escape instantiation with antitone and Q-arithmetic closing yields stop point <= S(S(ceil((8/C0)*h^alpha)))" "L195:ma443d4".
Definition NewGreenListV41 : list NewGreenFace :=
  cons ng_Piu1932TightBoundInstantiated
  nil.
Definition NewGreenV41Pieces  : nat := 1.
Definition NewGreenV41LineSum : nat := 195.
Definition NewGreenV41QedSum  : nat := 9.
Lemma NewGreenV41Pieces_matches : NewGreenV41Pieces = cnt_ng NewGreenListV41.
Proof. reflexivity. Qed.
Lemma NewGreenV41LineSum_matches : NewGreenV41LineSum = sum_ng_lines NewGreenListV41.
Proof. reflexivity. Qed.
Lemma NewGreenV41QedSum_matches : NewGreenV41QedSum = sum_ng_qed NewGreenListV41.
Proof. reflexivity. Qed.
Definition ng_Zb3pHpw : NewGreenFace :=
  MkNewGreenFace "zb3p_hpw.v" 478 10 20261014
  "hpw closed carrier with zero-premise qle upper bound and transparent closed-form extraction" "L478:m96ee5c".
Definition ng_Zb3jBase15 : NewGreenFace :=
  MkNewGreenFace "zb3j_base15.v" 183 6 20261014
  "hanson segment closure on one-to-fifteen with bounded c-step machine chain" "L183:m8e1948".
Definition ng_U5cZeta3Assembly4 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta3_assembly4.v" 77 2 20261014
  "assembly two-to-one collapse under the universal m2-prime premise with base segment closure" "L77:m33e79d".
Definition ng_U5cZeta3Assembly5 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta3_assembly5.v" 83 2 20261014
  "zero-premise assembly segment expansion to fourteen by bounded one-shot substitution" "L83:m7769d5".
Definition ng_PellFamily : NewGreenFace :=
  MkNewGreenFace "pell_family.v" 415 19 20261014
  "period-one convergent family with sharp equality and separation certificates under two explicit premises" "L415:me85f88".
Definition ng_D3Family : NewGreenFace :=
  MkNewGreenFace "d3_family.v" 370 25 20261014
  "period-two class family for d equals three with constant norm quad invariants" "L370:mcd31e9".
Definition ng_D6Family : NewGreenFace :=
  MkNewGreenFace "d6_family.v" 365 25 20261014
  "period-two class family for d equals six with sharpness constant two" "L365:mc56784".
Definition ng_D13Family : NewGreenFace :=
  MkNewGreenFace "d13_family.v" 388 26 20261014
  "period-five class family for d equals thirteen with alternating norm stream" "L388:m0e43d4".
Definition NewGreenListV42 : list NewGreenFace :=
  cons ng_Zb3pHpw
  (cons ng_Zb3jBase15
  (cons ng_U5cZeta3Assembly4
  (cons ng_U5cZeta3Assembly5
  (cons ng_PellFamily
  (cons ng_D3Family
  (cons ng_D6Family
  (cons ng_D13Family
  nil))))))).
Definition NewGreenV42Pieces  : nat := 8.
Definition NewGreenV42LineSum : nat := 2359.
Definition NewGreenV42QedSum  : nat := 115.
Lemma NewGreenV42Pieces_matches : NewGreenV42Pieces = cnt_ng NewGreenListV42.
Proof. reflexivity. Qed.
Lemma NewGreenV42LineSum_matches : NewGreenV42LineSum = sum_ng_lines NewGreenListV42.
Proof. reflexivity. Qed.
Lemma NewGreenV42QedSum_matches : NewGreenV42QedSum = sum_ng_qed NewGreenListV42.
Proof. reflexivity. Qed.
Definition ng_SharpConst : NewGreenFace :=
  MkNewGreenFace "sharp_const.v" 431 38 20261014
  "general sharpness constant theorems for arbitrary integer matrices with class level T one and T two coverage and a d thirteen instance recovering four family generations" "L431:m024ca3".
Definition ng_CfBridge : NewGreenFace :=
  MkNewGreenFace "cf_bridge.v" 669 68 20261014
  "continued fraction construction face bridge proving the block product second row entry equals the denominator stream component with full spectrum twenty seven piece recovery" "L669:m367147".
Definition NewGreenListV43 : list NewGreenFace :=
  cons ng_SharpConst
  (cons ng_CfBridge
  nil).
Definition NewGreenV43Pieces  : nat := 2.
Definition NewGreenV43LineSum : nat := 1100.
Definition NewGreenV43QedSum  : nat := 106.
Lemma NewGreenV43Pieces_matches : NewGreenV43Pieces = cnt_ng NewGreenListV43.
Proof. reflexivity. Qed.
Lemma NewGreenV43LineSum_matches : NewGreenV43LineSum = sum_ng_lines NewGreenListV43.
Proof. reflexivity. Qed.
Lemma NewGreenV43QedSum_matches : NewGreenV43QedSum = sum_ng_qed NewGreenListV43.
Proof. reflexivity. Qed.
Definition ng_GclCert : NewGreenFace :=
  MkNewGreenFace "gcl_cert.v" 1149 69 20261015
  "CM filtering ladder closing limb three with zero premise Isum symmetry nonnegativity plus binometric partial sum bound and weld three supply chain assembly" "L1149:m10c692".
Definition ng_GclHent : NewGreenFace :=
  MkNewGreenFace "gcl_hent.v" 159 10 20261015
  "Hanson entropy bounded window elimination for m between three and eight with weld three window consumer" "L159:m34e42e".
Definition ng_D41Family : NewGreenFace :=
  MkNewGreenFace "d41_family.v" 402 31 20261015
  "period three Pell type family for d forty one with norm quadruple determinant sharpness and separation theorems" "L402:mf7e787".
Definition ng_D7Family : NewGreenFace :=
  MkNewGreenFace "d7_family.v" 377 30 20261015
  "period four Pell type family for d seven with norm quadruple determinant sharpness and separation theorems" "L377:mbcd74f".
Definition ng_D14Family : NewGreenFace :=
  MkNewGreenFace "d14_family.v" 377 30 20261015
  "period four Pell type family for d fourteen with norm quadruple determinant sharpness and separation theorems" "L377:mf0edff".
Definition ng_Dnf2Oddlcm : NewGreenFace :=
  MkNewGreenFace "abl_dmdnf2_oddlcm.v" 176 12 20261015
  "odd least common multiple denominator carrier with witness multiplier interface and growth bounds" "L176:m6218b9".
Definition NewGreenListV44 : list NewGreenFace :=
  cons ng_GclCert
  (cons ng_GclHent
  (cons ng_D41Family
  (cons ng_D7Family
  (cons ng_D14Family
  (cons ng_Dnf2Oddlcm
  nil))))).
Definition NewGreenV44Pieces  : nat := 6.
Definition NewGreenV44LineSum : nat := 2640.
Definition NewGreenV44QedSum  : nat := 182.
Lemma NewGreenV44Pieces_matches : NewGreenV44Pieces = cnt_ng NewGreenListV44.
Proof. reflexivity. Qed.
Lemma NewGreenV44LineSum_matches : NewGreenV44LineSum = sum_ng_lines NewGreenListV44.
Proof. reflexivity. Qed.
Lemma NewGreenV44QedSum_matches : NewGreenV44QedSum = sum_ng_qed NewGreenListV44.
Proof. reflexivity. Qed.
Definition ng_Zzm1Gauss : NewGreenFace :=
  MkNewGreenFace "zzm1_gauss.v" 227 18 20261015
  "gaussian integer base ring with set level equality re-injection six operations and gcd free division form" "L227:m233f24".
Definition ng_Zzm1bLinformBridge : NewGreenFace :=
  MkNewGreenFace "zzm1b_linform_bridge.v" 290 34 20261015
  "contour discretization linear form bridge with residue record and canonical sigT carrier" "L290:m3c5a2b".
Definition NewGreenListV45 : list NewGreenFace :=
  cons ng_Zzm1Gauss
  (cons ng_Zzm1bLinformBridge
  nil).
Definition NewGreenV45Pieces  : nat := 2.
Definition NewGreenV45LineSum : nat := 517.
Definition NewGreenV45QedSum  : nat := 52.
Lemma NewGreenV45Pieces_matches : NewGreenV45Pieces = cnt_ng NewGreenListV45.
Proof. reflexivity. Qed.
Lemma NewGreenV45LineSum_matches : NewGreenV45LineSum = sum_ng_lines NewGreenListV45.
Proof. reflexivity. Qed.
Lemma NewGreenV45QedSum_matches : NewGreenV45QedSum = sum_ng_qed NewGreenListV45.
Proof. reflexivity. Qed.
Definition ng_Zb3zBase42 : NewGreenFace :=
  MkNewGreenFace "zb3z_base42.v" 697 46 20261016
  "z shore crossing base closing value order bound one through forty two with canonical comparison and block accumulation" "L697:m27890b".
Definition ng_Zeta3Assembly7 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta3_assembly7.v" 85 0 20261016
  "assembly extension substituting base forty two face lifting zero premise supply segment to five through forty one" "L85:mf1828a".
Definition ng_Zeta3Assembly6 : NewGreenFace :=
  MkNewGreenFace "u5c_zeta3_assembly6.v" 154 4 20261016
  "assembly extension lifting bounded face to one through sixteen with symbolic step and zero premise base form" "L154:m0037d2".
Definition ng_GclHent2 : NewGreenFace :=
  MkNewGreenFace "gcl_hent2.v" 193 8 20261016
  "hanson entropy bounded window right extension to eleven with ladder recurrence and weld three window consumer" "L193:mcb5a87".
Definition ng_GclFull : NewGreenFace :=
  MkNewGreenFace "gcl_full.v" 451 15 20261016
  "full supply chain assembly with zero residual premises inside window and four stage family bound elimination" "L451:m18ca99".
Definition ng_D519a2Cert : NewGreenFace :=
  MkNewGreenFace "d519a2_cert.v" 356 11 20261016
  "pointwise improvement certificate fifty six n at most three plus s minus two p with pure algebraic two branch proof" "L356:m71f9f2".
Definition ng_N1AffineTransform : NewGreenFace :=
  MkNewGreenFace "u5c_n1_affine_transform.v" 1058 29 20261016
  "affine transform family pinned constants shift scale and inverse with unified windows" "L1058:m6dd37f".
Definition ng_Zzm2Qpoly : NewGreenFace :=
  MkNewGreenFace "zzm2_qpoly.v" 385 55 20261016
  "q polynomial layer eight arithmetic operations with pseudo division and shift general form and fifty five anchors" "L385:m9a4516".
Definition NewGreenListV46 : list NewGreenFace :=
 cons ng_Zb3zBase42
 (cons ng_Zeta3Assembly7
 (cons ng_Zeta3Assembly6
 (cons ng_GclHent2
 (cons ng_GclFull
 (cons ng_D519a2Cert
 (cons ng_N1AffineTransform
 (cons ng_Zzm2Qpoly
 nil))))))).
Definition NewGreenV46Pieces  : nat := 8.
Definition NewGreenV46LineSum : nat := 3379.
Definition NewGreenV46QedSum  : nat := 168.
Lemma NewGreenV46Pieces_matches : NewGreenV46Pieces = cnt_ng NewGreenListV46.
Proof. reflexivity. Qed.
Lemma NewGreenV46LineSum_matches : NewGreenV46LineSum = sum_ng_lines NewGreenListV46.
Proof. reflexivity. Qed.
Lemma NewGreenV46QedSum_matches : NewGreenV46QedSum = sum_ng_qed NewGreenListV46.
Proof. reflexivity. Qed.
Definition ng_PiuMuCriterion : NewGreenFace :=
  MkNewGreenFace "piu_mu_criterion.v" 281 8 20261016
  "irrational measure criterion linear form with coefficient and value bounds finite verification" "L281:mdc5b47".
Definition ng_PiuZzConstants : NewGreenFace :=
  MkNewGreenFace "piu_zz_constants.v" 556 59 20261016
  "zeilberger zudilin route rational skeleton constants with closed form computational shape" "L556:m6cd82e".
Definition ng_PiuZzGaussPair : NewGreenFace :=
  MkNewGreenFace "piu_zz_gauss_pair.v" 266 24 20261016
  "gauss rational pairs algebraic carrier over rationals for discrete kernel bookkeeping" "L266:m0e9d50".
Definition ng_PiuZzPadicClearing : NewGreenFace :=
  MkNewGreenFace "piu_zz_padic_clearing.v" 927 35 20261016
  "padic clearing lemmas with valuation clearing factor bounds and lcm divisibility propagation" "L927:m927ee9".
Definition ng_PiuZzPoincareEngine : NewGreenFace :=
  MkNewGreenFace "piu_zz_poincare_engine.v" 371 9 20261016
  "poincare root limit engine for recurrence part one with monotone comparison" "L371:m7c0ac4".
Definition ng_PiuZzJuryCubic : NewGreenFace :=
  MkNewGreenFace "piu_zz_jury_cubic.v" 902 39 20261016
  "third order schur jury criterion over rationals with radius instance at twenty five thousand" "L902:m9866fe".
Definition ng_PiuZzPoincareL1 : NewGreenFace :=
  MkNewGreenFace "piu_zz_poincare_L1.v" 719 38 20261016
  "poincare engine part two sub lemmas of the root limit program" "L719:m785fd1".
Definition ng_PiuZzKernelSum : NewGreenFace :=
  MkNewGreenFace "piu_zz_kernel_sum.v" 1127 51 20261016
  "discrete multiple sum carrier for partial fraction coefficients with crude size bound" "L1127:m0c44b7".
Definition ng_PiuZzKernelFaceGd2p01 : NewGreenFace :=
  MkNewGreenFace "piu_zz_kernel_face_gd2p01.v" 678 26 20261016
  "kernel face linfinity bound with bcoef arithmetic and dual exit registration" "L678:m8aca61".
Definition ng_PiuZzJuryL2aGd2q01 : NewGreenFace :=
  MkNewGreenFace "piu_zz_jury_l2a_gd2q01.v" 249 12 20261016
  "L2a alpha resultant face of third order jury criterion slice with six eval lemmas" "L249:mafad66".
Definition ng_PiuZzJuryL2a2Gd2q02 : NewGreenFace :=
  MkNewGreenFace "piu_zz_jury_l2a2_gd2q02.v" 380 16 20261016
  "L2a continuation slice alternating toolkit quadratic bridge and common root bridge" "L380:m7f9307".
Definition ng_PiuZzLnRateBound : NewGreenFace :=
  MkNewGreenFace "piu_zz_ln_rate_bound.v" 303 11 20261016
  "L n rate type finite point verification with step ratio counterexamples and honest residual" "L303:me2ad1b".
Definition ng_PiuZzBridgeReal : NewGreenFace :=
  MkNewGreenFace "piu_zz_bridge_real.v" 421 20 20261016
  "real layer mu certificate to distance form tail bridge with halving chain" "L421:m3eafd3".
Definition ng_PiuZzBridgeRateslot : NewGreenFace :=
  MkNewGreenFace "piu_zz_bridge_rateslot.v" 252 6 20261016
  "rate slot version two merged bridge with precombined halving threshold" "L252:m5bf2f4".
Definition ng_Piu1932UncondZz : NewGreenFace :=
  MkNewGreenFace "piu1932_uncond_zz.v" 127 7 20261016
  "route b assembly main piece unconditional power rate tight upper bound instantiation" "L127:m61baed".
Definition ng_PiuZzTauEnclosureBase : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_enclosure_base.v" 1499 85 20261024
  "tau enclosure base definitions and rational helper lemmas of the seventeen piece split" "L1499:m417fe3".
Definition ng_PiuZzTauEnclosureBank1 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_enclosure_bank1.v" 5166 731 20261024
  "tau enclosure proof bank one segment of the seventeen piece split" "L5166:m6021ea".
Definition ng_PiuZzTauEnclosureBank2 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_enclosure_bank2.v" 4382 569 20261024
  "tau enclosure proof bank two segment of the seventeen piece split" "L4382:m342d62".
Definition ng_PiuZzTauEnclosureBank3 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_enclosure_bank3.v" 4108 512 20261024
  "tau enclosure proof bank three segment of the seventeen piece split" "L4108:m806772".
Definition ng_PiuZzTauEnclosureBank4 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_enclosure_bank4.v" 6266 957 20261024
  "tau enclosure proof bank four segment of the seventeen piece split" "L6266:m6796d3".
Definition ng_PiuZzTauEnclosureHead : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_enclosure_head.v" 808 3 20261024
  "tau enclosure head literal chain of the seventeen piece split" "L808:me3b91d".
Definition ng_PiuZzTauHbWave1 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave1.v" 382 16 20261024
  "tau enclosure hb promotion wave one segment of the seventeen piece split" "L382:m2d4e30".
Definition ng_PiuZzTauHbWave2 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave2.v" 382 16 20261024
  "tau enclosure hb promotion wave two segment of the seventeen piece split" "L382:m7845ad".
Definition ng_PiuZzTauHbWave3a : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave3a.v" 106 4 20261024
  "tau enclosure hb promotion wave three a quarter segment of the seventeen piece split" "L106:m220c8a".
Definition ng_PiuZzTauHbWave3b : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave3b.v" 106 4 20261024
  "tau enclosure hb promotion wave three b quarter segment of the seventeen piece split" "L106:m09d392".
Definition ng_PiuZzTauHbWave3c : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave3c.v" 106 4 20261024
  "tau enclosure hb promotion wave three c quarter segment of the seventeen piece split" "L106:m8741b5".
Definition ng_PiuZzTauHbWave3d : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave3d.v" 106 4 20261024
  "tau enclosure hb promotion wave three d quarter segment of the seventeen piece split" "L106:mc589e0".
Definition ng_PiuZzTauHbWave4a : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave4a.v" 106 4 20261025
  "tau enclosure hb promotion wave four a quarter segment of the seventeen piece split" "L106:m1a4b45".
Definition ng_PiuZzTauHbWave4b : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave4b.v" 106 4 20261025
  "tau enclosure hb promotion wave four b quarter segment of the seventeen piece split" "L106:m540324".
Definition ng_PiuZzTauHbWave4c : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave4c.v" 106 4 20261025
  "tau enclosure hb promotion wave four c quarter segment of the seventeen piece split" "L106:me15bf5".
Definition ng_PiuZzTauHbWave4d : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave4d.v" 106 4 20261025
  "tau enclosure hb promotion wave four d quarter segment of the seventeen piece split" "L106:md4a412".
Definition ng_PiuZzTauHbWave5 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave5.v" 382 16 20261024
  "tau enclosure hb promotion wave five segment of the seventeen piece split" "L382:me19590".
Definition ng_PiuZzTauHbWave6 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave6.v" 382 16 20261024
  "tau enclosure hb promotion wave six segment of the seventeen piece split" "L382:m5c6cda".
Definition ng_PiuZzTauHbWave7 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave7.v" 382 16 20261024
  "tau enclosure hb promotion wave seven segment of the seventeen piece split" "L382:m442ea0".
Definition ng_PiuZzTauHbWave8 : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_hb_wave8.v" 382 16 20261024
  "tau enclosure hb promotion wave eight segment of the seventeen piece split" "L382:m1d0e8e".
Definition ng_PiuZzTauEnclosurePhi1024Slim : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_enclosure_phi1024_slim.v" 428 2 20261025
  "tau enclosure phi1024 slim composition with hb instantiation of the seventeen piece split" "L428:m821933".
Definition ng_PiuZzTauEnclosureLiterals : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_enclosure_literals.v" 74 9 20261024
  "tau enclosure literals zone of the seventeen piece split" "L74:md38f2c".
Definition ng_PiuZzTauEnclosure : NewGreenFace :=
  MkNewGreenFace "piu_zz_tau_enclosure.v" 98 10 20261024
  "tau enclosure rational sandwich carrier with face low and nonzero source lemma over rationals" "L98:mb09c02".
Definition ng_Piu1930DomfaceNegative : NewGreenFace :=
  MkNewGreenFace "piu1930_domface_negative.v" 400 20 20261027
  "band parameterized monotone supply mismatch negative theorem for reduced band points with fixed height" "L400:m40e413".
Definition ng_PiuZzMuAssembly : NewGreenFace :=
  MkNewGreenFace "piu_zz_mu_assembly.v" 194 7 20261027
  "real layer rate form interface adapters for the pi irrationality measure certificate with criterion data pins and tau power cancellation" "L194:m12798c".
Definition ng_PiuZzECarrier : NewGreenFace :=
  MkNewGreenFace "piu_zz_e_carrier.v" 761 33 20261027
  "conditional mu certificate chain over the e side linear form with six explicit premises closing the rate form real layer goal" "L761:mf22b5b".
Definition ng_NsepBudgetExhaustion : NewGreenFace :=
  MkNewGreenFace "NsepBudgetExhaustion.v" 164 8 20261029
  "budget exhaustion witness refuting the unconditional hit form of the budgeted minimal separation search over the q0 window chain" "L164:m4f7495".
Definition ng_NsepBudgetVerify : NewGreenFace :=
  MkNewGreenFace "NsepBudgetVerify.v" 92 5 20261029
  "verification split piece with q0 computation pins and the constantized all-levels window lemma" "L92:me45ad5".
Definition ng_U5cQuadUniformEscape : NewGreenFace :=
  MkNewGreenFace "u5c_quad_uniform_escape.v" 1255 33 20261029
  "parameterized uniform sqrt-d escape certificate closing a positive separation constant against the Newton sequence through an integer gap kernel and a uniform decay window" "L1255:m762127".
Definition ng_U5cQuadDemoSqrt7 : NewGreenFace :=
  MkNewGreenFace "u5c_quad_demo_sqrt7.v" 175 3 20261029
  "sqrt-7 demonstration instance closing the uniform escape family by one parameter call with a Set-level nonsquare witness and pure-conversion sample certificates" "L175:mbc7066".
Definition ng_PiuZzPntWindow : NewGreenFace :=
  MkNewGreenFace "piu_zz_pnt_window.v" 135 4 20261030
  "window coverage of the kept prime set P_n via fractional-part boolean membership with the window-position corollary" "L135:m1f1571".
Definition ng_PiuZzPntWinsum : NewGreenFace :=
  MkNewGreenFace "piu_zz_pnt_winsum.v" 156 9 20261030
  "window-sum density certificates with positivity, monotone decrease and telescoping majoration feeding the explicit K=150 numeric slot" "L156:m0f5802".
Definition ng_PiuZzPntQexp : NewGreenFace :=
  MkNewGreenFace "piu_zz_pnt_qexp.v" 681 30 20261030
  "Q-exponential certificate machinery: Taylor partial-sum monotonicity, the e^20 numeric anchor and geometric remainder majoration for the Dusart normalization slot" "L681:m78d0c3".
Definition ng_PiuZzPntLcmpow : NewGreenFace :=
  MkNewGreenFace "piu_zz_pnt_lcmpow.v" 807 37 20261030
  "power characterization of lcm(1..N): prime-power divisibility, boolean-face coprimality, prime-factor stripping and the psi-fold absorption lcm | zz_psi N" "L807:mee004a".
Definition ng_PiuZzPntPhi : NewGreenFace :=
  MkNewGreenFace "piu_zz_pnt_phi.v" 697 28 20261030
  "Phi_n lower bound: boolean window membership, width-sum domination n*(322/500)-302, per-window prime-product divisibility, pairwise coprimality and the assembled Taylor-product face zz_pnt_phi_lower" "L697:me75ea3".
Definition ng_PiuZzPntIpow : NewGreenFace :=
  MkNewGreenFace "piu_zz_pnt_ipow.v" 386 23 20261030
  "integer-power certificate machinery: exact rational-power split, floor and ceiling sandwiches for the C=ceil(e^{rD}) face and relative-loss bounds at the D=10^4 budget face" "L386:m354448".
Definition ng_PiuZzPntPsi : NewGreenFace :=
  MkNewGreenFace "piu_zz_pnt_psi.v" 239 7 20261030
  "psi-versus-primorial split: the root-primorial fold bounded by pec_prim faces isolating the analytic input on the leading primorial factor" "L239:m1d6a25".
Definition ng_PiuZzPntRateup : NewGreenFace :=
  MkNewGreenFace "piu_zz_pnt_rateup.v" 272 11 20261030
  "assembly spine: the eventual upper rate face for L_n assembled from two explicit Set-carried eventual slots into the sigT certificate QleT' (zq (zz_L n)) ((29#1)^n)" "L272:m6172ac".
Definition ng_PiuZzPntAssembly : NewGreenFace :=
  MkNewGreenFace "piu_zz_pnt_assembly.v" 181 6 20261030
  "PNT-side total assembly: five born pieces tabulated, rate and window-theta slots carried as explicit Section parameters never discharged, delivering the multiplicative decomposition zq(zz_L n)*zq(zz_Phi n) <= zq(psi(4n)) with six Closed assumption faces" "L181:maf3472".
Definition ng_PiuZzCageConstants : NewGreenFace :=
  MkNewGreenFace "piu_zz_cage_constants.v" 474 35 20261101
  "gammaP1 N2a cage constant face: KB41b C1-C7 EXACT chain as Set-carried statements (C1-C4 rho pin-face calibration + C5+C7 sigma assembly coverage + N0 poly absorption)" "L474:m5b5a48".
Definition ng_PiuZzSigmaDecay : NewGreenFace :=
  MkNewGreenFace "piu_zz_sigma_decay.v" 231 10 20261101
  "gammaP1 N2b sigma value-decay face: raw EXACT band / sup_j control band / assembly slack as Set-carried statements serving N2c/N5/N4" "L231:m7b1921".
Definition ng_PiuZzNailMu : NewGreenFace :=
  MkNewGreenFace "piu_zz_nail_mu.v" 387 51 20261101
  "gammaP1 N6'-a main-nail and mu-conversion face: rho=(3/20)^n main nail with mu bracket honest interface (explicit Q params) + KB41d C6 exact Q cross-checks" "L387:m191cea".
Definition ng_PiuZzN1Linform : NewGreenFace :=
  MkNewGreenFace "piu_zz_n1_linform.v" 423 34 20261101
  "gammaP1 N1 ZZ coefficient linear-form length face: |M_j|<=(3n+1)^6<=2^(2n) chain (n>=18, fails n=17), Q-order predicate, max-T witness (sigT), finite-check face n<18, vm_compute samples" "L423:mf96119".
Definition ng_PiuZzS2Headledger : NewGreenFace :=
  MkNewGreenFace "piu_zz_s2_headledger.v" 485 23 20261101
  "S2(n) Mertens head-ledger: KB76 max-form certificate |s2(n)|<=max(C1*n^(3/4),C2*n) for n>=41 as EXACT Q brackets of C1/C2*, three-regime splice, two-branch max union with the C1 branch in the exact fourth-power Q face, D10 Prop 5.1 domain repair, min form banned and KB61 retired" "L485:ma3df0f".
Definition ng_PiuZzEcEscwinNescD : NewGreenFace :=
  MkNewGreenFace "piu_zz_ec_escwin_nescD.v" 478 26 20261101
  "escape-window turnkey unit: closed-form witness nescD(q)=ceil((2L+1)/5) re-arms the (D)-window with nat limbs E1D/E3D holding for every q>=1 over the 5-band induction, the sigT Q-face window supply with its QleT' variant, the HescD premise slot as an explicit Set face, and the dual-engine rejection faces" "L478:m124f79".
Definition ng_PiuZzEcEscwinBracket : NewGreenFace :=
  MkNewGreenFace "piu_zz_ec_escwin_bracket.v" 289 11 20261101
  "escape-window EXACT brackets and head-coverage statement face: L* upper threshold, q* rational brackets, lower-edge dyadic certificate, slope certificate and q=1 witness-forcing anchor, plus the hcage_head/tail/all QleT' faces over the Hasm/Hadm interface kept honestly un-instantiated" "L289:m4951eb".
Definition ng_PiuZzN2cSigmaAssembly : NewGreenFace :=
  MkNewGreenFace "piu_zz_n2c_sigma_assembly.v" 314 22 20261101
  "N2c assembly-surface constants unit: acceptance object the A coefficient-value face Qabs(piu_zz_Aj n j) with the sharp obligation and finite flags, the sigma_ZZ assembly pin and mu_ZZ name mapping, and the KB41k numeric-bank v2 anchors; machine-outside fit values banned from the statement surface" "L314:m8c1e82".
Definition ng_Piu1932UncondZzReland : NewGreenFace :=
  MkNewGreenFace "piu1932_uncond_zz.v" 179 8 20261103
  "Route B assembly main piece, W5 four-slot direct-supply form: the rate-slot nsep bound is derived with all four slots of tlw1703_unif_rebase_le_Sbpowc supplied directly, slot 3 from the six-premise conditional chain piu_zz_ec_mu_cond via the v2 rate-slot bridge, so no rate-form certificate is an abstract premise; the six premises Hp/Htri/Hcoef/Hesc/Hcage/Hexit are the explicit honest interface; previous rate-loaded signature kept as a twin theorem; C0 = 1/10^9, alpha = 8" "L179:m46f5f5".
Definition ng_Sl12Constants : NewGreenFace :=
  MkNewGreenFace "sl12_constants.v" 877 103 20261114
  "22 checked Gantumur certificate-family constants cast as Q-form definitions with per-constant vm_compute anchors" "L877:m661649".
Definition ng_Sl1PhaseFaces : NewGreenFace :=
  MkNewGreenFace "sl1_phase_faces.v" 172 4 20261114
  "SL1 supply faces: psi-band phase certificate faces over the shared L_n object" "L172:mcfb294".
Definition ng_Sl1PhiDividesL : NewGreenFace :=
  MkNewGreenFace "sl1_phi_divides_L.v" 348 20 20261114
  "SL1 supply face: Phi_n divides L_n integer divisibility chain over the lcm carrier" "L348:md67014".
Definition ng_Sl1HeadAnchors : NewGreenFace :=
  MkNewGreenFace "sl1_head_anchors.v" 86 7 20261114
  "SL1 supply face: head-side numeric anchors for the L_n and Phi_n faces (n = 1..40 table)" "L86:m356d5d".
Definition ng_Sl1LznAssembly : NewGreenFace :=
  MkNewGreenFace "sl1_lzn_assembly.v" 319 15 20261114
  "SL1 supply face: L_n/Phi_n ratio assembly toward the exponential-bound statement" "L319:m89a782".
Definition ng_Sl1Lzn48Chain : NewGreenFace :=
  MkNewGreenFace "sl1_lzn48_chain.v" 56 1 20261114
  "SL1 supply face: the ln-48 chain instance tying the certificate family to the budget line" "L56:mb523f9".
Definition ng_Sl2AnchorCarrier : NewGreenFace :=
  MkNewGreenFace "sl2_anchor_carrier.v" 530 48 20261114
  "SL2 supply face: the anchor carrier with Hval-direct consumption alignment" "L530:m4e8f49".
Definition ng_Sl2RintRecast : NewGreenFace :=
  MkNewGreenFace "sl2_rint_recast.v" 428 56 20261114
  "SL2 supply face: the real-integral recast toward the |I_n| bound" "L428:me841ce".
Definition ng_Planb4Sl4Skeleton : NewGreenFace :=
  MkNewGreenFace "planb4_sl4_skeleton.v" 239 0 20261114
  "SL4 skeleton unit: delta/bgrowth/denom/proportional statement faces with born-clean declarations" "L239:m3e02c2".
Definition ng_Sl4D5Proportional : NewGreenFace :=
  MkNewGreenFace "sl4_d5_proportional.v" 186 5 20261114
  "D-SL4-5: Delta_n = 0 implies the two coefficients are Q-proportional (rank-1 algebra)" "L186:m17e024".
Definition ng_Sl4D3GrowthAnchor : NewGreenFace :=
  MkNewGreenFace "sl4_d3_growth_anchor.v" 214 13 20261114
  "D-SL4-3 table-domain anchor: B-side bit-growth lower bound over the landed table window" "L214:m565d91".
Definition ng_Sl4D4DenomAnchors : NewGreenFace :=
  MkNewGreenFace "sl4_d4_denom_anchors.v" 220 12 20261114
  "D-SL4-4 table-domain anchors: reduced-denominator bound point anchors n = 1..12" "L220:m065684".
Definition ng_Sl4D4DenomSkeleton : NewGreenFace :=
  MkNewGreenFace "sl4_d4_denom_skeleton.v" 197 3 20261114
  "D-SL4-4 reduction skeleton: the gcd upper-bound face the open accounts plug into" "L197:m6751c3".
Definition ng_Sl3D3GfCarrier : NewGreenFace :=
  MkNewGreenFace "sl3_d3_gf_carrier.v" 365 31 20261114
  "D-SL3-3 carrier: the nat->Z generating-function coefficient-table fold machinery" "L365:mc3a022".
Definition ng_Sl3D1SigmaLift : NewGreenFace :=
  MkNewGreenFace "sl3_d1_sigma_lift.v" 255 4 20261114
  "D-SL3-1: sigma lift bridge plus slot-face isomorphism in both dialects (up-band only)" "L255:m4db000".
Definition ng_Sl3D2Flag : NewGreenFace :=
  MkNewGreenFace "sl3_d2_flag.v" 392 21 20261114
  "D-SL3-2: Z-exact binary finite flag (s-parameterized) with the proven-spec weld" "L392:m7a8d6b".
Definition ng_Sl3D2FlagAnchors : NewGreenFace :=
  MkNewGreenFace "sl3_d2_flag_anchors.v" 63 2 20261114
  "D-SL3-2 head anchors n = 3..4 by vm_compute over the binary flag weld" "L64:m3c5e19".
Definition ng_Sl3D3GfAnchors : NewGreenFace :=
  MkNewGreenFace "sl3_d3_gf_anchors.v" 104 7 20261114
  "D-SL3-3 small-sample anchors: GF dominance face spot checks n = 1..3" "L104:mac8304".
Definition ng_Sl3D4Chain : NewGreenFace :=
  MkNewGreenFace "sl3_d4_chain.v" 237 9 20261114
  "D-SL3-4: the N2c chain assembly 37 -> 17 over the GF bound, b0 bridge and sharp face" "L237:md05b6a".
Definition ng_Sl3D5Param : NewGreenFace :=
  MkNewGreenFace "sl3_d5_param.v" 251 7 20261114
  "D-SL3-5: sigma-parameterized supply recast with the three-pin annotation face" "L251:m5baae8".
Definition ng_Sl4W2GrowthAnchor : NewGreenFace :=
  MkNewGreenFace "sl4_w2_growth_anchor.v" 191 7 20261117
  "D-SL4-3: growth window anchors n=13..18 six bites + bgrowth_table_18 with born face" "L191:mb286b5".
Definition ng_Sl4W2GrowthD4DenomAnchor : NewGreenFace :=
  MkNewGreenFace "sl4_w2_growth_d4_denom_anchor.v" 471 24 20261117
  "D-SL4-4: gcd upper band gcdub_5..18 fourteen pieces + overshoot twin anchors" "L471:m20a9dc".
Definition ng_Sl4W2SurveyPdivfix : NewGreenFace :=
  MkNewGreenFace "sl4_w2_survey_pdivfix.v" 214 18 20261117
  "D-SL4-8: pdivfix delivery with coqchk 224-module green closure" "L214:mba42b2".
Definition ng_Sl4W2Propweld : NewGreenFace :=
  MkNewGreenFace "sl4_w2_propweld.v" 356 0 20261117
  "D-SL4-5: proportional weld piece linking d5 to d4 denom anchors (PA 8 Closed, Defined transparent)" "L356:mb11aa7".
Definition ng_Sl3W2BodyPoleDom : NewGreenFace :=
  MkNewGreenFace "sl3_w2_body_pole_dom.v" 828 0 20261117
  "D-SL3-3: awZ weighted-assignment engine + universal absolute bound + conditional assembly (PA 25)" "L828:m6ad29f".
Definition ng_Sl3W2BodyIdentityAnchors : NewGreenFace :=
  MkNewGreenFace "sl3_w2_body_identity_anchors.v" 534 0 20261117
  "D-SL3-3: machine-evidence identity anchors n=3,4 full j and n=5 head, 28 anchors (PA 28)" "L534:m7f7c32".
Definition ng_Sl3W2BodyFlagTab : NewGreenFace :=
  MkNewGreenFace "sl3_w2_body_flag_tab.v" 120 1 20261117
  "D-SL3-3: table-back Pascal row carrier core + SCOPE REGISTER (pruned form, PA 3, zero admission)" "L120:m512e20".
Definition ng_Sl3W2BandBArm : NewGreenFace :=
  MkNewGreenFace "sl3_w2_band_b_arm.v" 283 0 20261117
  "D-SL3-3: band-face B arm 13 statements (band-up only, sigma-parameterized, two born contract faces honestly unproven)" "L283:mc19198".
Definition ng_Sl3W2BandMigration : NewGreenFace :=
  MkNewGreenFace "sl3_w2_band_migration.v" 217 0 20261117
  "D-SL3-7: dialect bridge ZleT <-> QleTp both ways + composed migration 7 statements (planb17 -> B@18 face complete)" "L217:mbb246e".
Definition ng_Sl1W2ExtendedAnchors : NewGreenFace :=
  MkNewGreenFace "sl1_w2_extended_anchors.v" 101 4 20261117
  "D-SL1-W2: extension anchors - table-domain direct + extended three-band + Set-carrier bounded + K=41/121 instances" "L101:mdf8e0e".
Definition ng_Sl2W2RintDecayChain : NewGreenFace :=
  MkNewGreenFace "sl2_w2_rint_decay_chain.v" 456 2 20261117
  "D-SL2-W2: rate-algebra engine + flagship assembly chain + kernel bricks + ratio anchors (PA 18, SL2-b retained)" "L456:mde6cde".
Definition ng_Planb4CalibChainGlueQred : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_glue_qred.v" 54 2 20261119
  "F3 glue: zzId bool-face to eq-face bridge (pb4cwin_zzId_eq), the rewrite material for the host anchors" "L54:m9df620".
Definition ng_Planb4CalibChainGlueLaur : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_glue_laur.v" 54 1 20261119
  "F1 glue: Laurent wrapper bridges for the chain states" "L54:mcfc497".
Definition ng_Planb4CalibChainGlueSumf : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_glue_sumf.v" 67 2 20261119
  "F2 glue: fold-window sumf bridges (Qeq fold windows, per-window Qred discharge)" "L67:m692845".
Definition ng_Planb4CalibChainStepN7 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n7.v" 94 0 20261119
  "F4..F15 chain step leaf at n=7: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L94:m8d20ac".
Definition ng_Planb4CalibChainStepN8 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n8.v" 118 0 20261119
  "F4..F15 chain step leaf at n=8: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L118:m024acc".
Definition ng_Planb4CalibChainStepN9 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n9.v" 118 0 20261119
  "F4..F15 chain step leaf at n=9: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L118:m0f1765".
Definition ng_Planb4CalibChainStepN10 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n10.v" 118 0 20261119
  "F4..F15 chain step leaf at n=10: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L118:m838383".
Definition ng_Planb4CalibChainStepN11 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n11.v" 142 0 20261119
  "F4..F15 chain step leaf at n=11: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L142:m7ed41e".
Definition ng_Planb4CalibChainStepN12 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n12.v" 142 0 20261119
  "F4..F15 chain step leaf at n=12: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L142:m1ff26d".
Definition ng_Planb4CalibChainStepN13 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n13.v" 142 0 20261119
  "F4..F15 chain step leaf at n=13: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L142:mf2862e".
Definition ng_Planb4CalibChainStepN14 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n14.v" 166 0 20261119
  "F4..F15 chain step leaf at n=14: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L166:m3333b0".
Definition ng_Planb4CalibChainStepN15 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n15.v" 166 0 20261119
  "F4..F15 chain step leaf at n=15: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L166:m97ffe7".
Definition ng_Planb4CalibChainStepN16 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n16.v" 190 0 20261119
  "F4..F15 chain step leaf at n=16: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L190:mf79b5d".
Definition ng_Planb4CalibChainStepN17 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n17.v" 190 0 20261119
  "F4..F15 chain step leaf at n=17: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L190:md52cc3".
Definition ng_Planb4CalibChainStepN18 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n18.v" 190 0 20261119
  "F4..F15 chain step leaf at n=18: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L190:ma613ef".
Definition ng_Planb4CalibChainBuildN7 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n7.v" 245 8 20261119
  "F16..F27 chain build at n=7: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L245:me6e1d4".
Definition ng_Planb4CalibChainBuildN8 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n8.v" 287 8 20261119
  "F16..F27 chain build at n=8: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L287:m62e538".
Definition ng_Planb4CalibChainBuildN9 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n9.v" 287 8 20261119
  "F16..F27 chain build at n=9: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L287:m2d397d".
Definition ng_Planb4CalibChainBuildN10 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n10.v" 287 8 20261119
  "F16..F27 chain build at n=10: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L287:m19ea2d".
Definition ng_Planb4CalibChainBuildN11 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n11.v" 339 8 20261119
  "F16..F27 chain build at n=11: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L339:madf681".
Definition ng_Planb4CalibChainBuildN12 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n12.v" 329 8 20261119
  "F16..F27 chain build at n=12: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L329:m89c5ab".
Definition ng_Planb4CalibChainBuildN13 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n13.v" 329 8 20261119
  "F16..F27 chain build at n=13: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L329:mb67fb6".
Definition ng_Planb4CalibChainBuildN14 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n14.v" 381 8 20261119
  "F16..F27 chain build at n=14: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L381:ma5a958".
Definition ng_Planb4CalibChainBuildN15 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n15.v" 381 8 20261119
  "F16..F27 chain build at n=15: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L381:mf65349".
Definition ng_Planb4CalibChainBuildN16 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n16.v" 423 8 20261119
  "F16..F27 chain build at n=16: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L423:m18ddb7".
Definition ng_Planb4CalibChainBuildN17 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n17.v" 423 8 20261119
  "F16..F27 chain build at n=17: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L423:m768689".
Definition ng_Planb4CalibChainBuildN18 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n18.v" 423 8 20261119
  "F16..F27 chain build at n=18: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L423:m98f02f".
Definition ng_Planb4CalibChainHostN7 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n7.v" 38 2 20261119
  "F28..F39 window anchor host at n=7: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:m50da97".
Definition ng_Planb4CalibChainHostN8 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n8.v" 38 2 20261119
  "F28..F39 window anchor host at n=8: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:mca36e5".
Definition ng_Planb4CalibChainHostN9 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n9.v" 38 2 20261119
  "F28..F39 window anchor host at n=9: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:m7caaf1".
Definition ng_Planb4CalibChainHostN10 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n10.v" 38 2 20261119
  "F28..F39 window anchor host at n=10: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:mddbb7f".
Definition ng_Planb4CalibChainHostN11 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n11.v" 38 2 20261119
  "F28..F39 window anchor host at n=11: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:m0f8a1c".
Definition ng_Planb4CalibChainHostN12 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n12.v" 38 2 20261119
  "F28..F39 window anchor host at n=12: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:mb1e9ad".
Definition ng_Planb4CalibChainHostN13 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n13.v" 38 2 20261119
  "F28..F39 window anchor host at n=13: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:m6f040e".
Definition ng_Planb4CalibChainHostN14 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n14.v" 38 2 20261119
  "F28..F39 window anchor host at n=14: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:m91c65a".
Definition ng_Planb4CalibChainHostN15 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n15.v" 38 2 20261119
  "F28..F39 window anchor host at n=15: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:ma59db1".
Definition ng_Planb4CalibChainHostN16 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n16.v" 38 2 20261119
  "F28..F39 window anchor host at n=16: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:mec42dc".
Definition ng_Planb4CalibChainHostN17 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n17.v" 38 2 20261119
  "F28..F39 window anchor host at n=17: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:m76aa39".
Definition ng_Planb4CalibChainHostN18 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n18.v" 38 2 20261119
  "F28..F39 window anchor host at n=18: byte-twin of the landed calibwin anchor, closed from the chain tail (rewrite + one small bite)" "L38:mcae27d".
Definition ng_Sl12W3Zz2020Transcript : NewGreenFace :=
  MkNewGreenFace "sl12_w3_zz2020_transcript.v" 328 3 20261118
  "SL2-b supply face: ZZ2020 v2 transcription, eq.(3) mirror identity green, Lemma 1/2/3 born, Phi divides lcm proved face, vm_compute sample anchors; forall-n analytic recast stays need-breakthrough (wave-3 T3)" "L328:ma8da7b".
Definition ng_Sl12W3Sl1Certs : NewGreenFace :=
  MkNewGreenFace "sl12_w3_sl1_certs.v" 225 9 20261118
  "SL1 two premise certificates at K=121 freeze plus forall-n reduction bodies (lcm split-body B=65 margin 7.58e-5; Phi window-form c=34/25 from N0=15); tail premises OPEN with named recheck conditions (wave-3 T3)" "L225:mb95298".
Definition ng_L6CarrierMigration : NewGreenFace :=
  MkNewGreenFace "l6_carrier_migration.v" 217 2 20261118
  "hexit route B-1 carrier migration: l6_env_L lower envelope, exit face at it, tail-bound premise slot, two PROVEN bridges (exit-from-tail-bound witness K=m0 uniform; l2dv twin orientation); route A-1 stays need-breakthrough (wave-3 T4)" "L217:mb8f5a1".
Definition ng_Planb4CalibChainStepN19 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n19.v" 214 0 20261121
  "chain step leaf at n=19: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L214:m2999fa".
Definition ng_Planb4CalibChainStepN20 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n20.v" 214 0 20261121
  "chain step leaf at n=20: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L214:m5bc169".
Definition ng_Planb4CalibChainStepN21 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n21.v" 214 0 20261121
  "chain step leaf at n=21: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L214:mdd54d0".
Definition ng_Planb4CalibChainStepN22 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n22.v" 238 0 20261121
  "chain step leaf at n=22: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L238:md5e071".
Definition ng_Planb4CalibChainStepN23 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n23.v" 238 0 20261121
  "chain step leaf at n=23: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L238:m8505fc".
Definition ng_Planb4CalibChainStepN24 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n24.v" 262 0 20261121
  "chain step leaf at n=24: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L262:m0e8e22".
Definition ng_Planb4CalibChainStepN25 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n25.v" 262 0 20261121
  "chain step leaf at n=25: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L262:m50b601".
Definition ng_Planb4CalibChainStepN26 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n26.v" 262 0 20261121
  "chain step leaf at n=26: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L262:md55f64".
Definition ng_Planb4CalibChainStepN27 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n27.v" 286 0 20261121
  "chain step leaf at n=27: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L286:m249dcc".
Definition ng_Planb4CalibChainStepN28 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n28.v" 286 0 20261121
  "chain step leaf at n=28: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L286:m2808c7".
Definition ng_Planb4CalibChainStepN29 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n29.v" 286 0 20261121
  "chain step leaf at n=29: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L286:m44b3cf".
Definition ng_Planb4CalibChainStepN30 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n30.v" 310 0 20261121
  "chain step leaf at n=30: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L310:mb955ec".
Definition ng_Planb4CalibChainStepN31 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n31.v" 310 0 20261121
  "chain step leaf at n=31: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L310:m17b0e6".
Definition ng_Planb4CalibChainStepN32 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n32.v" 334 0 20261121
  "chain step leaf at n=32: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L334:me9d87a".
Definition ng_Planb4CalibChainStepN33 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n33.v" 334 0 20261121
  "chain step leaf at n=33: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L334:m9a23b9".
Definition ng_Planb4CalibChainStepN34 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n34.v" 334 0 20261121
  "chain step leaf at n=34: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L334:m20623e".
Definition ng_Planb4CalibChainStepN35 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n35.v" 358 0 20261121
  "chain step leaf at n=35: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L358:m3e3985".
Definition ng_Planb4CalibChainStepN36 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n36.v" 358 0 20261121
  "chain step leaf at n=36: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L358:m6e1ccc".
Definition ng_Planb4CalibChainStepN37 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n37.v" 358 0 20261121
  "chain step leaf at n=37: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L358:mbfca92".
Definition ng_Planb4CalibChainStepN38 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n38.v" 382 0 20261121
  "chain step leaf at n=38: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L382:medc548".
Definition ng_Planb4CalibChainStepN39 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n39.v" 382 0 20261121
  "chain step leaf at n=39: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L382:ma17559".
Definition ng_Planb4CalibChainStepN40 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_step_n40.v" 406 0 20261121
  "chain step leaf at n=40: Laurent segment literals + fold-window anchors (w-step polynomial increment, one vm_compute cap per anchor)" "L406:mb79aa7".
Definition ng_Planb4CalibChainBuildN19 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n19.v" 475 8 20261121
  "chain build at n=19: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L475:m6fb2f0".
Definition ng_Planb4CalibChainBuildN20 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n20.v" 465 8 20261121
  "chain build at n=20: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L465:m97501e".
Definition ng_Planb4CalibChainBuildN21 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n21.v" 465 8 20261121
  "chain build at n=21: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L465:m14a630".
Definition ng_Planb4CalibChainBuildN22 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n22.v" 517 8 20261121
  "chain build at n=22: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L517:m4a6ee5".
Definition ng_Planb4CalibChainBuildN23 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n23.v" 517 8 20261121
  "chain build at n=23: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L517:mfa14f7".
Definition ng_Planb4CalibChainBuildN24 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n24.v" 559 8 20261121
  "chain build at n=24: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L559:me8cef9".
Definition ng_Planb4CalibChainBuildN25 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n25.v" 559 8 20261121
  "chain build at n=25: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L559:mbce02a".
Definition ng_Planb4CalibChainBuildN26 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n26.v" 559 8 20261121
  "chain build at n=26: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L559:m148e1f".
Definition ng_Planb4CalibChainBuildN27 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n27.v" 611 8 20261121
  "chain build at n=27: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L611:m2d54c5".
Definition ng_Planb4CalibChainBuildN28 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n28.v" 601 8 20261121
  "chain build at n=28: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L601:mf3eab8".
Definition ng_Planb4CalibChainBuildN29 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n29.v" 601 8 20261121
  "chain build at n=29: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L601:mdca450".
Definition ng_Planb4CalibChainBuildN30 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n30.v" 653 8 20261121
  "chain build at n=30: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L653:m872b82".
Definition ng_Planb4CalibChainBuildN31 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n31.v" 653 8 20261121
  "chain build at n=31: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L653:m6f3d34".
Definition ng_Planb4CalibChainBuildN32 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n32.v" 695 8 20261121
  "chain build at n=32: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L695:m46d7f3".
Definition ng_Planb4CalibChainBuildN33 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n33.v" 677 8 20261121
  "chain build at n=33: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L677:m5c9b09".
Definition ng_Planb4CalibChainBuildN34 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n34.v" 677 8 20261121
  "chain build at n=34: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L677:m7525be".
Definition ng_Planb4CalibChainBuildN35 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n35.v" 725 8 20261121
  "chain build at n=35: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L725:md50fb7".
Definition ng_Planb4CalibChainBuildN36 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n36.v" 719 8 20261121
  "chain build at n=36: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L719:m271b60".
Definition ng_Planb4CalibChainBuildN37 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n37.v" 719 8 20261121
  "chain build at n=37: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L719:m6ab414".
Definition ng_Planb4CalibChainBuildN38 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n38.v" 767 8 20261121
  "chain build at n=38: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L767:ma5ddd9".
Definition ng_Planb4CalibChainBuildN39 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n39.v" 767 8 20261121
  "chain build at n=39: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L767:m7297a4".
Definition ng_Planb4CalibChainBuildN40 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_build_n40.v" 809 8 20261121
  "chain build at n=40: poleA/poleB eq+bool tail certificates composed from the step leaves (substantive derivation chain, no full-chain vm_compute)" "L809:m349a3b".
Definition ng_Planb4CalibChainHostN19 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n19.v" 38 2 20261121
  "window anchor host at n=19: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m8d761e".
Definition ng_Planb4CalibChainHostN20 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n20.v" 38 2 20261121
  "window anchor host at n=20: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m9c9656".
Definition ng_Planb4CalibChainHostN21 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n21.v" 38 2 20261121
  "window anchor host at n=21: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m29e503".
Definition ng_Planb4CalibChainHostN22 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n22.v" 38 2 20261121
  "window anchor host at n=22: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m602e7e".
Definition ng_Planb4CalibChainHostN23 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n23.v" 38 2 20261121
  "window anchor host at n=23: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:mb76111".
Definition ng_Planb4CalibChainHostN24 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n24.v" 38 2 20261121
  "window anchor host at n=24: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:mc36b30".
Definition ng_Planb4CalibChainHostN25 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n25.v" 38 2 20261121
  "window anchor host at n=25: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m5383d5".
Definition ng_Planb4CalibChainHostN26 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n26.v" 38 2 20261121
  "window anchor host at n=26: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m833ecc".
Definition ng_Planb4CalibChainHostN27 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n27.v" 38 2 20261121
  "window anchor host at n=27: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:me9ffda".
Definition ng_Planb4CalibChainHostN28 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n28.v" 38 2 20261121
  "window anchor host at n=28: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:mbc05b7".
Definition ng_Planb4CalibChainHostN29 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n29.v" 38 2 20261121
  "window anchor host at n=29: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:mebd426".
Definition ng_Planb4CalibChainHostN30 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n30.v" 38 2 20261121
  "window anchor host at n=30: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m02668c".
Definition ng_Planb4CalibChainHostN31 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n31.v" 38 2 20261121
  "window anchor host at n=31: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:maa7ce2".
Definition ng_Planb4CalibChainHostN32 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n32.v" 38 2 20261121
  "window anchor host at n=32: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:me54b73".
Definition ng_Planb4CalibChainHostN33 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n33.v" 38 2 20261121
  "window anchor host at n=33: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m9c61cd".
Definition ng_Planb4CalibChainHostN34 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n34.v" 38 2 20261121
  "window anchor host at n=34: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m4f8f70".
Definition ng_Planb4CalibChainHostN35 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n35.v" 38 2 20261121
  "window anchor host at n=35: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m7133f8".
Definition ng_Planb4CalibChainHostN36 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n36.v" 38 2 20261121
  "window anchor host at n=36: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m8531b3".
Definition ng_Planb4CalibChainHostN37 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n37.v" 38 2 20261121
  "window anchor host at n=37: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:ma36ba0".
Definition ng_Planb4CalibChainHostN38 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n38.v" 38 2 20261121
  "window anchor host at n=38: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m6caa9a".
Definition ng_Planb4CalibChainHostN39 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n39.v" 38 2 20261121
  "window anchor host at n=39: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m693ee7".
Definition ng_Planb4CalibChainHostN40 : NewGreenFace :=
  MkNewGreenFace "planb4_calib_chain_host_n40.v" 38 2 20261121
  "window anchor host at n=40: statement twin of the calibwin group-(c) anchor face, closed from the chain tail (rewrite + one small bite)" "L38:m043ca0".
Definition ng_Planb4G1CalibwinB2 : NewGreenFace :=
  MkNewGreenFace "planb4_g1_calibwin_b2.v" 225 12 20261121
  "F106 calibwin segment-2 replant shim (n = 13..18): group-(b) int round-trip anchors re-closed from build eq-face certificates, group-(c) anchors aliased to the host byte-twin certificates" "L225:m22ed96".
Definition NewGreenListV47 : list NewGreenFace :=
 cons ng_PiuMuCriterion
 (cons ng_PiuZzConstants
 (cons ng_PiuZzGaussPair
 (cons ng_PiuZzPadicClearing
 (cons ng_PiuZzPoincareEngine
 (cons ng_PiuZzJuryCubic
 (cons ng_PiuZzPoincareL1
 (cons ng_PiuZzKernelSum
 (cons ng_PiuZzKernelFaceGd2p01
 (cons ng_PiuZzJuryL2aGd2q01
 (cons ng_PiuZzJuryL2a2Gd2q02
 (cons ng_PiuZzLnRateBound
 (cons ng_PiuZzBridgeReal
 (cons ng_PiuZzBridgeRateslot
 (cons ng_Piu1932UncondZz
 (cons ng_PiuZzTauEnclosureBase
 (cons ng_PiuZzTauEnclosureBank1
 (cons ng_PiuZzTauEnclosureBank2
 (cons ng_PiuZzTauEnclosureBank3
 (cons ng_PiuZzTauEnclosureBank4
 (cons ng_PiuZzTauEnclosureHead
 (cons ng_PiuZzTauHbWave1
 (cons ng_PiuZzTauHbWave2
 (cons ng_PiuZzTauHbWave3a
 (cons ng_PiuZzTauHbWave3b
 (cons ng_PiuZzTauHbWave3c
 (cons ng_PiuZzTauHbWave3d
 (cons ng_PiuZzTauHbWave4a
 (cons ng_PiuZzTauHbWave4b
 (cons ng_PiuZzTauHbWave4c
 (cons ng_PiuZzTauHbWave4d
 (cons ng_PiuZzTauHbWave5
 (cons ng_PiuZzTauHbWave6
 (cons ng_PiuZzTauHbWave7
 (cons ng_PiuZzTauHbWave8
 (cons ng_PiuZzTauEnclosurePhi1024Slim
 (cons ng_PiuZzTauEnclosureLiterals
 (cons ng_PiuZzTauEnclosure
 (cons ng_Piu1930DomfaceNegative
 (cons ng_PiuZzMuAssembly
 (cons ng_PiuZzECarrier
 (cons ng_NsepBudgetExhaustion
 (cons ng_NsepBudgetVerify
 (cons ng_U5cQuadUniformEscape
 (cons ng_U5cQuadDemoSqrt7
 (cons ng_PiuZzPntWindow
 (cons ng_PiuZzPntWinsum
 (cons ng_PiuZzPntQexp
 (cons ng_PiuZzPntLcmpow
 (cons ng_PiuZzPntPhi
 (cons ng_PiuZzPntIpow
 (cons ng_PiuZzPntPsi
 (cons ng_PiuZzPntRateup
 (cons ng_PiuZzPntAssembly
 (cons ng_PiuZzCageConstants
 (cons ng_PiuZzSigmaDecay
 (cons ng_PiuZzNailMu
 (cons ng_PiuZzN1Linform
 (cons ng_PiuZzS2Headledger
 (cons ng_PiuZzEcEscwinNescD
 (cons ng_PiuZzEcEscwinBracket
 (cons ng_PiuZzN2cSigmaAssembly
 (cons ng_Piu1932UncondZzReland
 (cons ng_Sl12Constants (cons ng_Sl1PhaseFaces (cons ng_Sl1PhiDividesL (cons ng_Sl1HeadAnchors (cons ng_Sl1LznAssembly (cons ng_Sl1Lzn48Chain (cons ng_Sl2AnchorCarrier (cons ng_Sl2RintRecast (cons ng_Planb4Sl4Skeleton (cons ng_Sl4D5Proportional (cons ng_Sl4D3GrowthAnchor (cons ng_Sl4D4DenomAnchors (cons ng_Sl4D4DenomSkeleton (cons ng_Sl3D3GfCarrier (cons ng_Sl3D1SigmaLift (cons ng_Sl3D2Flag (cons ng_Sl3D2FlagAnchors (cons ng_Sl3D3GfAnchors (cons ng_Sl3D4Chain (cons ng_Sl3D5Param (cons ng_Sl4W2GrowthAnchor (cons ng_Sl4W2GrowthD4DenomAnchor (cons ng_Sl4W2SurveyPdivfix (cons ng_Sl4W2Propweld (cons ng_Sl3W2BodyPoleDom (cons ng_Sl3W2BodyIdentityAnchors (cons ng_Sl3W2BodyFlagTab (cons ng_Sl3W2BandBArm (cons ng_Sl3W2BandMigration (cons ng_Sl1W2ExtendedAnchors (cons ng_Sl2W2RintDecayChain (cons ng_Sl12W3Zz2020Transcript (cons ng_Sl12W3Sl1Certs (cons ng_L6CarrierMigration (cons ng_Planb4CalibChainGlueQred (cons ng_Planb4CalibChainGlueLaur (cons ng_Planb4CalibChainGlueSumf (cons ng_Planb4CalibChainStepN7 (cons ng_Planb4CalibChainStepN8 (cons ng_Planb4CalibChainStepN9 (cons ng_Planb4CalibChainStepN10 (cons ng_Planb4CalibChainStepN11 (cons ng_Planb4CalibChainStepN12 (cons ng_Planb4CalibChainStepN13 (cons ng_Planb4CalibChainStepN14 (cons ng_Planb4CalibChainStepN15 (cons ng_Planb4CalibChainStepN16 (cons ng_Planb4CalibChainStepN17 (cons ng_Planb4CalibChainStepN18 (cons ng_Planb4CalibChainBuildN7 (cons ng_Planb4CalibChainBuildN8 (cons ng_Planb4CalibChainBuildN9 (cons ng_Planb4CalibChainBuildN10 (cons ng_Planb4CalibChainBuildN11 (cons ng_Planb4CalibChainBuildN12 (cons ng_Planb4CalibChainBuildN13 (cons ng_Planb4CalibChainBuildN14 (cons ng_Planb4CalibChainBuildN15 (cons ng_Planb4CalibChainBuildN16 (cons ng_Planb4CalibChainBuildN17 (cons ng_Planb4CalibChainBuildN18 (cons ng_Planb4CalibChainHostN7 (cons ng_Planb4CalibChainHostN8 (cons ng_Planb4CalibChainHostN9 (cons ng_Planb4CalibChainHostN10 (cons ng_Planb4CalibChainHostN11 (cons ng_Planb4CalibChainHostN12 (cons ng_Planb4CalibChainHostN13 (cons ng_Planb4CalibChainHostN14 (cons ng_Planb4CalibChainHostN15 (cons ng_Planb4CalibChainHostN16 (cons ng_Planb4CalibChainHostN17 (cons ng_Planb4CalibChainHostN18 (cons ng_Planb4CalibChainStepN19 (cons ng_Planb4CalibChainStepN20 (cons ng_Planb4CalibChainStepN21 (cons ng_Planb4CalibChainStepN22 (cons ng_Planb4CalibChainStepN23 (cons ng_Planb4CalibChainStepN24 (cons ng_Planb4CalibChainStepN25 (cons ng_Planb4CalibChainStepN26 (cons ng_Planb4CalibChainStepN27 (cons ng_Planb4CalibChainStepN28 (cons ng_Planb4CalibChainStepN29 (cons ng_Planb4CalibChainStepN30 (cons ng_Planb4CalibChainStepN31 (cons ng_Planb4CalibChainStepN32 (cons ng_Planb4CalibChainStepN33 (cons ng_Planb4CalibChainStepN34 (cons ng_Planb4CalibChainStepN35 (cons ng_Planb4CalibChainStepN36 (cons ng_Planb4CalibChainStepN37 (cons ng_Planb4CalibChainStepN38 (cons ng_Planb4CalibChainStepN39 (cons ng_Planb4CalibChainStepN40 (cons ng_Planb4CalibChainBuildN19 (cons ng_Planb4CalibChainBuildN20 (cons ng_Planb4CalibChainBuildN21 (cons ng_Planb4CalibChainBuildN22 (cons ng_Planb4CalibChainBuildN23 (cons ng_Planb4CalibChainBuildN24 (cons ng_Planb4CalibChainBuildN25 (cons ng_Planb4CalibChainBuildN26 (cons ng_Planb4CalibChainBuildN27 (cons ng_Planb4CalibChainBuildN28 (cons ng_Planb4CalibChainBuildN29 (cons ng_Planb4CalibChainBuildN30 (cons ng_Planb4CalibChainBuildN31 (cons ng_Planb4CalibChainBuildN32 (cons ng_Planb4CalibChainBuildN33 (cons ng_Planb4CalibChainBuildN34 (cons ng_Planb4CalibChainBuildN35 (cons ng_Planb4CalibChainBuildN36 (cons ng_Planb4CalibChainBuildN37 (cons ng_Planb4CalibChainBuildN38 (cons ng_Planb4CalibChainBuildN39 (cons ng_Planb4CalibChainBuildN40 (cons ng_Planb4CalibChainHostN19 (cons ng_Planb4CalibChainHostN20 (cons ng_Planb4CalibChainHostN21 (cons ng_Planb4CalibChainHostN22 (cons ng_Planb4CalibChainHostN23 (cons ng_Planb4CalibChainHostN24 (cons ng_Planb4CalibChainHostN25 (cons ng_Planb4CalibChainHostN26 (cons ng_Planb4CalibChainHostN27 (cons ng_Planb4CalibChainHostN28 (cons ng_Planb4CalibChainHostN29 (cons ng_Planb4CalibChainHostN30 (cons ng_Planb4CalibChainHostN31 (cons ng_Planb4CalibChainHostN32 (cons ng_Planb4CalibChainHostN33 (cons ng_Planb4CalibChainHostN34 (cons ng_Planb4CalibChainHostN35 (cons ng_Planb4CalibChainHostN36 (cons ng_Planb4CalibChainHostN37 (cons ng_Planb4CalibChainHostN38 (cons ng_Planb4CalibChainHostN39 (cons ng_Planb4CalibChainHostN40 (cons ng_Planb4G1CalibwinB2 nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Definition NewGreenV47Pieces : nat := 203.
Definition NewGreenV47LineSum : nat := 81483.
Definition NewGreenV47QedSum : nat := 4646.
Lemma NewGreenV47Pieces_matches : NewGreenV47Pieces = cnt_ng NewGreenListV47.
Proof. reflexivity. Qed.
Lemma NewGreenV47LineSum_matches : NewGreenV47LineSum = sum_ng_lines NewGreenListV47.
Proof. reflexivity. Qed.
Lemma NewGreenV47QedSum_matches : NewGreenV47QedSum = sum_ng_qed NewGreenListV47.
Proof. reflexivity. Qed.

(* ---- Section 5: assumption audit (one Print Assumptions per lemma) ---- *)

Print Assumptions cnt_mod_length.
Print Assumptions minus_absorb_r.
Print Assumptions TotalModules_matches.
Print Assumptions DeliveredItems_matches.
Print Assumptions DeliveredModules_matches.
Print Assumptions UniverseItems_matches.
Print Assumptions Universe_splits.
Print Assumptions AttnFaceModules_matches.
Print Assumptions AttnFaceItems_matches.
Print Assumptions SLiveGroups_matches.
Print Assumptions SFaceQed_matches.
Print Assumptions GMergeGroups_matches.
Print Assumptions GMergeMembers_matches.
Print Assumptions GMergeQed_matches.
Print Assumptions G01_merge_lossless.
Print Assumptions G02_merge_lossless.
Print Assumptions G04_merge_lossless.
Print Assumptions G05_merge_lossless.
Print Assumptions G06_merge_lossless.
Print Assumptions G07_merge_lossless.
Print Assumptions G08_merge_lossless.
Print Assumptions G09_merge_lossless.
Print Assumptions G10_merge_lossless.
Print Assumptions G11_merge_lossless.
Print Assumptions G12_merge_lossless.
Print Assumptions G13_merge_lossless.
Print Assumptions LiveXSplits.
Print Assumptions NewGreenPieces_matches.
Print Assumptions NewGreenLineSum_matches.
Print Assumptions NewGreenQedSum_matches.
Print Assumptions NewGreenV22Pieces_matches.
Print Assumptions NewGreenV22LineSum_matches.
Print Assumptions NewGreenV22QedSum_matches.
Print Assumptions NewGreenV23Pieces_matches.
Print Assumptions NewGreenV23LineSum_matches.
Print Assumptions NewGreenV23QedSum_matches.
Print Assumptions NewGreenV24Pieces_matches.
Print Assumptions NewGreenV24LineSum_matches.
Print Assumptions NewGreenV24QedSum_matches.
Print Assumptions Align4AmendLines.
Print Assumptions Align4AmendQed.
Print Assumptions Align4AmendLineSum.
Print Assumptions Align4AmendQedSum.
Print Assumptions NewGreenV25Pieces_matches.
Print Assumptions NewGreenV25LineSum_matches.
Print Assumptions NewGreenV25QedSum_matches.
Print Assumptions NewGreenV26Pieces_matches.
Print Assumptions NewGreenV26LineSum_matches.
Print Assumptions NewGreenV26QedSum_matches.
Print Assumptions NewGreenV27Pieces_matches.
Print Assumptions NewGreenV27LineSum_matches.
Print Assumptions NewGreenV27QedSum_matches.
Print Assumptions NewGreenV28Pieces_matches.
Print Assumptions NewGreenV28LineSum_matches.
Print Assumptions NewGreenV28QedSum_matches.
Print Assumptions NewGreenV29Pieces_matches.
Print Assumptions NewGreenV29LineSum_matches.
Print Assumptions NewGreenV29QedSum_matches.
Print Assumptions NewGreenV30Pieces_matches.
Print Assumptions NewGreenV30LineSum_matches.
Print Assumptions NewGreenV30QedSum_matches.
Print Assumptions NewGreenV32Pieces_matches.
Print Assumptions NewGreenV32LineSum_matches.
Print Assumptions NewGreenV32QedSum_matches.
Print Assumptions NewGreenV33Pieces_matches.
Print Assumptions NewGreenV33LineSum_matches.
Print Assumptions NewGreenV33QedSum_matches.
Print Assumptions NewGreenV34Pieces_matches.
Print Assumptions NewGreenV34LineSum_matches.
Print Assumptions NewGreenV34QedSum_matches.
Print Assumptions NewGreenV35Pieces_matches.
Print Assumptions NewGreenV35LineSum_matches.
Print Assumptions NewGreenV35QedSum_matches.
Print Assumptions NewGreenV36Pieces_matches.
Print Assumptions NewGreenV36LineSum_matches.
Print Assumptions NewGreenV36QedSum_matches.
Print Assumptions NewGreenV37Pieces_matches.
Print Assumptions NewGreenV37LineSum_matches.
Print Assumptions NewGreenV37QedSum_matches.
Print Assumptions NewGreenV38Pieces_matches.
Print Assumptions NewGreenV38LineSum_matches.
Print Assumptions NewGreenV38QedSum_matches.
Print Assumptions NewGreenV39Pieces_matches.
Print Assumptions NewGreenV39LineSum_matches.
Print Assumptions NewGreenV39QedSum_matches.
Print Assumptions NewGreenV40Pieces_matches.
Print Assumptions NewGreenV40LineSum_matches.
Print Assumptions NewGreenV40QedSum_matches.
Print Assumptions NewGreenV41Pieces_matches.
Print Assumptions NewGreenV41LineSum_matches.
Print Assumptions NewGreenV41QedSum_matches.
Print Assumptions NewGreenV42Pieces_matches.
Print Assumptions NewGreenV42LineSum_matches.
Print Assumptions NewGreenV42QedSum_matches.
Print Assumptions NewGreenV43Pieces_matches.
Print Assumptions NewGreenV43LineSum_matches.
Print Assumptions NewGreenV43QedSum_matches.
Print Assumptions NewGreenV44Pieces_matches.
Print Assumptions NewGreenV44LineSum_matches.
Print Assumptions NewGreenV44QedSum_matches.
Print Assumptions NewGreenV45Pieces_matches.
Print Assumptions NewGreenV45LineSum_matches.
Print Assumptions NewGreenV45QedSum_matches.
Print Assumptions NewGreenV46Pieces_matches.
Print Assumptions NewGreenV46LineSum_matches.
Print Assumptions NewGreenV46QedSum_matches.
Print Assumptions NewGreenV47Pieces_matches.
Print Assumptions NewGreenV47LineSum_matches.
Print Assumptions NewGreenV47QedSum_matches.
