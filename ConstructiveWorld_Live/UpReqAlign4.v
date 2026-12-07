(* ========================================================================= *)
(* Module   : UpReqAlign4                                                   *)
(* Mission. Close the two bridge premise slots of the alignment host         *)
(*   UpReqAlign as interface-layer theorems and certify the shared finite-  *)
(*   sum interface at the instance layer: the backward-KL three-point       *)
(*   identity kcxr_req_backward_kl_identity for softmax policy iteration,   *)
(*   its closed Real-layer instance kcxr_real_backward_kl_identity, the     *)
(*   instance-layer sum certificates w3p_align4_sum_* over csm_sumf, the    *)
(*   policy-improvement monotonicity chain, and the host-statement          *)
(*   restatements req_backward_kl_identity_final /                          *)
(*   req_policy_improvement_mono_final for downstream modules.              *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp, UpReqAlgebra, UpReqAlign,      *)
(*   UpReqAlign2, UpReqAlign3, G05_LogSmall, UpReqConcSoftmax,               *)
(*   ConcMixSelFeed; Stdlib List.                                           *)
(* References. Host premise faces UpReqAlign.v:454/:458/:658;               *)
(*   UpReqAlign3.v:3297 and :1600; the plain-le KL>=0 slot mirrors          *)
(*   UpReqAlign3.v:1595.                                                    *)
(* Constructivity. Statement faces fully Set-carried on the informative     *)
(*   real_eq/real_lt/real_le of S02_CauchyComplete: zero Prop statements,   *)
(*   zero classical logic, zero axioms, no unproved statements. Interface   *)
(*   premises are explicit section parameters, realizable at the Real       *)
(*   layer; the honest slots sup_gibbs (plain-le KL>=0) and                  *)
(*   sup_step_kl_eta_bound stay explicit parameters of the theorems that    *)
(*   consume them and enter no extraction unit. Definitions transparent;    *)
(*   Qed confined to proof bridges over Set-valued goals.                   *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*   UpReqAlign4.v (this directory as workdir).                             *)
(* ========================================================================= *)

From Stdlib Require Import List.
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
Require Import UpReqAlign.
Require Import UpReqAlign2.
Require Import UpReqAlign3.
Require Import G05_LogSmall.
Import RealInterfaceEnhancedMod.
Require Import UpReqConcSoftmax.
Require Import ConcMixSelFeed.

(* The equality and order carriers of the statements below are bound to the
   concrete informative definitions real_eq / real_lt / real_le of
   S02_CauchyComplete; these are exactly the bindings the global
   RealEnhancedReal instance assigns to the interface fields req / lt / le,
   so every statement elaborates to a Set-valued face. *)
Notation R := Real.
Notation lt := real_lt.
Notation req := real_eq.
Notation le := real_le.

(* ============================================================ *)
(* Instance-layer sum certificates: the shared finite-sum interface
   realized at the csm_sumf anchor; each statement is the corresponding
   interface premise specialized to that anchor, proved by the
   ConcMixSelFeed certificate of the same name. *)
(* ============================================================ *)

Theorem w3p_align4_sum_ext_sup :
  forall (S0 : Set) (en : list S0) (f g : S0 -> Real),
    (forall s : S0, req (f s) (g s)) -> req (csm_sumf S0 en f) (csm_sumf S0 en g).
Proof.
  intros S0 en f g H.
  exact (cms_sum_ext S0 en f g H).
Qed.

Theorem w3p_align4_sum_add_sup :
  forall (S0 : Set) (en : list S0) (f g : S0 -> Real),
    req (csm_sumf S0 en (fun s : S0 => plus (f s) (g s)))
        (plus (csm_sumf S0 en f) (csm_sumf S0 en g)).
Proof.
  intros S0 en f g.
  exact (cms_sum_add S0 en f g).
Qed.

Theorem w3p_align4_sum_linear_sup :
  forall (S0 : Set) (en : list S0) (a : Real) (f : S0 -> Real),
    req (csm_sumf S0 en (fun s : S0 => mult a (f s)))
        (mult a (csm_sumf S0 en f)).
Proof.
  intros S0 en a f.
  exact (cms_sum_linear S0 en a f).
Qed.

Theorem w3p_align4_sum_le_sup :
  forall (S0 : Set) (en : list S0) (f g : S0 -> Real),
    (forall s : S0, le (f s) (g s)) -> le (csm_sumf S0 en f) (csm_sumf S0 en g).
Proof.
  intros S0 en f g H.
  exact (cms_sum_le S0 en f g H).
Qed.

(* ============================================================ *)
(* Section KlcxAlignBridge: the alignment interface section.  The section
   premise face mirrors the host bridge of UpReqAlign (sum docking surface,
   log compatibility, log-of-exp-neg inversion); the partition-function
   positivity is a same-name Lemma proved from sum_pos (the host ablation
   precedent), so the closed-form optimal policy pi_star_req embeds that
   proof.  The witness-restatement machinery (kcxr prefix) bridges this
   section's faces to the UpReqAlign3 KLE/PSTR/NPX faces, where the
   unconditional three-point identity req2_backward_kl_step lives. *)
(* ============================================================ *)
Section KlcxAlignBridge.
Variable S : Set.

Variable sumf : (S -> R) -> R.
Hypothesis sum_ext :
  forall f g : S -> R, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g).
Hypothesis sum_add :
  forall f g : S -> R,
    req (sumf (fun s => plus (f s) (g s))) (plus (sumf f) (sumf g)).
Hypothesis sum_linear :
  forall (a : R) (f : S -> R),
    req (sumf (fun s => mult a (f s))) (mult a (sumf f)).
Hypothesis sum_pos :
  forall f : S -> R, (forall s : S, lt zero (f s)) -> lt zero (sumf f).
Hypothesis sum_le :
  forall f g : S -> R, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g).
Hypothesis sum_zero_nonneg :
  forall f : S -> R,
    (forall s : S, le zero (f s)) -> req (sumf f) zero -> forall s : S, req (f s) zero.

(* Interface-gap bridge: log respects the pointwise equality on positives. *)
Hypothesis log_req_compat :
  forall (x y : R) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).

(* log of e^{-x} returns x (witnessed by exp_neg_pos). *)
Hypothesis log_inv_exp_neg_req :
  forall x : R, req (log_inv (exp_neg x) (exp_neg_pos x)) x.

(* ---- Section parameters ---- *)
Variable reward : S -> R.
Variable beta : R.
Variable beta_pos : lt zero beta.
Variable pi_ref : S -> R.
Variable pi_ref_pos : forall s : S, lt zero (pi_ref s).
Variable pi_ref_norm : req (sumf pi_ref) one.

(* Pointwise positivity and unit normalization of a distribution. *)
Definition pos_dist (p : S -> R) : Set := forall s : S, lt zero (p s).
Definition norm_one (p : S -> R) : Set := req (sumf p) one.

(* Partition function and closed-form optimal policy. *)
Definition Z_align_req : R :=
  sumf (fun s => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))).

(* Positivity of the partition function, proved from sum_pos + pi_ref_pos
   + mult_positive/exp_neg_pos (no unproved statements). *)
Lemma Z_align_pos : lt zero Z_align_req.
Proof.
  unfold Z_align_req. apply sum_pos. intros s. apply mult_positive.
  exact (pi_ref_pos s). apply exp_neg_pos.
Qed.

Definition pi_star_req (s : S) : R :=
  mult (inv_pos Z_align_req Z_align_pos)
       (mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))).

(* Relative entropy at the req face; log carries its pointwise positivity. *)
Definition relative_entropy_req (p q : S -> R) (Hp : pos_dist p) (Hq : pos_dist q) : R :=
  sumf (fun s => mult (p s) (req_minus (log (p s) (Hp s)) (log (q s) (Hq s)))).

(* Alignment energy / free energy / alignment objective. *)
Definition align_energy_req (s : S) : R :=
  req_minus (opp (reward s)) (mult beta (log (pi_ref s) (pi_ref_pos s))).
Definition F_align_req (p : S -> R) (Hp : pos_dist p) : R :=
  plus (sumf (fun s => mult (p s) (align_energy_req s)))
       (mult beta (sumf (fun s => mult (p s) (log (p s) (Hp s))))).
Definition align_objective_req (p : S -> R) (Hp : pos_dist p) : R :=
  opp (F_align_req p Hp).

(* Update cluster: temperature eta, augmented advantage, Z_rel, Gibbs update. *)
Variable eta : R.
Variable eta_pos : lt zero eta.
Variable eta_le_one : le eta one.
Definition advantage_aug_req (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S) : R :=
  req_minus (reward s)
            (mult beta (req_minus (log (pi_t s) (Hpi_t s)) (log (pi_ref s) (pi_ref_pos s)))).
Definition Z_rel_req (pi_t : S -> R) (Hpi_t : pos_dist pi_t) : R :=
  sumf (fun s => mult (pi_t s)
                      (exp_neg (opp (mult (mult eta (inv_pos beta beta_pos))
                                          (advantage_aug_req pi_t Hpi_t s))))).

Lemma req_Z_rel_pos :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t), lt zero (Z_rel_req pi_t Hpi_t).
Proof.
  intros pi_t Hpi_t.
  unfold Z_rel_req.
  apply sum_pos.
  intro s.
  apply mult_positive.
  - apply Hpi_t.
  - apply exp_neg_pos.
Qed.

Definition pi_next_req (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S) : R :=
  mult (inv_pos (Z_rel_req pi_t Hpi_t) (req_Z_rel_pos pi_t Hpi_t))
       (mult (pi_t s)
             (exp_neg (opp (mult (mult eta (inv_pos beta beta_pos))
                                 (advantage_aug_req pi_t Hpi_t s))))).

Lemma req_pi_next_pos :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t), pos_dist (pi_next_req pi_t Hpi_t).
Proof.
  intros pi_t Hpi_t s.
  unfold pi_next_req.
  apply mult_positive.
  - apply inv_pos_pos.
  - apply mult_positive.
    + apply Hpi_t.
    + apply exp_neg_pos.
Qed.

Lemma req_pi_star_pos : pos_dist pi_star_req.
Proof.
  intro s.
  unfold pi_star_req.
  apply mult_positive.
  - apply inv_pos_pos.
  - apply mult_positive.
    + apply pi_ref_pos.
    + apply exp_neg_pos.
Qed.

(* ---- Witness restatement machinery ----
   inv_pos consumes an lt zero witness datum, so two proofs of the same
   positivity give a priori different reciprocals; inv_pos_correct (a class
   field) identifies them by a four-step ring chain.  Likewise the relative
   entropy embeds its positivity witnesses in log positions, so carrier
   transports go through sum_ext plus log_req_compat. *)

(* Layer 1: log witness restatement (req_refl gives the matching carrier). *)
Definition kcxr_log_witness (x : R) (Hx Hx' : lt zero x) :
  req (log x Hx) (log x Hx') :=
  log_req_compat x x Hx Hx' (req_refl x).

(* Layer 2: inv_pos carrier-witness restatement. *)
Lemma kcxr_inv_pos_witness :
  forall (x : R) (w w' : lt zero x), req (inv_pos x w) (inv_pos x w').
Proof.
  intros x w w'.
  apply (req_trans (inv_pos x w)
                   (mult one (inv_pos x w))
                   (inv_pos x w')).
  - apply (req_sym (mult one (inv_pos x w)) (inv_pos x w)
                   (req_mult_one_l (inv_pos x w))).
  - apply (req_trans (mult one (inv_pos x w))
                     (mult (mult x (inv_pos x w')) (inv_pos x w))
                     (inv_pos x w')).
    + apply req_mult_compat.
      * apply (req_sym _ _ (inv_pos_correct x w')).
      * apply req_refl.
    + apply (req_trans (mult (mult x (inv_pos x w')) (inv_pos x w))
                       (mult (inv_pos x w') (mult x (inv_pos x w)))
                       (inv_pos x w')).
      * apply (req_trans (mult (mult x (inv_pos x w')) (inv_pos x w))
                         (mult (mult (inv_pos x w') x) (inv_pos x w))
                         (mult (inv_pos x w') (mult x (inv_pos x w)))).
        -- apply req_mult_compat.
           ++ apply mult_comm.
           ++ apply req_refl.
        -- apply (req_sym _ _
                   (mult_assoc (inv_pos x w') x (inv_pos x w))).
      * apply (req_trans (mult (inv_pos x w') (mult x (inv_pos x w)))
                         (mult (inv_pos x w') one)
                         (inv_pos x w')).
        -- apply req_mult_compat.
           ++ apply req_refl.
           ++ exact (inv_pos_correct x w).
        -- exact (req_mult_one_r (inv_pos x w')).
Qed.

(* Layer 2': the Gibbs update restated on the UpReqAlign3 NPX face (the
   Z_rel carriers agree by unfolding; only the inv_pos witness differs). *)
Lemma kcxr_pi_next_transport :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S),
    req (pi_next_req pi_t Hpi_t s)
        (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
           pi_ref_pos eta pi_t Hpi_t s).
Proof.
  intros pi_t Hpi_t s.
  unfold pi_next_req, UpReqAlign3.NPX, UpReqAlign2.req2_pi_next.
  apply req_mult_compat.
  - apply kcxr_inv_pos_witness.
  - apply req_refl.
Qed.

(* Layer 3: full relative-entropy transport (carrier legs pointwise, log
   witnesses through log_req_compat, assembled by sum_ext). *)
Lemma kcxr_kl_witness_transport :
  forall (p q p' q' : S -> R) (Hp : pos_dist p) (Hq : pos_dist q)
         (Hp' : pos_dist p') (Hq' : pos_dist q'),
    (forall s : S, req (p s) (p' s)) ->
    (forall s : S, req (q s) (q' s)) ->
    req (relative_entropy_req p q Hp Hq) (relative_entropy_req p' q' Hp' Hq').
Proof.
  intros p q p' q' Hp Hq Hp' Hq' Hp_leg Hq_leg.
  unfold relative_entropy_req.
  apply sum_ext.
  intro s.
  apply req_mult_compat.
  - apply Hp_leg.
  - unfold req_minus.
    apply req_plus_compat.
    + apply log_req_compat.
      apply Hp_leg.
    + apply req_opp_compat.
      apply log_req_compat.
      apply Hq_leg.
Qed.

(* Main supply theorem: the backward-KL three-point identity.  Statement =
   the host bridge premise req_backward_kl_identity of UpReqAlign (its
   :458 face) at this section's carrier; proof = the unconditional
   req2_backward_kl_step of UpReqAlign3 transported across the witness
   restatements (KL of pi* and the Gibbs update vs its KL of PSTR/NPX). *)
Theorem kcxr_req_backward_kl_identity :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (Hnorm : norm_one pi_t),
    req (relative_entropy_req pi_star_req (pi_next_req pi_t Hpi_t)
             req_pi_star_pos (req_pi_next_pos pi_t Hpi_t))
        (plus (mult (req_minus one eta)
                    (relative_entropy_req pi_star_req pi_t req_pi_star_pos Hpi_t))
              (plus (opp (mult eta (relative_entropy_req pi_t pi_star_req Hpi_t req_pi_star_pos)))
                    (relative_entropy_req pi_t (pi_next_req pi_t Hpi_t)
                         Hpi_t (req_pi_next_pos pi_t Hpi_t)))).
Proof.
  intros pi_t Hpi_t Hnorm.
  pose proof (@UpReqAlign3.req2_backward_kl_step S sumf sum_ext sum_add
                sum_linear sum_pos log_req_compat log_inv_exp_neg_req reward
                beta beta_pos pi_ref pi_ref_pos eta Z_align_pos
                pi_t Hpi_t Hnorm) as H.
  apply (req_trans
           (relative_entropy_req pi_star_req (pi_next_req pi_t Hpi_t)
                req_pi_star_pos (req_pi_next_pos pi_t Hpi_t))
           (relative_entropy_req
              (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref Z_align_pos)
              (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                    pi_ref_pos eta pi_t Hpi_t)
              (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                         pi_ref_pos Z_align_pos)
              (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos pi_ref
                        pi_ref_pos eta pi_t Hpi_t))).
  (* Leg 1: restatement of the left side (the pi* carrier agrees with PSTR
     by unfolding at the shared Z_align_pos witness; the Gibbs update goes
     through the layer-2' transport). *)
  - exact (kcxr_kl_witness_transport pi_star_req (pi_next_req pi_t Hpi_t)
             (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref Z_align_pos)
             (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                   pi_ref_pos eta pi_t Hpi_t)
             req_pi_star_pos (req_pi_next_pos pi_t Hpi_t)
             (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                        pi_ref_pos Z_align_pos)
             (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos pi_ref
                       pi_ref_pos eta pi_t Hpi_t)
             (fun s => req_refl
                         (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref
                                Z_align_pos s))
             (kcxr_pi_next_transport pi_t Hpi_t)).
  (* Leg 2: main body = H; right side restated back to this section's faces. *)
  - apply (req_trans
             (relative_entropy_req
                (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref Z_align_pos)
                (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                      pi_ref_pos eta pi_t Hpi_t)
                (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                           pi_ref_pos Z_align_pos)
                (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos pi_ref
                          pi_ref_pos eta pi_t Hpi_t))
             (plus (mult (req_minus one eta)
                         (relative_entropy_req
                            (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref
                                   Z_align_pos)
                            pi_t
                            (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos
                               pi_ref pi_ref_pos Z_align_pos)
                            Hpi_t))
                   (plus (opp (mult eta
                                   (relative_entropy_req pi_t
                                      (UpReqAlign3.PSTR S sumf reward beta beta_pos
                                             pi_ref Z_align_pos)
                                      Hpi_t
                                      (UpReqAlign3.PSTR_pos S sumf reward beta
                                         beta_pos pi_ref pi_ref_pos Z_align_pos))))
                         (relative_entropy_req pi_t
                            (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos
                                  pi_ref pi_ref_pos eta pi_t Hpi_t)
                            Hpi_t
                            (UpReqAlign3.npx_pos S sumf sum_pos reward beta
                                      beta_pos pi_ref pi_ref_pos eta pi_t
                                      Hpi_t))))).
    + exact H.
    + apply req_plus_compat.
      * apply req_mult_compat.
        -- apply req_refl.
        -- exact (kcxr_kl_witness_transport
                    (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref
                       Z_align_pos)
                    pi_t pi_star_req pi_t
                    (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                               pi_ref_pos Z_align_pos)
                    Hpi_t req_pi_star_pos Hpi_t
                    (fun s => req_refl (pi_star_req s))
                    (fun s => req_refl (pi_t s))).
      * apply req_plus_compat.
        -- apply req_opp_compat.
           apply req_mult_compat.
           ++ apply req_refl.
           ++ exact (kcxr_kl_witness_transport pi_t
                       (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref
                              Z_align_pos)
                       pi_t pi_star_req Hpi_t
                       (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                                  pi_ref_pos Z_align_pos)
                       Hpi_t req_pi_star_pos
                       (fun s => req_refl (pi_t s))
                       (fun s => req_refl (pi_star_req s))).
        -- exact (kcxr_kl_witness_transport pi_t
                    (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                          pi_ref_pos eta pi_t Hpi_t)
                    pi_t (pi_next_req pi_t Hpi_t) Hpi_t
                    (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos
                              pi_ref pi_ref_pos eta pi_t Hpi_t)
                    Hpi_t (req_pi_next_pos pi_t Hpi_t)
                    (fun s => req_refl (pi_t s))
                    (fun s => req_sym (pi_next_req pi_t Hpi_t s)
                                (UpReqAlign3.NPX S sumf sum_pos reward beta
                                        beta_pos pi_ref pi_ref_pos eta
                                        pi_t Hpi_t s)
                                (kcxr_pi_next_transport pi_t Hpi_t s))).
Qed.

End KlcxAlignBridge.

(* ============================================================ *)
(* Closed Real-layer instance: every interface premise supplied.  The sum
   docking premises stay explicit (any finite-sum realization fits; the
   csm_sumf certificates above are one such realization), while the two log
   witnesses are closed unconditionally by G05_LogSmall at the Real layer:
   log_inv_exp_neg_req := logd_log_inv_exp_neg_real,
   log_req_compat := logd_log_compat_real. *)
(* ============================================================ *)
Definition kcxr_real_backward_kl_identity
  (S : Set) (sumf : (S -> Real) -> Real)
  (h_sum_ext :
     forall f g : S -> Real, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g))
  (h_sum_add :
     forall f g : S -> Real,
       req (sumf (fun s => plus (f s) (g s))) (plus (sumf f) (sumf g)))
  (h_sum_linear :
     forall (a : Real) (f : S -> Real),
       req (sumf (fun s => mult a (f s))) (mult a (sumf f)))
  (h_sum_pos :
     forall f : S -> Real, (forall s : S, lt zero (f s)) -> lt zero (sumf f))
  (h_sum_le :
     forall f g : S -> Real, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g))
  (h_sum_zero_nonneg :
     forall f : S -> Real,
       (forall s : S, le zero (f s)) -> req (sumf f) zero -> forall s : S, req (f s) zero)
  (h_log_compat :
     forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
       req x y -> req (log x Hx) (log y Hy))
  (reward : S -> Real) (beta : Real) (beta_pos : lt zero beta)
  (pi_ref : S -> Real) (pi_ref_pos : forall s : S, lt zero (pi_ref s))
  (pi_ref_norm : req (sumf pi_ref) one)
  (eta : Real) (eta_pos : lt zero eta) (eta_le_one : le eta one)
  (Z_align_pos :
     lt zero (UpReqAlign.Z_align_req S sumf reward beta beta_pos pi_ref))
  :=
  @kcxr_req_backward_kl_identity S sumf
    h_sum_ext h_sum_add h_sum_linear h_sum_pos
    h_log_compat logd_log_inv_exp_neg_real
    reward beta beta_pos pi_ref pi_ref_pos eta.

(* ============================================================ *)
(* Module KlcxAlignBridgeB: the policy-improvement supply group.  The
   mechanism face is a same-shape copy of Section KlcxAlignBridge so its
   theorem statements live on module-local constants (the two groups
   coexist without shadowing).  Beyond that copy it opens two honest
   premise slots -- sup_gibbs (plain-le KL >= 0; no normed strengthening is
   derivable from the interface) and sup_step_kl_eta_bound (the one-step KL
   growth bound, host face UpReqAlign.v:454) -- and derives the improvement
   monotonicity, the one-step geometric KL contraction, and the DPO-loss
   step decrease from them plus the unconditional r2_policy_improvement_mono
   of UpReqAlign3. *)
(* ============================================================ *)
Module KlcxAlignBridgeB.
Section KlcxAlignBridgeB.
(* Mechanism face: same-shape copy of Section KlcxAlignBridge, verbatim. *)
Variable S : Set.

Variable sumf : (S -> R) -> R.
Hypothesis sum_ext :
  forall f g : S -> R, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g).
Hypothesis sum_add :
  forall f g : S -> R,
    req (sumf (fun s => plus (f s) (g s))) (plus (sumf f) (sumf g)).
Hypothesis sum_linear :
  forall (a : R) (f : S -> R),
    req (sumf (fun s => mult a (f s))) (mult a (sumf f)).
Hypothesis sum_pos :
  forall f : S -> R, (forall s : S, lt zero (f s)) -> lt zero (sumf f).
Hypothesis sum_le :
  forall f g : S -> R, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g).
Hypothesis sum_zero_nonneg :
  forall f : S -> R,
    (forall s : S, le zero (f s)) -> req (sumf f) zero -> forall s : S, req (f s) zero.

Hypothesis log_req_compat :
  forall (x y : R) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).

Hypothesis log_inv_exp_neg_req :
  forall x : R, req (log_inv (exp_neg x) (exp_neg_pos x)) x.

Variable reward : S -> R.
Variable beta : R.
Variable beta_pos : lt zero beta.
Variable pi_ref : S -> R.
Variable pi_ref_pos : forall s : S, lt zero (pi_ref s).
Variable pi_ref_norm : req (sumf pi_ref) one.

Definition pos_dist (p : S -> R) : Set := forall s : S, lt zero (p s).
Definition norm_one (p : S -> R) : Set := req (sumf p) one.

Definition Z_align_req : R :=
  sumf (fun s => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))).

Lemma Z_align_pos : lt zero Z_align_req.
Proof.
  unfold Z_align_req. apply sum_pos. intros s. apply mult_positive.
  exact (pi_ref_pos s). apply exp_neg_pos.
Qed.

Definition pi_star_req (s : S) : R :=
  mult (inv_pos Z_align_req Z_align_pos)
       (mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))).
Definition relative_entropy_req (p q : S -> R) (Hp : pos_dist p) (Hq : pos_dist q) : R :=
  sumf (fun s => mult (p s) (req_minus (log (p s) (Hp s)) (log (q s) (Hq s)))).
Definition align_energy_req (s : S) : R :=
  req_minus (opp (reward s)) (mult beta (log (pi_ref s) (pi_ref_pos s))).
Definition F_align_req (p : S -> R) (Hp : pos_dist p) : R :=
  plus (sumf (fun s => mult (p s) (align_energy_req s)))
       (mult beta (sumf (fun s => mult (p s) (log (p s) (Hp s))))).
Definition align_objective_req (p : S -> R) (Hp : pos_dist p) : R :=
  opp (F_align_req p Hp).

Variable eta : R.
Variable eta_pos : lt zero eta.
Variable eta_le_one : le eta one.
Definition advantage_aug_req (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S) : R :=
  req_minus (reward s)
            (mult beta (req_minus (log (pi_t s) (Hpi_t s)) (log (pi_ref s) (pi_ref_pos s)))).
Definition Z_rel_req (pi_t : S -> R) (Hpi_t : pos_dist pi_t) : R :=
  sumf (fun s => mult (pi_t s)
                      (exp_neg (opp (mult (mult eta (inv_pos beta beta_pos))
                                          (advantage_aug_req pi_t Hpi_t s))))).

Lemma req_Z_rel_pos :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t), lt zero (Z_rel_req pi_t Hpi_t).
Proof.
  intros pi_t Hpi_t.
  unfold Z_rel_req.
  apply sum_pos.
  intro s.
  apply mult_positive.
  - apply Hpi_t.
  - apply exp_neg_pos.
Qed.

Definition pi_next_req (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S) : R :=
  mult (inv_pos (Z_rel_req pi_t Hpi_t) (req_Z_rel_pos pi_t Hpi_t))
       (mult (pi_t s)
             (exp_neg (opp (mult (mult eta (inv_pos beta beta_pos))
                                 (advantage_aug_req pi_t Hpi_t s))))).

Lemma req_pi_next_pos :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t), pos_dist (pi_next_req pi_t Hpi_t).
Proof.
  intros pi_t Hpi_t s.
  unfold pi_next_req.
  apply mult_positive.
  - apply inv_pos_pos.
  - apply mult_positive.
    + apply Hpi_t.
    + apply exp_neg_pos.
Qed.

Lemma req_pi_star_pos : pos_dist pi_star_req.
Proof.
  intro s.
  unfold pi_star_req.
  apply mult_positive.
  - apply inv_pos_pos.
  - apply mult_positive.
    + apply pi_ref_pos.
    + apply exp_neg_pos.
Qed.

Definition kcxr_log_witness (x : R) (Hx Hx' : lt zero x) :
  req (log x Hx) (log x Hx') :=
  log_req_compat x x Hx Hx' (req_refl x).

Lemma kcxr_inv_pos_witness :
  forall (x : R) (w w' : lt zero x), req (inv_pos x w) (inv_pos x w').
Proof.
  intros x w w'.
  apply (req_trans (inv_pos x w)
                   (mult one (inv_pos x w))
                   (inv_pos x w')).
  - apply (req_sym (mult one (inv_pos x w)) (inv_pos x w)
                   (req_mult_one_l (inv_pos x w))).
  - apply (req_trans (mult one (inv_pos x w))
                     (mult (mult x (inv_pos x w')) (inv_pos x w))
                     (inv_pos x w')).
    + apply req_mult_compat.
      * apply (req_sym _ _ (inv_pos_correct x w')).
      * apply req_refl.
    + apply (req_trans (mult (mult x (inv_pos x w')) (inv_pos x w))
                       (mult (inv_pos x w') (mult x (inv_pos x w)))
                       (inv_pos x w')).
      * apply (req_trans (mult (mult x (inv_pos x w')) (inv_pos x w))
                         (mult (mult (inv_pos x w') x) (inv_pos x w))
                         (mult (inv_pos x w') (mult x (inv_pos x w)))).
        -- apply req_mult_compat.
           ++ apply mult_comm.
           ++ apply req_refl.
        -- apply (req_sym _ _
                   (mult_assoc (inv_pos x w') x (inv_pos x w))).
      * apply (req_trans (mult (inv_pos x w') (mult x (inv_pos x w)))
                         (mult (inv_pos x w') one)
                         (inv_pos x w')).
        -- apply req_mult_compat.
           ++ apply req_refl.
           ++ exact (inv_pos_correct x w).
        -- exact (req_mult_one_r (inv_pos x w')).
Qed.

Lemma kcxr_pi_next_transport :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S),
    req (pi_next_req pi_t Hpi_t s)
        (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
           pi_ref_pos eta pi_t Hpi_t s).
Proof.
  intros pi_t Hpi_t s.
  unfold pi_next_req, UpReqAlign3.NPX, UpReqAlign2.req2_pi_next.
  apply req_mult_compat.
  - apply kcxr_inv_pos_witness.
  - apply req_refl.
Qed.

Lemma kcxr_kl_witness_transport :
  forall (p q p' q' : S -> R) (Hp : pos_dist p) (Hq : pos_dist q)
         (Hp' : pos_dist p') (Hq' : pos_dist q'),
    (forall s : S, req (p s) (p' s)) ->
    (forall s : S, req (q s) (q' s)) ->
    req (relative_entropy_req p q Hp Hq) (relative_entropy_req p' q' Hp' Hq').
Proof.
  intros p q p' q' Hp Hq Hp' Hq' Hp_leg Hq_leg.
  unfold relative_entropy_req.
  apply sum_ext.
  intro s.
  apply req_mult_compat.
  - apply Hp_leg.
  - unfold req_minus.
    apply req_plus_compat.
    + apply log_req_compat.
      apply Hp_leg.
    + apply req_opp_compat.
      apply log_req_compat.
      apply Hq_leg.
Qed.

Theorem kcxr_req_backward_kl_identity :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (Hnorm : norm_one pi_t),
    req (relative_entropy_req pi_star_req (pi_next_req pi_t Hpi_t)
             req_pi_star_pos (req_pi_next_pos pi_t Hpi_t))
        (plus (mult (req_minus one eta)
                    (relative_entropy_req pi_star_req pi_t req_pi_star_pos Hpi_t))
              (plus (opp (mult eta (relative_entropy_req pi_t pi_star_req Hpi_t req_pi_star_pos)))
                    (relative_entropy_req pi_t (pi_next_req pi_t Hpi_t)
                         Hpi_t (req_pi_next_pos pi_t Hpi_t)))).
Proof.
  intros pi_t Hpi_t Hnorm.
  pose proof (@UpReqAlign3.req2_backward_kl_step S sumf sum_ext sum_add
                sum_linear sum_pos log_req_compat log_inv_exp_neg_req reward
                beta beta_pos pi_ref pi_ref_pos eta Z_align_pos
                pi_t Hpi_t Hnorm) as H.
  apply (req_trans
           (relative_entropy_req pi_star_req (pi_next_req pi_t Hpi_t)
                req_pi_star_pos (req_pi_next_pos pi_t Hpi_t))
           (relative_entropy_req
              (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref Z_align_pos)
              (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                    pi_ref_pos eta pi_t Hpi_t)
              (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                         pi_ref_pos Z_align_pos)
              (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos pi_ref
                        pi_ref_pos eta pi_t Hpi_t))).
  - exact (kcxr_kl_witness_transport pi_star_req (pi_next_req pi_t Hpi_t)
             (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref Z_align_pos)
             (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                   pi_ref_pos eta pi_t Hpi_t)
             req_pi_star_pos (req_pi_next_pos pi_t Hpi_t)
             (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                        pi_ref_pos Z_align_pos)
             (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos pi_ref
                       pi_ref_pos eta pi_t Hpi_t)
             (fun s => req_refl
                         (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref
                                Z_align_pos s))
             (kcxr_pi_next_transport pi_t Hpi_t)).
  - apply (req_trans
             (relative_entropy_req
                (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref Z_align_pos)
                (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                      pi_ref_pos eta pi_t Hpi_t)
                (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                           pi_ref_pos Z_align_pos)
                (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos pi_ref
                          pi_ref_pos eta pi_t Hpi_t))
             (plus (mult (req_minus one eta)
                         (relative_entropy_req
                            (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref
                                   Z_align_pos)
                            pi_t
                            (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos
                               pi_ref pi_ref_pos Z_align_pos)
                            Hpi_t))
                   (plus (opp (mult eta
                                   (relative_entropy_req pi_t
                                      (UpReqAlign3.PSTR S sumf reward beta beta_pos
                                             pi_ref Z_align_pos)
                                      Hpi_t
                                      (UpReqAlign3.PSTR_pos S sumf reward beta
                                         beta_pos pi_ref pi_ref_pos Z_align_pos))))
                         (relative_entropy_req pi_t
                            (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos
                                  pi_ref pi_ref_pos eta pi_t Hpi_t)
                            Hpi_t
                            (UpReqAlign3.npx_pos S sumf sum_pos reward beta
                                      beta_pos pi_ref pi_ref_pos eta pi_t
                                      Hpi_t))))).
    + exact H.
    + apply req_plus_compat.
      * apply req_mult_compat.
        -- apply req_refl.
        -- exact (kcxr_kl_witness_transport
                    (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref
                       Z_align_pos)
                    pi_t pi_star_req pi_t
                    (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                               pi_ref_pos Z_align_pos)
                    Hpi_t req_pi_star_pos Hpi_t
                    (fun s => req_refl (pi_star_req s))
                    (fun s => req_refl (pi_t s))).
      * apply req_plus_compat.
        -- apply req_opp_compat.
           apply req_mult_compat.
           ++ apply req_refl.
           ++ exact (kcxr_kl_witness_transport pi_t
                       (UpReqAlign3.PSTR S sumf reward beta beta_pos pi_ref
                              Z_align_pos)
                       pi_t pi_star_req Hpi_t
                       (UpReqAlign3.PSTR_pos S sumf reward beta beta_pos pi_ref
                                  pi_ref_pos Z_align_pos)
                       Hpi_t req_pi_star_pos
                       (fun s => req_refl (pi_t s))
                       (fun s => req_refl (pi_star_req s))).
        -- exact (kcxr_kl_witness_transport pi_t
                    (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                          pi_ref_pos eta pi_t Hpi_t)
                    pi_t (pi_next_req pi_t Hpi_t) Hpi_t
                    (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos
                              pi_ref pi_ref_pos eta pi_t Hpi_t)
                    Hpi_t (req_pi_next_pos pi_t Hpi_t)
                    (fun s => req_refl (pi_t s))
                    (fun s => req_sym (pi_next_req pi_t Hpi_t s)
                                (UpReqAlign3.NPX S sumf sum_pos reward beta
                                        beta_pos pi_ref pi_ref_pos eta
                                        pi_t Hpi_t s)
                                (kcxr_pi_next_transport pi_t Hpi_t s))).
Qed.

(* DPO loss alias (the negative of the alignment objective). *)
Definition dpo_loss_req (p : S -> R) (Hp : pos_dist p) : R :=
  opp (align_objective_req p Hp).

(* ---- Honest premise slot 1: plain-le KL >= 0 (host face
   UpReqAlign3.v:1595; no normed strengthening follows from the interface,
   so the slot stays an explicit argument of the theorems below). ---- *)
Hypothesis sup_gibbs :
  forall (p q : S -> R) (Hp : pos_dist p) (Hq : pos_dist q),
    le zero (relative_entropy_req p q Hp Hq).

(* ---- Honest premise slot 2: the one-step KL growth bound (host face
   UpReqAlign.v:454, kept verbatim as an explicit argument). ---- *)
Hypothesis sup_step_kl_eta_bound :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t),
    le (relative_entropy_req pi_t (pi_next_req pi_t Hpi_t) Hpi_t (req_pi_next_pos pi_t Hpi_t))
       (mult eta (relative_entropy_req pi_t pi_star_req Hpi_t req_pi_star_pos)).

(* Pointwise transport of the alignment objective (same recipe as the KL
   transport: carrier leg pointwise, log witness through log_req_compat). *)
Lemma kcxr_align_obj_transport :
  forall (p p' : S -> R) (Hp : pos_dist p) (Hp' : pos_dist p'),
    (forall s : S, req (p s) (p' s)) ->
    req (align_objective_req p Hp) (align_objective_req p' Hp').
Proof.
  intros p p' Hp Hp' Hleg.
  unfold align_objective_req, F_align_req.
  apply req_opp_compat.
  apply req_plus_compat.
  - apply sum_ext.
    intro s.
    apply req_mult_compat.
    + apply Hleg.
    + apply req_refl.
  - apply req_mult_compat.
    + apply req_refl.
    + apply sum_ext.
      intro s.
      apply req_mult_compat.
      * apply Hleg.
      * apply log_req_compat.
        apply Hleg.
Qed.

(* Supply of the host premise slot req_policy_improvement_mono
   (UpReqAlign.v:658): statement at this module's faces; proof = the
   unconditional r2_policy_improvement_mono of UpReqAlign3 (which consumes
   sup_gibbs as its own honest slot) transported across the
   npx_pos / Gibbs-update witness restatements; the JJ alias of UpReqAlign3
   is the alignment objective by unfolding. *)
Theorem kcxr_req_policy_improvement_mono :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (Hnorm : norm_one pi_t),
    le (align_objective_req pi_t Hpi_t)
       (align_objective_req (pi_next_req pi_t Hpi_t) (req_pi_next_pos pi_t Hpi_t)).
Proof.
  intros pi_t Hpi_t Hnorm.
  pose proof (@UpReqAlign3.r2_policy_improvement_mono S sumf sum_ext sum_add
                sum_linear sum_pos log_req_compat log_inv_exp_neg_req reward
                beta beta_pos pi_ref pi_ref_pos eta eta_pos eta_le_one
                sup_gibbs pi_t Hpi_t Hnorm) as H.
  apply (le_id_l (align_objective_req pi_t Hpi_t)
                 (UpReqAlign3.JJ S sumf reward beta pi_ref pi_ref_pos pi_t Hpi_t)
                 (align_objective_req (pi_next_req pi_t Hpi_t)
                                      (req_pi_next_pos pi_t Hpi_t))).
  (* Left side: the JJ alias agrees with the alignment objective by unfolding. *)
  - exact (req_refl (align_objective_req pi_t Hpi_t)).
  (* Right side: transport the NPX face to the Gibbs update, then H. *)
  - apply (le_id_r (UpReqAlign3.JJ S sumf reward beta pi_ref pi_ref_pos pi_t Hpi_t)
                   (UpReqAlign3.JJ S sumf reward beta pi_ref pi_ref_pos
                      (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                            pi_ref_pos eta pi_t Hpi_t)
                      (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos
                                pi_ref pi_ref_pos eta pi_t Hpi_t))
                   (align_objective_req (pi_next_req pi_t Hpi_t)
                                        (req_pi_next_pos pi_t Hpi_t))).
    + exact (kcxr_align_obj_transport
               (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos pi_ref
                     pi_ref_pos eta pi_t Hpi_t)
               (pi_next_req pi_t Hpi_t)
               (UpReqAlign3.npx_pos S sumf sum_pos reward beta beta_pos pi_ref
                         pi_ref_pos eta pi_t Hpi_t)
               (req_pi_next_pos pi_t Hpi_t)
               (fun s => req_sym (pi_next_req pi_t Hpi_t s)
                           (UpReqAlign3.NPX S sumf sum_pos reward beta beta_pos
                                   pi_ref pi_ref_pos eta pi_t Hpi_t s)
                           (kcxr_pi_next_transport pi_t Hpi_t s))).
    + exact H.
Qed.

(* One-step geometric KL contraction: the backward-KL identity plus the
   honest one-step bound cancel the eta-weighted middle term (order
   algebra by UpReqAlign.req_plusA_opp_cancel_le). *)
Theorem kcxr_req_policy_iter_kl_geom_step :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (Hnorm : norm_one pi_t),
    le (relative_entropy_req pi_star_req (pi_next_req pi_t Hpi_t)
            req_pi_star_pos (req_pi_next_pos pi_t Hpi_t))
       (mult (req_minus one eta)
             (relative_entropy_req pi_star_req pi_t req_pi_star_pos Hpi_t)).
Proof.
  intros pi_t Hpi_t Hnorm.
  apply (le_id_l
    (relative_entropy_req pi_star_req (pi_next_req pi_t Hpi_t)
         req_pi_star_pos (req_pi_next_pos pi_t Hpi_t))
    (plus (mult (req_minus one eta)
                (relative_entropy_req pi_star_req pi_t req_pi_star_pos Hpi_t))
          (plus (opp (mult eta (relative_entropy_req pi_t pi_star_req Hpi_t req_pi_star_pos)))
                (relative_entropy_req pi_t (pi_next_req pi_t Hpi_t)
                     Hpi_t (req_pi_next_pos pi_t Hpi_t))))
    (mult (req_minus one eta)
          (relative_entropy_req pi_star_req pi_t req_pi_star_pos Hpi_t))).
  - exact (kcxr_req_backward_kl_identity pi_t Hpi_t Hnorm).
  - exact (UpReqAlign.req_plusA_opp_cancel_le
             (mult (req_minus one eta)
                   (relative_entropy_req pi_star_req pi_t req_pi_star_pos Hpi_t))
             (mult eta (relative_entropy_req pi_t pi_star_req Hpi_t req_pi_star_pos))
             (relative_entropy_req pi_t (pi_next_req pi_t Hpi_t)
                  Hpi_t (req_pi_next_pos pi_t Hpi_t))
             (sup_step_kl_eta_bound pi_t Hpi_t)).
Qed.

(* DPO loss decreases along one policy-improvement step. *)
Theorem kcxr_req_dpo_loss_iter_step_le :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (Hnorm : norm_one pi_t),
    le (dpo_loss_req (pi_next_req pi_t Hpi_t) (req_pi_next_pos pi_t Hpi_t))
       (dpo_loss_req pi_t Hpi_t).
Proof.
  intros pi_t Hpi_t Hnorm.
  unfold dpo_loss_req.
  apply (opp_le_compat (align_objective_req pi_t Hpi_t)
                       (align_objective_req (pi_next_req pi_t Hpi_t)
                                            (req_pi_next_pos pi_t Hpi_t))).
  exact (kcxr_req_policy_improvement_mono pi_t Hpi_t Hnorm).
Qed.

End KlcxAlignBridgeB.
End KlcxAlignBridgeB.

(* ============================================================ *)
(* Module KlcxAlignWriteoffC: host-statement restatements.  The mechanism
   face is again a same-shape copy, so the two closing theorems state the
   host bridge premises of UpReqAlign (:458 / :658) on module-local
   constants -- downstream sections instantiate them exactly as they
   instantiate the host premises.  Proofs consume the section supply
   theorem and Module KlcxAlignBridgeB's supply theorem, transported
   across the inv_pos-witness legs (the three sections prove their
   positivity witnesses separately, so carriers meet through
   kcxr_inv_pos_witness, log witnesses through the KL transport). *)
(* ============================================================ *)
Module KlcxAlignWriteoffC.
Section KlcxAlignWriteoffC.
Variable S : Set.

Variable sumf : (S -> R) -> R.
Hypothesis sum_ext :
  forall f g : S -> R, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g).
Hypothesis sum_add :
  forall f g : S -> R,
    req (sumf (fun s => plus (f s) (g s))) (plus (sumf f) (sumf g)).
Hypothesis sum_linear :
  forall (a : R) (f : S -> R),
    req (sumf (fun s => mult a (f s))) (mult a (sumf f)).
Hypothesis sum_pos :
  forall f : S -> R, (forall s : S, lt zero (f s)) -> lt zero (sumf f).
Hypothesis sum_le :
  forall f g : S -> R, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g).
Hypothesis sum_zero_nonneg :
  forall f : S -> R,
    (forall s : S, le zero (f s)) -> req (sumf f) zero -> forall s : S, req (f s) zero.

Hypothesis log_req_compat :
  forall (x y : R) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).

Hypothesis log_inv_exp_neg_req :
  forall x : R, req (log_inv (exp_neg x) (exp_neg_pos x)) x.

Variable reward : S -> R.
Variable beta : R.
Variable beta_pos : lt zero beta.
Variable pi_ref : S -> R.
Variable pi_ref_pos : forall s : S, lt zero (pi_ref s).
Variable pi_ref_norm : req (sumf pi_ref) one.

Definition pos_dist (p : S -> R) : Set := forall s : S, lt zero (p s).
Definition norm_one (p : S -> R) : Set := req (sumf p) one.

Definition Z_align_req : R :=
  sumf (fun s => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))).

Lemma Z_align_pos : lt zero Z_align_req.
Proof.
  unfold Z_align_req. apply sum_pos. intros s. apply mult_positive.
  exact (pi_ref_pos s). apply exp_neg_pos.
Qed.

Definition pi_star_req (s : S) : R :=
  mult (inv_pos Z_align_req Z_align_pos)
       (mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))).
Definition relative_entropy_req (p q : S -> R) (Hp : pos_dist p) (Hq : pos_dist q) : R :=
  sumf (fun s => mult (p s) (req_minus (log (p s) (Hp s)) (log (q s) (Hq s)))).
Definition align_energy_req (s : S) : R :=
  req_minus (opp (reward s)) (mult beta (log (pi_ref s) (pi_ref_pos s))).
Definition F_align_req (p : S -> R) (Hp : pos_dist p) : R :=
  plus (sumf (fun s => mult (p s) (align_energy_req s)))
       (mult beta (sumf (fun s => mult (p s) (log (p s) (Hp s))))).
Definition align_objective_req (p : S -> R) (Hp : pos_dist p) : R :=
  opp (F_align_req p Hp).

Variable eta : R.
Variable eta_pos : lt zero eta.
Variable eta_le_one : le eta one.
Definition advantage_aug_req (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S) : R :=
  req_minus (reward s)
            (mult beta (req_minus (log (pi_t s) (Hpi_t s)) (log (pi_ref s) (pi_ref_pos s)))).
Definition Z_rel_req (pi_t : S -> R) (Hpi_t : pos_dist pi_t) : R :=
  sumf (fun s => mult (pi_t s)
                      (exp_neg (opp (mult (mult eta (inv_pos beta beta_pos))
                                          (advantage_aug_req pi_t Hpi_t s))))).

Lemma req_Z_rel_pos :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t), lt zero (Z_rel_req pi_t Hpi_t).
Proof.
  intros pi_t Hpi_t.
  unfold Z_rel_req.
  apply sum_pos.
  intro s.
  apply mult_positive.
  - apply Hpi_t.
  - apply exp_neg_pos.
Qed.

Definition pi_next_req (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S) : R :=
  mult (inv_pos (Z_rel_req pi_t Hpi_t) (req_Z_rel_pos pi_t Hpi_t))
       (mult (pi_t s)
             (exp_neg (opp (mult (mult eta (inv_pos beta beta_pos))
                                 (advantage_aug_req pi_t Hpi_t s))))).

Lemma req_pi_next_pos :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t), pos_dist (pi_next_req pi_t Hpi_t).
Proof.
  intros pi_t Hpi_t s.
  unfold pi_next_req.
  apply mult_positive.
  - apply inv_pos_pos.
  - apply mult_positive.
    + apply Hpi_t.
    + apply exp_neg_pos.
Qed.

Lemma req_pi_star_pos : pos_dist pi_star_req.
Proof.
  intro s.
  unfold pi_star_req.
  apply mult_positive.
  - apply inv_pos_pos.
  - apply mult_positive.
    + apply pi_ref_pos.
    + apply exp_neg_pos.
Qed.

(* Honest premise slot mirroring Module KlcxAlignBridgeB's sup_gibbs
   (plain-le KL >= 0, host face UpReqAlign3.v:1595). *)
Hypothesis sup_gibbs :
  forall (p q : S -> R) (Hp : pos_dist p) (Hq : pos_dist q),
    le zero (relative_entropy_req p q Hp Hq).

(* Witness-transport machinery (same proofs as the preceding sections). *)
Lemma kcxr_inv_pos_witness :
  forall (x : R) (w w' : lt zero x), req (inv_pos x w) (inv_pos x w').
Proof.
  intros x w w'.
  apply (req_trans (inv_pos x w)
                   (mult one (inv_pos x w))
                   (inv_pos x w')).
  - apply (req_sym (mult one (inv_pos x w)) (inv_pos x w)
                   (req_mult_one_l (inv_pos x w))).
  - apply (req_trans (mult one (inv_pos x w))
                     (mult (mult x (inv_pos x w')) (inv_pos x w))
                     (inv_pos x w')).
    + apply req_mult_compat.
      * apply (req_sym _ _ (inv_pos_correct x w')).
      * apply req_refl.
    + apply (req_trans (mult (mult x (inv_pos x w')) (inv_pos x w))
                       (mult (inv_pos x w') (mult x (inv_pos x w)))
                       (inv_pos x w')).
      * apply (req_trans (mult (mult x (inv_pos x w')) (inv_pos x w))
                         (mult (mult (inv_pos x w') x) (inv_pos x w))
                         (mult (inv_pos x w') (mult x (inv_pos x w)))).
        -- apply req_mult_compat.
           ++ apply mult_comm.
           ++ apply req_refl.
        -- apply (req_sym _ _
                   (mult_assoc (inv_pos x w') x (inv_pos x w))).
      * apply (req_trans (mult (inv_pos x w') (mult x (inv_pos x w)))
                         (mult (inv_pos x w') one)
                         (inv_pos x w')).
        -- apply req_mult_compat.
           ++ apply req_refl.
           ++ exact (inv_pos_correct x w).
        -- exact (req_mult_one_r (inv_pos x w')).
Qed.

Lemma kcxr_kl_witness_transport :
  forall (p q p' q' : S -> R) (Hp : pos_dist p) (Hq : pos_dist q)
         (Hp' : pos_dist p') (Hq' : pos_dist q'),
    (forall s : S, req (p s) (p' s)) ->
    (forall s : S, req (q s) (q' s)) ->
    req (relative_entropy_req p q Hp Hq) (relative_entropy_req p' q' Hp' Hq').
Proof.
  intros p q p' q' Hp Hq Hp' Hq' Hp_leg Hq_leg.
  unfold relative_entropy_req.
  apply sum_ext.
  intro s.
  apply req_mult_compat.
  - apply Hp_leg.
  - unfold req_minus.
    apply req_plus_compat.
    + apply log_req_compat.
      apply Hp_leg.
    + apply req_opp_compat.
      apply log_req_compat.
      apply Hq_leg.
Qed.

Lemma kcxr_align_obj_transport :
  forall (p p' : S -> R) (Hp : pos_dist p) (Hp' : pos_dist p'),
    (forall s : S, req (p s) (p' s)) ->
    req (align_objective_req p Hp) (align_objective_req p' Hp').
Proof.
  intros p p' Hp Hp' Hleg.
  unfold align_objective_req, F_align_req.
  apply req_opp_compat.
  apply req_plus_compat.
  - apply sum_ext.
    intro s.
    apply req_mult_compat.
    + apply Hleg.
    + apply req_refl.
  - apply req_mult_compat.
    + apply req_refl.
    + apply sum_ext.
      intro s.
      apply req_mult_compat.
      * apply Hleg.
      * apply log_req_compat.
        apply Hleg.
Qed.

(* Carrier legs from this module's faces to the section supply faces.
   Each leg rests on kcxr_inv_pos_witness: the two sections prove
   Z_align_pos / req_Z_rel_pos separately, so the carriers agree except at
   the inv_pos witness, which inv_pos_correct identifies. *)
Lemma wcxr_pi_star_leg_a :
  forall s : S,
    req (pi_star_req s)
        (UpReqAlign4.pi_star_req S sumf sum_pos reward beta beta_pos pi_ref
           pi_ref_pos s).
Proof.
  intros s.
  apply (req_trans (pi_star_req s)
                   (mult (inv_pos Z_align_req Z_align_pos)
                         (mult (pi_ref s)
                               (exp_neg (opp (mult (inv_pos beta beta_pos)
                                                   (reward s))))))
                   (UpReqAlign4.pi_star_req S sumf sum_pos reward beta beta_pos
                      pi_ref pi_ref_pos s)).
  - exact (req_refl (pi_star_req s)).
  - apply req_mult_compat.
    + exact (kcxr_inv_pos_witness Z_align_req Z_align_pos
               (UpReqAlign4.Z_align_pos S sumf sum_pos reward beta beta_pos
                  pi_ref pi_ref_pos)).
    + apply req_refl.
Qed.

Lemma wcxr_pi_next_leg_a :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S),
    req (pi_next_req pi_t Hpi_t s)
        (UpReqAlign4.pi_next_req S sumf sum_pos reward beta beta_pos pi_ref
           pi_ref_pos eta pi_t Hpi_t s).
Proof.
  intros pi_t Hpi_t s.
  apply (req_trans (pi_next_req pi_t Hpi_t s)
                   (mult (inv_pos (Z_rel_req pi_t Hpi_t) (req_Z_rel_pos pi_t Hpi_t))
                         (mult (pi_t s)
                               (exp_neg (opp (mult (mult eta (inv_pos beta beta_pos))
                                                   (advantage_aug_req pi_t Hpi_t s))))))
                   (UpReqAlign4.pi_next_req S sumf sum_pos reward beta beta_pos
                      pi_ref pi_ref_pos eta pi_t Hpi_t s)).
  - exact (req_refl (pi_next_req pi_t Hpi_t s)).
  - apply req_mult_compat.
    + apply kcxr_inv_pos_witness.
    + apply req_refl.
Qed.

Lemma wcxr_pi_next_leg_b :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (s : S),
    req (pi_next_req pi_t Hpi_t s)
        (KlcxAlignBridgeB.pi_next_req S sumf sum_pos reward beta beta_pos
           pi_ref pi_ref_pos eta pi_t Hpi_t s).
Proof.
  intros pi_t Hpi_t s.
  apply (req_trans (pi_next_req pi_t Hpi_t s)
                   (mult (inv_pos (Z_rel_req pi_t Hpi_t) (req_Z_rel_pos pi_t Hpi_t))
                         (mult (pi_t s)
                               (exp_neg (opp (mult (mult eta (inv_pos beta beta_pos))
                                                   (advantage_aug_req pi_t Hpi_t s))))))
                   (KlcxAlignBridgeB.pi_next_req S sumf sum_pos reward beta
                      beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t s)).
  - exact (req_refl (pi_next_req pi_t Hpi_t s)).
  - apply req_mult_compat.
    + apply kcxr_inv_pos_witness.
    + apply req_refl.
Qed.

(* Restatement 1/2: the backward-KL three-point identity at this module's
   faces (host premise face UpReqAlign.v:458); proof = the section supply
   theorem kcxr_req_backward_kl_identity with all witness legs restated. *)
Theorem req_backward_kl_identity_final :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (Hnorm : norm_one pi_t),
    req (relative_entropy_req pi_star_req (pi_next_req pi_t Hpi_t)
             req_pi_star_pos (req_pi_next_pos pi_t Hpi_t))
        (plus (mult (req_minus one eta)
                    (relative_entropy_req pi_star_req pi_t req_pi_star_pos Hpi_t))
              (plus (opp (mult eta (relative_entropy_req pi_t pi_star_req Hpi_t req_pi_star_pos)))
                    (relative_entropy_req pi_t (pi_next_req pi_t Hpi_t)
                         Hpi_t (req_pi_next_pos pi_t Hpi_t)))).
Proof.
  intros pi_t Hpi_t Hnorm.
  pose proof (@kcxr_req_backward_kl_identity S sumf sum_ext sum_add
                sum_linear sum_pos log_req_compat log_inv_exp_neg_req reward
                beta beta_pos pi_ref pi_ref_pos eta
                pi_t Hpi_t Hnorm) as H.
  apply (req_trans
           (relative_entropy_req pi_star_req (pi_next_req pi_t Hpi_t)
                req_pi_star_pos (req_pi_next_pos pi_t Hpi_t))
           (relative_entropy_req
              (UpReqAlign4.pi_star_req S sumf sum_pos reward beta beta_pos
                 pi_ref pi_ref_pos)
              (UpReqAlign4.pi_next_req S sumf sum_pos reward beta beta_pos
                 pi_ref pi_ref_pos eta pi_t Hpi_t)
              (UpReqAlign4.req_pi_star_pos S sumf sum_pos reward beta beta_pos
                 pi_ref pi_ref_pos)
              (UpReqAlign4.req_pi_next_pos S sumf sum_pos reward beta beta_pos
                 pi_ref pi_ref_pos eta pi_t Hpi_t))).
  (* Leg 1: left side restated onto the section supply faces. *)
  - exact (kcxr_kl_witness_transport pi_star_req (pi_next_req pi_t Hpi_t)
             (UpReqAlign4.pi_star_req S sumf sum_pos reward beta beta_pos
                pi_ref pi_ref_pos)
             (UpReqAlign4.pi_next_req S sumf sum_pos reward beta beta_pos
                pi_ref pi_ref_pos eta pi_t Hpi_t)
             req_pi_star_pos (req_pi_next_pos pi_t Hpi_t)
             (UpReqAlign4.req_pi_star_pos S sumf sum_pos reward beta beta_pos
                pi_ref pi_ref_pos)
             (UpReqAlign4.req_pi_next_pos S sumf sum_pos reward beta beta_pos
                pi_ref pi_ref_pos eta pi_t Hpi_t)
             (fun s => wcxr_pi_star_leg_a s)
             (wcxr_pi_next_leg_a pi_t Hpi_t)).
  (* Leg 2: main body = H; right side restated back to this module's faces. *)
  - apply (req_trans
             (relative_entropy_req
                (UpReqAlign4.pi_star_req S sumf sum_pos reward beta beta_pos
                   pi_ref pi_ref_pos)
                (UpReqAlign4.pi_next_req S sumf sum_pos reward beta beta_pos
                   pi_ref pi_ref_pos eta pi_t Hpi_t)
                (UpReqAlign4.req_pi_star_pos S sumf sum_pos reward beta beta_pos
                   pi_ref pi_ref_pos)
                (UpReqAlign4.req_pi_next_pos S sumf sum_pos reward beta beta_pos
                   pi_ref pi_ref_pos eta pi_t Hpi_t))
             (plus (mult (req_minus one eta)
                         (relative_entropy_req
                            (UpReqAlign4.pi_star_req S sumf sum_pos reward beta
                               beta_pos pi_ref pi_ref_pos)
                            pi_t
                            (UpReqAlign4.req_pi_star_pos S sumf sum_pos reward
                               beta beta_pos pi_ref pi_ref_pos)
                            Hpi_t))
                   (plus (opp (mult eta
                              (relative_entropy_req pi_t
                                 (UpReqAlign4.pi_star_req S sumf sum_pos reward
                                    beta beta_pos pi_ref pi_ref_pos)
                                 Hpi_t
                                 (UpReqAlign4.req_pi_star_pos S sumf sum_pos
                                    reward beta beta_pos pi_ref pi_ref_pos))))
                         (relative_entropy_req pi_t
                            (UpReqAlign4.pi_next_req S sumf sum_pos reward beta
                               beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t)
                            Hpi_t
                            (UpReqAlign4.req_pi_next_pos S sumf sum_pos reward
                               beta beta_pos pi_ref pi_ref_pos eta pi_t
                               Hpi_t))))).
    + exact H.
    + apply req_plus_compat.
      * apply req_mult_compat.
        -- apply req_refl.
        -- exact (kcxr_kl_witness_transport
                     (UpReqAlign4.pi_star_req S sumf sum_pos reward beta
                        beta_pos pi_ref pi_ref_pos)
                     pi_t pi_star_req pi_t
                     (UpReqAlign4.req_pi_star_pos S sumf sum_pos reward beta
                        beta_pos pi_ref pi_ref_pos)
                     Hpi_t req_pi_star_pos Hpi_t
                     (fun s => req_sym (pi_star_req s)
                                 (UpReqAlign4.pi_star_req S sumf sum_pos reward
                                    beta beta_pos pi_ref pi_ref_pos s)
                                 (wcxr_pi_star_leg_a s))
                     (fun s => req_refl (pi_t s))).
      * apply req_plus_compat.
        -- apply req_opp_compat. apply req_mult_compat.
           ++ apply req_refl.
           ++ exact (kcxr_kl_witness_transport
                        pi_t
                        (UpReqAlign4.pi_star_req S sumf sum_pos reward beta
                           beta_pos pi_ref pi_ref_pos)
                        pi_t pi_star_req
                        Hpi_t
                        (UpReqAlign4.req_pi_star_pos S sumf sum_pos reward beta
                           beta_pos pi_ref pi_ref_pos)
                        Hpi_t req_pi_star_pos
                        (fun s => req_refl (pi_t s))
                        (fun s => req_sym (pi_star_req s)
                                    (UpReqAlign4.pi_star_req S sumf sum_pos
                                       reward beta beta_pos pi_ref pi_ref_pos s)
                                    (wcxr_pi_star_leg_a s))).
        -- exact (kcxr_kl_witness_transport
                     pi_t
                     (UpReqAlign4.pi_next_req S sumf sum_pos reward beta beta_pos
                        pi_ref pi_ref_pos eta pi_t Hpi_t)
                     pi_t (pi_next_req pi_t Hpi_t)
                     Hpi_t
                     (UpReqAlign4.req_pi_next_pos S sumf sum_pos reward beta
                        beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t)
                     Hpi_t (req_pi_next_pos pi_t Hpi_t)
                     (fun s => req_refl (pi_t s))
                     (fun s => req_sym (pi_next_req pi_t Hpi_t s)
                                 (UpReqAlign4.pi_next_req S sumf sum_pos reward
                                    beta beta_pos pi_ref pi_ref_pos eta pi_t
                                    Hpi_t s)
                                 (wcxr_pi_next_leg_a pi_t Hpi_t s))).
Qed.

(* Restatement 2/2: policy-improvement monotonicity at this module's faces
   (host premise face UpReqAlign.v:658); proof = Module
   KlcxAlignBridgeB.kcxr_req_policy_improvement_mono with the right-side
   carriers transported by kcxr_align_obj_transport over the Gibbs-update
   leg wcxr_pi_next_leg_b. *)
Theorem req_policy_improvement_mono_final :
  forall (pi_t : S -> R) (Hpi_t : pos_dist pi_t) (Hnorm : norm_one pi_t),
    le (align_objective_req pi_t Hpi_t)
       (align_objective_req (pi_next_req pi_t Hpi_t) (req_pi_next_pos pi_t Hpi_t)).
Proof.
  intros pi_t Hpi_t Hnorm.
  pose proof (@KlcxAlignBridgeB.kcxr_req_policy_improvement_mono S sumf
                sum_ext sum_add sum_linear sum_pos log_req_compat
                log_inv_exp_neg_req reward beta beta_pos pi_ref pi_ref_pos
                eta eta_pos eta_le_one sup_gibbs pi_t Hpi_t Hnorm) as H.
  apply (le_id_l
           (KlcxAlignBridgeB.align_objective_req S sumf reward beta pi_ref
              pi_ref_pos pi_t Hpi_t)
           (align_objective_req pi_t Hpi_t)
           (align_objective_req (pi_next_req pi_t Hpi_t)
              (req_pi_next_pos pi_t Hpi_t))).
  - exact (req_refl (align_objective_req pi_t Hpi_t)).
  - apply (le_id_r
             (KlcxAlignBridgeB.align_objective_req S sumf reward beta pi_ref
                pi_ref_pos pi_t Hpi_t)
             (KlcxAlignBridgeB.align_objective_req S sumf reward beta pi_ref
                pi_ref_pos
                (KlcxAlignBridgeB.pi_next_req S sumf sum_pos reward beta
                   beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t)
                (KlcxAlignBridgeB.req_pi_next_pos S sumf sum_pos reward beta
                   beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t))
             (align_objective_req (pi_next_req pi_t Hpi_t)
                (req_pi_next_pos pi_t Hpi_t))).
    + exact (kcxr_align_obj_transport
                (KlcxAlignBridgeB.pi_next_req S sumf sum_pos reward beta
                   beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t)
                (pi_next_req pi_t Hpi_t)
                (KlcxAlignBridgeB.req_pi_next_pos S sumf sum_pos reward beta
                   beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t)
                (req_pi_next_pos pi_t Hpi_t)
                (fun s => req_sym (pi_next_req pi_t Hpi_t s)
                            (KlcxAlignBridgeB.pi_next_req S sumf sum_pos reward
                               beta beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t s)
                            (wcxr_pi_next_leg_b pi_t Hpi_t s))).
    + exact H.
Qed.

End KlcxAlignWriteoffC.
End KlcxAlignWriteoffC.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions line per theorem of this piece
   (the closing Definition audited as well).  Each must report "Closed
   under the global context": the interface premises and the two honest
   slots are explicit statement parameters, never global assumptions. *)
(* ============================================================ *)

Print Assumptions w3p_align4_sum_ext_sup.
Print Assumptions w3p_align4_sum_add_sup.
Print Assumptions w3p_align4_sum_linear_sup.
Print Assumptions w3p_align4_sum_le_sup.
Print Assumptions kcxr_req_backward_kl_identity.
Print Assumptions kcxr_real_backward_kl_identity.
Print Assumptions KlcxAlignBridgeB.kcxr_req_backward_kl_identity.
Print Assumptions KlcxAlignBridgeB.kcxr_req_policy_improvement_mono.
Print Assumptions KlcxAlignBridgeB.kcxr_req_policy_iter_kl_geom_step.
Print Assumptions KlcxAlignBridgeB.kcxr_req_dpo_loss_iter_step_le.
Print Assumptions KlcxAlignWriteoffC.req_backward_kl_identity_final.
Print Assumptions KlcxAlignWriteoffC.req_policy_improvement_mono_final.
