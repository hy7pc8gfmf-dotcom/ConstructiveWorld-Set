(* ========================================================================= *)
(* Module   : UpReqMinUniqueTight                                            *)
(* Mission. Variational free energy F[p] of a finite system (losses e,      *)
(*            temperature D > 0): (1) canonical KL decomposition            *)
(*            F[p] = F[p_b] + D*KL(p||p_b) (real_kl_decomp_full_canon and   *)
(*            partition variant; ELBO/evidence interface; per-eps bound);   *)
(*            (2) Boltzmann minimality per eps F[p_b] <= F[p] + D*eps       *)
(*            (min_free_energy_is_boltzmann_eps family); (3) uniqueness    *)
(*            and tightness of the free-energy equation: tangent equation, *)
(*            F-equality gives KL = 0 and pointwise p = p_b, strict branch *)
(*            KL > 0 gives F[p_b] < F[p], assemblies t15/t12/t33.          *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp; UpReqRealFEP (rfep lemmas);   *)
(*            UpReqKLSTangent (t1_log_eq_linear_inject,                     *)
(*            t1_gibbe2_gibbs_equality_bool); G07_KLWall (klst lemmas);     *)
(*            G08_Gibbs (gibbsd_p_mult_ratio); Stdlib List.                 *)
(* References. Gibbs variational principle: the Boltzmann law minimizes    *)
(*            the free energy, equality exactly at the Boltzmann law.      *)
(* Constructivity. Statement faces Set-carried: Real is sigT of Cauchy      *)
(*            Q-sequences; real_eq/real_lt/real_le are Set-valued forms on *)
(*            the decidable Q order (QltT/QeqT embedded in sigT; the       *)
(*            Qlt-in-sigT shape occurs only in these existing carrier      *)
(*            definitions, declared here); bool-carrier conjunctions use   *)
(*            the Set-sorted And, typing-enforced zero Prop; the abstract  *)
(*            t12_elbo_tight carries two Set-valued faces in the           *)
(*            Type-sorted product (S ranges over Type). Everything closes  *)
(*            Defined: no statement is a pure Prop, hence no Qed; proofs   *)
(*            reason constructively; zero axioms/admits/classical logic;   *)
(*            vm_compute unused.                                           *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" UpReqMinUniqueTight.v *)
(* ========================================================================= *)

From Stdlib Require Import List.
Import ListNotations.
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
Require Import UpReqRealFEP.
Require Import UpReqKLSTangent.
Require Import G07_KLWall.
Require Import G08_Gibbs.

(* ============================================================ *)
(* Section 1: canonical KL decomposition of the free energy.                *)
(* The main lemma resolves the abstract decomposition statement of          *)
(* rfep_real_kl_decomp_full into an explicit fully-parameterized form:      *)
(* the conclusion face is verbatim real_eq (F p) (F p_b + D * sum kl_term), *)
(* with the sum-interface hypotheses (extensionality, additivity,           *)
(* linearity) and the normalization premise Hnormb lifted to arguments.     *)
(* ============================================================ *)

Lemma real_kl_decomp_full_canon :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  (forall f g : S -> Real,
    real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
            (real_plus (real_sum_over_S f) (real_sum_over_S g))) ->
  (forall (a : Real) (f : S -> Real),
    real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
            (real_mult a (real_sum_over_S f))) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
  real_eq (real_sum_over_S p) real_one ->
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one ->
  real_eq (real_free_energy S real_sum_over_S real_base_loss D p Hp)
          (real_plus
             (real_free_energy S real_sum_over_S real_base_loss D
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
                (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos))
             (real_mult D
                (real_sum_over_S
                   (fun s : S => real_kl_term (p s)
                      (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                      (Hp s)
                      (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
Proof.
  intros S real_sum_over_S real_sum_over_S_ext real_sum_over_S_add
         real_sum_over_S_linear real_base_loss D D_pos Z_align_r Z_align_r_pos
         p Hp Hnormp Hnormb.
  exact (rfep_real_kl_decomp_full
           S real_sum_over_S real_sum_over_S_ext real_sum_over_S_add
           real_sum_over_S_linear real_base_loss D D_pos Z_align_r Z_align_r_pos
           p Hp Hnormp Hnormb).
Defined.

(* ============================================================ *)
(* Partition-function variant of the same decomposition: the Boltzmann      *)
(* normalization premise Hnormb is replaced by the physical partition       *)
(* condition (the sum of exp(-e/D) equals Z), which is resolved to Hnormb   *)
(* in one step by rfep_boltzmann_normalized_real before applying the main   *)
(* lemma.                                                                   *)
(* ============================================================ *)

Lemma real_kl_decomp_full_canon_partition :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  (forall f g : S -> Real,
    real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
            (real_plus (real_sum_over_S f) (real_sum_over_S g))) ->
  (forall (a : Real) (f : S -> Real),
    real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
            (real_mult a (real_sum_over_S f))) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
  real_eq (real_sum_over_S p) real_one ->
  real_eq (real_sum_over_S
             (fun s : S => real_exp_neg
                             (real_mult (real_inv_pos D D_pos) (real_base_loss s))))
          Z_align_r ->
  real_eq (real_free_energy S real_sum_over_S real_base_loss D p Hp)
          (real_plus
             (real_free_energy S real_sum_over_S real_base_loss D
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
                (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos))
             (real_mult D
                (real_sum_over_S
                   (fun s : S => real_kl_term (p s)
                      (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                      (Hp s)
                      (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
Proof.
  intros S real_sum_over_S real_sum_over_S_ext real_sum_over_S_add
         real_sum_over_S_linear real_base_loss D D_pos Z_align_r Z_align_r_pos
         p Hp Hnormp Hpart.
  apply (rfep_real_kl_decomp_full
           S real_sum_over_S real_sum_over_S_ext real_sum_over_S_add
           real_sum_over_S_linear real_base_loss D D_pos Z_align_r Z_align_r_pos
           p Hp Hnormp).
  exact (rfep_boltzmann_normalized_real
           S real_sum_over_S real_sum_over_S_ext real_sum_over_S_linear
           real_base_loss D D_pos Z_align_r Z_align_r_pos Hpart).
Defined.

(* ============================================================ *)
(* Named real-layer forms of the ELBO and the evidence:                     *)
(*   ELBO(q) := -F[q]    and    evidence := -F[p_b],                        *)
(* where p_b is the Boltzmann distribution at temperature D.                *)
(* ============================================================ *)

Definition real_elbo (S : Type) (real_sum_over_S : (S -> Real) -> Real)
  (real_base_loss : S -> Real) (D : Real)
  (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s)) : Real :=
  real_opp (real_free_energy S real_sum_over_S real_base_loss D q Hq).

Definition real_evidence (S : Type) (real_sum_over_S : (S -> Real) -> Real)
  (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
  (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r) : Real :=
  real_opp
    (real_free_energy S real_sum_over_S real_base_loss D
       (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r
          Z_align_r_pos)).

(* Definitional lemmas at reflexivity level, for downstream use of the      *)
(* two names against their unfolding.                                       *)

Lemma real_elbo_def :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real)
    (real_base_loss : S -> Real) (D : Real)
    (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s)),
  real_eq (real_elbo S real_sum_over_S real_base_loss D q Hq)
          (real_opp (real_free_energy S real_sum_over_S real_base_loss D q Hq)).
Proof.
  intros S real_sum_over_S real_base_loss D q Hq.
  unfold real_elbo.
  exact (real_eq_refl
           (real_opp (real_free_energy S real_sum_over_S real_base_loss D q Hq))).
Defined.

Lemma real_evidence_def :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real)
    (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r),
  real_eq (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos)
          (real_opp
             (real_free_energy S real_sum_over_S real_base_loss D
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
                (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r
                   Z_align_r_pos))).
Proof.
  intros S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos.
  unfold real_evidence.
  exact (real_eq_refl
           (real_opp
              (real_free_energy S real_sum_over_S real_base_loss D
                 (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
                 (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r
                    Z_align_r_pos)))).
Defined.

(* ============================================================ *)
(* Core identity: evidence = ELBO(q) + D * KL(q || p_b).                    *)
(* Assembly: rfep_rlhf_free_energy_kl instantiated at the reference law     *)
(* p_b itself (pointwise alignment by reflexivity) gives the F-shaped       *)
(* decomposition; a negation algebra chain (negation compatibility,         *)
(* commutativity of addition, annihilation of x + (-x)) transports it to    *)
(* the ELBO/evidence faces.                                                 *)
(* ============================================================ *)

Lemma real_evidence_kl_decomp :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  (forall f g : S -> Real,
    real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
            (real_plus (real_sum_over_S f) (real_sum_over_S g))) ->
  (forall (a : Real) (f : S -> Real),
    real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
            (real_mult a (real_sum_over_S f))) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s)),
  real_eq (real_sum_over_S q) real_one ->
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one ->
  real_eq
    (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos)
    (real_plus
       (real_elbo S real_sum_over_S real_base_loss D q Hq)
       (real_mult D
          (real_sum_over_S
             (fun s : S => real_kl_term (q s)
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                (Hq s)
                (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
Proof.
  intros S real_sum_over_S real_sum_over_S_ext real_sum_over_S_add
         real_sum_over_S_linear real_base_loss D D_pos Z_align_r Z_align_r_pos
         q Hq Hnormq Hnormb.
  set (pb := real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (pbpos := real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (KLsum := real_sum_over_S (fun s : S => real_kl_term (q s) (pb s) (Hq s) (pbpos s))).
  set (Fq := real_free_energy S real_sum_over_S real_base_loss D q Hq).
  set (Fb := real_free_energy S real_sum_over_S real_base_loss D pb pbpos).
  (* First leg: the arbitrary-reference decomposition instantiated at p_b
     itself, with the alignment taken pointwise by reflexivity. *)
  assert (Hrlhf : real_eq Fq (real_plus Fb (real_mult D KLsum))).
  { exact (rfep_rlhf_free_energy_kl
             S real_sum_over_S real_sum_over_S_ext real_sum_over_S_add
             real_sum_over_S_linear real_base_loss D D_pos Z_align_r Z_align_r_pos
             pb pbpos
             (fun s : S => real_eq_refl (pb s))
             q Hq Hnormq Hnormb). }
  (* Second leg: negation algebra chain, from the F shape to the
     ELBO/evidence faces. *)
  unfold real_evidence, real_elbo.
  set (DK := real_mult D KLsum).
  assert (Hbridge : real_eq (real_opp Fq) (real_plus (real_opp Fb) (real_opp DK))).
  { apply (real_eq_trans (real_opp Fq) (real_opp (real_plus Fb DK))
                         (real_plus (real_opp Fb) (real_opp DK))).
    - exact (RealSetoid.real_eq_opp_compat Fq (real_plus Fb DK) Hrlhf).
    - exact (real_opp_plus Fb DK). }
  assert (Hdk0 : real_eq (real_plus (real_opp DK) DK) real_zero).
  { apply (real_eq_trans (real_plus (real_opp DK) DK)
                         (real_plus DK (real_opp DK)) real_zero).
    - exact (real_plus_comm (real_opp DK) DK).
    - exact (real_plus_opp DK). }
  apply (real_eq_trans (real_opp Fb)
                       (real_plus (real_opp Fb) (real_plus (real_opp DK) DK))
                       (real_plus (real_opp Fq) DK)).
  - (* -Fb = -Fb + (-DK + DK): annihilation leg plus compatibility leg. *)
    apply (real_eq_trans (real_opp Fb) (real_plus (real_opp Fb) real_zero)
                         (real_plus (real_opp Fb) (real_plus (real_opp DK) DK))).
    + exact (real_eq_sym (real_plus (real_opp Fb) real_zero) (real_opp Fb)
                         (real_plus_zero (real_opp Fb))).
    + exact (RealSetoid.real_eq_plus_compat (real_opp Fb) real_zero
               (real_opp Fb) (real_plus (real_opp DK) DK)
               (real_eq_refl (real_opp Fb)) (real_eq_sym _ _ Hdk0)).
  - (* After the associativity regrouping, transport along the bridge. *)
    apply (real_eq_trans (real_plus (real_opp Fb) (real_plus (real_opp DK) DK))
                         (real_plus (real_plus (real_opp Fb) (real_opp DK)) DK)
                         (real_plus (real_opp Fq) DK)).
    + exact (real_plus_assoc (real_opp Fb) (real_opp DK) DK).
    + exact (RealSetoid.real_eq_plus_compat
               (real_plus (real_opp Fb) (real_opp DK)) DK
               (real_opp Fq) DK
               (real_eq_sym _ _ Hbridge) (real_eq_refl DK)).
Defined.

(* ============================================================ *)
(* Generic per-epsilon finishing machine (order algebra only):              *)
(*   0 < D, 0 < eps, Evidence = ELBO + D*KL, 0 <= KL + eps                  *)
(*   imply ELBO <= Evidence + D*eps.                                        *)
(* Proof: scale 0 <= KL + eps by D > 0 to get 0 <= D*KL + D*eps, then       *)
(* transport Evidence + D*eps along the identity to ELBO + D*(KL + eps),    *)
(* add order compatibly, and annihilate the zero term.                      *)
(* ============================================================ *)

Lemma elbo_lower_bound_close_eps :
  forall (D KLsum Elbo Evidence eps : Real),
  real_lt real_zero D ->
  real_lt real_zero eps ->
  real_eq Evidence (real_plus Elbo (real_mult D KLsum)) ->
  real_le real_zero (real_plus KLsum eps) ->
  real_le Elbo (real_plus Evidence (real_mult D eps)).
Proof.
  intros D KLsum Elbo Evidence eps D_pos Heps Hdec Hgibbs.
  (* Weaken D > 0 to D >= 0, then scale. *)
  assert (Hdle : real_le real_zero D).
  { apply (RealSetoid.real_lt_le_iff_req real_zero D). left. exact D_pos. }
  assert (Hm0 : real_le (real_mult D real_zero)
                        (real_mult D (real_plus KLsum eps))).
  { exact (real_le_mult_compat_r D real_zero (real_plus KLsum eps)
             Hdle Hgibbs). }
  assert (Hm1 : real_le real_zero (real_mult D (real_plus KLsum eps))).
  { exact (RealSetoid.real_le_id_l real_zero (real_mult D real_zero)
             (real_mult D (real_plus KLsum eps))
             (real_eq_sym (real_mult D real_zero) real_zero
                (real_mult_zero D)) Hm0). }
  assert (Hscale : real_le real_zero
                     (real_plus (real_mult D KLsum) (real_mult D eps))).
  { exact (RealSetoid.real_le_id_r real_zero
             (real_mult D (real_plus KLsum eps))
             (real_plus (real_mult D KLsum) (real_mult D eps))
             (real_distrib D KLsum eps) Hm1). }
  (* Per-epsilon finish. *)
  apply (RealSetoid.real_le_id_r Elbo
           (real_plus Elbo (real_plus (real_mult D KLsum) (real_mult D eps)))
           (real_plus Evidence (real_mult D eps))).
  - (* Equality face: ELBO + D*(KL + eps) = Evidence + D*eps. *)
    apply (real_eq_trans
             (real_plus Elbo (real_plus (real_mult D KLsum) (real_mult D eps)))
             (real_plus (real_plus Elbo (real_mult D KLsum)) (real_mult D eps))
             (real_plus Evidence (real_mult D eps))).
    + exact (real_plus_assoc Elbo (real_mult D KLsum) (real_mult D eps)).
    + exact (RealSetoid.real_eq_plus_compat
               (real_plus Elbo (real_mult D KLsum)) (real_mult D eps)
               Evidence (real_mult D eps)
               (real_eq_sym Evidence (real_plus Elbo (real_mult D KLsum)) Hdec)
               (real_eq_refl (real_mult D eps))).
  - (* Order face: ELBO <= ELBO + (D*KL + D*eps). *)
    apply (RealSetoid.real_le_id_l Elbo (real_plus Elbo real_zero)
             (real_plus Elbo (real_plus (real_mult D KLsum) (real_mult D eps)))
             (real_eq_sym (real_plus Elbo real_zero) Elbo
                (real_plus_zero Elbo))).
    exact (real_le_plus_compat Elbo Elbo real_zero
             (real_plus (real_mult D KLsum) (real_mult D eps))
             (real_le_refl Elbo) Hscale).
Defined.

(* ============================================================ *)
(* Main statement: per-epsilon Boltzmann lower bound for the ELBO on a      *)
(* concrete list carrier. All premises explicit: normalization of q and     *)
(* of the Boltzmann law (supplied by the caller or by the partition         *)
(* variant below). Assembly: the evidence identity above, then the real     *)
(* Gibbs inequality per epsilon.                                            *)
(* ============================================================ *)

Theorem real_elbo_lower_bound_eps :
  forall (X : Type) (l : list X) (real_base_loss : X -> Real)
    (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : X -> Real) (Hq : forall s : X, real_lt real_zero (q s)),
  real_eq (real_list_sum X q l) real_one ->
  real_eq
    (real_list_sum X
       (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
       l) real_one ->
  forall eps : Real,
  real_lt real_zero eps ->
  real_le
    (real_elbo X (fun f : X -> Real => real_list_sum X f l)
       real_base_loss D q Hq)
    (real_plus
       (real_evidence X (fun f : X -> Real => real_list_sum X f l)
          real_base_loss D D_pos Z_align_r Z_align_r_pos)
       (real_mult D eps)).
Proof.
  intros X l real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq
         Hnormb eps Heps.
  apply (elbo_lower_bound_close_eps D
           (real_list_sum X
              (fun s : X =>
                 real_kl_term (q s)
                   (real_boltzmann_dist_r X real_base_loss D D_pos
                      Z_align_r Z_align_r_pos s)
                   (Hq s)
                   (real_boltzmann_dist_r_pos X real_base_loss D D_pos
                      Z_align_r Z_align_r_pos s))
              l)
           (real_elbo X (fun f : X -> Real => real_list_sum X f l)
              real_base_loss D q Hq)
           (real_evidence X (fun f : X -> Real => real_list_sum X f l)
              real_base_loss D D_pos Z_align_r Z_align_r_pos)
           eps D_pos Heps).
  - (* Evidence identity, instantiated at the list carrier. *)
    exact (real_evidence_kl_decomp X
             (fun f : X -> Real => real_list_sum X f l)
             (fun (f g : X -> Real)
                  (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g l Hfg)
             (fun f g : X -> Real => real_list_sum_add X f g l)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f l)
             real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq
             Hnormq Hnormb).
  - (* Real Gibbs inequality per epsilon. *)
    exact (real_gibbs_inequality_eps X l q
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r
                Z_align_r_pos)
             Hq
             (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r
                Z_align_r_pos)
             Hnormq Hnormb eps Heps).
Defined.

(* ============================================================ *)
(* Partition variant of the ELBO bound: the Boltzmann normalization         *)
(* premise is replaced by the partition condition and resolved in one       *)
(* step by rfep_boltzmann_normalized_real.                                  *)
(* ============================================================ *)

Theorem real_elbo_lower_bound_eps_partition :
  forall (X : Type) (l : list X) (real_base_loss : X -> Real)
    (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : X -> Real) (Hq : forall s : X, real_lt real_zero (q s)),
  real_eq (real_list_sum X q l) real_one ->
  real_eq
    (real_list_sum X
       (fun s : X =>
          real_exp_neg (real_mult (real_inv_pos D D_pos) (real_base_loss s)))
       l) Z_align_r ->
  forall eps : Real,
  real_lt real_zero eps ->
  real_le
    (real_elbo X (fun f : X -> Real => real_list_sum X f l)
       real_base_loss D q Hq)
    (real_plus
       (real_evidence X (fun f : X -> Real => real_list_sum X f l)
          real_base_loss D D_pos Z_align_r Z_align_r_pos)
       (real_mult D eps)).
Proof.
  intros X l real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq
         Hpart eps Heps.
  assert (Hnormb : real_eq
                     (real_list_sum X
                        (real_boltzmann_dist_r X real_base_loss D D_pos
                           Z_align_r Z_align_r_pos) l) real_one).
  { exact (rfep_boltzmann_normalized_real X
             (fun f : X -> Real => real_list_sum X f l)
             (fun (f g : X -> Real)
                  (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g l Hfg)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f l)
             real_base_loss D D_pos Z_align_r Z_align_r_pos Hpart). }
  apply (elbo_lower_bound_close_eps D
           (real_list_sum X
              (fun s : X =>
                 real_kl_term (q s)
                   (real_boltzmann_dist_r X real_base_loss D D_pos
                      Z_align_r Z_align_r_pos s)
                   (Hq s)
                   (real_boltzmann_dist_r_pos X real_base_loss D D_pos
                      Z_align_r Z_align_r_pos s))
              l)
           (real_elbo X (fun f : X -> Real => real_list_sum X f l)
              real_base_loss D q Hq)
           (real_evidence X (fun f : X -> Real => real_list_sum X f l)
              real_base_loss D D_pos Z_align_r Z_align_r_pos)
           eps D_pos Heps).
  - exact (real_evidence_kl_decomp X
             (fun f : X -> Real => real_list_sum X f l)
             (fun (f g : X -> Real)
                  (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g l Hfg)
             (fun f g : X -> Real => real_list_sum_add X f g l)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f l)
             real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq
             Hnormq Hnormb).
  - exact (real_gibbs_inequality_eps X l q
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r
                Z_align_r_pos)
             Hq
             (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r
                Z_align_r_pos)
             Hnormq Hnormb eps Heps).
Defined.

(* ============================================================ *)
(* Section 2: tightness equivalence for the ELBO (Theorem 4.8 shape).       *)
(* Pointwise tangent equation predicate, Set-valued conclusion faces:       *)
(* log(p_b(s) / q(s)) = p_b(s) / q(s) - 1, with positivity of the ratio     *)
(* supplied explicitly.                                                     *)
(* ============================================================ *)

Definition t12_tangent_eq
  (S : Type) (real_base_loss : S -> Real) (D : Real)
  (D_pos : real_lt real_zero D) (Z_align_r : Real)
  (Z_align_r_pos : real_lt real_zero Z_align_r)
  (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s))
  (s : S) :=
  real_eq
    (real_log
       (real_mult (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                  (real_inv_pos (q s) (Hq s)))
       (real_mult_positive
          (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
          (real_inv_pos (q s) (Hq s))
          (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
          (real_inv_pos_pos (q s) (Hq s))))
    (real_plus
       (real_mult (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                  (real_inv_pos (q s) (Hq s)))
       (real_opp real_one)).

(* Tightness core: ELBO(q) = evidence implies KL(q || p_b) = 0.             *)
(* Chain: transport the premise along the evidence identity, giving         *)
(* ELBO = ELBO + D*KL; cancel on the left; cancel the positive factor D.    *)

Lemma t12_tight_kl_zero :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  (forall f g : S -> Real,
    real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
            (real_plus (real_sum_over_S f) (real_sum_over_S g))) ->
  (forall (a : Real) (f : S -> Real),
    real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
            (real_mult a (real_sum_over_S f))) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s)),
  real_eq (real_sum_over_S q) real_one ->
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one ->
  real_eq (real_elbo S real_sum_over_S real_base_loss D q Hq)
          (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos) ->
  real_eq (real_sum_over_S
             (fun s : S => real_kl_term (q s)
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                (Hq s)
                (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
          real_zero.
Proof.
  intros S real_sum_over_S sumf_ext sumf_add sumf_linear
         real_base_loss D D_pos Z_align_r Z_align_r_pos
         q Hq Hnormq Hnormb Htight.
  set (pb := real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (pbpos := real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (KLsum := real_sum_over_S (fun s : S => real_kl_term (q s) (pb s) (Hq s) (pbpos s))).
  assert (Hdec : real_eq (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos)
                         (real_plus (real_elbo S real_sum_over_S real_base_loss D q Hq)
                                    (real_mult D KLsum))).
  { exact (real_evidence_kl_decomp S real_sum_over_S sumf_ext sumf_add sumf_linear
             real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb). }
  (* Transport the tightness premise along the identity. *)
  assert (Hloop : real_eq (real_elbo S real_sum_over_S real_base_loss D q Hq)
                          (real_plus (real_elbo S real_sum_over_S real_base_loss D q Hq)
                                     (real_mult D KLsum))).
  { exact (real_eq_trans (real_elbo S real_sum_over_S real_base_loss D q Hq)
                         (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos)
                         (real_plus (real_elbo S real_sum_over_S real_base_loss D q Hq)
                                    (real_mult D KLsum))
                         Htight Hdec). }
  (* Left cancellation: D*KL = 0. *)
  assert (Hdk : real_eq (real_mult D KLsum) real_zero).
  { apply (real_eq_plus_cancel_l (real_elbo S real_sum_over_S real_base_loss D q Hq)
                                 (real_mult D KLsum) real_zero).
    apply (real_eq_trans
             (real_plus (real_elbo S real_sum_over_S real_base_loss D q Hq)
                        (real_mult D KLsum))
             (real_elbo S real_sum_over_S real_base_loss D q Hq)
             (real_plus (real_elbo S real_sum_over_S real_base_loss D q Hq) real_zero)).
    - exact (real_eq_sym (real_elbo S real_sum_over_S real_base_loss D q Hq)
                         (real_plus (real_elbo S real_sum_over_S real_base_loss D q Hq)
                                    (real_mult D KLsum))
                         Hloop).
    - exact (real_eq_sym (real_plus (real_elbo S real_sum_over_S real_base_loss D q Hq) real_zero)
                         (real_elbo S real_sum_over_S real_base_loss D q Hq)
                         (real_plus_zero (real_elbo S real_sum_over_S real_base_loss D q Hq))). }
  (* Cancel the positive right factor D: KL = 0. *)
  apply (real_eq_mult_cancel_r KLsum real_zero D D_pos).
  apply (real_eq_trans (real_mult KLsum D) real_zero (real_mult real_zero D)).
  - apply (real_eq_trans (real_mult KLsum D) (real_mult D KLsum) real_zero).
    + exact (real_mult_comm KLsum D).
    + exact Hdk.
  - exact (real_eq_trans real_zero (real_mult D real_zero) (real_mult real_zero D)
             (real_eq_sym (real_mult D real_zero) real_zero (real_mult_zero D))
             (real_mult_comm D real_zero)).
Defined.

(* Forward half of the equivalence (abstract carrier): tightness plus the   *)
(* explicit interface premise (KL = 0 implies the pointwise tangent         *)
(* equation) yield pointwise q = p_b.                                       *)
(* Pointwise chain: tangent equation plus the unconditional injectivity of  *)
(* log (log u = u - 1 implies u = 1) gives ratio one; the Gibbs tail chain  *)
(* then yields q s = p_b s.                                                 *)

Theorem t12_elbo_tight_forward :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  (forall f g : S -> Real,
    real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
            (real_plus (real_sum_over_S f) (real_sum_over_S g))) ->
  (forall (a : Real) (f : S -> Real),
    real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
            (real_mult a (real_sum_over_S f))) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s)),
  real_eq (real_sum_over_S q) real_one ->
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one ->
  (* Explicit interface premise (honest carrier interface): KL = 0 implies
     the pointwise tangent equation; on the bool sample carrier it is
     discharged in full by the integral chain below, leaving no residue. *)
  (real_eq (real_sum_over_S
              (fun s : S => real_kl_term (q s)
                 (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                 (Hq s)
                 (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
           real_zero ->
   forall s : S,
     t12_tangent_eq S real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq s) ->
  real_eq (real_elbo S real_sum_over_S real_base_loss D q Hq)
          (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos) ->
  forall s : S,
    real_eq (q s)
            (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s).
Proof.
  intros S real_sum_over_S sumf_ext sumf_add sumf_linear
         real_base_loss D D_pos Z_align_r Z_align_r_pos
         q Hq Hnormq Hnormb Htan0 Htight s.
  set (pb := real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (pbpos := real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  (* Tightness core: KL = 0. *)
  assert (Hkl0 : real_eq (real_sum_over_S
                            (fun s0 : S => real_kl_term (q s0) (pb s0) (Hq s0) (pbpos s0)))
                         real_zero).
  { exact (t12_tight_kl_zero S real_sum_over_S sumf_ext sumf_add sumf_linear
             real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb Htight). }
  (* Tangent equation plus log-injectivity: ratio one. *)
  assert (Hu1 : real_eq (real_mult (pb s) (real_inv_pos (q s) (Hq s))) real_one).
  { apply (t1_log_eq_linear_inject (real_mult (pb s) (real_inv_pos (q s) (Hq s)))
             (real_mult_positive (pb s) (real_inv_pos (q s) (Hq s))
                (pbpos s) (real_inv_pos_pos (q s) (Hq s)))).
    exact (Htan0 Hkl0 s). }
  (* Ratio one implies q s = p_b s (Gibbs tail chain). *)
  apply (real_eq_trans (q s)
           (real_mult (q s) (real_mult (pb s) (real_inv_pos (q s) (Hq s))))
           (pb s)).
  - apply (real_eq_trans (q s) (real_mult (q s) real_one)
             (real_mult (q s) (real_mult (pb s) (real_inv_pos (q s) (Hq s))))).
    + exact (real_eq_sym (real_mult (q s) real_one) (q s) (real_mult_one (q s))).
    + exact (RealSetoid.real_eq_mult_compat (q s) real_one (q s)
               (real_mult (pb s) (real_inv_pos (q s) (Hq s)))
               (real_eq_refl (q s))
               (real_eq_sym (real_mult (pb s) (real_inv_pos (q s) (Hq s))) real_one Hu1)).
  - exact (gibbsd_p_mult_ratio (q s) (pb s) (Hq s)).
Defined.

(* Backward half of the equivalence (abstract carrier, no interface         *)
(* premise): pointwise q = p_b implies free-energy equality by              *)
(* rfep_free_energy_ext_r (extensionality interface only), then negation    *)
(* compatibility gives ELBO(q) = evidence.                                  *)

Theorem t12_elbo_tight_backward :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s)),
  (forall s : S,
     real_eq (q s)
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)) ->
  real_eq (real_elbo S real_sum_over_S real_base_loss D q Hq)
          (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos).
Proof.
  intros S real_sum_over_S sumf_ext real_base_loss D D_pos Z_align_r Z_align_r_pos
         q Hq Hpoint.
  unfold real_elbo, real_evidence.
  apply (RealSetoid.real_eq_opp_compat
           (real_free_energy S real_sum_over_S real_base_loss D q Hq)
           (real_free_energy S real_sum_over_S real_base_loss D
              (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
              (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos))).
  exact (rfep_free_energy_ext_r S real_sum_over_S sumf_ext real_base_loss D q
           (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hq (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hpoint).
Defined.

(* Assembly: the two halves of the tightness equivalence as a product of    *)
(* two Set-valued implication faces (the carrier type S ranges over Type,   *)
(* so the composite is Type-sorted; zero Prop component anywhere).          *)

Theorem t12_elbo_tight :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  (forall f g : S -> Real,
    real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
            (real_plus (real_sum_over_S f) (real_sum_over_S g))) ->
  (forall (a : Real) (f : S -> Real),
    real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
            (real_mult a (real_sum_over_S f))) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s)),
  real_eq (real_sum_over_S q) real_one ->
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one ->
  (real_eq (real_sum_over_S
              (fun s : S => real_kl_term (q s)
                 (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                 (Hq s)
                 (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
           real_zero ->
   forall s : S,
     t12_tangent_eq S real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq s) ->
   prod (real_eq (real_elbo S real_sum_over_S real_base_loss D q Hq)
                (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos)
        -> forall s : S,
             real_eq (q s)
                     (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s))
       ((forall s : S,
           real_eq (q s)
                   (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s))
        -> real_eq (real_elbo S real_sum_over_S real_base_loss D q Hq)
                   (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos)).
Proof.
  intros S real_sum_over_S sumf_ext sumf_add sumf_linear
         real_base_loss D D_pos Z_align_r Z_align_r_pos
         q Hq Hnormq Hnormb Htan0.
  split.
  - exact (t12_elbo_tight_forward S real_sum_over_S sumf_ext sumf_add sumf_linear
             real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb Htan0).
  - exact (t12_elbo_tight_backward S real_sum_over_S sumf_ext
             real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq).
Defined.

(* Bool sample carrier, forward half: the explicit interface premise is     *)
(* discharged in full by the integral Gibbs equality chain (the injectivity *)
(* leg is supplied unconditionally by t1_log_eq_linear_inject), so no       *)
(* interface premise remains beyond the physical ones.                      *)

Theorem t12_elbo_tight_forward_bool :
  forall (real_base_loss : bool -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : bool -> Real) (Hq : forall s : bool, real_lt real_zero (q s)),
  real_eq (real_list_sum bool q [true; false]) real_one ->
  real_eq (real_list_sum bool
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             [true; false]) real_one ->
  real_eq (real_elbo bool (fun f : bool -> Real => real_list_sum bool f [true; false])
             real_base_loss D q Hq)
          (real_evidence bool (fun f : bool -> Real => real_list_sum bool f [true; false])
             real_base_loss D D_pos Z_align_r Z_align_r_pos) ->
  forall s : bool,
    real_eq (q s)
            (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s).
Proof.
  intros real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb Htight s.
  apply (t1_gibbe2_gibbs_equality_bool q
           (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hq
           (real_boltzmann_dist_r_pos bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hnormq Hnormb).
  exact (t12_tight_kl_zero bool
           (fun f : bool -> Real => real_list_sum bool f [true; false])
           (fun (f g : bool -> Real)
                (Hfg : forall s : bool, real_eq (f s) (g s)) =>
              real_list_sum_ext bool f g [true; false] Hfg)
           (fun f g : bool -> Real => real_list_sum_add bool f g [true; false])
           (fun (a : Real) (f : bool -> Real) =>
              real_list_sum_linear bool a f [true; false])
           real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb Htight).
Defined.

(* Bool sample carrier, full equivalence: only the explicit physical        *)
(* premises (pointwise positivity and the two normalizations) remain.       *)

Theorem t12_elbo_tight_bool :
  forall (real_base_loss : bool -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : bool -> Real) (Hq : forall s : bool, real_lt real_zero (q s)),
  real_eq (real_list_sum bool q [true; false]) real_one ->
  real_eq (real_list_sum bool
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             [true; false]) real_one ->
  And (real_eq (real_elbo bool (fun f : bool -> Real => real_list_sum bool f [true; false])
                  real_base_loss D q Hq)
                (real_evidence bool (fun f : bool -> Real => real_list_sum bool f [true; false])
                   real_base_loss D D_pos Z_align_r Z_align_r_pos)
        -> forall s : bool,
             real_eq (q s)
                     (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s))
      ((forall s : bool,
           real_eq (q s)
                   (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s))
        -> real_eq (real_elbo bool (fun f : bool -> Real => real_list_sum bool f [true; false])
                      real_base_loss D q Hq)
                   (real_evidence bool (fun f : bool -> Real => real_list_sum bool f [true; false])
                      real_base_loss D D_pos Z_align_r Z_align_r_pos)).
Proof.
  intros real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb.
  split.
  - exact (t12_elbo_tight_forward_bool real_base_loss D D_pos Z_align_r Z_align_r_pos
             q Hq Hnormq Hnormb).
  - intros Hpoint.
    exact (t12_elbo_tight_backward bool
             (fun f : bool -> Real => real_list_sum bool f [true; false])
             (fun (f g : bool -> Real)
                  (Hfg : forall s : bool, real_eq (f s) (g s)) =>
                real_list_sum_ext bool f g [true; false] Hfg)
             real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hpoint).
Defined.

(* ============================================================ *)
(* Section 3: strict separation for the ELBO.                               *)
(* Negation flip: F[p_b] < F[q] implies ELBO(q) < evidence, since           *)
(* ELBO(q) = -F[q] and evidence = -F[p_b] and negation reverses strict      *)
(* order.                                                                   *)
(* ============================================================ *)

Lemma t33_elbo_strict_of_fe_strict :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real)
    (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s)),
  real_lt (real_free_energy S real_sum_over_S real_base_loss D
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          (real_free_energy S real_sum_over_S real_base_loss D q Hq) ->
  real_lt (real_elbo S real_sum_over_S real_base_loss D q Hq)
          (real_evidence S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos).
Proof.
  intros S real_sum_over_S real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hfs.
  unfold real_elbo, real_evidence.
  exact (real_opp_lt_compat
           (real_free_energy S real_sum_over_S real_base_loss D
              (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
              (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos))
           (real_free_energy S real_sum_over_S real_base_loss D q Hq)
           Hfs).
Defined.

(* Strict tail chain on the list carrier: KL > 0 implies F[p_b] < F[q].     *)
(* Five steps, the D factor carried verbatim: canonical decomposition,      *)
(* D > 0 times KL > 0, additive translation, right-zero simplification,     *)
(* transport along the decomposition.                                       *)

Lemma t33_fe_strict_of_kl_pos :
  forall (X : Type) (L : list X)
    (real_base_loss : X -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : X -> Real) (Hq : forall s : X, real_lt real_zero (q s)),
  real_eq (real_list_sum X q L) real_one ->
  real_eq (real_list_sum X
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos) L)
          real_one ->
  real_lt real_zero
    (real_list_sum X
       (fun s : X => real_kl_term (q s)
          (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s)
          (Hq s)
          (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos s))
       L) ->
  real_lt (real_free_energy X
             (fun f : X -> Real => real_list_sum X f L) real_base_loss D
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos))
          (real_free_energy X
             (fun f : X -> Real => real_list_sum X f L) real_base_loss D q Hq).
Proof.
  intros X L real_base_loss D D_pos Z_align_r Z_align_r_pos
         q Hq Hnormq Hnormb Hkl.
  set (pb := real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (pbpos := real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (sumf := fun f : X -> Real => real_list_sum X f L).
  set (KLsum := real_list_sum X (fun s : X => real_kl_term (q s) (pb s) (Hq s) (pbpos s)) L).
  set (Fq := real_free_energy X sumf real_base_loss D q Hq).
  set (Fb := real_free_energy X sumf real_base_loss D pb pbpos).
  (* Step 1: canonical decomposition F[q] = F[p_b] + D*KL. *)
  assert (Hdec : real_eq Fq (real_plus Fb (real_mult D KLsum))).
  { exact (real_kl_decomp_full_canon X sumf
             (fun (f g : X -> Real)
                  (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g L Hfg)
             (fun f g : X -> Real => real_list_sum_add X f g L)
             (fun (a : Real) (f : X -> Real) => real_list_sum_linear X a f L)
             real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb). }
  (* Step 2: D*KL > 0 (D > 0 and KL > 0). *)
  assert (HdK : real_lt real_zero (real_mult D KLsum)).
  { exact (real_mult_pos_compat D KLsum D_pos Hkl). }
  (* Step 3: additive translation. *)
  assert (Hshift : real_lt (real_plus Fb real_zero) (real_plus Fb (real_mult D KLsum))).
  { exact (real_lt_plus_translate Fb real_zero (real_mult D KLsum) HdK). }
  (* Step 4: right-zero simplification. *)
  assert (Hcore : real_lt Fb (real_plus Fb (real_mult D KLsum))).
  { exact (RealSetoid.real_lt_compat (real_plus Fb real_zero) Fb
             (real_plus Fb (real_mult D KLsum)) (real_plus Fb (real_mult D KLsum))
             (real_plus_zero Fb)
             (real_eq_refl (real_plus Fb (real_mult D KLsum)))
             Hshift). }
  (* Step 5: transport along the decomposition. *)
  exact (RealSetoid.real_lt_compat Fb Fb
           (real_plus Fb (real_mult D KLsum)) Fq
           (real_eq_refl Fb)
           (real_eq_sym Fq (real_plus Fb (real_mult D KLsum)) Hdec)
           Hcore).
Defined.

(* Strict bound into the ELBO face: the strict free-energy gap above, then  *)
(* the negation flip.                                                       *)

Lemma t33_elbo_strict_of_kl_pos :
  forall (X : Type) (L : list X)
    (real_base_loss : X -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : X -> Real) (Hq : forall s : X, real_lt real_zero (q s)),
  real_eq (real_list_sum X q L) real_one ->
  real_eq (real_list_sum X
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos) L)
          real_one ->
  real_lt real_zero
    (real_list_sum X
       (fun s : X => real_kl_term (q s)
          (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s)
          (Hq s)
          (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos s))
       L) ->
  real_lt (real_elbo X (fun f : X -> Real => real_list_sum X f L) real_base_loss D q Hq)
          (real_evidence X (fun f : X -> Real => real_list_sum X f L) real_base_loss D
             D_pos Z_align_r Z_align_r_pos).
Proof.
  intros X L real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb Hkl.
  apply (t33_elbo_strict_of_fe_strict X
           (fun f : X -> Real => real_list_sum X f L) real_base_loss D D_pos
           Z_align_r Z_align_r_pos q Hq).
  exact (t33_fe_strict_of_kl_pos X L real_base_loss D D_pos Z_align_r Z_align_r_pos
           q Hq Hnormq Hnormb Hkl).
Defined.

(* One-sided comparison version: pointwise q <= p_b on the three list       *)
(* segments, with strict separation at the marked state s0, imply the       *)
(* strict KL positivity (klst_kl_sum_strict, reference law taken in the     *)
(* same orientation, no swap), hence the strict ELBO bound.                 *)

Theorem t33_elbo_strict_divergence_le :
  forall (X : Type) (l1 : list X) (s0 : X) (l2 : list X)
    (real_base_loss : X -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : X -> Real) (Hq : forall s : X, real_lt real_zero (q s)),
  real_eq (real_list_sum X q (l1 ++ s0 :: l2)) real_one ->
  real_eq (real_list_sum X
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (l1 ++ s0 :: l2)) real_one ->
  (forall s : X, real_le (q s)
                   (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s)) ->
  real_lt (q s0)
    (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s0) ->
  real_lt (real_elbo X (fun f : X -> Real => real_list_sum X f (l1 ++ s0 :: l2))
             real_base_loss D q Hq)
          (real_evidence X (fun f : X -> Real => real_list_sum X f (l1 ++ s0 :: l2))
             real_base_loss D D_pos Z_align_r Z_align_r_pos).
Proof.
  intros X l1 s0 l2 real_base_loss D D_pos Z_align_r Z_align_r_pos
         q Hq Hnormq Hnormb Hpq Hdiv.
  apply (t33_elbo_strict_of_kl_pos X (l1 ++ s0 :: l2) real_base_loss D D_pos
           Z_align_r Z_align_r_pos q Hq Hnormq Hnormb).
  exact (klst_kl_sum_strict X l1 s0 l2 q
           (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hq
           (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hpq Hnormq Hnormb Hdiv).
Defined.

(* Two-sided witness version: pointwise comparability in either direction   *)
(* (Set-layer Or, honest interface) plus an explicit strict divergence      *)
(* witness at s0 in either direction (Set-layer Or) give strict KL          *)
(* positivity (klst_kl_energy_nonconst), hence the strict ELBO bound.       *)

Theorem t33_elbo_strict_divergence :
  forall (X : Type) (l1 : list X) (s0 : X) (l2 : list X)
    (real_base_loss : X -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : X -> Real) (Hq : forall s : X, real_lt real_zero (q s)),
  real_eq (real_list_sum X q (l1 ++ s0 :: l2)) real_one ->
  real_eq (real_list_sum X
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (l1 ++ s0 :: l2)) real_one ->
  (* Pointwise two-sided comparability (honest interface: the equivariant
     form is not provable intuitionistically, so an explicit witness is
     taken as input). *)
  (forall s : X,
     Or (real_le (q s)
                   (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s))
        (real_le (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                 (q s))) ->
  (* Explicit divergence witness at s0, in either direction. *)
  (Or (real_lt (q s0)
               (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s0))
      (real_lt (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s0)
               (q s0))) ->
  real_lt (real_elbo X (fun f : X -> Real => real_list_sum X f (l1 ++ s0 :: l2))
             real_base_loss D q Hq)
          (real_evidence X (fun f : X -> Real => real_list_sum X f (l1 ++ s0 :: l2))
             real_base_loss D D_pos Z_align_r Z_align_r_pos).
Proof.
  intros X l1 s0 l2 real_base_loss D D_pos Z_align_r Z_align_r_pos
         q Hq Hnormq Hnormb Hpq Hdiv.
  apply (t33_elbo_strict_of_kl_pos X (l1 ++ s0 :: l2) real_base_loss D D_pos
           Z_align_r Z_align_r_pos q Hq Hnormq Hnormb).
  exact (klst_kl_energy_nonconst X l1 s0 l2 q
           (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hq
           (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hpq Hnormq Hnormb Hdiv).
Defined.

(* Bool sample carrier instance of the two-sided version (s0 = true,        *)
(* l1 = [], l2 = [false]).                                                  *)

Theorem t33_elbo_strict_divergence_bool :
  forall (real_base_loss : bool -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : bool -> Real) (Hq : forall s : bool, real_lt real_zero (q s)),
  real_eq (real_list_sum bool q [true; false]) real_one ->
  real_eq (real_list_sum bool
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             [true; false]) real_one ->
  (forall s : bool,
     Or (real_le (q s)
                   (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s))
        (real_le (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                 (q s))) ->
  (Or (real_lt (q true)
               (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos true))
      (real_lt (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos true)
               (q true))) ->
  real_lt (real_elbo bool (fun f : bool -> Real => real_list_sum bool f [true; false])
             real_base_loss D q Hq)
          (real_evidence bool (fun f : bool -> Real => real_list_sum bool f [true; false])
             real_base_loss D D_pos Z_align_r Z_align_r_pos).
Proof.
  intros real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb Hpq Hdiv.
  exact (t33_elbo_strict_divergence bool [] true [false] real_base_loss D D_pos
           Z_align_r Z_align_r_pos q Hq Hnormq Hnormb Hpq Hdiv).
Defined.

(* Boundary assembly on the bool sample carrier as a Set-layer conjunction: *)
(* (a) pointwise q = p_b implies tightness (extensionality plus negation    *)
(*     compatibility, one flip);                                            *)
(* (b) the strict divergence branch above.                                  *)

Theorem t33_elbo_boundary_bool :
  forall (real_base_loss : bool -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (q : bool -> Real) (Hq : forall s : bool, real_lt real_zero (q s)),
  real_eq (real_list_sum bool q [true; false]) real_one ->
  real_eq (real_list_sum bool
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             [true; false]) real_one ->
  And ((forall s : bool,
           real_eq (q s)
                   (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s))
        -> real_eq (real_elbo bool
                      (fun f : bool -> Real => real_list_sum bool f [true; false])
                      real_base_loss D q Hq)
                   (real_evidence bool
                      (fun f : bool -> Real => real_list_sum bool f [true; false])
                      real_base_loss D D_pos Z_align_r Z_align_r_pos))
      ((forall s : bool,
           Or (real_le (q s)
                         (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s))
              (real_le (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                       (q s)))
        -> (Or (real_lt (q true)
                        (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos true))
               (real_lt (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos true)
                        (q true)))
        -> real_lt (real_elbo bool
                      (fun f : bool -> Real => real_list_sum bool f [true; false])
                      real_base_loss D q Hq)
                   (real_evidence bool
                      (fun f : bool -> Real => real_list_sum bool f [true; false])
                      real_base_loss D D_pos Z_align_r Z_align_r_pos)).
Proof.
  intros real_base_loss D D_pos Z_align_r Z_align_r_pos q Hq Hnormq Hnormb.
  split.
  - (* Branch (a): pointwise equality implies tightness. *)
    intros Hpoint.
    unfold real_elbo, real_evidence.
    apply (RealSetoid.real_eq_opp_compat
             (real_free_energy bool
                (fun f : bool -> Real => real_list_sum bool f [true; false])
                real_base_loss D q Hq)
             (real_free_energy bool
                (fun f : bool -> Real => real_list_sum bool f [true; false])
                real_base_loss D
                (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
                (real_boltzmann_dist_r_pos bool real_base_loss D D_pos Z_align_r
                   Z_align_r_pos))).
    exact (rfep_free_energy_ext_r bool
             (fun f : bool -> Real => real_list_sum bool f [true; false])
             (fun (f g : bool -> Real)
                  (Hfg : forall s : bool, real_eq (f s) (g s)) =>
                real_list_sum_ext bool f g [true; false] Hfg)
             real_base_loss D q
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             Hq
             (real_boltzmann_dist_r_pos bool real_base_loss D D_pos Z_align_r
                Z_align_r_pos)
             Hpoint).
  - (* Branch (b): the strict divergence branch. *)
    exact (t33_elbo_strict_divergence_bool real_base_loss D D_pos
             Z_align_r Z_align_r_pos q Hq Hnormq Hnormb).
Defined.

(* ============================================================ *)
(* Section 4: Boltzmann minimality of the free energy, per epsilon.         *)
(* Generic finishing machine (order algebra only):                          *)
(*   0 < eps, F[p] = F[p_b] + D*KL, 0 <= KL + eps imply                     *)
(*   F[p_b] <= F[p] + D*eps.                                                *)
(* Proof: scale 0 <= KL + eps by D > 0, then transport F[p] + D*eps along   *)
(* the decomposition to F[p_b] + D*(KL + eps), add order compatibly and     *)
(* annihilate the zero term.                                                *)
(* ============================================================ *)

Lemma min_free_energy_close_eps :
  forall (D KLsum Fp Fb eps : Real),
  real_lt real_zero D ->
  real_lt real_zero eps ->
  real_eq Fp (real_plus Fb (real_mult D KLsum)) ->
  real_le real_zero (real_plus KLsum eps) ->
  real_le Fb (real_plus Fp (real_mult D eps)).
Proof.
  intros D KLsum Fp Fb eps D_pos Heps Hdec Hgibbs.
  (* Weaken D > 0 to D >= 0, then scale. *)
  assert (Hdle : real_le real_zero D).
  { apply (RealSetoid.real_lt_le_iff_req real_zero D). left. exact D_pos. }
  assert (Hm0 : real_le (real_mult D real_zero)
                        (real_mult D (real_plus KLsum eps))).
  { exact (real_le_mult_compat_r D real_zero (real_plus KLsum eps)
             Hdle Hgibbs). }
  assert (Hm1 : real_le real_zero (real_mult D (real_plus KLsum eps))).
  { exact (RealSetoid.real_le_id_l real_zero (real_mult D real_zero)
             (real_mult D (real_plus KLsum eps))
             (real_eq_sym (real_mult D real_zero) real_zero
                (real_mult_zero D)) Hm0). }
  assert (Hscale : real_le real_zero
                     (real_plus (real_mult D KLsum) (real_mult D eps))).
  { exact (RealSetoid.real_le_id_r real_zero
             (real_mult D (real_plus KLsum eps))
             (real_plus (real_mult D KLsum) (real_mult D eps))
             (real_distrib D KLsum eps) Hm1). }
  (* Per-epsilon finish. *)
  apply (RealSetoid.real_le_id_r Fb
           (real_plus Fb (real_plus (real_mult D KLsum) (real_mult D eps)))
           (real_plus Fp (real_mult D eps))).
  - (* Equality face: F[p_b] + D*(KL + eps) = F[p] + D*eps. *)
    apply (real_eq_trans
             (real_plus Fb (real_plus (real_mult D KLsum) (real_mult D eps)))
             (real_plus (real_plus Fb (real_mult D KLsum)) (real_mult D eps))
             (real_plus Fp (real_mult D eps))).
    + exact (real_plus_assoc Fb (real_mult D KLsum) (real_mult D eps)).
    + exact (real_eq_sym (real_plus Fp (real_mult D eps))
               (real_plus (real_plus Fb (real_mult D KLsum))
                          (real_mult D eps))
               (RealSetoid.real_eq_plus_compat Fp (real_mult D eps)
                  (real_plus Fb (real_mult D KLsum)) (real_mult D eps)
                  Hdec (real_eq_refl (real_mult D eps)))).
  - (* Order face: F[p_b] <= F[p_b] + (D*KL + D*eps). *)
    apply (RealSetoid.real_le_id_l Fb (real_plus Fb real_zero)
             (real_plus Fb (real_plus (real_mult D KLsum) (real_mult D eps)))
             (real_eq_sym (real_plus Fb real_zero) Fb
                (real_plus_zero Fb))).
    exact (real_le_plus_compat Fb Fb real_zero
             (real_plus (real_mult D KLsum) (real_mult D eps))
             (real_le_refl Fb) Hscale).
Defined.

(* Main statement: per-epsilon Boltzmann minimality of the free energy on   *)
(* a concrete list carrier, with all premises explicit (normalization of p  *)
(* and of the Boltzmann law). Assembly: the canonical decomposition         *)
(* instantiated at the list carrier, then the real Gibbs inequality per     *)
(* epsilon.                                                                 *)

Theorem min_free_energy_is_boltzmann_eps :
  forall (X : Type) (l : list X) (real_base_loss : X -> Real)
    (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)),
  real_eq (real_list_sum X p l) real_one ->
  real_eq
    (real_list_sum X
       (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
       l) real_one ->
  forall eps : Real,
  real_lt real_zero eps ->
  real_le
    (real_free_energy X (fun f : X -> Real => real_list_sum X f l)
       real_base_loss D
       (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
       (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r
          Z_align_r_pos))
    (real_plus
       (real_free_energy X (fun f : X -> Real => real_list_sum X f l)
          real_base_loss D p Hp)
       (real_mult D eps)).
Proof.
  intros X l real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp Hnormp
         Hnormb eps Heps.
  apply (min_free_energy_close_eps D
           (real_list_sum X
              (fun s : X =>
                 real_kl_term (p s)
                   (real_boltzmann_dist_r X real_base_loss D D_pos
                      Z_align_r Z_align_r_pos s)
                   (Hp s)
                   (real_boltzmann_dist_r_pos X real_base_loss D D_pos
                      Z_align_r Z_align_r_pos s))
              l)
           (real_free_energy X (fun f : X -> Real => real_list_sum X f l)
              real_base_loss D p Hp)
           (real_free_energy X (fun f : X -> Real => real_list_sum X f l)
              real_base_loss D
              (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r
                 Z_align_r_pos)
              (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r
                 Z_align_r_pos))
           eps D_pos Heps).
  - (* Canonical decomposition at the list carrier. *)
    exact (real_kl_decomp_full_canon X
             (fun f : X -> Real => real_list_sum X f l)
             (fun (f g : X -> Real)
                  (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g l Hfg)
             (fun f g : X -> Real => real_list_sum_add X f g l)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f l)
             real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp
             Hnormp Hnormb).
  - (* Real Gibbs inequality per epsilon. *)
    exact (real_gibbs_inequality_eps X l p
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r
                Z_align_r_pos)
             Hp
             (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r
                Z_align_r_pos)
             Hnormp Hnormb eps Heps).
Defined.

(* Partition variant: the Boltzmann normalization premise is replaced by    *)
(* the partition condition and resolved in one step by                      *)
(* rfep_boltzmann_normalized_real; the Gibbs leg is unchanged.              *)

Theorem min_free_energy_is_boltzmann_eps_partition :
  forall (X : Type) (l : list X) (real_base_loss : X -> Real)
    (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)),
  real_eq (real_list_sum X p l) real_one ->
  real_eq
    (real_list_sum X
       (fun s : X =>
          real_exp_neg (real_mult (real_inv_pos D D_pos) (real_base_loss s)))
       l) Z_align_r ->
  forall eps : Real,
  real_lt real_zero eps ->
  real_le
    (real_free_energy X (fun f : X -> Real => real_list_sum X f l)
       real_base_loss D
       (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
       (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r
          Z_align_r_pos))
    (real_plus
       (real_free_energy X (fun f : X -> Real => real_list_sum X f l)
          real_base_loss D p Hp)
       (real_mult D eps)).
Proof.
  intros X l real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp Hnormp
         Hpart eps Heps.
  assert (Hnormb : real_eq
                     (real_list_sum X
                        (real_boltzmann_dist_r X real_base_loss D D_pos
                           Z_align_r Z_align_r_pos) l) real_one).
  { exact (rfep_boltzmann_normalized_real X
             (fun f : X -> Real => real_list_sum X f l)
             (fun (f g : X -> Real)
                  (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g l Hfg)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f l)
             real_base_loss D D_pos Z_align_r Z_align_r_pos Hpart). }
  apply (min_free_energy_close_eps D
           (real_list_sum X
              (fun s : X =>
                 real_kl_term (p s)
                   (real_boltzmann_dist_r X real_base_loss D D_pos
                      Z_align_r Z_align_r_pos s)
                   (Hp s)
                   (real_boltzmann_dist_r_pos X real_base_loss D D_pos
                      Z_align_r Z_align_r_pos s))
              l)
           (real_free_energy X (fun f : X -> Real => real_list_sum X f l)
              real_base_loss D p Hp)
           (real_free_energy X (fun f : X -> Real => real_list_sum X f l)
              real_base_loss D
              (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r
                 Z_align_r_pos)
              (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r
                 Z_align_r_pos))
           eps D_pos Heps).
  - exact (real_kl_decomp_full_canon_partition X
             (fun f : X -> Real => real_list_sum X f l)
             (fun (f g : X -> Real)
                  (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g l Hfg)
             (fun f g : X -> Real => real_list_sum_add X f g l)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f l)
             real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp
             Hnormp Hpart).
  - exact (real_gibbs_inequality_eps X l p
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r
                Z_align_r_pos)
             Hp
             (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r
                Z_align_r_pos)
             Hnormp Hnormb eps Heps).
Defined.

(* ============================================================ *)
(* Section 5: uniqueness of the free-energy equation.                       *)
(* Pointwise tangent equation predicate (Set-valued conclusion faces):      *)
(* log(p_b(s) / p(s)) = p_b(s) / p(s) - 1, with positivity of the ratio     *)
(* supplied explicitly.                                                     *)
(* ============================================================ *)

Definition t15_tangent_eq
  (S : Type) (real_base_loss : S -> Real) (D : Real)
  (D_pos : real_lt real_zero D) (Z_align_r : Real)
  (Z_align_r_pos : real_lt real_zero Z_align_r)
  (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s))
  (s : S) :=
  real_eq
    (real_log
       (real_mult (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                  (real_inv_pos (p s) (Hp s)))
       (real_mult_positive
          (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
          (real_inv_pos (p s) (Hp s))
          (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
          (real_inv_pos_pos (p s) (Hp s))))
    (real_plus
       (real_mult (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                  (real_inv_pos (p s) (Hp s)))
       (real_opp real_one)).

(* Equality core: F[p] = F[p_b] implies KL(p || p_b) = 0.                   *)
(* Chain: transport the free-energy equality along the canonical            *)
(* decomposition, giving F[p_b] = F[p_b] + D*KL; cancel on the left;        *)
(* cancel the positive factor D.                                            *)

Lemma t15_fe_eq_kl_zero :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  (forall f g : S -> Real,
    real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
            (real_plus (real_sum_over_S f) (real_sum_over_S g))) ->
  (forall (a : Real) (f : S -> Real),
    real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
            (real_mult a (real_sum_over_S f))) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
  real_eq (real_sum_over_S p) real_one ->
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one ->
  real_eq (real_free_energy S real_sum_over_S real_base_loss D p Hp)
          (real_free_energy S real_sum_over_S real_base_loss D
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos)) ->
  real_eq (real_sum_over_S
             (fun s : S => real_kl_term (p s)
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                (Hp s)
                (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
          real_zero.
Proof.
  intros S real_sum_over_S sumf_ext sumf_add sumf_linear
         real_base_loss D D_pos Z_align_r Z_align_r_pos
         p Hp Hnormp Hnormb Feq.
  set (pb := real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (pbpos := real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (KLsum := real_sum_over_S (fun s : S => real_kl_term (p s) (pb s) (Hp s) (pbpos s))).
  set (Fp := real_free_energy S real_sum_over_S real_base_loss D p Hp).
  set (Fb := real_free_energy S real_sum_over_S real_base_loss D pb pbpos).
  (* Step 1: canonical decomposition F[p] = F[p_b] + D*KL. *)
  assert (Hdec : real_eq Fp (real_plus Fb (real_mult D KLsum))).
  { exact (real_kl_decomp_full_canon S real_sum_over_S sumf_ext sumf_add sumf_linear
             real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp Hnormp Hnormb). }
  (* Step 2: transport the equality along the decomposition. *)
  assert (Hloop : real_eq Fb (real_plus Fb (real_mult D KLsum))).
  { exact (real_eq_trans Fb Fp (real_plus Fb (real_mult D KLsum))
             (real_eq_sym Fp Fb Feq) Hdec). }
  (* Step 3: left cancellation: D*KL = 0. *)
  assert (Hdk : real_eq (real_mult D KLsum) real_zero).
  { apply (real_eq_plus_cancel_l Fb (real_mult D KLsum) real_zero).
    apply (real_eq_trans (real_plus Fb (real_mult D KLsum)) Fb (real_plus Fb real_zero)).
    - exact (real_eq_sym Fb (real_plus Fb (real_mult D KLsum)) Hloop).
    - exact (real_eq_sym (real_plus Fb real_zero) Fb (real_plus_zero Fb)). }
  (* Step 4: cancel the positive right factor D: KL = 0. *)
  apply (real_eq_mult_cancel_r KLsum real_zero D D_pos).
  apply (real_eq_trans (real_mult KLsum D) real_zero (real_mult real_zero D)).
  - apply (real_eq_trans (real_mult KLsum D) (real_mult D KLsum) real_zero).
    + exact (real_mult_comm KLsum D).
    + exact Hdk.
  - exact (real_eq_trans real_zero (real_mult D real_zero) (real_mult real_zero D)
             (real_eq_sym (real_mult D real_zero) real_zero (real_mult_zero D))
             (real_mult_comm D real_zero)).
Defined.

(* Reachable form (a), gibbs-style explicit premise shape (abstract         *)
(* carrier): F[p] = F[p_b] (hence KL = 0 by the equality core) plus the     *)
(* explicit interface premise (KL = 0 implies the pointwise tangent         *)
(* equation) give pointwise p = p_b.                                        *)
(* Pointwise chain: tangent equation plus the unconditional injectivity of  *)
(* log (log u = u - 1 implies u = 1) give ratio one; the Gibbs tail chain   *)
(* then yields p s = p_b s.                                                 *)

Theorem t15_fe_eq_unique_explicit :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  (forall f g : S -> Real,
    real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
            (real_plus (real_sum_over_S f) (real_sum_over_S g))) ->
  (forall (a : Real) (f : S -> Real),
    real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
            (real_mult a (real_sum_over_S f))) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
  real_eq (real_sum_over_S p) real_one ->
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one ->
  (* Explicit interface premise (honest carrier interface): KL = 0 implies
     the pointwise tangent equation; on the bool sample carrier it is
     discharged in full by the integral chain below, leaving no residue. *)
  (real_eq (real_sum_over_S
              (fun s : S => real_kl_term (p s)
                 (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                 (Hp s)
                 (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
           real_zero ->
   forall s : S,
     t15_tangent_eq S real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp s) ->
  real_eq (real_free_energy S real_sum_over_S real_base_loss D p Hp)
          (real_free_energy S real_sum_over_S real_base_loss D
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos)) ->
  forall s : S,
    real_eq (p s)
            (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s).
Proof.
  intros S real_sum_over_S sumf_ext sumf_add sumf_linear
         real_base_loss D D_pos Z_align_r Z_align_r_pos
         p Hp Hnormp Hnormb Htan0 Feq s.
  set (pb := real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (pbpos := real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  (* Equality core: KL = 0. *)
  assert (Hkl0 : real_eq (real_sum_over_S
                            (fun s0 : S => real_kl_term (p s0) (pb s0) (Hp s0) (pbpos s0)))
                         real_zero).
  { exact (t15_fe_eq_kl_zero S real_sum_over_S sumf_ext sumf_add sumf_linear
             real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp Hnormp Hnormb Feq). }
  (* Tangent equation plus log-injectivity: ratio one. *)
  assert (Hu1 : real_eq (real_mult (pb s) (real_inv_pos (p s) (Hp s))) real_one).
  { apply (t1_log_eq_linear_inject (real_mult (pb s) (real_inv_pos (p s) (Hp s)))
             (real_mult_positive (pb s) (real_inv_pos (p s) (Hp s))
                (pbpos s) (real_inv_pos_pos (p s) (Hp s)))).
    exact (Htan0 Hkl0 s). }
  (* Ratio one implies p s = p_b s (Gibbs tail chain). *)
  apply (real_eq_trans (p s)
           (real_mult (p s) (real_mult (pb s) (real_inv_pos (p s) (Hp s))))
           (pb s)).
  - apply (real_eq_trans (p s) (real_mult (p s) real_one)
             (real_mult (p s) (real_mult (pb s) (real_inv_pos (p s) (Hp s))))).
    + exact (real_eq_sym (real_mult (p s) real_one) (p s) (real_mult_one (p s))).
    + exact (RealSetoid.real_eq_mult_compat (p s) real_one (p s)
               (real_mult (pb s) (real_inv_pos (p s) (Hp s)))
               (real_eq_refl (p s))
               (real_eq_sym (real_mult (pb s) (real_inv_pos (p s) (Hp s))) real_one Hu1)).
  - exact (gibbsd_p_mult_ratio (p s) (pb s) (Hp s)).
Defined.

(* Reachable form (a) on the bool sample carrier: the explicit interface    *)
(* premise is discharged in full by the integral Gibbs equality chain (the  *)
(* injectivity leg is supplied unconditionally by t1_log_eq_linear_inject), *)
(* so no interface premise remains beyond the physical ones.                *)

Theorem t15_fe_eq_unique_bool :
  forall (real_base_loss : bool -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
  real_eq (real_list_sum bool p [true; false]) real_one ->
  real_eq (real_list_sum bool
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             [true; false]) real_one ->
  real_eq (real_free_energy bool
             (fun f : bool -> Real => real_list_sum bool f [true; false])
             real_base_loss D p Hp)
          (real_free_energy bool
             (fun f : bool -> Real => real_list_sum bool f [true; false])
             real_base_loss D
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (real_boltzmann_dist_r_pos bool real_base_loss D D_pos Z_align_r Z_align_r_pos)) ->
  forall s : bool,
    real_eq (p s)
            (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s).
Proof.
  intros real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp Hnormp Hnormb Feq s.
  apply (t1_gibbe2_gibbs_equality_bool p
           (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hp
           (real_boltzmann_dist_r_pos bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hnormp Hnormb).
  exact (t15_fe_eq_kl_zero bool
           (fun f : bool -> Real => real_list_sum bool f [true; false])
           (fun (f g : bool -> Real)
                (Hfg : forall s : bool, real_eq (f s) (g s)) =>
              real_list_sum_ext bool f g [true; false] Hfg)
           (fun f g : bool -> Real => real_list_sum_add bool f g [true; false])
           (fun (a : Real) (f : bool -> Real) =>
              real_list_sum_linear bool a f [true; false])
           real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp Hnormp Hnormb Feq).
Defined.

(* Strict tail chain on the list carrier: KL > 0 implies F[p_b] < F[p].     *)
(* Chain: D*KL > 0 (positive-factor compatibility), additive translation,   *)
(* then two transport hops under strict-order compatibility with equality.  *)
(* The accounting F[p] - F[p_b] = D*KL is carried verbatim by the           *)
(* canonical decomposition (the D factor is not absorbed).                  *)

Lemma t15_fe_strict_of_kl_pos :
  forall (X : Type) (L : list X)
    (real_base_loss : X -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)),
  real_eq (real_list_sum X p L) real_one ->
  real_eq (real_list_sum X
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos) L)
          real_one ->
  real_lt real_zero
    (real_list_sum X
       (fun s : X => real_kl_term (p s)
          (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s)
          (Hp s)
          (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos s))
       L) ->
  real_lt (real_free_energy X
             (fun f : X -> Real => real_list_sum X f L) real_base_loss D
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos))
          (real_free_energy X
             (fun f : X -> Real => real_list_sum X f L) real_base_loss D p Hp).
Proof.
  intros X L real_base_loss D D_pos Z_align_r Z_align_r_pos
         p Hp Hnormp Hnormb Hkl.
  set (pb := real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (pbpos := real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (sumf := fun f : X -> Real => real_list_sum X f L).
  set (KLsum := real_list_sum X (fun s : X => real_kl_term (p s) (pb s) (Hp s) (pbpos s)) L).
  set (Fp := real_free_energy X sumf real_base_loss D p Hp).
  set (Fb := real_free_energy X sumf real_base_loss D pb pbpos).
  (* Step 1: canonical decomposition F[p] = F[p_b] + D*KL. *)
  assert (Hdec : real_eq Fp (real_plus Fb (real_mult D KLsum))).
  { exact (real_kl_decomp_full_canon X sumf
             (fun (f g : X -> Real)
                  (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g L Hfg)
             (fun f g : X -> Real => real_list_sum_add X f g L)
             (fun (a : Real) (f : X -> Real) => real_list_sum_linear X a f L)
             real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp Hnormp Hnormb). }
  (* Step 2: D*KL > 0 (D > 0 and KL > 0). *)
  assert (HdK : real_lt real_zero (real_mult D KLsum)).
  { exact (real_mult_pos_compat D KLsum D_pos Hkl). }
  (* Step 3: additive translation. *)
  assert (Hshift : real_lt (real_plus Fb real_zero) (real_plus Fb (real_mult D KLsum))).
  { exact (real_lt_plus_translate Fb real_zero (real_mult D KLsum) HdK). }
  (* Step 4: right-zero simplification. *)
  assert (Hcore : real_lt Fb (real_plus Fb (real_mult D KLsum))).
  { exact (RealSetoid.real_lt_compat (real_plus Fb real_zero) Fb
             (real_plus Fb (real_mult D KLsum)) (real_plus Fb (real_mult D KLsum))
             (real_plus_zero Fb)
             (real_eq_refl (real_plus Fb (real_mult D KLsum)))
             Hshift). }
  (* Step 5: transport along the decomposition. *)
  exact (RealSetoid.real_lt_compat Fb Fb
           (real_plus Fb (real_mult D KLsum)) Fp
           (real_eq_refl Fb)
           (real_eq_sym Fp (real_plus Fb (real_mult D KLsum)) Hdec)
           Hcore).
Defined.

(* Reachable form (b), one-sided comparison: pointwise p <= p_b with strict *)
(* separation at the marked state s0 give strict KL positivity              *)
(* (klst_kl_sum_strict), hence the strict free-energy gap.                  *)

Theorem t15_fe_strict_divergence_le :
  forall (X : Type) (l1 : list X) (s0 : X) (l2 : list X)
    (real_base_loss : X -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)),
  real_eq (real_list_sum X p (l1 ++ s0 :: l2)) real_one ->
  real_eq (real_list_sum X
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (l1 ++ s0 :: l2)) real_one ->
  (forall s : X, real_le (p s)
                   (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s)) ->
  real_lt (p s0)
    (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s0) ->
  real_lt (real_free_energy X
             (fun f : X -> Real => real_list_sum X f (l1 ++ s0 :: l2)) real_base_loss D
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos))
          (real_free_energy X
             (fun f : X -> Real => real_list_sum X f (l1 ++ s0 :: l2)) real_base_loss D p Hp).
Proof.
  intros X l1 s0 l2 real_base_loss D D_pos Z_align_r Z_align_r_pos
         p Hp Hnormp Hnormb Hpq Hdiv.
  apply (t15_fe_strict_of_kl_pos X (l1 ++ s0 :: l2) real_base_loss D D_pos
           Z_align_r Z_align_r_pos p Hp Hnormp Hnormb).
  exact (klst_kl_sum_strict X l1 s0 l2 p
           (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hp
           (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hpq Hnormp Hnormb Hdiv).
Defined.

(* Reachable form (b), two-sided witness: pointwise comparability in either *)
(* direction (Set-layer Or, honest interface: the equivariant form is not   *)
(* provable intuitionistically) plus an explicit strict divergence witness  *)
(* at s0 in either direction give strict KL positivity                      *)
(* (klst_kl_energy_nonconst), hence the strict free-energy gap.             *)

Theorem t15_fe_strict_divergence_or :
  forall (X : Type) (l1 : list X) (s0 : X) (l2 : list X)
    (real_base_loss : X -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)),
  real_eq (real_list_sum X p (l1 ++ s0 :: l2)) real_one ->
  real_eq (real_list_sum X
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (l1 ++ s0 :: l2)) real_one ->
  (forall s : X,
     Or (real_le (p s)
                   (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s))
        (real_le (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                 (p s))) ->
  (Or (real_lt (p s0)
               (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s0))
      (real_lt (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos s0)
               (p s0))) ->
  real_lt (real_free_energy X
             (fun f : X -> Real => real_list_sum X f (l1 ++ s0 :: l2)) real_base_loss D
             (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos))
          (real_free_energy X
             (fun f : X -> Real => real_list_sum X f (l1 ++ s0 :: l2)) real_base_loss D p Hp).
Proof.
  intros X l1 s0 l2 real_base_loss D D_pos Z_align_r Z_align_r_pos
         p Hp Hnormp Hnormb Hpq Hdiv.
  apply (t15_fe_strict_of_kl_pos X (l1 ++ s0 :: l2) real_base_loss D D_pos
           Z_align_r Z_align_r_pos p Hp Hnormp Hnormb).
  exact (klst_kl_energy_nonconst X l1 s0 l2 p
           (real_boltzmann_dist_r X real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hp
           (real_boltzmann_dist_r_pos X real_base_loss D D_pos Z_align_r Z_align_r_pos)
           Hpq Hnormp Hnormb Hdiv).
Defined.

(* Reachable form (b) on the bool sample carrier (s0 = true, l1 = [],       *)
(* l2 = [false]).                                                           *)

Theorem t15_fe_strict_divergence_bool :
  forall (real_base_loss : bool -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
  real_eq (real_list_sum bool p [true; false]) real_one ->
  real_eq (real_list_sum bool
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             [true; false]) real_one ->
  (forall s : bool,
     Or (real_le (p s)
                   (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s))
        (real_le (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                 (p s))) ->
  (Or (real_lt (p true)
               (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos true))
      (real_lt (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos true)
               (p true))) ->
  real_lt (real_free_energy bool
             (fun f : bool -> Real => real_list_sum bool f [true; false]) real_base_loss D
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             (real_boltzmann_dist_r_pos bool real_base_loss D D_pos Z_align_r Z_align_r_pos))
          (real_free_energy bool
             (fun f : bool -> Real => real_list_sum bool f [true; false]) real_base_loss D p Hp).
Proof.
  intros real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp Hnormp Hnormb Hpq Hdiv.
  exact (t15_fe_strict_divergence_or bool [] true [false] real_base_loss D D_pos
           Z_align_r Z_align_r_pos p Hp Hnormp Hnormb Hpq Hdiv).
Defined.

(* Assembly on the bool sample carrier as a Set-layer conjunction, the two  *)
(* reachable forms of the uniqueness theorem:                               *)
(* (a) free-energy equality implies pointwise p = p_b (no interface          *)
(*     premise);                                                            *)
(* (b) pointwise comparability plus an explicit divergence witness at true  *)
(*     imply the strict free-energy gap.                                    *)

Theorem t15_free_energy_min_unique :
  forall (real_base_loss : bool -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
  real_eq (real_list_sum bool p [true; false]) real_one ->
  real_eq (real_list_sum bool
             (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
             [true; false]) real_one ->
  And (real_eq (real_free_energy bool
                   (fun f : bool -> Real => real_list_sum bool f [true; false])
                   real_base_loss D p Hp)
                (real_free_energy bool
                   (fun f : bool -> Real => real_list_sum bool f [true; false])
                   real_base_loss D
                   (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
                   (real_boltzmann_dist_r_pos bool real_base_loss D D_pos Z_align_r Z_align_r_pos))
        -> forall s : bool,
             real_eq (p s)
                     (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s))
      ((forall s : bool,
           Or (real_le (p s)
                         (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s))
              (real_le (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                       (p s)))
        -> (Or (real_lt (p true)
                        (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos true))
               (real_lt (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos true)
                        (p true)))
        -> real_lt (real_free_energy bool
                      (fun f : bool -> Real => real_list_sum bool f [true; false])
                      real_base_loss D
                      (real_boltzmann_dist_r bool real_base_loss D D_pos Z_align_r Z_align_r_pos)
                      (real_boltzmann_dist_r_pos bool real_base_loss D D_pos Z_align_r Z_align_r_pos))
                   (real_free_energy bool
                      (fun f : bool -> Real => real_list_sum bool f [true; false])
                      real_base_loss D p Hp)).
Proof.
  intros real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp Hnormp Hnormb.
  split.
  - exact (t15_fe_eq_unique_bool real_base_loss D D_pos Z_align_r Z_align_r_pos
             p Hp Hnormp Hnormb).
  - exact (t15_fe_strict_divergence_bool real_base_loss D D_pos Z_align_r Z_align_r_pos
             p Hp Hnormp Hnormb).
Defined.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per lemma and theorem.           *)
(* ============================================================ *)

Print Assumptions real_kl_decomp_full_canon.
Print Assumptions real_kl_decomp_full_canon_partition.
Print Assumptions real_elbo_def.
Print Assumptions real_evidence_def.
Print Assumptions real_evidence_kl_decomp.
Print Assumptions elbo_lower_bound_close_eps.
Print Assumptions real_elbo_lower_bound_eps.
Print Assumptions real_elbo_lower_bound_eps_partition.
Print Assumptions t12_tight_kl_zero.
Print Assumptions t12_elbo_tight_forward.
Print Assumptions t12_elbo_tight_backward.
Print Assumptions t12_elbo_tight.
Print Assumptions t12_elbo_tight_forward_bool.
Print Assumptions t12_elbo_tight_bool.
Print Assumptions t33_elbo_strict_of_fe_strict.
Print Assumptions t33_fe_strict_of_kl_pos.
Print Assumptions t33_elbo_strict_of_kl_pos.
Print Assumptions t33_elbo_strict_divergence_le.
Print Assumptions t33_elbo_strict_divergence.
Print Assumptions t33_elbo_strict_divergence_bool.
Print Assumptions t33_elbo_boundary_bool.
Print Assumptions min_free_energy_close_eps.
Print Assumptions min_free_energy_is_boltzmann_eps.
Print Assumptions min_free_energy_is_boltzmann_eps_partition.
Print Assumptions t15_fe_eq_kl_zero.
Print Assumptions t15_fe_eq_unique_explicit.
Print Assumptions t15_fe_eq_unique_bool.
Print Assumptions t15_fe_strict_of_kl_pos.
Print Assumptions t15_fe_strict_divergence_le.
Print Assumptions t15_fe_strict_divergence_or.
Print Assumptions t15_fe_strict_divergence_bool.
Print Assumptions t15_free_energy_min_unique.
