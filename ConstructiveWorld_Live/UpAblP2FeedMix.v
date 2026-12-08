(* ============================================================================================== *)
(* Mission. UpAblP2FeedMix.v -- Paper 2 ablation member: summation-operator instances and         *)
(* positivity-preservation witnesses. With Paper-1 certified constants as arguments, supply the   *)
(* summation instance and positivity witnesses for the steady pair, the kernel, and the Gibbs     *)
(* interface, in five groups: (1) the P2FeedA sum interface (p2f_sumf specializing e66s_sumf at   *)
(* (S0, enum0); restated faces p2f_ext, p2f_le, p2f_add, p2f_linear); (2) fold bridge             *)
(* p2f_lsum_bridge and transfer p2f_ext_lsum; (3) the steady pair p2f_steady_attn_direct and      *)
(* p2f_steady_thermo_direct; (4) kernel normalization p2f_minp_kernel_direct (decidable Or-face   *)
(* argument kdec and positivity premise tsum_pos explicit); (5) partition positivity              *)
(* p2f_partition_pos_slot, p2f_sum_pos_preserved_list, p2f_gibbs_partition_pos_direct, each with  *)
(* one extra nonemptiness premise Hnn : Not (Id l nil).                                           *)
(* Dependencies. S01_BaseRing S02_CauchyComplete S03_QExp S04_RealExpLogConv S05_AlignmentGRPO    *)
(* S06_DiffSamplingGibbs S07_RealSetoidExpLog S08_RealMainlineDPO UpReqSumD UpReqSteadyThermo     *)
(* UpAblZposReal UpAblEps66Sum UpAblEps49List UpAblP2WByPass; Stdlib List.                        *)
(* References. NsepBudgetVerify.v (header and audit-tail style); donor faces in the UpAbl/UpReq   *)
(* members and S08_RealMainlineDPO.                                                               *)
(* Constructivity. zero axioms, zero admits; real_eq/real_le/real_lt are Set-valued               *)
(* (S02_CauchyComplete), Or/Not/Id are Set aliases (S01_BaseRing); no Prop statements; the twelve *)
(* theorems and one definition all close Defined (transparent constructive faces).                *)
(* Build. coqc -q -Q <tree root> "" UpAblP2FeedMix.v; the tail audit must print Closed for every  *)
(* face.                                                                                          *)
(* ============================================================================================== *)

Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import UpReqSumD.
Require Import UpReqSteadyThermo.
Require Import UpAblZposReal.
Require Import UpAblEps66Sum.
Require Import UpAblEps49List.
From Stdlib Require Import List.
Require Import S02_CauchyComplete.
Require Import S01_BaseRing.
Require Import UpAblP2WByPass.
Require Import S03_QExp.
Require Import S01_BaseRing.
Import ListNotations.
Import RealInterfaceEnhancedMod.

(* ============================================================ *)
(* Section 1: sum interface pieces; restatement of the          *)
(*   extensionality / order / additivity / linearity faces of   *)
(*   e66s_sumf with the operator specialized to p2f_sumf.       *)
(* ============================================================ *)
Section P2FeedA.

Context (S0 : Set).
Context (enum0 : list S0).

(* Summation instance p2f_sumf: specialization of e66s_sumf     *)
(*   at the world (S0, enum0).                                  *)
Definition p2f_sumf (f : S0 -> Real) : Real := e66s_sumf S0 enum0 f.

(* p2f_ext, extensionality: two function lists pointwise        *)
(*   real_eq have equal p2f_sumf sums; from                     *)
(*   e66s_real_sum_over_S_ext.                                  *)
Theorem p2f_ext :
  forall (f g : S0 -> Real),
    (forall s : S0, real_eq (f s) (g s)) ->
    real_eq (p2f_sumf f) (p2f_sumf g).
Proof.
  intros f g H.
  exact (e66s_real_sum_over_S_ext S0 enum0 f g H).
Defined.

(* p2f_le, order preservation: pointwise real_le is preserved   *)
(*   by p2f_sumf, with no nonemptiness premise; from            *)
(*   e66s_real_sum_over_S_le.                                   *)
Theorem p2f_le :
  forall (f g : S0 -> Real),
    (forall s : S0, real_le (f s) (g s)) ->
    real_le (p2f_sumf f) (p2f_sumf g).
Proof.
  intros f g H.
  exact (e66s_real_sum_over_S_le S0 enum0 f g H).
Defined.

(* p2f_add, additivity: summing pointwise additions equals      *)
(*   adding the two sums; from e66s_real_sum_over_S_add.        *)
Theorem p2f_add :
  forall (f g : S0 -> Real),
    real_eq (p2f_sumf (fun s : S0 => real_plus (f s) (g s)))
            (real_plus (p2f_sumf f) (p2f_sumf g)).
Proof.
  intros f g.
  exact (e66s_real_sum_over_S_add S0 enum0 f g).
Defined.

(* p2f_linear, linearity: scalar multiplication commutes with   *)
(*   the sum; from sumd_sum_linear (in this world e66s_sumf     *)
(*   agrees pointwise with sumd_sumf).                          *)
Theorem p2f_linear :
  forall (a : Real) (f : S0 -> Real),
    real_eq (p2f_sumf (fun s : S0 => real_mult a (f s)))
            (real_mult a (p2f_sumf f)).
Proof.
  intros a f.
  exact (sumd_sum_linear S0 enum0 a f).
Defined.

End P2FeedA.

(* ============================================================ *)
(* Section 2: the fold bridge p2f_lsum_bridge and the extension *)
(*   transfer p2f_ext_lsum.                                     *)
(* ============================================================ *)

(* p2f_lsum_bridge, fold bridge: the e66s_sumf fold and the     *)
(*   real_list_sum fold agree by real_eq on the same list;      *)
(*   proof by list induction.                                   *)
Theorem p2f_lsum_bridge :
  forall (X : Set) (l : list X) (f : X -> Real),
    real_eq (e66s_sumf X l f) (real_list_sum X f l).
Proof.
  intros X l f.
  unfold e66s_sumf.
  induction l as [| w t IH]; simpl.
  - (* case l = []: after unfolding e66s_sumf and simpl both sides *)
    (* are real_zero; close by real_eq_refl.                       *)
    apply real_eq_refl.
  - (* induction step l = w :: t: the head f w by real_eq_refl,    *)
    (* the tail sum by the induction premise IH; combine with      *)
    (* real_eq_plus_compat_adapt.                                  *)
    exact (RealSetoid.real_eq_plus_compat_adapt
             (f w) (f w)
             (sumd_list_sum X f t) (real_list_sum X f t)
             (real_eq_refl (f w)) IH).
Defined.

(* p2f_ext_lsum, extension transfer: three-step composition via *)
(*   real_eq_sym, p2f_lsum_bridge, e66s_real_sum_over_S_ext and *)
(*   real_eq_trans.                                             *)
Theorem p2f_ext_lsum :
  forall (X : Set) (l : list X) (f g : X -> Real),
    (forall s : X, real_eq (f s) (g s)) ->
    real_eq (real_list_sum X f l) (real_list_sum X g l).
Proof.
  intros X l f g H.
  exact (real_eq_trans (real_list_sum X f l) (e66s_sumf X l f)
                       (real_list_sum X g l)
           (real_eq_sym (real_list_sum X f l) (e66s_sumf X l f)
                        (p2f_lsum_bridge X l f))
           (real_eq_trans (e66s_sumf X l f) (e66s_sumf X l g)
                          (real_list_sum X g l)
              (e66s_real_sum_over_S_ext X l f g H)
              (p2f_lsum_bridge X l g))).
Defined.

(* ============================================================ *)
(* Section 3: the two steady-state equations; sum-operator      *)
(*   arguments are the e66s instance, each closed in one exact  *)
(*   step.                                                      *)
(* ============================================================ *)

(* p2f_steady_attn_direct: restatement of                       *)
(*   real_steady_state_boltzmann_attn (attention-side steady    *)
(*   state); sum-operator arguments at the e66s instance,       *)
(*   premises as in the donor theorem.                          *)
Theorem p2f_steady_attn_direct :
  forall (S0 : Set) (enum0 : list S0)
    (D : Real) (D_pos : real_lt real_zero D) (energy : S0 -> Real)
    (Z_thermo : Real) (Z_thermo_pos : real_lt real_zero Z_thermo)
    (T : S0 -> S0 -> Real),
  (forall s s' : S0,
     real_eq (real_mult
                (real_boltzmann_dist_attn_s S0 D D_pos energy Z_thermo Z_thermo_pos s')
                (T s' s))
             (real_mult
                (real_boltzmann_dist_attn_s S0 D D_pos energy Z_thermo Z_thermo_pos s)
                (T s s'))) ->
  (forall s : S0,
     real_eq (e66s_sumf S0 enum0 (fun s' : S0 => T s s')) real_one) ->
  forall s : S0,
    real_eq (e66s_sumf S0 enum0
               (fun s' : S0 =>
                  real_mult (real_boltzmann_dist_attn_s S0 D D_pos energy Z_thermo Z_thermo_pos s')
                            (T s' s)))
            (real_boltzmann_dist_attn_s S0 D D_pos energy Z_thermo Z_thermo_pos s).
Proof.
  intros S0 enum0 D D_pos energy Z_thermo Z_thermo_pos T Hdb Hnorm s.
  exact (real_steady_state_boltzmann_attn S0 (e66s_sumf S0 enum0)
           (e66s_real_sum_over_S_ext S0 enum0)
           (fun (a : Real) (f : S0 -> Real) => sumd_sum_linear S0 enum0 a f)
           D D_pos energy Z_thermo Z_thermo_pos T Hdb Hnorm s).
Defined.

(* p2f_steady_thermo_direct: restatement of                     *)
(*   real_steady_state_boltzmann (thermodynamic side,           *)
(*   real_boltzmann_prob carrier); sum-operator arguments at    *)
(*   the e66s instance; the partition-positivity, kernel        *)
(*   normalization and detailed-balance premises are those of   *)
(*   the donor theorem, which carries no partition-equality or  *)
(*   nonnegativity premise, honestly omitted here.              *)
Theorem p2f_steady_thermo_direct :
  forall (S0 : Set) (enum0 : list S0)
    (energy : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_r : Real) (Z_r_pos : real_lt real_zero Z_r)
    (T : S0 -> S0 -> Real),
  (forall s : S0,
     real_eq (e66s_sumf S0 enum0 (fun s' : S0 => T s s')) real_one) ->
  (forall s s' : S0,
     real_eq (real_mult (real_boltzmann_prob S0 energy D D_pos Z_r Z_r_pos s) (T s s'))
             (real_mult (real_boltzmann_prob S0 energy D D_pos Z_r Z_r_pos s') (T s' s))) ->
  forall s : S0,
    real_eq (e66s_sumf S0 enum0
               (fun s' : S0 =>
                  real_mult (real_boltzmann_prob S0 energy D D_pos Z_r Z_r_pos s') (T s' s)))
            (real_boltzmann_prob S0 energy D D_pos Z_r Z_r_pos s).
Proof.
  intros S0 enum0 energy D D_pos Z_r Z_r_pos T Hnorm Hdb s.
  exact (real_steady_state_boltzmann S0 (e66s_sumf S0 enum0)
           (e66s_real_sum_over_S_ext S0 enum0)
           (fun (a : Real) (f : S0 -> Real) => sumd_sum_linear S0 enum0 a f)
           energy D D_pos Z_r Z_r_pos T Hnorm Hdb s).
Defined.

(* ============================================================ *)
(* Section 4: minimal-probability kernel normalization, the     *)
(*   explicit instantiation of real_minp_markov_kernel_         *)
(*   normalized; the decidable Or-face argument kdec and the    *)
(*   positivity premise tsum_pos stay explicit per the donor    *)
(*   signature.                                                 *)
(* ============================================================ *)
Theorem p2f_minp_kernel_direct :
  forall (S0 : Set) (enum0 : list S0)
    (tf : S0 -> Real)
    (keep : list S0 -> S0 -> Set)
    (kdec : forall (prefix : list S0) (w : S0),
              Or (keep prefix w) (Not (keep prefix w)))
    (tsum_pos : forall prefix : list S0,
                  real_lt real_zero
                    (real_minp_temp_sum S0 enum0 tf keep kdec prefix)),
  forall prefix : list S0,
    real_eq (real_list_sum S0
               (fun w : S0 =>
                  real_minp_markov_kernel S0 enum0 tf keep kdec tsum_pos prefix w)
               enum0)
            real_one.
Proof.
  intros S0 enum0 tf keep kdec tsum_pos prefix.
  exact (real_minp_markov_kernel_normalized S0 enum0 tf keep kdec tsum_pos prefix).
Defined.

(* ============================================================ *)
(* Section 5: partition positivity, supplied by e49l_partition_ *)
(*   pos and zabr_sum_over_S_pos; relative to the               *)
(*   real_Z_thermo_pos interface family each face carries one   *)
(*   extra nonemptiness premise Hnn : Not (Id l nil).           *)
(* ============================================================ *)

(* p2f_partition_pos_slot: on a nonempty list, the e49l sum of  *)
(*   the pointwise real_exp_neg (real_mult (real_inv_pos D      *)
(*   D_pos) (e s)) is positive; supplied pointwise via          *)
(*   zabr_sum_over_S_pos, each term positive by the unconditional *)
(*   real_exp_neg_pos.                                          *)
Theorem p2f_partition_pos_slot :
  forall (X : Set) (l : list X) (Hnn : Not (Id l nil))
    (e : X -> Real) (D : Real) (D_pos : real_lt real_zero D),
    real_lt real_zero
      (e49l_sumf X l (fun s : X =>
         real_exp_neg (real_mult (real_inv_pos D D_pos) (e s)))).
Proof.
  intros X l Hnn e D D_pos.
  exact (zabr_sum_over_S_pos X
           (fun s : X => real_exp_neg (real_mult (real_inv_pos D D_pos) (e s)))
           l Hnn
           (fun s : X => real_exp_neg_pos
              (real_mult (real_inv_pos D D_pos) (e s)))).
Defined.

(* p2f_sum_pos_preserved_list: on a nonempty list, a function   *)
(*   list pointwise positive has positive e49l_sumf sum; from   *)
(*   zabr_sum_over_S_pos (same nonemptiness premise).           *)
Theorem p2f_sum_pos_preserved_list :
  forall (X : Set) (l : list X) (Hnn : Not (Id l nil)) (f : X -> Real),
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (e49l_sumf X l f).
Proof.
  intros X l Hnn f Hf.
  exact (zabr_sum_over_S_pos X f l Hnn Hf).
Defined.

(* p2f_gibbs_partition_pos_direct: the positivity arguments of  *)
(*   real_attention_is_gibbs are instantiated directly with     *)
(*   zabr_sum_over_S_pos and e49l_partition_pos; the remaining  *)
(*   premises (unit temperature, energy as negative logit,      *)
(*   partition equality) are those of the donor theorem.        *)
Theorem p2f_gibbs_partition_pos_direct :
  forall (X : Set) (l : list X) (Hnn : Not (Id l nil))
    (D : Real) (D_pos : real_lt real_zero D) (e z : X -> Real),
  real_eq (real_inv_pos D D_pos) real_one ->
  (forall s : X, real_eq (e s) (real_opp (z s))) ->
  real_eq (real_Z_thermo X (e49l_sumf X l) D D_pos e)
          (real_partition_function X (e49l_sumf X l) z) ->
  forall s : X,
    real_eq (real_softmax X (e49l_sumf X l)
               (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
                  zabr_sum_over_S_pos X f l Hnn Hf) z s)
            (real_boltzmann_dist_attn X (e49l_sumf X l) D D_pos e
               (e49l_partition_pos X l Hnn e D D_pos) s).
Proof.
  intros X l Hnn D D_pos e z Hunit Henergy HZZ s.
  exact (real_attention_is_gibbs X (e49l_sumf X l)
           (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
              zabr_sum_over_S_pos X f l Hnn Hf)
           D D_pos e z (e49l_partition_pos X l Hnn e D D_pos)
           Hunit Henergy HZZ s).
Defined.

(* ============================================================ *)
(* Assumption audit: each face must print Closed under the      *)
(*   global context.                                            *)
(* ============================================================ *)
Print Assumptions p2f_ext.
Print Assumptions p2f_le.
Print Assumptions p2f_add.
Print Assumptions p2f_linear.
Print Assumptions p2f_lsum_bridge.
Print Assumptions p2f_ext_lsum.
Print Assumptions p2f_steady_attn_direct.
Print Assumptions p2f_steady_thermo_direct.
Print Assumptions p2f_minp_kernel_direct.
Print Assumptions p2f_partition_pos_slot.
Print Assumptions p2f_sum_pos_preserved_list.
Print Assumptions p2f_gibbs_partition_pos_direct.
