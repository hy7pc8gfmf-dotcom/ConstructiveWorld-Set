(* ===================================================================== *)
(* Module      : gqc_ntl                                                 *)
(* Mission.    : concrete bool two-element group carrier closing the      *)
(*               abstract GRPO premise group item by item (gqc_Group,     *)
(*               gqc_enum, gqc_cover, gqc_grp_eq_dec, gqc_Hnd,            *)
(*               gqc_supplied, gqc_indicator_sum_one_bool,                *)
(*               gqc_uniform_mass_bool) plus the temperature-window       *)
(*               difference triangle corollaries (B-form, eps-form), the  *)
(*               two window arms and the ntl_tw_ h-le feed chain faces.   *)
(* Source      : verbatim copy of ConstructiveWorld_Live/UpAblMetaEngine  *)
(*               .v lines 587-711 and 1649-1951 (all fixes included;      *)
(*               byte-identical body; ownership and Requires as source).  *)
(* Dependencies. : S01_BaseRing through S15_TailFEPUp, plus UpRealLeB,    *)
(*               UpTempWindow, UpAblAbsSumLeB.                            *)
(* Constructivity. : axiom-free on all ten faces; every Print Assumptions *)
(*               prints "Closed under the global context"; extraction     *)
(*               magic debt cured in place via a typed intermediate       *)
(*               definition and a concrete-carrier pack reconstruction    *)
(*               (statement faces byte-conserved; probe reports zero).    *)
(* Build.      : rocq c -native-compiler no -Q <Live-tree> "" wrapped in  *)
(*               the thermal guard; gate = rc 0 + PA Closed x10 + vo      *)
(*               magic 436f7121 000160bc + vo mtime newer than source;    *)
(*               extraction probe Obj.magic 0, statement faces intact.    *)
(* Custodian   : leaf seat gqc_ntl, leafification run 345, Dec 7 2026.    *)
(* ===================================================================== *)
(* ---- bool two-element group carrier supplying the abstract premise group item by item, closed into the instantiation theorems on the concrete carrier ---- *)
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
Import ListNotations.

Section GQCWorld.
Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

Definition gqc_Group : Set := bool.
Definition gqc_enum : list gqc_Group := [true; false].

Lemma gqc_cover : forall i : gqc_Group, InT i gqc_enum.
Proof.
  intro i. destruct i.
  - exact (InT_here true (false :: nil)).
  - exact (InT_next false true (false :: nil) (InT_here false (@nil bool))).
Qed.

Lemma gqc_true_neq_false : Not (Id true false).
Proof. intro h. inversion h. Qed.

Lemma gqc_false_neq_true : Not (Id false true).
Proof. intro h. inversion h. Qed.

Definition gqc_grp_eq_dec : forall i j : gqc_Group, Or (Id i j) (Not (Id i j)) :=
  fun i j =>
    match i as a return (Or (Id a j) (Not (Id a j))) with
    | true =>
        match j as b return (Or (Id true b) (Not (Id true b))) with
        | true => @inl _ _ id_refl
        | false => @inr _ _ gqc_true_neq_false
        end
    | false =>
        match j as b return (Or (Id false b) (Not (Id false b))) with
        | true => @inr _ _ gqc_false_neq_true
        | false => @inl _ _ id_refl
        end
    end.

Definition gqc_reward : gqc_Group -> R := fun _ => zero.

Lemma gqc_G_pos : lt zero (UpGRPO219.nat_to_R_g (length gqc_enum)).
Proof.
  exact (UpGRPO219.nat_to_R_g_pos (Datatypes.S O)).
Qed.

Lemma gqc_InT_nil_empty : forall b : gqc_Group, InT b nil -> Empty_set.
Proof. intros b Hin. inversion Hin. Qed.

Lemma gqc_notin_tf : InT true (false :: nil) -> Empty_set.
Proof. intro Hin. now inversion Hin. Qed.

Lemma gqc_notin_ft : InT false (true :: nil) -> Empty_set.
Proof. intro Hin. now inversion Hin. Qed.

(* Empty match rewritten through the nil-empty face (typed intermediate). *)
Definition gqc_notin_fnil_cured : InT false (@nil gqc_Group) -> Empty_set :=
  fun Hin : InT false (@nil gqc_Group) => gqc_InT_nil_empty false Hin.

Definition gqc_Hnd : UpGRPO219.nodup_g gqc_Group gqc_enum :=
  UpGRPO219.ndg_cons gqc_Group true (false :: nil) gqc_notin_tf
    (UpGRPO219.ndg_cons gqc_Group false nil
       gqc_notin_fnil_cured
       (UpGRPO219.ndg_nil gqc_Group)).

(* Carrier reconstructed to the concrete bool instantiation (leaf mission: *)
(* concrete group carrier); the abstract-Grp slot was the extraction magic *)
(* source; statement faces are byte-conserved.                             *)
Inductive gqc_pack : Type :=
| gqc_pack_intro :
    forall (grp_enum : list gqc_Group)
           (group_cover : forall i : gqc_Group, InT i grp_enum)
           (grp_eq_dec : forall i j : gqc_Group, Or (Id i j) (Not (Id i j)))
           (reward_group : gqc_Group -> R)
           (G_pos : lt zero (UpGRPO219.nat_to_R_g (length grp_enum)))
           (Hnd_g : UpGRPO219.nodup_g gqc_Group grp_enum),
      gqc_pack.

Theorem gqc_supplied : gqc_pack.
Proof.
  exact (gqc_pack_intro gqc_enum gqc_cover gqc_grp_eq_dec
                        gqc_reward gqc_G_pos gqc_Hnd).
Qed.

Theorem gqc_indicator_sum_one_bool : forall j : gqc_Group,
  InT j gqc_enum ->
  Id (UpGRPO219.list_sum_g gqc_Group (fun i : gqc_Group =>
        match gqc_grp_eq_dec i j with
        | inl _ => one
        | inr _ => zero
        end) gqc_enum) one.
Proof.
  intro j. intro Hin.
  exact (UpGRPO219.grpo_indicator_sum_one gqc_Group gqc_enum gqc_grp_eq_dec
                                          gqc_Hnd j Hin).
Qed.

Theorem gqc_uniform_mass_bool : forall j : gqc_Group,
  InT j gqc_enum ->
  Id (UpGRPO219.list_sum_g gqc_Group (fun i : gqc_Group =>
        mult (inv_pos (UpGRPO219.nat_to_R_g (length gqc_enum)) gqc_G_pos)
             (match gqc_grp_eq_dec i j with
              | inl _ => one
              | inr _ => zero
              end)) gqc_enum)
     (inv_pos (UpGRPO219.nat_to_R_g (length gqc_enum)) gqc_G_pos).
Proof.
  intro j. intro Hin.
  exact (UpGRPO219.grpo_uniform_mass gqc_Group gqc_enum gqc_grp_eq_dec
                                     gqc_G_pos gqc_Hnd j Hin).
Qed.

End GQCWorld.

Print Assumptions gqc_supplied.
Print Assumptions gqc_indicator_sum_one_bool.
Print Assumptions gqc_uniform_mass_bool.
(* ---- temperature-window difference triangle in B-form and eps-form, with the two window arms ---- *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.Qring.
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
Require Import UpRealLeB.
Require Import UpTempWindow.
Require Import UpAblAbsSumLeB.

Check tw_h_le.                   
Check tw_unif_dist.              
Check tw_wT.                     
Check tw_E2.                     
Check tw_E2L.                    
Check uabS4_le_add_r.            
Check uabS4_abs_diff_triangle_le_eps. 
Check uabS4_abs_diff_triangle_le_B.   
Check real_le_closure_b_one.     
Check real_le_to_le_b.           
Check tw_abs_le.                 
Check tw_ring_sub_mult.          
Check tw_ring_sub_mult_l.        
Check tw_wT_le_E2invN.           
Check tw_E2LinvN_le_wT.          
Check tw_one_minus_exp_le.       
Check real_le_plus_compat.       
Check real_le_mult_compat.       
Check real_le_trans.             
Check real_opp_plus.             
Check real_opp_opp.              
Check real_plus_comm.            
Check real_inv_pos_pos.          
Check real_minus_r.              

Corollary ntl_tw_diff_tri_B : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le_b
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_plus
       (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                  (real_mult (tw_E2L Delta T Ht)
                             (tw_unif_dist Tok states states_nonempty))))
       (real_abs (real_minus_r
                    (real_mult (tw_E2L Delta T Ht)
                               (tw_unif_dist Tok states states_nonempty))
                    (tw_unif_dist Tok states states_nonempty)))).
Proof.
  intros Tok states states_nonempty zz Delta T Ht x.
  exact (uabS4_abs_diff_triangle_le_B
           (tw_wT Tok states states_nonempty zz T Ht x)
           (real_mult (tw_E2L Delta T Ht)
                      (tw_unif_dist Tok states states_nonempty))
           (tw_unif_dist Tok states states_nonempty)).
Qed.

Corollary ntl_tw_diff_tri_eps : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok) (e : Real),
  real_lt real_zero e ->
  real_le
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_plus
       (real_plus
          (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                     (real_mult (tw_E2L Delta T Ht)
                                (tw_unif_dist Tok states states_nonempty))))
          (real_abs (real_minus_r
                       (real_mult (tw_E2L Delta T Ht)
                                  (tw_unif_dist Tok states states_nonempty))
                       (tw_unif_dist Tok states states_nonempty))))
       e).
Proof.
  intros Tok states states_nonempty zz Delta T Ht x e He.
  exact (uabS4_abs_diff_triangle_le_eps
           (tw_wT Tok states states_nonempty zz T Ht x)
           (real_mult (tw_E2L Delta T Ht)
                      (tw_unif_dist Tok states states_nonempty))
           (tw_unif_dist Tok states states_nonempty) e He).
Qed.

Lemma ntl_tw_arm_upper : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le
    (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                  (tw_unif_dist Tok states states_nonempty))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta Hlo Hhi T Ht x.
  apply (tw_le_eq_r
           (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                         (tw_unif_dist Tok states states_nonempty))
           (real_minus_r (real_mult (tw_E2 Delta T Ht)
                                    (tw_unif_dist Tok states states_nonempty))
                         (tw_unif_dist Tok states states_nonempty))
           (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                      (tw_unif_dist Tok states states_nonempty))).
  - apply (real_le_plus_compat
             (tw_wT Tok states states_nonempty zz T Ht x)
             (real_mult (tw_E2 Delta T Ht)
                        (tw_unif_dist Tok states states_nonempty))
             (real_opp (tw_unif_dist Tok states states_nonempty))
             (real_opp (tw_unif_dist Tok states states_nonempty))).
    + exact (tw_wT_le_E2invN Tok states states_nonempty zz Delta Hlo Hhi T Ht x).
    + apply real_le_refl.
  - exact (tw_ring_sub_mult (tw_E2 Delta T Ht)
                            (tw_unif_dist Tok states states_nonempty)).
Qed.

Lemma ntl_tw_arm_lower : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (HDelta : real_lt real_zero Delta)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le
    (real_opp (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x.
  assert (HinvN : real_lt real_zero (tw_unif_dist Tok states states_nonempty))
    by (unfold tw_unif_dist; apply real_inv_pos_pos).
  
  assert (Hstep1 : real_le
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
                          (tw_wT Tok states states_nonempty zz T Ht x))
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
               (real_mult (tw_E2L Delta T Ht)
                          (tw_unif_dist Tok states states_nonempty)))).
  { apply (real_le_plus_compat
             (tw_unif_dist Tok states states_nonempty)
             (tw_unif_dist Tok states states_nonempty)
             (real_opp (tw_wT Tok states states_nonempty zz T Ht x))
             (real_opp (real_mult (tw_E2L Delta T Ht)
                                  (tw_unif_dist Tok states states_nonempty)))).
    - apply real_le_refl.
    - apply (tw_le_opp_compat
               (real_mult (tw_E2L Delta T Ht)
                          (tw_unif_dist Tok states states_nonempty))
               (tw_wT Tok states states_nonempty zz T Ht x)).
      exact (tw_E2LinvN_le_wT Tok states states_nonempty zz Delta Hlo Hhi T Ht x). }
  
  assert (Hreshape : real_eq
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
               (real_mult (tw_E2L Delta T Ht)
                          (tw_unif_dist Tok states states_nonempty)))
            (real_mult (real_plus real_one (real_opp (tw_E2L Delta T Ht)))
                       (tw_unif_dist Tok states states_nonempty)))
    by exact (tw_ring_sub_mult_l (tw_E2L Delta T Ht)
                                 (tw_unif_dist Tok states states_nonempty)).
  
  assert (Hstep2 : real_le
            (real_mult (real_plus real_one (real_opp (tw_E2L Delta T Ht)))
                       (tw_unif_dist Tok states states_nonempty))
            (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                       (tw_unif_dist Tok states states_nonempty)))
    by exact (real_le_mult_compat
                (real_plus real_one (real_opp (tw_E2L Delta T Ht)))
                (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                (tw_unif_dist Tok states states_nonempty) HinvN
                (tw_one_minus_exp_le (tw_u2 Delta T Ht)
                                     (tw_u2_pos Delta HDelta T Ht))).
  
  assert (Hcore : real_le
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
                          (tw_wT Tok states states_nonempty zz T Ht x))
            (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                       (tw_unif_dist Tok states states_nonempty))).
  { apply (real_le_trans
             (real_minus_r (tw_unif_dist Tok states states_nonempty)
                           (tw_wT Tok states states_nonempty zz T Ht x))
             (real_minus_r (tw_unif_dist Tok states states_nonempty)
                (real_mult (tw_E2L Delta T Ht)
                           (tw_unif_dist Tok states states_nonempty)))
             (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                        (tw_unif_dist Tok states states_nonempty))).
    - exact Hstep1.
    - apply (real_le_trans
               (real_minus_r (tw_unif_dist Tok states states_nonempty)
                  (real_mult (tw_E2L Delta T Ht)
                             (tw_unif_dist Tok states states_nonempty)))
               (real_mult (real_plus real_one (real_opp (tw_E2L Delta T Ht)))
                          (tw_unif_dist Tok states states_nonempty))
               (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                          (tw_unif_dist Tok states states_nonempty))).
      + exact (inr Hreshape).
      + exact Hstep2. }
  
  assert (Hsym : real_eq
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
                          (tw_wT Tok states states_nonempty zz T Ht x))
            (real_opp (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                                    (tw_unif_dist Tok states states_nonempty)))).
  { eapply real_eq_trans.
    - apply real_plus_comm.
    - apply real_eq_sym.
      eapply real_eq_trans.
      + apply real_opp_plus.
      + apply (RealSetoid.real_eq_plus_compat
                 (real_opp (tw_wT Tok states states_nonempty zz T Ht x))
                 (real_opp (real_opp (tw_unif_dist Tok states states_nonempty)))
                 (real_opp (tw_wT Tok states states_nonempty zz T Ht x))
                 (tw_unif_dist Tok states states_nonempty)).
        * apply real_eq_refl.
        * apply real_opp_opp. }
  
  exact (tw_le_eq_l
           (real_minus_r (tw_unif_dist Tok states states_nonempty)
                         (tw_wT Tok states states_nonempty zz T Ht x))
           (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                      (tw_unif_dist Tok states states_nonempty))
           (real_opp (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                                   (tw_unif_dist Tok states states_nonempty)))
           Hcore Hsym).
Qed.

Corollary ntl_tw_h_le_b_feed : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (HDelta : real_lt real_zero Delta)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le_b
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x.
  apply real_le_closure_b_one. intros e He.
  apply tw_abs_le.
  - exact (uabS4_le_add_r _ _ _
             (ntl_tw_arm_upper Tok states states_nonempty zz Delta Hlo Hhi T Ht x)
             He).
  - exact (uabS4_le_add_r _ _ _
             (ntl_tw_arm_lower Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x)
             He).
Qed.

Corollary ntl_tw_h_le_feed : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (HDelta : real_lt real_zero Delta)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x.
  apply tw_abs_le.
  - exact (ntl_tw_arm_upper Tok states states_nonempty zz Delta Hlo Hhi T Ht x).
  - exact (ntl_tw_arm_lower Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x).
Qed.

Corollary ntl_tw_h_le_feed_to_b : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (HDelta : real_lt real_zero Delta)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le_b
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x.
  exact (real_le_to_le_b _ _
           (ntl_tw_h_le_feed Tok states states_nonempty zz Delta
                             HDelta Hlo Hhi T Ht x)).
Qed.

Print Assumptions ntl_tw_diff_tri_eps.
Print Assumptions ntl_tw_diff_tri_B.
Print Assumptions ntl_tw_arm_upper.
Print Assumptions ntl_tw_arm_lower.
Print Assumptions ntl_tw_h_le_b_feed.
Print Assumptions ntl_tw_h_le_feed.
Print Assumptions ntl_tw_h_le_feed_to_b.
