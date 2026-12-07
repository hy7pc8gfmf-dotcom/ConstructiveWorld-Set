(* ========================================================================= *)
(* FepIdConsume.v - identification-class consumption faces (Gibbs carrier). *)
(* Mission. fic2_attention_is_gibbs_temp_id_consume (identified Gibbs       *)
(* temperature identity), fic2_identified_boltzmann_dual (identified        *)
(* Boltzmann dual), fic2_fep_align_face_consume (fep_align dual face),      *)
(* fic2_rlhf_gap_identified_consume (rlhf gap consumption), and             *)
(* fic2_real_instance_gibbs_consume (concrete Cauchy-real instance).        *)
(* Dependencies. FepIdentClass, S01_BaseRing, S02_CauchyComplete, S03_QExp, *)
(* S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,            *)
(* S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,              *)
(* S10_KVQuantTrig, S11_TP3B5, S12_B5RecycleSF, S13_NLiveAudit,             *)
(* S14_B5BatchBlock, S15_TailFEPUp, TempSoftmaxInstantiation.               *)
(* References. fic_attention_is_gibbs_temp_via_id and                       *)
(* fic_attention_is_gibbs_temp (FepIdentClass), fep_align (S15_TailFEPUp),  *)
(* rlhf_suboptimality_gap (S05_AlignmentGRPO), boltzmann_dist               *)
(* (S04_RealExpLogConv), Id family, mult_comm, inv_pos_ext (S01_BaseRing).  *)
(* Constructivity. All five faces are Set-carried (Id family, Set-sorted    *)
(* req/lt comparators; zero Prop, zero classical logic, zero admits).       *)
(* Statement adaptations: fic2_rlhf_gap_identified_consume's identification *)
(* premise is spelled in the landed four-place class form (carrier, Id, lt, *)
(* state set); the concrete-instance face consumes Real creq clt bool (creq *)
(* comparator). Every face closes Defined (extraction-visible).             *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" FepIdConsume.v    *)
(* (single shot, this directory as workdir; dependencies pre-landed).       *)
(* ========================================================================= *)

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
Require Import TempSoftmaxInstantiation.
Require Import FepIdentClass.

(* ===================================================================== *)
(* Face 1: the identified Gibbs temperature identity. With the three     *)
(* identification conditions present, the class-level consumption lemma  *)
(* supplies the conclusion face at every state.                          *)
(* ===================================================================== *)
Theorem fic2_attention_is_gibbs_temp_id_consume :
  forall (RI : RealInterfaceEnhanced) (SS : StateSpace RI) (SO : SumOver RI SS),
  forall (spp : forall f : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI,
            (forall s : @S01_BaseRing.S RI SS,
               @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (f s)) ->
            @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (@sum_over_S RI SS SO f)),
  forall (T : @S01_BaseRing.R RI) (T_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) T),
  forall (D : @S01_BaseRing.R RI) (D_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) D),
  forall (energy0 z0 : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
  forall (Zp : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI)
            (@Z_thermo RI SS SO D D_pos energy0)),
  Id (@S01_BaseRing.inv_pos RI T T_pos) (@S01_BaseRing.inv_pos RI D D_pos) ->
  (forall s : @S01_BaseRing.S RI SS,
     Id (energy0 s) (@S01_BaseRing.opp RI (z0 s))) ->
  Id (@Z_thermo RI SS SO D D_pos energy0)
     (@partition_function_temp RI SS SO T T_pos z0) ->
  forall s : @S01_BaseRing.S RI SS,
    Id (@softmax_temp RI SS SO spp T T_pos z0 s)
       (@boltzmann_dist_attn RI SS SO spp D D_pos energy0 s).
Proof.
  intros RI SS SO spp T T_pos D D_pos energy0 z0 Zp H1 H2 H3 s.
  exact (@fic_attention_is_gibbs_temp_via_id RI SS SO spp T T_pos D D_pos
           energy0 z0 Zp H1 H2 H3 s).
Defined.

(* ===================================================================== *)
(* Face 2: the identified Boltzmann dual. Left: the identified argument  *)
(* face (energy realized as opp z, partition realized as the temperature *)
(* partition); right: the thermodynamic face. All three identifications  *)
(* enter the derivation: inverse unification, the pointwise energy       *)
(* match, and the inverse equality.                                      *)
(* ===================================================================== *)
Theorem fic2_identified_boltzmann_dual :
  forall (RI : RealInterfaceEnhanced) (SS : StateSpace RI) (SO : SumOver RI SS),
  forall (spp : forall f : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI,
            (forall s : @S01_BaseRing.S RI SS,
               @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (f s)) ->
            @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (@sum_over_S RI SS SO f)),
  forall (T : @S01_BaseRing.R RI) (T_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) T),
  forall (D : @S01_BaseRing.R RI) (D_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) D),
  forall (energy0 z0 : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
  forall (Zp : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI)
            (@Z_thermo RI SS SO D D_pos energy0)),
  Id (@S01_BaseRing.inv_pos RI T T_pos) (@S01_BaseRing.inv_pos RI D D_pos) ->
  (forall s : @S01_BaseRing.S RI SS,
     Id (energy0 s) (@S01_BaseRing.opp RI (z0 s))) ->
  Id (@Z_thermo RI SS SO D D_pos energy0)
     (@partition_function_temp RI SS SO T T_pos z0) ->
  forall s : @S01_BaseRing.S RI SS,
    Id (@boltzmann_dist RI SS
           (fun s0 : @S01_BaseRing.S RI SS => @S01_BaseRing.opp RI (z0 s0))
           T T_pos
           (@partition_function_temp RI SS SO T T_pos z0)
           (@partition_function_temp_pos RI SS SO spp T T_pos z0) s)
       (@boltzmann_dist_attn RI SS SO spp D D_pos energy0 s).
Proof.
  intros RI SS SO spp T T_pos D D_pos energy0 z0 Zp H1 H2 H3 s.
  (* inverse unification: inv of the temperature partition equals inv of
     the thermodynamic partition *)
  assert (Hie : Id (@S01_BaseRing.inv_pos RI
                      (@partition_function_temp RI SS SO T T_pos z0)
                      (@partition_function_temp_pos RI SS SO spp T T_pos z0))
                     (@S01_BaseRing.inv_pos RI (@Z_thermo RI SS SO D D_pos energy0) Zp))
    by exact (inv_pos_ext (@partition_function_temp RI SS SO T T_pos z0)
               (@Z_thermo RI SS SO D D_pos energy0)
               (@partition_function_temp_pos RI SS SO spp T T_pos z0) Zp
               (id_sym H3)).
  (* pointwise factor: exp of invT times opp z equals exp of invD times
     energy *)
  assert (Hfac : Id (@S01_BaseRing.exp_neg RI
                       (@S01_BaseRing.mult RI
                          (@S01_BaseRing.inv_pos RI T T_pos)
                          (@S01_BaseRing.opp RI (z0 s))))
                    (@S01_BaseRing.exp_neg RI
                       (@S01_BaseRing.mult RI
                          (@S01_BaseRing.inv_pos RI D D_pos) (energy0 s))))
    by exact (id_cong (@S01_BaseRing.exp_neg RI)
               (id_trans
                  (id_cong2 (@S01_BaseRing.mult RI)
                     id_refl
                     (id_sym (H2 s)))
                  (id_cong2 (@S01_BaseRing.mult RI) H1
                     id_refl))).
  (* exchange, compatibility lift, and exchange closure: inv(Zf) times
     the left factor equals inv(Z) times the right factor *)
  exact (id_trans
           (mult_comm (@S01_BaseRing.inv_pos RI
                          (@partition_function_temp RI SS SO T T_pos z0)
                          (@partition_function_temp_pos RI SS SO spp T T_pos z0))
                       (@S01_BaseRing.exp_neg RI
                          (@S01_BaseRing.mult RI
                             (@S01_BaseRing.inv_pos RI T T_pos)
                             (@S01_BaseRing.opp RI (z0 s)))))
           (id_trans
              (id_cong2 (@S01_BaseRing.mult RI) Hfac Hie)
              (id_trans
                 (id_cong2 (@S01_BaseRing.mult RI) id_refl
                    (inv_pos_ext (@Z_thermo RI SS SO D D_pos energy0)
                       (@Z_thermo RI SS SO D D_pos energy0) Zp
                       (Z_thermo_pos spp D D_pos energy0)
                       id_refl))
                 (mult_comm (@S01_BaseRing.exp_neg RI
                                (@S01_BaseRing.mult RI
                                   (@S01_BaseRing.inv_pos RI D D_pos) (energy0 s)))
                            (@S01_BaseRing.inv_pos RI
                               (@Z_thermo RI SS SO D D_pos energy0)
                               (Z_thermo_pos spp D D_pos energy0)))))).
Defined.

(* ===================================================================== *)
(* Face 3: the fep_align dual face, Boltzmann on the left and softmax on *)
(* the right. The energy identification is built into the argument face  *)
(* via base := opp z; the face itself is unconditional (honest note).    *)
(* ===================================================================== *)
Theorem fic2_fep_align_face_consume :
  forall (RI : RealInterfaceEnhanced) (SS : StateSpace RI) (SO : SumOver RI SS),
  forall (z0 : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI)
         (T : @S01_BaseRing.R RI) (T_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) T),
  forall (spp : forall f : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI,
            (forall s : @S01_BaseRing.S RI SS,
               @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (f s)) ->
            @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (@sum_over_S RI SS SO f)),
  forall s : @S01_BaseRing.S RI SS,
    Id (@boltzmann_dist RI SS
           (fun s0 : @S01_BaseRing.S RI SS => @S01_BaseRing.opp RI (z0 s0))
           T T_pos
           (@partition_function_temp RI SS SO T T_pos z0)
           (@partition_function_temp_pos RI SS SO spp T T_pos z0) s)
       (@softmax_temp RI SS SO spp T T_pos z0 s).
Proof.
  intros RI SS SO z0 T T_pos spp s.
  exact (@fep_align RI SS SO z0 T T_pos spp s).
Defined.

(* ===================================================================== *)
(* Face 4: the rlhf suboptimality gap on the identified-class carrier.   *)
(* On the same carrier of the identified-instance world the gap identity *)
(* stands as usual; the identification premise records the presence of   *)
(* the named class instance on this carrier (honest note: the identity   *)
(* itself is unconditional; the identification supplies the semantic     *)
(* entry point, not a rewrite of the algebra).                           *)
(* ===================================================================== *)
Theorem fic2_rlhf_gap_identified_consume :
  forall (RI : RealInterfaceEnhanced) (SS : StateSpace RI) (SO : SumOver RI SS),
  forall (I : @FepIdentification (@S01_BaseRing.R RI)
            (@Id (@S01_BaseRing.R RI))
            (@S01_BaseRing.lt RI)
            (@S01_BaseRing.S RI SS)),
  forall (reward : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI)
         (beta : @S01_BaseRing.R RI)
         (beta_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) beta)
         (pi_ref : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
  (forall s : @S01_BaseRing.S RI SS,
     @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (pi_ref s)) ->
  forall (Z_align_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI)
            (Z_align reward beta beta_pos pi_ref))
         (pi : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
  normalized pi ->
  positive_dist pi ->
  Id (minus (align_objective reward beta pi_ref
               (pi_star reward beta beta_pos pi_ref Z_align_pos))
            (align_objective reward beta pi_ref pi))
     (@S01_BaseRing.mult RI beta
        (relative_entropy pi
           (pi_star reward beta beta_pos pi_ref Z_align_pos))).
Proof.
  intros RI SS SO I reward beta beta_pos pi_ref pi_ref_pos Z_align_pos pi
         Hp Hpos.
  exact (@rlhf_suboptimality_gap RI SS SO reward beta beta_pos pi_ref
           pi_ref_pos Z_align_pos pi Hp Hpos).
Defined.

(* ===================================================================== *)
(* Face 5: the two halves of the identified class meet on the concrete   *)
(* Cauchy-real instance (temperature and distance both one, energy as    *)
(* opp one): the instance softmax face equals the instance Boltzmann     *)
(* face at every state, through the exp congruence carrier.              *)
(* ===================================================================== *)
Theorem fic2_real_instance_gibbs_consume :
  forall s : bool,
    creq (@fic_softmax_temp Real creq clt bool FepIdentificationReal s)
         (@fic_boltzmann_dist Real creq clt bool FepIdentificationReal s).
Proof.
  intro s.
  exact (@fic_attention_is_gibbs_temp Real creq clt bool FepIdentificationReal
           fic_real_exp_neg_compat s).
Defined.

(* ===================================================================== *)
(* Assumption audit: one line per face of this piece.                    *)
(* ===================================================================== *)
Print Assumptions fic2_attention_is_gibbs_temp_id_consume.
Print Assumptions fic2_identified_boltzmann_dual.
Print Assumptions fic2_fep_align_face_consume.
Print Assumptions fic2_rlhf_gap_identified_consume.
Print Assumptions fic2_real_instance_gibbs_consume.
