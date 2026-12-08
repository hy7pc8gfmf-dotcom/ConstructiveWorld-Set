(* ========================================================================= *)
(* Module   : Arch_UpAbl_30 (Set-tree build; Main statement names kept)      *)
(* Mission. The uapkg6 supply/coverage families (temp-param full supply, EMS *)
(*   coverage, feeders, v2 assembly), the loi inflation family (abstract and *)
(*   attention instances), the mtdc ConjBridge piece, and the mtd nat/Q/Real *)
(*   Bernoulli-Doeblin unboundedness family.                                 *)
(* Dependencies. S01..S15, the UpReq*/UpAblP6*/fa5x/fka/Attn*/SecondLaw      *)
(*   family, UpAblMetaWorld3; W-B lane: the frozen UpAblMetaEngine monolith  *)
(*   is replaced by leaf-family leaves UpAblMetaEngine_mte_sub1/mte_sub2;    *)
(*   cmk_/mtw_/req_* class data flow is re-pinned to literal real_* faces.   *)
(* References. Main-tree Arch_UpAbl_30.v; theorem statement names kept.      *)
(* Constructivity. Statement faces Set-carried (real_lt/real_eq, sigT/And/  *)
(*   Not of S01, QltT/QleT'/QeqT of S02); zero axioms/admits/classical.     *)
(* J8 declared deviations. (1) Seventeen Q-Prop statement faces recast on   *)
(*   S02 Set carriers. (2) fic fields follow the Set-tree FepIdConsume face *)
(*   (creq/clt six-arg). (3) Root cure (extraction magic=0 gate): every     *)
(*   RealInterfaceEnhancedSetoid projection consumption is re-pinned to     *)
(*   the literal real_* face by file-level Local Notations (keeper4 same    *)
(*   pattern); pow_tail/scale/r_pow and the World3 two-state faces are      *)
(*   rebuilt in-file as the mtdc_/mtdw_ kits; the four loir cf2 slots keep  *)
(*   their UpReqConcFin2 providers under the re-pinned faces; the feeder    *)
(*   thermo/fold legs are restated as literal singleton folds (uapkg6c kit); *)
(*   the harch Arch slot is discharged from real_arch on mtdc_scale.        *)
(* Build. rocq c -native-compiler no -q -Q . "" Arch_UpAbl_30.v; all Closed. *)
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
Require Import UpRealLeB.
Require Import UpReqKLStrictB.
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import UpReqSumD.
Require Import UpReqAttnGibbs.
Require Import UpReqConcSoftmax.
Require Import fa56_id_carrier.
Require Import fa56c_ext.
Require Import p4a_GradSignQDec.
Require Import FepIdentClass.
From Stdlib Require Import QArith_base Qring Qabs.
Require Import UpAblP6_GibbsFamilyExt.
Require Import UpAblP6_TempDefs.
Require Import  UpAblP6_EntropyMonoSplit_B.
Require Import  UpAblP6_EntropyMonoSplit_B.
Require Import UpAblP6_S5SlotWire.
Require Import UpAblP6_ZPosLowRef.
Require Import UpAblP6_ConcMixSelFeed.
Require Import FepIdConsume.
Require Import UpAblP6_EntropyMonoSplit_C.
Require Import Arch_ToyR_02.
Require Import UpAblP6_SecondLaw_two_state.
Require Import fka_weak_triangle_ref.
Require Import AttnHardLimit218.
Require Import UpReqAttnUniformLimit.
Require Import SecondLawQuantified.
From Stdlib Require Import List.
Require Import AttnDoeblin.
Require Import UpReqUMixSelect.
Require Import fa53_compat_abs.
Require Import AbsLeId.
Require Import P7BoundedSoftmaxDeep.
Require Import UpReqConcFin2.
Require Export UpReqAlgebra.
Require Export UpReqConcMixSel.
Require Import UpAblP7_UMixSelect.
Require Import UpReqAlgebra.
Require Import UpReqDist.
Require Import UpReqSampling.
Require Import UpAblMetaWorld3.
Require Import UpAblMetaEngine_mte_sub1.
Require Import ToyR_UpAblP7_UMixSelect.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia.
Require Import S13_NLiveAudit.  (* keeper4: w_T resolution re-pin -- the bare w_T shadow order pins S13_NLiveAudit.w_T, statement-face source of pa6ul_strict_first_cut (lifts the AttnHardLimit218 shadow); statement faces untouched *)

(* ================= Sec.1 uapkg6_temp_param_full_suppl family ================= *)
Import RealInterfaceEnhancedMod.

(* keeper4: S01.Id world pinning (resolution re-route, statement faces untouched) -- the
   same-name clone kit (Id/id_refl/id_sym/id_trans/id_cong/id_cong2) shadowed the
   S01_BaseRing originals and mis-typed every bare Id/id_* face (uassw/pa6ul/loi
   supply slots; cross-module statement faces = the S01 world). In this Set-tree
   build the monolith Require is replaced by the leaf-family leaf family; this pin keeps
   bare Id/id_* faces on the S01 world (no true MetaEngine.Id reference herein). *)
Local Notation Id := S01_BaseRing.Id.
Local Notation id_refl := S01_BaseRing.id_refl.
Local Notation id_sym := S01_BaseRing.id_sym.
Local Notation id_trans := S01_BaseRing.id_trans.
Local Notation id_cong := S01_BaseRing.id_cong.
Local Notation id_cong2 := S01_BaseRing.id_cong2.

(* ---------- seven ablation pieces (explicit Requires) ---------- *)

(* Paper-6 source module: FepIdConsume (zero argument face, d-branch citation) *)

(* a face: temperature family x interface integration -- the assembled         *)
(*   temperature-argumentized full supply sentence. TempDefs export shape:    *)
(*   uap6t_* fully supplied on any positive T and any energy; GibbsFamilyExt   *)
(*   two temperature instances -- seven-branch sigT package, true proofs.      *)
Theorem uapkg6_temp_param_full_supply :
  forall (T : Real) (T_pos : real_lt real_zero T) (energy : unit -> Real),
    {_ : (forall s : unit, real_lt real_zero (uap6t_bf T T_pos energy s)) &
     {_ : real_lt real_zero (uap6t_Z T T_pos energy) &
     {_ : (forall s : unit, real_lt real_zero (uap6t_dist T T_pos energy s)) &
     {_ : real_eq (uap6t_sum1 (uap6t_dist T T_pos energy)) real_one &
     {_ : real_eq (uap6t_entropy_dist (uap6t_dist T T_pos energy)
                     (uap6t_dist_pos T T_pos energy))
                  (real_plus
                     (real_mult (real_inv_pos T T_pos)
                                (uap6t_energy_exp T T_pos energy))
                     (real_log (uap6t_Z T T_pos energy)
                               (uap6t_Z_pos T T_pos energy))) &
     {_ : (forall (p q : Real) (Hp : real_lt real_zero p)
                  (Hq : real_lt real_zero q),
             real_le_b (real_mult real_one (real_plus p (real_opp q)))
                       (real_mult real_one (real_kl_term p q Hp Hq))) &
          (forall (p q : Real) (Hp : real_lt real_zero p)
                  (Hq : real_lt real_zero q)
                  (eps : Real) (Heps : real_lt real_zero eps),
             real_le (real_mult (real_plus real_one real_one)
                                (real_plus p (real_opp q)))
                     (real_plus
                        (real_mult (real_plus real_one real_one)
                                   (real_kl_term p q Hp Hq))
                        (real_mult (real_plus real_one real_one)
                                   (real_mult p eps))))}}}}}}.
Proof.
  intros T T_pos energy.
  exact (existT _
           (fun s : unit => uap6t_bf_pos T T_pos energy s)
           (existT _
              (uap6t_Z_pos T T_pos energy)
              (existT _
                 (fun s : unit => uap6t_dist_pos T T_pos energy s)
                 (existT _
                    (uap6t_dist_normalized T T_pos energy)
                    (existT _
                       (uap6t_entropy_temp_explicit T T_pos energy)
                       (existT _
                          (fun (p q : Real) (Hp : real_lt real_zero p)
                                 (Hq : real_lt real_zero q) =>
                             uagfe_gibbs_temp_one_B p q Hp Hq)
                          (fun (p q : Real) (Hp : real_lt real_zero p)
                                 (Hq : real_lt real_zero q)
                                 (eps : Real) (Heps : real_lt real_zero eps) =>
                             uagfe_gibbs_temp_two_eps p q Hp Hq eps Heps))))))).
Qed.

(* b face: EntropyMonoSplit coverage assembly (A+B pieces vs 11 source items) *)
(*   source numbering (per source header order): #1 emsi_bt / #2 emsi_bt_pos *)
(*   #3 emsi_kl (three shorthand Lets -- B rebuilds uab_bt/uab_bt_pos/uab_kl *)
(*   with premises used via the #7-#11 export shapes; C1 covers);            *)
(*   #4-#11 theorem faces eight one-line Corollaries. A exports unchanged;   *)
(*   B exports join via beta conversion (bare real_boltzmann_dist_temp /     *)
(*   real_KL_temp clean forms, convertible with the B Let-renamed forms).    *)

(* C1 (covers #1/#2 shorthand slots): rebuilt bt pointwise positivity -- the *)
(*   upstream same-term direct supply (uab_bt_pos route, one step).          *)
Corollary uapkg6_ems_cov_bt_pos :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (u : Real) (Hu : real_lt real_zero u)
         (energy : S -> Real) (s : S),
    real_lt real_zero (real_boltzmann_dist_temp S rsu rsp u Hu energy s).
Proof.
  intros S rsu rsp u Hu energy s.
  exact (real_boltzmann_dist_temp_pos S rsu rsp u Hu energy s).
Qed.

(* C4 (covers #4 emsi_energy_pin_self): A-piece upstream direct reproof (uap63). *)
Corollary uapkg6_ems_cov_pin_self :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (energy : S -> Real) (u : Real) (Hu : real_lt real_zero u),
    real_eq
      (rsu (fun s : S =>
              real_mult
                (real_boltzmann_dist_temp S rsu rsp u Hu energy s)
                (energy s)))
      (real_energy_exp_temp S rsu rsp u Hu energy).
Proof.
  exact uap63_pin_self_updirect.
Qed.

(* C5 (covers #5 emsi_le_diff_ge_zero): A-piece independent chain (eq to le). *)
Corollary uapkg6_ems_cov_diff_ge_zero :
  forall a b : Real,
    real_le a b -> real_le real_zero (real_plus b (real_opp a)).
Proof.
  exact uap63_diff_ge_zero_indep.
Qed.

(* C6 (covers #6 emsi_le_plus_eps): A-piece generic form direct reproof.     *)
Corollary uapkg6_ems_cov_plus_eps :
  forall X eps : Real,
    real_le real_zero X -> real_lt real_zero eps ->
    real_le real_zero (real_plus X eps).
Proof.
  exact uap63_plus_eps_updirect.
Qed.

(* C7 (covers #7 emsi_kl_ge_zero_eps_mirror): B-piece dual substitution (16  *)
(*   explicit args, temperature slot T*; clean form joins the B export).     *)
Corollary uapkg6_ems_cov_kl_ge_zero_eps_mirror :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (rse : forall f g : S -> Real,
                  (forall s : S, real_eq (f s) (g s)) ->
                  real_eq (rsu f) (rsu g))
         (rsl : forall f g : S -> Real,
                  (forall s : S, real_le (f s) (g s)) ->
                  real_le (rsu f) (rsu g))
         (rln : forall (a : Real) (f : S -> Real),
                  real_eq (rsu (fun s : S => real_mult a (f s)))
                          (real_mult a (rsu f)))
         (radd : forall f g : S -> Real,
                   real_eq (rsu (fun s : S => real_plus (f s) (g s)))
                           (real_plus (rsu f) (rsu g)))
         (T_star : Real) (HT : real_lt real_zero T_star)
         (energy p : S -> Real)
         (Hp : forall s : S, real_lt real_zero (p s))
         (Hnp : real_eq (rsu p) real_one)
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le real_zero
      (real_plus (real_KL_temp S rsu rsp T_star HT energy p Hp) eps).
Proof.
  exact uab_kl_ge_zero_eps_mirror.
Qed.

(* C9 (covers #9 inst_pinned_at_peak): B-piece zero-premise peak closure.    *)
Corollary uapkg6_ems_cov_pinned_at_peak :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (T_star : Real) (HT : real_lt real_zero T_star)
         (energy : S -> Real),
    real_eq
      (rsu (fun s : S =>
              real_mult
                (real_boltzmann_dist_temp S rsu rsp T_star HT energy s)
                (energy s)))
      (real_energy_exp_temp S rsu rsp T_star HT energy).
Proof.
  exact uab_inst_pinned_at_peak.
Qed.

(* C8 (covers #8 inst_pinned): B certificate slot one Hpinned loaded.        *)
Corollary uapkg6_ems_cov_inst_pinned :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (T_star : Real) (HT : real_lt real_zero T_star)
         (energy : S -> Real),
    (forall (u : Real) (Hu : real_lt real_zero u),
       real_eq (real_energy_exp_temp S rsu rsp u Hu energy)
               (real_energy_exp_temp S rsu rsp T_star HT energy)) ->
    forall (u : Real) (Hu : real_lt real_zero u),
      real_eq
        (rsu (fun s : S =>
                real_mult
                  (real_boltzmann_dist_temp S rsu rsp u Hu energy s)
                  (energy s)))
        (real_energy_exp_temp S rsu rsp T_star HT energy).
Proof.
  exact uab_inst_pinned.
Qed.

(* C10 (covers #10 inst_kl_right): B certificate slot two Hkl_right (KL_v    *)
(*   first, no inversion; order matches the source file).                    *)
Corollary uapkg6_ems_cov_inst_kl_right :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (T_star : Real) (HT : real_lt real_zero T_star)
         (energy : S -> Real),
    (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
       real_le T_star u -> real_le u v ->
       real_le (real_KL_temp S rsu rsp T_star HT energy
                  (real_boltzmann_dist_temp S rsu rsp u Hu energy)
                  (real_boltzmann_dist_temp_pos S rsu rsp u Hu energy))
               (real_KL_temp S rsu rsp T_star HT energy
                  (real_boltzmann_dist_temp S rsu rsp v Hv energy)
                  (real_boltzmann_dist_temp_pos S rsu rsp v Hv energy))) ->
    forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
      real_le T_star u -> real_le u v ->
      forall eps : Real,
        real_lt real_zero eps ->
        real_le real_zero
          (real_plus
             (real_plus
                (real_KL_temp S rsu rsp T_star HT energy
                   (real_boltzmann_dist_temp S rsu rsp v Hv energy)
                   (real_boltzmann_dist_temp_pos S rsu rsp v Hv energy))
                (real_opp
                   (real_KL_temp S rsu rsp T_star HT energy
                      (real_boltzmann_dist_temp S rsu rsp u Hu energy)
                      (real_boltzmann_dist_temp_pos S rsu rsp u Hu energy))))
             eps).
Proof.
  exact uab_inst_kl_right.
Qed.

(* C11 (covers #11 inst_kl_left): B certificate slot three Hkl_left (KL_u).  *)
Corollary uapkg6_ems_cov_inst_kl_left :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (T_star : Real) (HT : real_lt real_zero T_star)
         (energy : S -> Real),
    (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
       real_le u v -> real_le v T_star ->
       real_le (real_KL_temp S rsu rsp T_star HT energy
                  (real_boltzmann_dist_temp S rsu rsp v Hv energy)
                  (real_boltzmann_dist_temp_pos S rsu rsp v Hv energy))
               (real_KL_temp S rsu rsp T_star HT energy
                  (real_boltzmann_dist_temp S rsu rsp u Hu energy)
                  (real_boltzmann_dist_temp_pos S rsu rsp u Hu energy))) ->
    forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
      real_le u v -> real_le v T_star ->
      forall eps : Real,
        real_lt real_zero eps ->
        real_le real_zero
          (real_plus
             (real_plus
                (real_KL_temp S rsu rsp T_star HT energy
                   (real_boltzmann_dist_temp S rsu rsp u Hu energy)
                   (real_boltzmann_dist_temp_pos S rsu rsp u Hu energy))
                (real_opp
                   (real_KL_temp S rsu rsp T_star HT energy
                      (real_boltzmann_dist_temp S rsu rsp v Hv energy)
                      (real_boltzmann_dist_temp_pos S rsu rsp v Hv energy))))
             eps).
Proof.
  exact uab_inst_kl_left.
Qed.

(* b-face closure: packaged completeness sentence (five sigT layers) -- the  *)
(*   diff/eps A-chain and B-rebuild chain side by side + A #5 o #6 combo.    *)
Corollary uapkg6_ems_coverage_complete :
  {_ : (forall a b : Real,
          real_le a b -> real_le real_zero (real_plus b (real_opp a))) &
   {_ : (forall X eps : Real,
           real_le real_zero X -> real_lt real_zero eps ->
           real_le real_zero (real_plus X eps)) &
   {_ : (forall a b eps : Real,
           real_le a b -> real_lt real_zero eps ->
           real_le real_zero (real_plus (real_plus b (real_opp a)) eps)) &
   {_ : (forall a b : Real,
           real_le a b -> real_le real_zero (real_plus b (real_opp a))) &
        (forall X eps : Real,
           real_le real_zero X -> real_lt real_zero eps ->
           real_le real_zero (real_plus X eps))}}}}.
Proof.
  exact (existT _
           uap63_diff_ge_zero_indep
           (existT _
              uap63_plus_eps_updirect
              (existT _
                 uap63_diff_eps_combo_indep
                 (existT _ uab_le_diff_ge_zero uab_le_plus_eps)))).
Qed.

(* c face: dependency-module family integration (S5SlotWire + ZPosLowRef     *)
(*   + ConcMixSelFeed). Abstract interface face: three representative slots  *)
(*   on any RealInterfaceEnhanced carrier (covariance positivity, production *)
(*   rate identity, inverse addition chain); section mirrors the sources.    *)
Section Uapkg6FeedRI.

Context {RI : RealInterfaceEnhanced}.
Context {DO : DecidableOrder RI}.
Local Existing Instance RI_base.

Let R := @S01_BaseRing.R RI.
Let zero := @S01_BaseRing.zero RI.
Let one := @S01_BaseRing.one RI.
Let plus := @S01_BaseRing.plus RI.
Let mult := @S01_BaseRing.mult RI.
Let le := @S01_BaseRing.le RI.
Let lt := @S01_BaseRing.lt RI.
Let inv_pos := @S01_BaseRing.inv_pos RI.

Theorem uapkg6_feeder_ri_abstract :
  {_ : lt zero (fa56_covariance one one) &
   {_ : Id (fa56c_entropy_production_rate unit unit
              (fun _ : unit => one) (fun _ : unit => one) tt tt)
           (mult one one) &
        (forall (a b c d : R) (Ha : lt zero a) (Hb : lt zero b),
           lt a b -> le c d ->
           lt (plus (inv_pos b Hb) c) (plus (inv_pos a Ha) d))}}.
Proof.
  exact (existT
           (fun _ : lt zero (fa56_covariance one one) =>
              {_ : Id (fa56c_entropy_production_rate unit unit
                        (fun _ : unit => one) (fun _ : unit => one) tt tt)
                   (mult one one) &
               forall (a b c d : R) (Ha : lt zero a) (Hb : lt zero b),
                 lt a b -> le c d ->
                 lt (plus (inv_pos b Hb) c) (plus (inv_pos a Ha) d)})
           uassw_covariance_unit_pos
           (existT
              (fun _ : Id (fa56c_entropy_production_rate unit unit
                             (fun _ : unit => one) (fun _ : unit => one) tt tt)
                          (mult one one) =>
                 forall (a b c d : R) (Ha : lt zero a) (Hb : lt zero b),
                   lt a b -> le c d ->
                   lt (plus (inv_pos b Hb) c) (plus (inv_pos a Ha) d))
              uassw_entropy_production_unit
              (fun (a b c d : R) (Ha : lt zero a) (Hb : lt zero b)
                     (Hab : lt a b) (Hcd : le c d) =>
                 uazlr_lf4_plus_inv_chain a b c d Ha Hb Hab Hcd))).
Qed.

End Uapkg6FeedRI.

(* literal singleton-fold kit (the sumd/Z_thermo_r provider faces carry the  *)
(*   class-dictionary data flow; the feeder legs are restated as literal     *)
(*   singleton folds with content preserved -- J8 declared).                 *)
Definition uapkg6c_en_bool : list bool := true :: false :: Datatypes.nil.

Fixpoint uapkg6c_sum_bool (f : bool -> Real) (l : list bool) : Real :=
  match l with
  | Datatypes.nil => real_zero
  | x :: t => real_plus (f x) (uapkg6c_sum_bool f t)
  end.

Theorem uapkg6c_zero_le_one : real_le real_zero real_one.
Proof.
  exact (inl real_lt_zero_one).
Qed.

Theorem uapkg6c_sum_bool_one_eval :
  real_eq (uapkg6c_sum_bool (fun _ : bool => real_one) uapkg6c_en_bool)
          (real_plus real_one (real_plus real_one real_zero)).
Proof.
  simpl. exact (real_eq_refl (real_plus real_one (real_plus real_one real_zero))).
Qed.

Definition uapkg6c_z_unit_thermo : Real :=
  real_exp_neg (real_mult (real_inv_pos real_one real_lt_zero_one) real_one).

Theorem uapkg6c_z_unit_thermo_pos : real_lt real_zero uapkg6c_z_unit_thermo.
Proof.
  exact (real_exp_neg_pos
           (real_mult (real_inv_pos real_one real_lt_zero_one) real_one)).
Qed.

(* concrete instance face: Q numeric decay supply (S5SlotWire slot 9a) plus  *)
(*   two literal supply points + the literal singleton thermo positivity.    *)
Open Scope Q_scope.
Theorem uapkg6_feeder_concrete_faces :
  {_ : QleT' (Qabs (gsq_grad (1#2)
                   (gsq_iter (1#2) (1#2) (O + Datatypes.S O) (1#2))))
           (gsq_pow (gsq_kappa (1#2) (1#2)) (Datatypes.S O)
              * Qabs (gsq_grad (1#2)
                        (gsq_iter (1#2) (1#2) O (1#2)))) &
   {_ : real_le real_zero real_one &
   {_ : real_eq (uapkg6c_sum_bool (fun _ : bool => real_one) uapkg6c_en_bool)
           (real_plus real_one (real_plus real_one real_zero)) &
        real_lt real_zero uapkg6c_z_unit_thermo}}}.
Proof.
  exact (existT _
           uassw_full_sign_decay_half
           (existT _
              uapkg6c_zero_le_one
              (existT _ uapkg6c_sum_bool_one_eval uapkg6c_z_unit_thermo_pos))).
Qed.
Close Scope Q_scope.

(* d face: engineering assembly Corollary -- paper-6 five exclusive modules  *)
(*   branch 1 GibbsFamilyExt: symmetric Jeffreys temperature face.           *)
(*   branch 2 TempDefs: temperature-node two core supplies (Z pos + norm).   *)
(*   branch 3 FepIdConsume zero-param: concrete Cauchy Gibbs==Boltzmann (the *)
(*   identification instance FepIdentificationReal present, no supply gap).  *)
(*   branch 4 EntropyMonoSplitInst: A+B coverage combo main branch.          *)
(*   branch 5 dependency family: concrete instance representative slot.      *)
Corollary uapkg6_campaign_supply_closed :
  {_ : (forall (p q b : Real) (Hp : real_lt real_zero p)
               (Hq : real_lt real_zero q) (Hb : real_lt real_zero b),
          real_le_b real_zero
            (real_mult b (real_plus (real_kl_term p q Hp Hq)
                                    (real_kl_term q p Hq Hp)))) &
   {_ : (forall (T : Real) (T_pos : real_lt real_zero T)
                (energy : unit -> Real),
            {_ : real_lt real_zero (uap6t_Z T T_pos energy) &
                 real_eq (uap6t_sum1 (uap6t_dist T T_pos energy)) real_one}) &
   {_ : (forall s : bool,
            creq (@fic_softmax_temp Real creq clt bool FepIdentificationReal s)
                 (@fic_boltzmann_dist Real creq clt bool FepIdentificationReal s)) &
   {_ : (forall a b eps : Real,
            real_le a b -> real_lt real_zero eps ->
            real_le real_zero (real_plus (real_plus b (real_opp a)) eps)) &
        real_le real_zero real_one}}}}.
Proof.
  exact (existT _
           (fun (p q b : Real) (Hp : real_lt real_zero p)
                  (Hq : real_lt real_zero q) (Hb : real_lt real_zero b) =>
              uagfe_jeffreys_sym_temp_B p q b Hp Hq Hb)
           (existT _
              (fun (T : Real) (T_pos : real_lt real_zero T)
                   (energy : unit -> Real) =>
                 existT _ (uap6t_Z_pos T T_pos energy)
                          (uap6t_dist_normalized T T_pos energy))
              (existT _
                 (fun s : bool => fic2_real_instance_gibbs_consume s)
                 (existT _ uap63_diff_eps_combo_indep
                          uapkg6c_zero_le_one)))).
Qed.

(* ---------- assumption audit (per-piece Closed, fourteen) ---------- *)
Print Assumptions uapkg6_temp_param_full_supply.
Print Assumptions uapkg6_ems_cov_bt_pos.
Print Assumptions uapkg6_ems_cov_pin_self.
Print Assumptions uapkg6_ems_cov_diff_ge_zero.
Print Assumptions uapkg6_ems_cov_plus_eps.
Print Assumptions uapkg6_ems_cov_kl_ge_zero_eps_mirror.
Print Assumptions uapkg6_ems_cov_pinned_at_peak.
Print Assumptions uapkg6_ems_cov_inst_pinned.
Print Assumptions uapkg6_ems_cov_inst_kl_right.
Print Assumptions uapkg6_ems_cov_inst_kl_left.
Print Assumptions uapkg6_ems_coverage_complete.
Print Assumptions uapkg6_feeder_ri_abstract.
Print Assumptions uapkg6_feeder_concrete_faces.
Print Assumptions uapkg6_campaign_supply_closed.

(* v2 completion assembly (pure append; the v1 sections unchanged)           *)
(* Mission: v1 (seven-piece assembly) predates EMS_C / UniformLimit /        *)
(*   two_state / fka; this section completes the assembly on four faces:     *)
(*   (1) EMS_C (15 Qed coverage verification) completeness citation: the     *)
(*      uac_e11_full_muster export-shape total citation (statement face =    *)
(*      five-component clean expansion; c_bt/c_bt_pos/c_kl inlined).         *)
(*   (2) UniformLimit (strict tier first 3 Qed) supply citation: the three   *)
(*      pa6ul_gamma_pos_supply / pa6ul_gap_le_supply / pa6ul_strict_first_   *)
(*      cut pieces bundled (Set-tree loading root: Arch_ToyR_02).            *)
(*   (3) two_state (12 Qed) whole-section instance citation: the full-arg    *)
(*      uab23_ts_second_law_eps + zero-premise anchor two-sided closure.     *)
(*   (4) fka (1 Qed) loading citation + engineering assembly v2: nine-branch *)
(*      supply closure upgrade (v1 five branches -> v2 nine).                *)
(* Constructivity notes: v1 sections and the four bodies unchanged (Require *)
(*   only); the pa6ul true-name loading root here is Arch_ToyR_02 (Set-tree  *)
(*   lane); Set-layer conjunctions packaged as sigT; six new true Qed        *)
(*   pieces (uapkg6v2_ prefix) each with own statement and proof; purely     *)
(*   constructive, zero axioms, zero admits; tail Print Assumptions audit.   *)

(* ---------- v2 dependency additions (named; Import payload not forwarded) *)

(* (1) EMS_C coverage completeness citation: uac_e11_full_muster total       *)
(*   EMS_C export shape (Section UpAblP6EmsC): S / sum / positivity / peak   *)
(*   pair / energy five params then three certificate slots (slice, growth,  *)
(*   decay); the statement face takes the clean expansion (c_bt/c_bt_pos/    *)
(*   c_kl inlined back to the upstream definition faces).                    *)
Corollary uapkg6v2_emsc_muster_total :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (T_star : Real) (HT : real_lt real_zero T_star)
         (energy : S -> Real),
    (forall (u : Real) (Hu : real_lt real_zero u),
       real_eq (real_energy_exp_temp S rsu rsp u Hu energy)
               (real_energy_exp_temp S rsu rsp T_star HT energy)) ->
    (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
       real_le T_star u -> real_le u v ->
       real_le (real_KL_temp S rsu rsp T_star HT energy
                  (real_boltzmann_dist_temp S rsu rsp u Hu energy)
                  (real_boltzmann_dist_temp_pos S rsu rsp u Hu energy))
               (real_KL_temp S rsu rsp T_star HT energy
                  (real_boltzmann_dist_temp S rsu rsp v Hv energy)
                  (real_boltzmann_dist_temp_pos S rsu rsp v Hv energy))) ->
    (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
       real_le u v -> real_le v T_star ->
       real_le (real_KL_temp S rsu rsp T_star HT energy
                  (real_boltzmann_dist_temp S rsu rsp v Hv energy)
                  (real_boltzmann_dist_temp_pos S rsu rsp v Hv energy))
               (real_KL_temp S rsu rsp T_star HT energy
                  (real_boltzmann_dist_temp S rsu rsp u Hu energy)
                  (real_boltzmann_dist_temp_pos S rsu rsp u Hu energy))) ->
    {_ : (forall (u : Real) (Hu : real_lt real_zero u),
            real_eq (rsu (fun s : S => real_mult
                              (real_boltzmann_dist_temp S rsu rsp u Hu energy s)
                              (energy s)))
                    (real_energy_exp_temp S rsu rsp T_star HT energy)) &
     {_ : (forall (u v : Real) (Hu : real_lt real_zero u)
                 (Hv : real_lt real_zero v),
             real_le T_star u -> real_le u v ->
             forall eps : Real, real_lt real_zero eps ->
             real_le real_zero
               (real_plus
                  (real_plus
                     (real_KL_temp S rsu rsp T_star HT energy
                        (real_boltzmann_dist_temp S rsu rsp v Hv energy)
                        (real_boltzmann_dist_temp_pos S rsu rsp v Hv energy))
                     (real_opp
                        (real_KL_temp S rsu rsp T_star HT energy
                           (real_boltzmann_dist_temp S rsu rsp u Hu energy)
                           (real_boltzmann_dist_temp_pos S rsu rsp u Hu energy))))
                  eps)) &
     {_ : (forall (u v : Real) (Hu : real_lt real_zero u)
                 (Hv : real_lt real_zero v),
             real_le u v -> real_le v T_star ->
             forall eps : Real, real_lt real_zero eps ->
             real_le real_zero
               (real_plus
                  (real_plus
                     (real_KL_temp S rsu rsp T_star HT energy
                        (real_boltzmann_dist_temp S rsu rsp u Hu energy)
                        (real_boltzmann_dist_temp_pos S rsu rsp u Hu energy))
                     (real_opp
                        (real_KL_temp S rsu rsp T_star HT energy
                           (real_boltzmann_dist_temp S rsu rsp v Hv energy)
                           (real_boltzmann_dist_temp_pos S rsu rsp v Hv energy))))
                  eps)) &
     {_ : real_eq (real_energy_exp_temp S rsu rsp T_star HT energy)
                  (rsu (fun s : S => real_mult
                              (real_boltzmann_dist_temp S rsu rsp T_star HT
                                 energy s)
                              (energy s))) &
          (forall a b : Real, real_le a b ->
             real_le real_zero
               (real_plus (real_plus b (real_opp a)) real_one))}}}}.
Proof.
  intros S rsu rsp T_star HT energy Hslice Hgrowth Hdecay.
  exact (uac_e11_full_muster S rsu rsp T_star HT energy Hslice Hgrowth Hdecay).
Qed.

(* (2) UniformLimit strict-tier supply citation: three-piece bundle (gamma>0 *)
(*   + true gap gap_le + strict main statement first construction). The      *)
(*   statement face quotes the upstream shape verbatim (true off-point).     *)
Corollary uapkg6v2_unilim_strict_supply :
  {_ : real_lt real_zero pa6ul_gamma &
   {_ : (forall x : bool, Not (Id x true) ->
           real_le (real_plus (pa6ul_z x) pa6ul_gamma) (pa6ul_z true)) &
        (forall eps : Real, real_lt real_zero eps ->
           sigT (fun T0 : Real =>
             And (real_lt real_zero T0)
               (forall (T : Real) (Ht : real_lt real_zero T),
                 real_lt T T0 ->
                 real_le
                   (real_list_sum bool
                      (fun x : bool =>
                         real_abs (real_minus_r
                             (alm_uniform bool pa6ul_vocab pa6ul_eq_dec true
                                pa6ul_m_in x)
                             (w_T bool pa6ul_vocab pa6ul_vocab_ne pa6ul_z T Ht
                                x)))
                      pa6ul_vocab)
                   eps)))}}.
Proof.
  exact (existT _
           pa6ul_gamma_pos_supply
           (existT _ pa6ul_gap_le_supply pa6ul_strict_first_cut)).
Qed.

(* (3) two_state whole-section instance citation: the two_state instance     *)
(*   face of the SlqSecondLaw list sum (uab23_ts_second_law_eps full-arg).   *)
Corollary uapkg6v2_ts_second_law_face :
  forall (T : Real) (Ht : real_lt real_zero T) (energy p : ts_state -> Real)
         (Hp : forall s : ts_state, real_lt real_zero (p s))
         (Hnp : real_eq (ts_lsumf p) real_one)
         (Henergy : real_eq
                      (ts_lsumf (fun s : ts_state =>
                                   real_mult (p s) (energy s)))
                      (real_energy_exp_temp ts_state ts_lsumf ts_lsumpos T Ht
                         energy))
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le (real_entropy_dist ts_state ts_lsumf p Hp)
            (real_plus
               (real_entropy_dist ts_state ts_lsumf
                  (slq_boltz ts_state ts_lsumf ts_lsumpos T Ht energy)
                  (slq_boltz_pos ts_state ts_lsumf ts_lsumpos T Ht energy))
               eps).
Proof.
  exact uab23_ts_second_law_eps.
Qed.

(* (3b) anchor-closed form: zero-premise instance pick (T:=real_one,         *)
(*   p:=Boltzmann itself) two-sided closure (anchor_closed_lower/upper).     *)
Corollary uapkg6v2_ts_anchor_two_side :
  forall eps : Real, real_lt real_zero eps ->
    {_ : real_le
           (real_minus_r
              (slq_kl_cur_boltz ts_state ts_sumf uab23_ts_sumpos real_one
                 real_lt_zero_one ts_energy uab23_ts_boltz_one
                 uab23_ts_boltz_one_pos)
              (slq_entropy_gain ts_state ts_sumf uab23_ts_sumpos real_one
                 real_lt_zero_one ts_energy uab23_ts_boltz_one
                 uab23_ts_boltz_one_pos))
           eps &
     real_le
       (real_minus_r
          (slq_entropy_gain ts_state ts_sumf uab23_ts_sumpos real_one
             real_lt_zero_one ts_energy uab23_ts_boltz_one
             uab23_ts_boltz_one_pos)
          (slq_kl_cur_boltz ts_state ts_sumf uab23_ts_sumpos real_one
             real_lt_zero_one ts_energy uab23_ts_boltz_one
             uab23_ts_boltz_one_pos))
       eps}.
Proof.
  intros eps Heps.
  exact (existT _ (uab23_ts_anchor_closed_lower eps Heps)
                  (uab23_ts_anchor_closed_upper eps Heps)).
Qed.

(* (4) fka citation + engineering assembly v2 (section context follows the   *)
(*   S01/fa53/WTC/fka pattern: Context {RI}{DO} + RI_base + bare Lets).      *)
Section Uapkg6V2Fka.

Context {RI : RealInterfaceEnhanced}.
Context {DO : DecidableOrder RI}.
Local Existing Instance RI_base.

Let R := @S01_BaseRing.R RI.
Let le := @S01_BaseRing.le RI.
Let mult := @S01_BaseRing.mult RI.
Let plus := @S01_BaseRing.plus RI.

(* (4a) citation slot: binary Gram kernel loading face (fka piece) direct    *)
(*   citation -- statement face = fka export face, proof term @-explicit.    *)
Corollary uapkg6v2_fka_gram_face :
  forall a b c d : R,
    le (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))
       (mult (plus (mult a a) (mult b b)) (plus (mult c c) (mult d d))).
Proof.
  intros a b c d.
  exact (@fka_weak_triangle_ref RI DO a b c d).
Qed.

(* (4b) engineering assembly v2: nine-branch supply closure upgrade         *)
(*   (v1 five -> v2 nine): branch 1 GibbsFamilyExt Jeffreys; branch 2        *)
(*   TempDefs two; branch 3 FepIdConsume Gibbs==Boltzmann; branch 4 EMS      *)
(*   A+B combo; branch 5 dependency concrete; branch 6 EMS_C peak dual;      *)
(*   branch 7 UniformLimit strict pair (gamma>0 + gap_le);                   *)
(*   branch 8 two_state zero-premise anchors; branch 9 fka loading.          *)
(*   All nine proof terms cite true proofs; any face mismatch fails typecheck. *)
Corollary uapkg6v2_campaign_supply_closed_v2 :
  {_ : (forall (p q b : Real) (Hp : real_lt real_zero p)
               (Hq : real_lt real_zero q) (Hb : real_lt real_zero b),
          real_le_b real_zero
            (real_mult b (real_plus (real_kl_term p q Hp Hq)
                                    (real_kl_term q p Hq Hp)))) &
   {_ : (forall (T : Real) (T_pos : real_lt real_zero T)
                (energy : unit -> Real),
            {_ : real_lt real_zero (uap6t_Z T T_pos energy) &
                 real_eq (uap6t_sum1 (uap6t_dist T T_pos energy)) real_one}) &
   {_ : (forall s : bool,
            creq (@fic_softmax_temp Real creq clt bool FepIdentificationReal s)
                 (@fic_boltzmann_dist Real creq clt bool FepIdentificationReal s)) &
   {_ : (forall a b eps : Real,
            real_le a b -> real_lt real_zero eps ->
            real_le real_zero (real_plus (real_plus b (real_opp a)) eps)) &
   {_ : real_le real_zero real_one &
   {_ : (forall (Sc : Type) (rsu : (Sc -> Real) -> Real)
                (rsp : forall f : Sc -> Real,
                         (forall s : Sc, real_lt real_zero (f s)) ->
                         real_lt real_zero (rsu f))
                (Tc : Real) (HTc : real_lt real_zero Tc)
                (energy : Sc -> Real),
            real_eq (real_energy_exp_temp Sc rsu rsp Tc HTc energy)
                    (rsu (fun s : Sc => real_mult
                                (real_boltzmann_dist_temp Sc rsu rsp Tc HTc
                                   energy s)
                                (energy s)))) &
   {_ : real_lt real_zero pa6ul_gamma &
   {_ : (forall x : bool, Not (Id x true) ->
            real_le (real_plus (pa6ul_z x) pa6ul_gamma) (pa6ul_z true)) &
   {_ : (forall eps : Real, real_lt real_zero eps ->
            {_ : real_le
                   (real_minus_r
                      (slq_kl_cur_boltz ts_state ts_sumf uab23_ts_sumpos
                         real_one real_lt_zero_one ts_energy
                         uab23_ts_boltz_one uab23_ts_boltz_one_pos)
                      (slq_entropy_gain ts_state ts_sumf uab23_ts_sumpos
                         real_one real_lt_zero_one ts_energy
                         uab23_ts_boltz_one uab23_ts_boltz_one_pos))
                   eps &
                 real_le
                   (real_minus_r
                      (slq_entropy_gain ts_state ts_sumf uab23_ts_sumpos
                         real_one real_lt_zero_one ts_energy
                         uab23_ts_boltz_one uab23_ts_boltz_one_pos)
                      (slq_kl_cur_boltz ts_state ts_sumf uab23_ts_sumpos
                         real_one real_lt_zero_one ts_energy
                         uab23_ts_boltz_one uab23_ts_boltz_one_pos))
                   eps}) &
        (forall a b c d : R,
           le (mult (plus (mult a c) (mult b d))
                    (plus (mult a c) (mult b d)))
              (mult (plus (mult a a) (mult b b))
                    (plus (mult c c) (mult d d))))}}}}}}}}}.
Proof.
  exact (existT _
           (fun (p q b : Real) (Hp : real_lt real_zero p)
                   (Hq : real_lt real_zero q) (Hb : real_lt real_zero b) =>
              uagfe_jeffreys_sym_temp_B p q b Hp Hq Hb)
           (existT _
              (fun (T : Real) (T_pos : real_lt real_zero T)
                   (energy : unit -> Real) =>
                 existT _ (uap6t_Z_pos T T_pos energy)
                          (uap6t_dist_normalized T T_pos energy))
              (existT _
                 (fun s : bool => fic2_real_instance_gibbs_consume s)
                 (existT _ uap63_diff_eps_combo_indep
                 (existT _ uapkg6c_zero_le_one
                 (existT _
                    (fun (Sc : Type) (rsu : (Sc -> Real) -> Real)
                           (rsp : forall f : Sc -> Real,
                                    (forall s : Sc, real_lt real_zero (f s)) ->
                                    real_lt real_zero (rsu f))
                           (Tc : Real) (HTc : real_lt real_zero Tc)
                           (energy : Sc -> Real) =>
                       uac_e9b_peak_sym Sc rsu rsp Tc HTc energy)
                    (existT _
                       pa6ul_gamma_pos_supply
                       (existT _
                          pa6ul_gap_le_supply
                          (existT _
                             (fun (eps : Real) (Heps : real_lt real_zero eps) =>
                                existT _ (uab23_ts_anchor_closed_lower eps Heps)
                                         (uab23_ts_anchor_closed_upper eps Heps))
                             (fun (a b c d : R) =>
                                fka_weak_triangle_ref RI DO a b c d)))))))))).
Qed.

End Uapkg6V2Fka.

(* ---------- v2 assumption audit (per-piece Closed, six) ---------- *)
Print Assumptions uapkg6v2_emsc_muster_total.
Print Assumptions uapkg6v2_unilim_strict_supply.
Print Assumptions uapkg6v2_ts_second_law_face.
Print Assumptions uapkg6v2_ts_anchor_two_side.
Print Assumptions uapkg6v2_fka_gram_face.
Print Assumptions uapkg6v2_campaign_supply_closed_v2.
(* ================= Sec.2 loi_le_one_four family ================= *)
(* ================= Sec.1 loi_le_one_four family ================= *)
(* ================= Sec.1 abstract inflation law (interface layer) ================= *)

Section LoInflation.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

(* keeper4: S01 interface pinning -- the RealInterfaceEnhancedMod req-version
   same-name projections shadow the S01_BaseRing originals, and the donor
   form @zero RI feeds RI into the Set argument slot and mis-types (the
   donor section had no such import). Section-local Notation pins below. *)
Local Notation zero := S01_BaseRing.zero.
Local Notation one := S01_BaseRing.one.
Local Notation le := S01_BaseRing.le.
Local Notation lt := S01_BaseRing.lt.
Local Notation plus := S01_BaseRing.plus.
Local Notation mult := S01_BaseRing.mult.
Local Notation inv_pos := S01_BaseRing.inv_pos.
Local Notation inv_pos_correct := S01_BaseRing.inv_pos_correct.
Local Notation plus_zero := S01_BaseRing.plus_zero.
Local Notation mult_assoc := S01_BaseRing.mult_assoc.
Local Notation mult_comm := S01_BaseRing.mult_comm.
Local Notation mult_one := S01_BaseRing.mult_one.
Local Notation mult_zero := S01_BaseRing.mult_zero.
Local Notation le_refl := S01_BaseRing.le_refl.
Local Notation le_trans := S01_BaseRing.le_trans.
Local Notation le_lt_trans := S01_BaseRing.le_lt_trans.
Local Notation lt_le_iff := S01_BaseRing.lt_le_iff.
Local Notation le_id_l := S01_BaseRing.le_id_l.
Local Notation le_id_r := S01_BaseRing.le_id_r.
Local Notation lt_id_l := S01_BaseRing.lt_id_l.
Local Notation one_pos := S01_BaseRing.one_pos.
Local Notation le_plus_compat := S01_BaseRing.le_plus_compat.
Local Notation plus_positive := S01_BaseRing.plus_positive.
Local Notation mult_positive := S01_BaseRing.mult_positive.
Local Notation le_mult_compat := S01_BaseRing.le_mult_compat.
Local Notation le_mult_compat_weak := S01_BaseRing.le_mult_compat_weak.
Local Notation inv_pos_pos := S01_BaseRing.inv_pos_pos.
Local Notation inv_pos_le_compat := S01_BaseRing.inv_pos_le_compat.

Let R := @S01_BaseRing.R RI.
Let one := @one RI.
Let zero := @zero RI.
Let le := @le RI.
Let lt := @lt RI.
Let plus := @plus RI.
Let mult := @mult RI.

(* interface argument: mixed lt+le addition monotonicity (same-name as      *)
(*   UpReqUMixSelect, for ums_pow_tail; declared in-section, not exported)   *)
Variable lt_plus_compat_lt_le : forall a b c d : R,
  lt a b -> le c d -> lt (plus a c) (plus b d).

(* ---- fixed arguments: TV0 / budget (fixed throughout) ---- *)
Variable TV0 : R.
Variable Htv0 : le zero TV0.
Variable budget : R.
Variable Hbudget : lt zero budget.

(* ---- inflation argument: lo (= expf(-Delta/T) in the attention instance) ---- *)
Variable lo : R.
Variable Hlo0 : lt zero lo.
Variable Hds1 : lt (mult lo lo) one.   (* delta* < 1: Doeblin certificate *)

(* Arch premise (the ums_k_select shape: le premise + nat-scale ums_scale form) *)
Variable Harch : forall x : R, le zero x ->
  sigT (fun N : nat => lt x (ums_scale (Datatypes.S N) one)).

(* ---- scaling constants: two / four and their inverses ---- *)
Let two := plus one one.
Let Htwo0 : lt zero two := plus_positive one one one_pos one_pos.
Let inv2 := inv_pos two Htwo0.
Let four := plus two two.
Let Hfour0 : lt zero four := plus_positive two two Htwo0 Htwo0.
Let inv4 := inv_pos four Hfour0.

(* ---- two configs: lo and lo/2; delta* := lo^2, delta2* := (lo/2)^2 = delta*/4 ---- *)
Let lo_half := mult lo inv2.
Let ds := mult lo lo.
Let ds2 := mult lo_half lo_half.
Let kap := minus one ds.
Let kap2 := minus one ds2.

(* ---- the two configs' Arch input = explicit selector k-bound ---- *)
Let Hds0 : lt zero ds := mult_positive lo lo Hlo0 Hlo0.
Let Hwb : lt zero (mult ds budget) :=
  mult_positive ds budget Hds0 Hbudget.
Let ub := mult TV0 (inv_pos (mult ds budget) Hwb).
Let Hlohalf0 : lt zero lo_half :=
  mult_positive lo inv2 Hlo0 (inv_pos_pos two Htwo0).
Let Hds2_0 : lt zero ds2 := mult_positive lo_half lo_half Hlohalf0 Hlohalf0.
Let Hwb2 : lt zero (mult ds2 budget) :=
  mult_positive ds2 budget Hds2_0 Hbudget.
Let ub2 := mult TV0 (inv_pos (mult ds2 budget) Hwb2).

(* ---------- basic order lemmas ---------- *)

(* 1 <= 4 (1 <= 2 <= 4). *)
Lemma loi_le_one_four : le one four.
Proof.
  apply (le_trans one (plus one one) four).
  - exact (ums_le_plus_r one one (lt_le_iff zero one (inl one_pos))).
  - exact (ums_le_plus_r two two
             (le_id_l zero (plus zero zero) two
                (id_sym (plus_zero zero))
                (le_plus_compat zero one zero one
                   (lt_le_iff zero one (inl one_pos))
                   (lt_le_iff zero one (inl one_pos))))).
Qed.

(* ---------- ring-law identities (interface-layer Id chains, no ring) ---------- *)

(* 2*inv2 == 1. *)
Lemma loi_inv2_two : Id (mult two inv2) one.
Proof.
  exact (inv_pos_correct two Htwo0).
Qed.

(* inv2*four == two (i.e. 4/2). *)
Lemma loi_inv2_four_two : Id (mult inv2 four) two.
Proof.
  apply (id_trans (mult_comm inv2 four)).
  apply (id_trans (mult_plus_distr_r two two inv2)).
  apply (id_trans (id_cong2 plus
             (inv_pos_correct two Htwo0)
             (inv_pos_correct two Htwo0))).
  exact (id_refl : Id (plus one one) two).
Qed.

(* inverse extensionality: a == b (both positive) implies inv a == inv b *)
Lemma loi_inv_wd : forall (a b : R) (Ha : lt zero a) (Hb : lt zero b),
  Id a b -> Id (inv_pos a Ha) (inv_pos b Hb).
Proof.
  intros a b Ha Hb Hab.
  apply (mult_cancel_l b (inv_pos a Ha) (inv_pos b Hb) Hb).
  exact (id_trans
           (id_trans
              (id_cong (fun x => mult x (inv_pos a Ha)) (id_sym Hab))
              (inv_pos_correct a Ha))
           (id_sym (inv_pos_correct b Hb))).
Qed.

(* ---------- (1) delta* halving law: (lo/2)^2 * 4 == lo^2 ---------- *)
Lemma loi_ds2_scale : Id (mult four ds2) ds.
Proof.
  assert (H1 : Id (mult four lo_half) (mult lo two)).
  { exact (id_trans (mult_assoc four lo inv2)
           (id_trans
              (id_cong2 mult (mult_comm four lo) (id_refl : Id inv2 inv2))
           (id_trans (id_sym (mult_assoc lo four inv2))
           (id_cong (fun x => mult lo x)
              (id_trans (mult_comm four inv2) loi_inv2_four_two))))). }
  assert (H2 : Id (mult four (mult lo_half lo_half))
                  (mult (mult four lo_half) lo_half)).
  { exact (mult_assoc four lo_half lo_half). }
  assert (H3 : Id (mult (mult four lo_half) lo_half)
                  (mult (mult lo two) lo_half)).
  { exact (id_cong2 mult H1 (id_refl : Id lo_half lo_half)). }
  assert (H4 : Id (mult (mult lo two) lo_half)
                  (mult (mult (mult lo two) lo) inv2)).
  { exact (mult_assoc (mult lo two) lo inv2). }
  assert (H5 : Id (mult (mult (mult lo two) lo) inv2)
                  (mult (mult (mult lo lo) two) inv2)).
  { exact (id_trans
             (id_cong2 mult (id_sym (mult_assoc lo two lo))
                             (id_refl : Id inv2 inv2))
             (id_cong2 mult
                (id_trans (id_cong (fun x => mult lo x) (mult_comm two lo))
                          (mult_assoc lo lo two))
                (id_refl : Id inv2 inv2))). }
  assert (H6 : Id (mult (mult (mult lo lo) two) inv2) ds).
  { exact (id_trans (id_sym (mult_assoc (mult lo lo) two inv2))
           (id_trans (id_cong (fun x => mult (mult lo lo) x) loi_inv2_two)
                     (mult_one (mult lo lo)))). }
  exact (id_trans (id_trans (id_trans H2 H3) H4) (id_trans H5 H6)).
Qed.

(* (lo/2)^2 <= lo^2 (via 1 <= 4 and loi_ds2_scale) *)
Lemma loi_ds2_le_ds : le ds2 ds.
Proof.
  apply (le_trans ds2 (mult ds2 one) ds).
  - exact (le_id_r ds2 ds2 (mult ds2 one)
             (id_sym (mult_one ds2)) (le_refl ds2)).
  - apply (le_trans (mult ds2 one) (mult ds2 four) ds).
    + exact (le_mult_compat_r ds2 one four
               (lt_le_iff zero ds2 (inl Hds2_0)) (loi_le_one_four)).
    + exact (le_id_l (mult ds2 four) ds ds
               (id_trans (mult_comm ds2 four) loi_ds2_scale) (le_refl ds)).
Qed.

(* delta2* = (lo/2)^2 < 1 (kappa2 certificate) *)
Lemma loi_ds2_lt_one : lt ds2 one.
Proof.
  exact (le_lt_trans ds2 ds one loi_ds2_le_ds Hds1).
Qed.


(* ---------- core quadrupling law: ub(lo/2) == 4 * ub(lo) ---------- *)
Lemma loi_ub2_quad : Id ub2 (mult four ub).
Proof.
  assert (Hsplit : Id (mult ds budget) (mult four (mult ds2 budget))).
  { exact (id_trans (id_cong2 mult (id_sym loi_ds2_scale)
                                   (id_refl : Id budget budget))
                    (id_sym (mult_assoc four ds2 budget))). }
  assert (Hbinv : Id (inv_pos (mult ds budget) Hwb)
                     (mult inv4 (inv_pos (mult ds2 budget) Hwb2))).
  { exact (id_trans
             (loi_inv_wd (mult ds budget)
                         (mult four (mult ds2 budget))
                         Hwb
                         (mult_positive four (mult ds2 budget)
                            Hfour0 Hwb2)
                         Hsplit)
             (inv_pos_mult_distr four (mult ds2 budget)
                                 Hfour0 Hwb2)). }
  assert (Hub' : Id ub (mult inv4 ub2)).
  { exact (id_trans (id_cong (fun x => mult TV0 x) Hbinv)
           (id_trans (mult_assoc TV0 inv4
                        (inv_pos (mult ds2 budget) Hwb2))
           (id_trans
              (id_cong2 mult (mult_comm TV0 inv4)
                        (id_refl : Id (inv_pos (mult ds2 budget) Hwb2)
                                      (inv_pos (mult ds2 budget) Hwb2)))
              (id_sym (mult_assoc inv4 TV0
                         (inv_pos (mult ds2 budget) Hwb2)))))). }
  assert (Hfin : Id (mult four (mult inv4 ub2)) ub2).
  { exact (id_trans (mult_assoc four inv4 ub2)
           (id_trans (id_cong2 mult
                        (inv_pos_correct four Hfour0)
                        (id_refl : Id ub2 ub2))
                     (ums_mult_one_l ub2))). }
  exact (id_sym (id_trans (id_cong (fun x => mult four x) Hub') Hfin)).
Qed.

(* ---------- inflation law: dual-config budget attainment + quadruple bound -- *)
(* k1 attains kappa^k1 * TV0 < budget (kappa := 1 - lo^2); k2 attains          *)
(*   kappa2^k2 * TV0 < budget (kappa2 := 1 - (lo/2)^2); and k2 > 4*ub(lo)      *)
(*   = 4*TV0/(lo^2*budget): halving lo exactly quadruples the k-bound.         *)
Theorem loi_lo_inflation :
  sigT (fun k1 : nat =>
    sigT (fun k2 : nat =>
      And (lt (mult (r_pow kap k1) TV0) budget)
        (And (lt (mult (r_pow kap2 k2) TV0) budget)
             (lt (mult four ub) (ums_scale k2 one))))).
Proof.
  assert (Hub : le zero ub).
  { exact (le_id_l zero
             (mult zero (inv_pos (mult ds budget) Hwb))
             (mult TV0 (inv_pos (mult ds budget) Hwb))
             (id_sym (id_trans
                (mult_comm zero (inv_pos (mult ds budget) Hwb))
                (mult_zero (inv_pos (mult ds budget) Hwb))))
             (le_mult_compat_weak zero TV0
                (inv_pos (mult ds budget) Hwb)
                (lt_le_iff zero (inv_pos (mult ds budget) Hwb)
                             (inl (inv_pos_pos (mult ds budget) Hwb)))
                Htv0)). }
  assert (Hub2 : le zero ub2).
  { exact (le_id_l zero
             (mult zero (inv_pos (mult ds2 budget) Hwb2))
             (mult TV0 (inv_pos (mult ds2 budget) Hwb2))
             (id_sym (id_trans
                (mult_comm zero (inv_pos (mult ds2 budget) Hwb2))
                (mult_zero (inv_pos (mult ds2 budget) Hwb2))))
             (le_mult_compat_weak zero TV0
                (inv_pos (mult ds2 budget) Hwb2)
                (lt_le_iff zero (inv_pos (mult ds2 budget) Hwb2)
                             (inl (inv_pos_pos (mult ds2 budget) Hwb2)))
                Htv0)). }
  destruct (Harch ub Hub) as [N1 HN1].
  destruct (Harch ub2 Hub2) as [N2 HN2].
  destruct (ums_pow_tail lt_plus_compat_lt_le kap TV0 budget ds N1 Hwb
              Hds0 Hds1
              (id_refl : Id kap (minus one ds)) Htv0
              (lt_le_iff zero budget (inl Hbudget)) HN1) as [k1 Hk1].
  pose (Hp2 := ums_pow_tail lt_plus_compat_lt_le kap2 TV0 budget ds2 N2 Hwb2
                 Hds2_0 loi_ds2_lt_one
                 (id_refl : Id kap2 (minus one ds2)) Htv0
                 (lt_le_iff zero budget (inl Hbudget)) HN2).
  exists k1. exists (projT1 Hp2). split.
  - exact Hk1.
  - split.
    + exact (projT2 Hp2).
    + exact (lt_id_l (mult four ub) ub2 (ums_scale (projT1 Hp2) one)
               (id_sym loi_ub2_quad) HN2).
Defined.

(* ---------- k-bound antitone law ---------- *)
(* lo^2 <= lo'^2 implies ub(lo') <= ub(lo): a weaker Doeblin constant gives    *)
(*   a larger explicit selector k-bound -- the onset quantitative law.         *)
Lemma loi_ub_antitone :
  forall (lo' : R) (Htv0s : lt zero TV0)
         (Hlo2b : lt zero (mult (mult lo' lo') budget)),
  le ds (mult lo' lo') ->
  le (mult TV0 (inv_pos (mult (mult lo' lo') budget) Hlo2b)) ub.
Proof.
  intros lo' Htv0s Hlo2b Hle.
  assert (Hdsb_le : le (mult ds budget) (mult (mult lo' lo') budget)).
  { exact (le_mult_compat ds (mult lo' lo') budget Hbudget Hle). }
  assert (Hinv : le (inv_pos (mult (mult lo' lo') budget) Hlo2b)
                    (inv_pos (mult ds budget) Hwb)).
  { exact (inv_pos_le_compat (mult ds budget)
                             (mult (mult lo' lo') budget)
                             Hwb Hlo2b Hdsb_le). }
  exact (le_id_l
           (mult TV0 (inv_pos (mult (mult lo' lo') budget) Hlo2b))
           (mult (inv_pos (mult (mult lo' lo') budget) Hlo2b) TV0)
           ub
           (mult_comm TV0 (inv_pos (mult (mult lo' lo') budget) Hlo2b))
           (le_id_r
              (mult (inv_pos (mult (mult lo' lo') budget) Hlo2b) TV0)
              (mult (inv_pos (mult ds budget) Hwb) TV0)
              ub
              (mult_comm (inv_pos (mult ds budget) Hwb) TV0)
              (le_mult_compat
                 (inv_pos (mult (mult lo' lo') budget) Hlo2b)
                 (inv_pos (mult ds budget) Hwb)
                 TV0 Htv0s Hinv))).
Qed.

End LoInflation.

(* ================= Sec.2 attention instantiation (BoundedSoftmax kernel) ==== 
   the BoundedSoftmax family instantiated with the UpReqAttnMixTime-style    
   argument face; lo := expf(invT * (-Delta)), delta_star := lo * lo (exact). *)

Section LoInflationAttn.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.

(* keeper4: S01 interface pinning -- same as the LoInflation section note (the
   req-version projections shadow S01; section-local, statement faces intact). *)
Local Notation zero := S01_BaseRing.zero.
Local Notation one := S01_BaseRing.one.
Local Notation le := S01_BaseRing.le.
Local Notation lt := S01_BaseRing.lt.
Local Notation plus := S01_BaseRing.plus.
Local Notation mult := S01_BaseRing.mult.
Local Notation opp := S01_BaseRing.opp.
Local Notation abs := S01_BaseRing.abs.
Local Notation inv_pos := S01_BaseRing.inv_pos.
Local Notation mult_comm := S01_BaseRing.mult_comm.
Local Notation mult_zero := S01_BaseRing.mult_zero.
Local Notation le_lt_trans := S01_BaseRing.le_lt_trans.
Local Notation lt_le_iff := S01_BaseRing.lt_le_iff.
Local Notation le_id_l := S01_BaseRing.le_id_l.
Local Notation one_pos := S01_BaseRing.one_pos.
Local Notation plus_positive := S01_BaseRing.plus_positive.
Local Notation mult_positive := S01_BaseRing.mult_positive.
Local Notation le_mult_compat_weak := S01_BaseRing.le_mult_compat_weak.
Local Notation inv_pos_pos := S01_BaseRing.inv_pos_pos.

Let R := @S01_BaseRing.R RI.
Let zero := @zero RI.
Let one := @one RI.
Let le := @le RI.
Let lt := @lt RI.
Let plus := @plus RI.
Let mult := @mult RI.
Let sum_over_S := @sum_over_S RI SS SO.
Let tv := @tv_dist RI SS SO.

(* ---- BoundedSoftmax interface set (the BoundedSoftmax argument face) ---- *)
Variable enum : list S.
Variable enum_nonempty : Not (Id enum nil).
Variable temp : R.
Variable temp_pos : lt zero temp.
Variable Delta : R.
Variable Delta_pos : lt zero Delta.
Variable z : S -> S -> R.
Variable z_lb : forall s s' : S, le (opp Delta) (z s s').
Variable z_ub : forall s s' : S, le (z s s') Delta.
Variable expf : R -> R.
Variable expf_pos : forall x : R, lt zero (expf x).
Variable expf_zero : Id (expf zero) one.
Variable expf_plus : forall a b : R, Id (expf (plus a b)) (mult (expf a) (expf b)).
Variable expf_mono_lt : forall a b : R, lt a b -> lt (expf a) (expf b).
Variable expf_mono_le : forall a b : R, le a b -> le (expf a) (expf b).
Variable bs_swap : forall f : S -> S -> R,
  Id (sum_over_S (fun s : S => sum_over_S (fun s' : S => f s s')))
     (sum_over_S (fun s' : S => sum_over_S (fun s : S => f s s'))).
Variable bs_abs : forall a : R, le zero a -> Id (abs a) a.
Variable bs_lpc : forall a b c d : R, lt a b -> le c d -> lt (plus a c) (plus b d).
Variable sum_eq_list : forall g : S -> R, Id (sum_over_S g) (bs_list_sum g enum).

(* ---- kernel instance (explicit instantiation of the argument face) ---- *)
Let invT := inv_pos temp temp_pos.
Let lo := expf (mult invT (opp Delta)).
Let delta_star := mult lo lo.
Let amt_kernel : S -> S -> R :=
  bs_kernel enum enum_nonempty temp temp_pos Delta z z_lb expf expf_pos
            expf_mono_le sum_eq_list.

(* ---- scaling constants and two configs (same shape as Sec.1) ---- *)
Let two := plus one one.
Let Htwo0 : lt zero two := plus_positive one one one_pos one_pos.
Let inv2 := inv_pos two Htwo0.
Let four := plus two two.
Let Hfour0 : lt zero four := plus_positive two two Htwo0 Htwo0.
Let lo_half_star := mult lo inv2.

Let Hlo0 : lt zero lo := expf_pos (mult invT (opp Delta)).
Let ds_star_pos : lt zero delta_star := mult_positive lo lo Hlo0 Hlo0.
Let Hlohalf0 : lt zero lo_half_star :=
  mult_positive lo inv2 Hlo0 (inv_pos_pos two Htwo0).
Let Hds2s0 : lt zero (mult lo_half_star lo_half_star) :=
  mult_positive lo_half_star lo_half_star Hlohalf0 Hlohalf0.

(* delta* < 1 (direct from bs_delta_star_lt_one) *)
Lemma loi_attn_ds_lt_one : lt delta_star one.
Proof.
  exact (bs_delta_star_lt_one temp temp_pos Delta Delta_pos expf expf_pos
           expf_zero expf_plus expf_mono_lt).
Qed.

(* ---------- attention-kernel TV inflation law ---------- *)
(* under the same Arch witness the selector returns a step count k with:       *)
(*   TV(T^k mu, T^k nu) < budget and k > TV0/(delta* * budget) (dominating).   *)
Theorem loi_attention_inflation :
  forall mu nu : S -> R,
  Id (sum_over_S mu) one -> Id (sum_over_S nu) one ->
  forall (budget : R) (Hbudget : lt zero budget),
  (forall x : R, le zero x ->
     sigT (fun N : nat => lt x (ums_scale (Datatypes.S N) one))) ->
  sigT (fun k : nat =>
    And (lt (tv (@u_titer RI SS SO amt_kernel k mu)
                (@u_titer RI SS SO amt_kernel k nu)) budget)
        (lt (mult (tv mu nu)
                  (inv_pos (mult delta_star budget)
                     (mult_positive delta_star budget ds_star_pos Hbudget)))
            (ums_scale k one))).
Proof.
  intros mu nu Hmu Hnu budget Hbudget Harch.
  assert (Htvnn : le zero (tv mu nu)) by exact (tv_dist_nonneg mu nu).
  pose (HwbA := mult_positive delta_star budget ds_star_pos Hbudget).
  assert (Hub : le zero (mult (tv mu nu)
                          (inv_pos (mult delta_star budget) HwbA))).
  { exact (le_id_l zero
             (mult zero (inv_pos (mult delta_star budget) HwbA))
             (mult (tv mu nu) (inv_pos (mult delta_star budget) HwbA))
             (id_sym (id_trans
                (mult_comm zero (inv_pos (mult delta_star budget) HwbA))
                (mult_zero (inv_pos (mult delta_star budget) HwbA))))
             (le_mult_compat_weak zero (tv mu nu)
                (inv_pos (mult delta_star budget) HwbA)
                (lt_le_iff zero (inv_pos (mult delta_star budget) HwbA)
                             (inl (inv_pos_pos (mult delta_star budget)
                                    HwbA)))
                Htvnn)). }
  destruct (Harch (mult (tv mu nu)
                     (inv_pos (mult delta_star budget) HwbA)) Hub) as [N HN].
  pose (Hp := ums_pow_tail bs_lpc (minus one delta_star) (tv mu nu) budget
                 delta_star N HwbA ds_star_pos loi_attn_ds_lt_one
                 (id_refl : Id (minus one delta_star)
                               (minus one delta_star))
                 Htvnn (lt_le_iff zero budget (inl Hbudget)) HN).
  exists (projT1 Hp). split.
  - apply (le_lt_trans _
             (mult (r_pow (minus one delta_star) (projT1 Hp)) (tv mu nu))
             budget).
    + exact (bounded_softmax_tv_iter enum enum_nonempty temp temp_pos
               Delta Delta_pos z z_lb z_ub expf expf_pos expf_zero
               expf_plus expf_mono_lt expf_mono_le bs_swap bs_abs bs_lpc
               sum_eq_list (projT1 Hp) mu nu Hmu Hnu).
    + exact (projT2 Hp).
  - exact HN.
Defined.

(* ---------- exact quadrupling law on the attention kernel ---------- *)
(* TV0 := tv mu nu and budget fixed: ub(lo/2) == 4 * ub(lo) (Id).              *)
Theorem loi_attention_halving_quad :
  forall (mu nu : S -> R) (budget : R) (Hbudget : lt zero budget),
  Id (mult (tv mu nu)
         (inv_pos (mult (mult lo_half_star lo_half_star) budget)
                  (mult_positive (mult lo_half_star lo_half_star) budget
                     Hds2s0 Hbudget)))
     (mult four
        (mult (tv mu nu)
           (inv_pos (mult delta_star budget)
              (mult_positive delta_star budget ds_star_pos Hbudget)))).
Proof.
  intros mu nu budget Hbudget.
  exact (loi_ub2_quad (tv mu nu) budget Hbudget lo Hlo0).
Qed.

(* ---------- full-arg instantiation of loi_lo_inflation at attention TV0/lo ---------- *)
Theorem loi_attention_inflation_half :
  forall mu nu : S -> R,
  Id (sum_over_S mu) one -> Id (sum_over_S nu) one ->
  forall (budget : R) (Hbudget : lt zero budget),
  (forall x : R, le zero x ->
     sigT (fun N : nat => lt x (ums_scale (Datatypes.S N) one))) ->
  sigT (fun k1 : nat =>
    sigT (fun k2 : nat =>
      And (lt (mult (r_pow (minus one delta_star) k1) (tv mu nu)) budget)
        (And (lt (mult (r_pow (minus one (mult lo_half_star lo_half_star)) k2)
                     (tv mu nu)) budget)
             (lt (mult four
                    (mult (tv mu nu)
                       (inv_pos (mult delta_star budget)
                          (mult_positive delta_star budget ds_star_pos
                             Hbudget))))
                 (ums_scale k2 one))))).
Proof.
  intros mu nu Hmu Hnu budget Hbudget Harch.
  exact (loi_lo_inflation bs_lpc (tv mu nu) (tv_dist_nonneg mu nu)
           budget Hbudget lo Hlo0 loi_attn_ds_lt_one Harch).
Qed.


(* ================= certificate slots dissolved in place (signature-keeping) ==== *)
(* bs_swap slot: derived wholesale from the sum_eq_list slot and list Fubini   *)
(*   combinatorics (p7d_swap_of_sum_eq_list full-arg supply, not a slot).      *)

Context {DO : DecidableOrder RI}.

Theorem loir_bs_swap : forall f : S -> S -> R,
  Id (sum_over_S (fun s : S => sum_over_S (fun s' : S => f s s')))
     (sum_over_S (fun s' : S => sum_over_S (fun s : S => f s s'))).
Proof.
  intro f.
  exact (p7d_swap_of_sum_eq_list enum sum_eq_list f).
Qed.

(* bs_abs slot: abs nonnegative identity (ali_abs_ge_zero_id supply).          *)
Theorem loir_bs_abs : forall a : R, le zero a -> Id (abs a) a.
Proof.
  intros a Ha.
  exact (ali_abs_ge_zero_id a Ha).
Qed.

(* bs_lpc slot: mixed lt/le strict addition monotonicity (fa53 supply).        *)
Theorem loir_bs_lpc : forall a b c d : R,
  lt a b -> le c d -> lt (plus a c) (plus b d).
Proof.
  intros a b c d Hab Hcd.
  exact (@fa53_lt_plus_compat_lt_le_dec RI DO a b c d Hab Hcd).
Qed.

End LoInflationAttn.

(* audit port: Print Assumptions (all expected Closed)                         *)

Print Assumptions loi_ds2_scale.
Print Assumptions loi_ub2_quad.
Print Assumptions loi_lo_inflation.
Print Assumptions loi_ub_antitone.
Print Assumptions loi_attention_inflation.
Print Assumptions loi_attention_halving_quad.
Print Assumptions loi_attention_inflation_half.

(* ================= concrete-realizable reading dissolution block ============ *)

(* expf slot five fields: real_expf_realizable packaging projections (the
   uabd1x split shape); Id-face slots take the req form on the canonical carrier. *)
Definition loir_expf : Real -> Real := projT1 real_expf_realizable.

Theorem loir_expf_pos : forall x : Real, real_lt real_zero (loir_expf x).
Proof.
  intro x.
  exact (fst (projT2 real_expf_realizable) x).
Qed.

Theorem loir_expf_zero : real_eq (loir_expf real_zero) real_one.
Proof.
  exact (fst (snd (projT2 real_expf_realizable))).
Qed.

Theorem loir_expf_plus : forall a b : Real,
  real_eq (loir_expf (real_plus a b)) (real_mult (loir_expf a) (loir_expf b)).
Proof.
  exact (fst (snd (snd (projT2 real_expf_realizable)))).
Qed.

Theorem loir_expf_mono_lt : forall a b : Real,
  real_lt a b -> real_lt (loir_expf a) (loir_expf b).
Proof.
  exact (fst (snd (snd (snd (projT2 real_expf_realizable))))).
Qed.

Theorem loir_expf_mono_le : forall a b : Real,
  real_le a b -> real_le (loir_expf a) (loir_expf b).
Proof.
  exact (snd (snd (snd (snd (projT2 real_expf_realizable))))).
Qed.


(*   folding machine elementwise agrees with bs_list_sum, by induction on en). *)
Section LoiResSumEqListIdt.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.

(* keeper4: S01 interface pinning -- same as the LoInflation section note      *)
(*   (req-version projections shadow S01; section-local, statement faces intact). *)
Local Notation zero := S01_BaseRing.zero.
Local Notation plus := S01_BaseRing.plus.
Local Notation R := S01_BaseRing.R.

Fixpoint loir_idt_list_sum (f : S -> R) (l : list S) : R :=
  match l with
  | nil => @zero RI
  | x :: t => @plus RI (f x) (loir_idt_list_sum f t)
  end.

Definition loir_idt_sumf (en : list S) (f : S -> R) : R :=
  loir_idt_list_sum f en.

Theorem loir_sum_eq_list : forall (en : list S) (g : S -> R),
  Id (loir_idt_sumf en g) (AttnDoeblin.bs_list_sum g en).
Proof.
  intros en g.
  unfold loir_idt_sumf.
  induction en as [| x t IH].
  - exact id_refl.
  - simpl. exact (id_cong2 (@plus RI) id_refl IH).
Qed.

End LoiResSumEqListIdt.

Import RealInterfaceEnhancedMod.

(* ============ root-cure world re-pin block (keeper4 same pattern) ========== *)
(* Every name below is re-pinned from the RealInterfaceEnhancedSetoid        *)
(*   projection face to the literal real_* face; the mtdc_/mtdw_ engines     *)
(*   rebuild the pow_tail/scale/r_pow machinery and the World3 two-state     *)
(*   faces in-file so no class-dictionary data flow remains downstream.      *)
From Stdlib Require Import ZArith.

Definition mtdc_minus (a b : Real) : Real := real_plus a (real_opp b).

Fixpoint mtdc_r_pow (x : Real) (n : nat) : Real :=
  match n with
  | Datatypes.O => real_one
  | Datatypes.S m => real_mult x (mtdc_r_pow x m)
  end.

Fixpoint mtdc_scale (k : nat) (w : Real) : Real :=
  match k with
  | Datatypes.O => real_zero
  | Datatypes.S m => real_plus w (mtdc_scale m w)
  end.

(* pairwise-convention wrappers over the diagonal S07 compat lemmas *)
Definition mtdc_plus_compat (x1 x2 y1 y2 : Real)
           (H12 : real_eq x1 x2) (H34 : real_eq y1 y2) :
  real_eq (real_plus x1 y1) (real_plus x2 y2) :=
  RealSetoid.real_eq_plus_compat x1 y1 x2 y2 H12 H34.

Definition mtdc_mult_compat (x1 x2 y1 y2 : Real)
           (H12 : real_eq x1 x2) (H34 : real_eq y1 y2) :
  real_eq (real_mult x1 y1) (real_mult x2 y2) :=
  RealSetoid.real_eq_mult_compat x1 y1 x2 y2 H12 H34.

Local Notation zero := real_zero.
Local Notation one := real_one.
Local Notation plus := real_plus.
Local Notation mult := real_mult.
Local Notation opp := real_opp.
Local Notation abs := real_abs.
Local Notation lt := real_lt.
Local Notation le := real_le.
Local Notation req := real_eq.
Local Notation inv_pos := real_inv_pos.
Local Notation plus_assoc := real_plus_assoc.
Local Notation plus_comm := real_plus_comm.
Local Notation plus_zero := real_plus_zero.
Local Notation plus_opp := real_plus_opp.
Local Notation mult_assoc := real_mult_assoc.
Local Notation mult_comm := real_mult_comm.
Local Notation mult_one := real_mult_one.
Local Notation mult_zero := real_mult_zero.
Local Notation distrib := real_distrib.
Local Notation lt_trans := real_lt_trans.
Local Notation le_refl := real_le_refl.
Local Notation le_trans := real_le_trans.
Local Notation le_lt_trans := real_le_lt_trans.
Local Notation lt_le_trans := real_lt_le_trans.
Local Notation le_id_l := RealSetoid.real_le_id_l.
Local Notation le_id_r := RealSetoid.real_le_id_r.
Local Notation lt_id_l := RealSetoid.real_lt_id_l.
Local Notation lt_id_r := RealSetoid.real_lt_id_r.
Local Notation lt_le_iff := RealSetoid.real_lt_le_iff_req.
Local Notation one_pos := real_lt_zero_one.
Local Notation plus_positive := real_plus_positive.
Local Notation mult_positive := real_mult_positive.
Local Notation lt_plus_compat := real_lt_plus_compat.
Local Notation lt_plus_compat_lt_le := real_lt_plus_compat_lt_le.
Local Notation le_plus_compat := real_le_plus_compat.
Local Notation lt_mult_compat := real_mult_lt_compat.
Local Notation le_mult_compat := real_le_mult_compat.
Local Notation le_mult_compat_weak := real_le_mult_compat_weak.
Local Notation inv_pos_correct := real_inv_pos_correct.
Local Notation inv_pos_pos := real_inv_pos_pos.
Local Notation inv_pos_ext := real_inv_pos_ext.
Local Notation inv_pos_le_compat := real_inv_pos_le_compat.
Local Notation req_refl := real_eq_refl.
Local Notation req_sym := real_eq_sym.
Local Notation req_trans := real_eq_trans.
Local Notation req_plus_compat := mtdc_plus_compat.
Local Notation req_mult_compat := mtdc_mult_compat.
Local Notation req_opp_compat := RealSetoid.real_eq_opp_compat.
Local Notation req_abs_compat := RealSetoid.real_eq_abs_compat.
Local Notation abs_pos := real_abs_pos_req.
Local Notation abs_opp := real_abs_opp.
Local Notation abs_zero := real_abs_zero_req.
Local Notation abs_mult := real_abs_mult_req.
Local Notation req_minus := mtdc_minus.
Local Notation req_r_pow := mtdc_r_pow.
Local Notation reqd_opp_zero := real_opp_zero.
Local Notation req_two_pos := real_two_pos.
(* ---- congruence and algebra twins (literal face) ---- *)

Lemma mtdc_mult_one_l : forall x : Real, req (mult one x) x.
Proof.
  intro x. exact (req_trans _ _ _ (mult_comm one x) (mult_one x)).
Defined.

Lemma mtdc_plus_congr_l : forall (a x y : Real), req x y -> req (plus a x) (plus a y).
Proof.
  intros a x y H. exact (req_plus_compat a a x y (req_refl a) H).
Defined.
Arguments mtdc_plus_congr_l a {x y} _.

Lemma mtdc_plus_congr_r : forall (b x y : Real), req x y -> req (plus x b) (plus y b).
Proof.
  intros b x y H. exact (req_plus_compat x y b b H (req_refl b)).
Defined.
Arguments mtdc_plus_congr_r b {x y} _.

Lemma mtdc_two_mult : forall a : Real, req (mult (plus one one) a) (plus a a).
Proof.
  intro a.
  apply (req_trans _ (plus (mult one a) (mult one a))).
  - exact (req_sym _ _ (real_distrib_r one one a)).
  - exact (req_trans _ _ _
             (mtdc_plus_congr_r (mult one a) (mtdc_mult_one_l a))
             (mtdc_plus_congr_l a (mtdc_mult_one_l a))).
Defined.

Lemma mtdc_mult_congr_l : forall (a x y : Real), req x y -> req (mult a x) (mult a y).
Proof.
  intros a x y H. exact (req_mult_compat a a x y (req_refl a) H).
Defined.
Arguments mtdc_mult_congr_l a {x y} _.

Lemma mtdc_mult_congr_r : forall (b x y : Real), req x y -> req (mult x b) (mult y b).
Proof.
  intros b x y H. exact (req_mult_compat x y b b H (req_refl b)).
Defined.
Arguments mtdc_mult_congr_r b {x y} _.

Lemma mtdc_plus_swap_mid : forall a b c d : Real,
  req (plus (plus a b) (plus c d)) (plus (plus a c) (plus b d)).
Proof.
  intros a b c d.
  apply (req_trans _ (plus a (plus b (plus c d)))).
  - exact (req_sym _ _ (plus_assoc a b (plus c d))).
  - apply (req_trans _ (plus a (plus c (plus b d)))).
    + exact (mtdc_plus_congr_l a
               (req_trans _ _ _
                  (plus_assoc b c d)
                  (req_trans _ _ _
                     (req_plus_compat (plus b c) (plus c b) d d
                        (plus_comm b c) (req_refl d))
                     (req_sym _ _ (plus_assoc c b d))))).
    + exact (plus_assoc a c (plus b d)).
Defined.

Lemma mtdc_mult_swap : forall a b c : Real,
  req (mult (mult a b) c) (mult b (mult a c)).
Proof.
  intros a b c.
  exact (req_trans _ _ _
           (req_mult_compat (mult a b) (mult b a) c c
              (mult_comm a b) (req_refl c))
           (req_sym _ _ (mult_assoc b a c))).
Defined.

Lemma mtdc_mult_div : forall (x y : Real) (H : lt zero x),
  req (mult x (mult y (inv_pos x H))) y.
Proof.
  intros x y H.
  apply (req_trans _ (mult (mult x y) (inv_pos x H)) _).
  { exact (mult_assoc x y (inv_pos x H)). }
  apply (req_trans _ (mult (mult y x) (inv_pos x H)) _).
  { exact (mtdc_mult_congr_r (inv_pos x H) (mult_comm x y)). }
  apply (req_trans _ (mult y (mult x (inv_pos x H))) _).
  { exact (req_sym _ _ (mult_assoc y x (inv_pos x H))). }
  apply (req_trans _ (mult y one) _).
  { exact (mtdc_mult_congr_l y (inv_pos_correct x H)). }
  exact (mult_one y).
Defined.

Lemma mtdc_mult_opp_l : forall a b : Real, req (mult a (opp b)) (opp (mult a b)).
Proof.
  intros a b. exact (req_sym _ _ (real_opp_mult a b)).
Defined.

Lemma mtdc_mult_opp_r : forall a b : Real, req (mult (opp a) b) (opp (mult a b)).
Proof.
  intros a b. exact (req_sym _ _ (real_opp_mult_r a b)).
Defined.

Lemma mtdc_minus_plus_cancel : forall a b : Real, req (plus (req_minus a b) b) a.
Proof.
  intros a b. unfold req_minus.
  apply (req_trans _ (plus a (plus (opp b) b)) _).
  { exact (req_sym _ _ (plus_assoc a (opp b) b)). }
  apply (req_trans _ (plus a zero) _).
  { exact (mtdc_plus_congr_l a
             (req_trans _ _ _ (plus_comm (opp b) b) (plus_opp b))). }
  exact (plus_zero a).
Defined.

Lemma mtdc_minus_compat : forall a b c d : Real,
  req a b -> req c d -> req (req_minus a c) (req_minus b d).
Proof.
  intros a b c d Hab Hcd. unfold req_minus.
  exact (req_plus_compat a b (opp c) (opp d) Hab (req_opp_compat c d Hcd)).
Defined.

Lemma mtdc_minus_plus_congr_l : forall a b c : Real,
  req (req_minus (plus a b) (plus a c)) (req_minus b c).
Proof.
  intros a b c. unfold req_minus.
  apply (req_trans (plus (plus a b) (opp (plus a c)))
                   (plus (plus a b) (plus (opp a) (opp c)))).
  - exact (req_plus_compat (plus a b) (plus a b) (opp (plus a c))
                           (plus (opp a) (opp c))
                           (req_refl (plus a b)) (req_opp_plus a c)).
  - apply (req_trans (plus (plus a b) (plus (opp a) (opp c)))
                     (plus (plus a (opp a)) (plus b (opp c)))).
    + exact (mtdc_plus_swap_mid a b (opp a) (opp c)).
    + apply (req_trans (plus (plus a (opp a)) (plus b (opp c)))
                       (plus zero (plus b (opp c)))).
      * exact (req_plus_compat (plus a (opp a)) zero (plus b (opp c))
                               (plus b (opp c))
                               (plus_opp a) (req_refl (plus b (opp c)))).
      * apply (req_trans (plus zero (plus b (opp c)))
                         (plus (plus b (opp c)) zero)).
        -- exact (plus_comm zero (plus b (opp c))).
        -- exact (plus_zero (plus b (opp c))).
Qed.

Lemma mtdc_minus_factor_pt : forall x y k : Real,
  req (req_minus (mult x k) (mult y k)) (mult (req_minus x y) k).
Proof.
  intros x y k. unfold req_minus.
  apply (req_trans (plus (mult x k) (opp (mult y k)))
                   (plus (mult x k) (mult (opp y) k))).
  - exact (req_plus_compat (mult x k) (mult x k) (opp (mult y k))
                           (mult (opp y) k)
                           (req_refl (mult x k))
                           (real_opp_mult_r y k)).
  - exact (real_distrib_r x (opp y) k).
Qed.

Lemma mtdc_minus_plus_distr : forall a b c d : Real,
  req (req_minus (plus a b) (plus c d)) (plus (req_minus a c) (req_minus b d)).
Proof.
  intros a b c d. unfold req_minus.
  apply (req_trans (plus (plus a b) (opp (plus c d)))
                   (plus (plus a b) (plus (opp c) (opp d)))).
  - exact (req_plus_compat (plus a b) (plus a b) (opp (plus c d))
                           (plus (opp c) (opp d))
                           (req_refl (plus a b)) (req_opp_plus c d)).
  - exact (mtdc_plus_swap_mid a b (opp c) (opp d)).
Qed.

Lemma mtdc_mult_minus_distr_l : forall a b c : Real,
  req (mult a (req_minus b c)) (req_minus (mult a b) (mult a c)).
Proof.
  intros a b c. unfold req_minus.
  apply (req_trans (mult a (plus b (opp c)))
                   (plus (mult a b) (mult a (opp c)))).
  - exact (distrib a b (opp c)).
  - exact (req_plus_compat (mult a b) (mult a b) (mult a (opp c))
                           (opp (mult a c))
                           (req_refl (mult a b)) (mtdc_mult_opp_l a c)).
Qed.

Lemma mtdc_opp_minus : forall a b : Real,
  req (opp (req_minus a b)) (plus (opp a) b).
Proof.
  intros a b. unfold req_minus.
  apply (req_trans (opp (plus a (opp b))) (plus (opp a) (opp (opp b)))).
  - exact (req_opp_plus a (opp b)).
  - exact (mtdc_plus_congr_l (opp a) (real_opp_opp b)).
Qed.

Lemma mtdc_le_mult_nonneg_t12 : forall a b : Real,
  le zero a -> le zero b -> le zero (mult a b).
Proof.
  intros a b Ha Hb.
  destruct Ha as [Halt | Haleq]; destruct Hb as [Hblt | Hbleq].
  - exact (inl (real_mult_pos_compat a b Halt Hblt)).
  - apply (le_id_r zero (mult a zero) (mult a b)).
    + exact (req_sym _ _ (req_mult_compat a a b zero (req_refl a) (req_sym _ _ Hbleq))).
    + apply (le_id_r zero zero (mult a zero)).
      * exact (req_sym _ _ (mult_zero a)).
      * exact (le_refl zero).
  - apply (le_id_r zero (mult zero b) (mult a b)).
    + exact (req_sym _ _ (req_mult_compat a zero b b (req_sym _ _ Haleq) (req_refl b))).
    + apply (le_id_r zero zero (mult zero b)).
      * exact (req_sym _ _ (req_trans _ _ _ (mult_comm zero b) (mult_zero b))).
      * exact (le_refl zero).
  - exact (inr (req_sym _ _
             (req_trans _ _ _
                (req_mult_compat a zero b zero (req_sym _ _ Haleq)
                   (req_sym _ _ Hbleq))
                (mult_zero zero)))).
Qed.

Lemma mtdc_le_mult_compat_r : forall a b c : Real,
  le zero a -> le b c -> le (mult a b) (mult a c).
Proof.
  intros a b c Ha Hbc. destruct Ha as [Halt | Haleq].
  - exact (RealSetoid.real_le_id_r (mult a b) (mult c a) (mult a c)
             (mult_comm c a)
             (RealSetoid.real_le_id_l (mult a b) (mult b a) (mult c a)
                (mult_comm a b)
                (mte_le_mult_compat_r b c a Hbc Halt))).
  - exact (inr (req_trans _ _ _
             (req_trans _ _ _
                (req_mult_compat a zero b b (req_sym _ _ Haleq) (req_refl b))
                (req_trans _ _ _ (mult_comm zero b) (mult_zero b)))
             (req_sym _ _ (req_trans _ _ _
                (req_mult_compat a zero c c (req_sym _ _ Haleq) (req_refl c))
                (req_trans _ _ _ (mult_comm zero c) (mult_zero c)))))).
Qed.

Lemma mtdc_le_plus_r : forall x d : Real, le zero d -> le x (plus x d).
Proof.
  intros x d Hd.
  exact (le_id_l x (plus x zero) (plus x d)
           (req_sym _ _ (plus_zero x))
           (le_plus_compat x x zero d (le_refl x) Hd)).
Defined.

Lemma mtdc_mult_cancel_l : forall (a b c : Real) (Ha : lt zero a),
  req (mult a b) (mult a c) -> req b c.
Proof.
  intros a b c Ha Habc.
  assert (Hl : req (mult (mult a b) (inv_pos a Ha)) b).
  { apply (req_trans _ (mult a (mult b (inv_pos a Ha)))).
    - exact (req_sym _ _ (mult_assoc a b (inv_pos a Ha))).
    - exact (mtdc_mult_div a b Ha). }
  assert (Hr : req (mult (mult a c) (inv_pos a Ha)) c).
  { apply (req_trans _ (mult a (mult c (inv_pos a Ha)))).
    - exact (req_sym _ _ (mult_assoc a c (inv_pos a Ha))).
    - exact (mtdc_mult_div a c Ha). }
  apply (req_trans b (mult (mult a b) (inv_pos a Ha)) c).
  - exact (req_sym _ _ Hl).
  - apply (req_trans _ (mult (mult a c) (inv_pos a Ha))).
    + exact (req_mult_compat (mult a b) (mult a c)
               (inv_pos a Ha) (inv_pos a Ha) Habc (req_refl (inv_pos a Ha))).
    + exact Hr.
Qed.

Lemma mtdc_inv_pos_mult_distr : forall (a b : Real) (Ha : lt zero a) (Hb : lt zero b),
  req (inv_pos (mult a b) (mult_positive a b Ha Hb))
      (mult (inv_pos a Ha) (inv_pos b Hb)).
Proof.
  intros a b Ha Hb.
  apply (real_inv_unique (mult a b)
           (inv_pos (mult a b) (mult_positive a b Ha Hb))
           (mult (inv_pos a Ha) (inv_pos b Hb))).
  - exact (inv_pos_correct (mult a b) (mult_positive a b Ha Hb)).
  - apply (req_trans _ (mult a (mult b (mult (inv_pos a Ha) (inv_pos b Hb))))).
    + exact (req_sym _ _ (mult_assoc a b
              (mult (inv_pos a Ha) (inv_pos b Hb)))).
    + apply (req_trans _
                 (mult a (mult (inv_pos a Ha) (mult b (inv_pos b Hb))))).
      * exact (mtdc_mult_congr_l a
          (req_trans _ _ _
             (mult_assoc b (inv_pos a Ha) (inv_pos b Hb))
             (req_trans _ _ _
                (req_mult_compat (mult b (inv_pos a Ha)) (mult (inv_pos a Ha) b)
                   (inv_pos b Hb) (inv_pos b Hb)
                   (mult_comm b (inv_pos a Ha)) (req_refl (inv_pos b Hb)))
                (req_sym _ _ (mult_assoc (inv_pos a Ha) b (inv_pos b Hb)))))).
      * apply (req_trans _ (mult (mult a (inv_pos a Ha))
                                 (mult b (inv_pos b Hb)))).
        -- exact (mult_assoc a (inv_pos a Ha)
                         (mult b (inv_pos b Hb))).
        -- apply (req_trans _ (mult one (mult b (inv_pos b Hb)))).
           ++ exact (req_mult_compat (mult a (inv_pos a Ha)) one
                       (mult b (inv_pos b Hb)) (mult b (inv_pos b Hb))
                       (inv_pos_correct a Ha)
                       (req_refl (mult b (inv_pos b Hb)))).
           ++ apply (req_trans _ (mult b (inv_pos b Hb))).
              ** exact (mtdc_mult_one_l (mult b (inv_pos b Hb))).
              ** exact (inv_pos_correct b Hb).
Qed.

Lemma mtdc_omd_lt_one : forall w : Real,
  lt zero w -> lt w one -> lt zero (req_minus one w).
Proof.
  intros w Hw0 Hw1. unfold req_minus.
  exact (lt_id_l zero (plus w (opp w)) (plus one (opp w))
           (req_sym _ _ (plus_opp w))
           (lt_plus_compat_lt_le w one (opp w) (opp w) Hw1 (le_refl (opp w)))).
Defined.

Lemma mtdc_rpow_eq_compat : forall (x y : Real) (k : nat),
  req x y -> req (mtdc_r_pow x k) (mtdc_r_pow y k).
Proof.
  intros x y k Hxy. induction k as [| k IH].
  - exact (req_refl one).
  - exact (req_mult_compat x y _ _ Hxy IH).
Defined.

Lemma mtdc_rpow_pos : forall (a : Real) (k : nat),
  lt zero a -> lt zero (mtdc_r_pow a k).
Proof.
  intros a k Ha. induction k as [| k IH].
  - exact one_pos.
  - exact (mult_positive a (mtdc_r_pow a k) Ha IH).
Defined.

Lemma mtdc_scale_nonneg : forall (w : Real) (k : nat),
  le zero w -> le zero (mtdc_scale k w).
Proof.
  intros w k Hw. induction k as [| k IH].
  - exact (le_refl zero).
  - exact (le_id_l zero (plus zero zero) (plus w (mtdc_scale k w))
             (req_sym _ _ (plus_zero zero))
             (le_plus_compat zero w zero (mtdc_scale k w) Hw IH)).
Defined.

Lemma mtdc_scale_S_pos : forall (w : Real) (k : nat),
  lt zero w -> lt zero (mtdc_scale (Datatypes.S k) w).
Proof.
  intros w k Hw.
  exact (lt_id_l zero (plus zero zero) (plus w (mtdc_scale k w))
           (req_sym _ _ (plus_zero zero))
           (lt_plus_compat_lt_le zero w zero (mtdc_scale k w)
              Hw (mtdc_scale_nonneg w k (lt_le_iff zero w (inl Hw))))).
Defined.

Lemma mtdc_boost_pos : forall (w : Real) (k : nat),
  le zero w -> lt zero (plus one (mtdc_scale k w)).
Proof.
  intros w k Hw.
  exact (lt_id_l zero (plus zero zero) (plus one (mtdc_scale k w))
           (req_sym _ _ (plus_zero zero))
           (lt_plus_compat_lt_le zero one zero (mtdc_scale k w)
              one_pos (mtdc_scale_nonneg w k Hw))).
Defined.

Lemma mtdc_scale_congr : forall (k : nat) (x y : Real),
  req x y -> req (mtdc_scale k x) (mtdc_scale k y).
Proof.
  intros k. induction k as [| k IH]; intros x y Hxy.
  - exact (req_refl zero).
  - exact (req_plus_compat x y (mtdc_scale k x) (mtdc_scale k y) Hxy
             (IH x y Hxy)).
Defined.

Lemma mtdc_scale_mult_distrib : forall (k : nat) (x z : Real),
  req (mult (mtdc_scale k x) z) (mtdc_scale k (mult x z)).
Proof.
  intros k. induction k as [| k IH]; intros x z.
  - exact (req_trans _ _ _ (mult_comm zero z) (mult_zero z)).
  - apply (req_trans _ (mult z (plus x (mtdc_scale k x))) _).
    { exact (mult_comm (plus x (mtdc_scale k x)) z). }
    apply (req_trans _ (plus (mult z x) (mult z (mtdc_scale k x))) _).
    { exact (distrib z x (mtdc_scale k x)). }
    apply (req_trans _ (plus (mult x z) (mult z (mtdc_scale k x))) _).
    { exact (mtdc_plus_congr_r (mult z (mtdc_scale k x)) (mult_comm z x)). }
    apply (req_trans _ (plus (mult x z) (mult (mtdc_scale k x) z)) _).
    { exact (mtdc_plus_congr_l (mult x z) (mult_comm z (mtdc_scale k x))). }
    apply (req_trans _ (plus (mult x z) (mtdc_scale k (mult x z))) _).
    { exact (mtdc_plus_congr_l (mult x z) (IH x z)). }
    exact (req_refl _).
Defined.

Lemma mtdc_scale_nat_one : forall m : nat,
  req (mtdc_scale m one) (mte_nat_to_R m).
Proof.
  intro m. induction m as [| m IH].
  - exact (req_refl zero).
  - exact (mtdc_plus_congr_l one IH).
Defined.

(* ---- the Bernoulli upper-bound chain (literal-face replay of the       ---- *)
(*      req-face cmk chain)                                                ---- *)

Lemma mtdc_bernoulli_cancel : forall w s : Real,
  req (plus (mult (req_minus one w) (plus one (plus w s))) (mult (plus w s) w))
       (plus one s).
Proof.
  intros w s. unfold req_minus.
  apply (req_trans _ (plus (plus (mult (plus one (opp w)) one)
                                 (mult (plus one (opp w)) (plus w s)))
                             (mult (plus w s) w)) _).
  { exact (mtdc_plus_congr_r (mult (plus w s) w)
             (distrib (plus one (opp w)) one (plus w s))). }
  apply (req_trans _ (plus (plus (plus one (opp w))
                                 (mult (plus one (opp w)) (plus w s)))
                             (mult (plus w s) w)) _).
  { exact (mtdc_plus_congr_r (mult (plus w s) w)
             (mtdc_plus_congr_r (mult (plus one (opp w)) (plus w s))
                (mult_one (plus one (opp w))))). }
  apply (req_trans _ (plus (plus (plus one (opp w))
                                 (mult (plus w s) (plus one (opp w))))
                             (mult (plus w s) w)) _).
  { exact (mtdc_plus_congr_r (mult (plus w s) w)
             (mtdc_plus_congr_l (plus one (opp w))
                (mult_comm (plus one (opp w)) (plus w s)))). }
  apply (req_trans _ (plus (plus (plus one (opp w))
                                 (plus (mult (plus w s) one)
                                       (mult (plus w s) (opp w))))
                             (mult (plus w s) w)) _).
  { exact (mtdc_plus_congr_r (mult (plus w s) w)
             (mtdc_plus_congr_l (plus one (opp w))
                (distrib (plus w s) one (opp w)))). }
  apply (req_trans _ (plus (plus (plus one (opp w))
                                 (plus (plus w s) (mult (plus w s) (opp w))))
                             (mult (plus w s) w)) _).
  { exact (mtdc_plus_congr_r (mult (plus w s) w)
             (mtdc_plus_congr_l (plus one (opp w))
                (mtdc_plus_congr_r (mult (plus w s) (opp w))
                   (mult_one (plus w s))))). }
  apply (req_trans _ (plus (plus (plus one (opp w))
                                 (plus (plus w s) (opp (mult (plus w s) w))))
                             (mult (plus w s) w)) _).
  { exact (mtdc_plus_congr_r (mult (plus w s) w)
             (mtdc_plus_congr_l (plus one (opp w))
                (mtdc_plus_congr_l (plus w s)
                   (mtdc_mult_opp_l (plus w s) w)))). }
  apply (req_trans _ (plus (plus one (opp w))
                           (plus (plus (plus w s) (opp (mult (plus w s) w)))
                                 (mult (plus w s) w))) _).
  { exact (req_sym _ _ (plus_assoc (plus one (opp w))
                          (plus (plus w s) (opp (mult (plus w s) w)))
                          (mult (plus w s) w))). }
  apply (req_trans _ (plus (plus one (opp w))
                           (plus (plus w s) (plus (opp (mult (plus w s) w))
                                                  (mult (plus w s) w)))) _).
  { exact (mtdc_plus_congr_l (plus one (opp w))
             (req_sym _ _ (plus_assoc (plus w s)
                             (opp (mult (plus w s) w))
                             (mult (plus w s) w)))). }
  apply (req_trans _ (plus (plus one (opp w)) (plus (plus w s) zero)) _).
  { exact (mtdc_plus_congr_l (plus one (opp w))
             (mtdc_plus_congr_l (plus w s)
                (req_trans _ _ _
                   (plus_comm (opp (mult (plus w s) w)) (mult (plus w s) w))
                   (plus_opp (mult (plus w s) w))))). }
  apply (req_trans _ (plus (plus one (opp w)) (plus w s)) _).
  { exact (mtdc_plus_congr_l (plus one (opp w)) (plus_zero (plus w s))). }
  apply (req_trans _ (plus one (plus (opp w) (plus w s))) _).
  { exact (req_sym _ _ (plus_assoc one (opp w) (plus w s))). }
  apply (req_trans _ (plus one (plus (plus (opp w) w) s)) _).
  { exact (mtdc_plus_congr_l one (plus_assoc (opp w) w s)). }
  apply (req_trans _ (plus one (plus zero s)) _).
  { exact (mtdc_plus_congr_l one
             (mtdc_plus_congr_r s
                (req_trans _ _ _ (plus_comm (opp w) w) (plus_opp w)))). }
  apply (req_trans _ (plus one (plus s zero)) _).
  { exact (mtdc_plus_congr_l one (plus_comm zero s)). }
  exact (mtdc_plus_congr_l one (plus_zero s)).
Defined.

Lemma mtdc_cancel_to_minus : forall X Y Z : Real,
  req (plus X Y) Z -> req X (req_minus Z Y).
Proof.
  intros X Y Z HC. unfold req_minus.
  exact (req_trans _ _ _
           (req_sym _ _ (plus_zero X))
           (req_trans _ _ _
              (mtdc_plus_congr_l X (req_sym _ _ (plus_opp Y)))
              (req_trans _ _ _
                 (plus_assoc X Y (opp Y))
                 (mtdc_plus_congr_r (opp Y) HC)))).
Defined.

Lemma mtdc_ring_sc : forall u a : Real,
  req (mult (req_minus one u) (plus one (plus u a)))
       (req_minus (plus one a) (mult (plus u a) u)).
Proof.
  intros u a.
  exact (mtdc_cancel_to_minus
           (mult (req_minus one u) (plus one (plus u a)))
           (mult (plus u a) u) (plus one a)
           (mtdc_bernoulli_cancel u a)).
Defined.

Lemma mtdc_minus_le : forall X d : Real, le zero d -> le (req_minus X d) X.
Proof.
  intros X d Hd.
  exact (le_id_r (req_minus X d) (plus (req_minus X d) d) X
           (mtdc_minus_plus_cancel X d) (mtdc_le_plus_r (req_minus X d) d Hd)).
Defined.

Lemma mtdc_bernoulli_upper : forall (w : Real) (k : nat),
  lt zero w -> lt w one ->
  le (mult (mtdc_r_pow (req_minus one w) k) (plus one (mtdc_scale k w))) one.
Proof.
  intros w k Hwp Hwlt. induction k as [| k IH].
  - exact (le_id_l (mult one (plus one (mtdc_scale 0 w))) one one
             (req_trans _ _ _ (mult_comm one (plus one (mtdc_scale 0 w)))
                (req_trans _ _ _ (mult_one (plus one (mtdc_scale 0 w)))
                           (plus_zero one)))
             (le_refl one)).
  - assert (Hbpos : lt zero (req_minus one w))
      by exact (mtdc_omd_lt_one w Hwp Hwlt).
    assert (HPk : lt zero (mtdc_r_pow (req_minus one w) k))
      by exact (mtdc_rpow_pos (req_minus one w) k Hbpos).
    assert (HC : lt zero (mult (mtdc_scale (Datatypes.S k) w) w))
      by exact (mult_positive (mtdc_scale (Datatypes.S k) w) w
                  (mtdc_scale_S_pos w k Hwp) Hwp).
    assert (HSC : le (mult (req_minus one w)
                             (plus one (mtdc_scale (Datatypes.S k) w)))
                       (plus one (mtdc_scale k w))).
    { apply (le_id_l (mult (req_minus one w)
                             (plus one (plus w (mtdc_scale k w))))
                       (req_minus (plus one (mtdc_scale k w))
                                  (mult (mtdc_scale (Datatypes.S k) w) w))
                       (plus one (mtdc_scale k w))).
      - exact (mtdc_ring_sc w (mtdc_scale k w)).
      - exact (mtdc_minus_le (plus one (mtdc_scale k w))
                 (mult (mtdc_scale (Datatypes.S k) w) w)
                 (lt_le_iff zero (mult (mtdc_scale (Datatypes.S k) w) w)
                              (inl HC))). }
    assert (HeqR : req (mult (mult (req_minus one w)
                                     (mtdc_r_pow (req_minus one w) k))
                               (plus one (mtdc_scale (Datatypes.S k) w)))
                          (mult (mult (req_minus one w)
                                      (plus one (mtdc_scale (Datatypes.S k) w)))
                                (mtdc_r_pow (req_minus one w) k)))
      by exact (req_trans _ _ _
                  (mtdc_mult_swap (req_minus one w)
                     (mtdc_r_pow (req_minus one w) k)
                     (plus one (mtdc_scale (Datatypes.S k) w)))
                  (mult_comm (mtdc_r_pow (req_minus one w) k)
                     (mult (req_minus one w)
                           (plus one (mtdc_scale (Datatypes.S k) w))))).
    assert (IH' : le (mult (plus one (mtdc_scale k w))
                               (mtdc_r_pow (req_minus one w) k))
                       one).
    { exact (le_id_l (mult (plus one (mtdc_scale k w))
                               (mtdc_r_pow (req_minus one w) k))
                       (mult (mtdc_r_pow (req_minus one w) k)
                             (plus one (mtdc_scale k w)))
                       one
                       (mult_comm (plus one (mtdc_scale k w))
                                  (mtdc_r_pow (req_minus one w) k))
                       IH). }
    apply (le_trans _ (mult (plus one (mtdc_scale k w))
                                (mtdc_r_pow (req_minus one w) k))).
    + exact (le_id_l (mult (mtdc_r_pow (req_minus one w) (Datatypes.S k))
                               (plus one (mtdc_scale (Datatypes.S k) w)))
                       (mult (mult (req_minus one w)
                                   (plus one (mtdc_scale (Datatypes.S k) w)))
                             (mtdc_r_pow (req_minus one w) k))
                       (mult (plus one (mtdc_scale k w))
                             (mtdc_r_pow (req_minus one w) k))
                       HeqR
                       (le_mult_compat (mult (req_minus one w)
                                           (plus one (mtdc_scale (Datatypes.S k) w)))
                                       (plus one (mtdc_scale k w))
                                       (mtdc_r_pow (req_minus one w) k) HPk HSC)).
    + exact IH'.
Defined.

Lemma mtdc_le_inv : forall (A B : Real) (HB : lt zero B),
  le (mult A B) one -> le A (inv_pos B HB).
Proof.
  intros A B HB HAB.
  assert (HBp : lt zero (inv_pos B HB)) by exact (inv_pos_pos B HB).
  apply (le_trans A (mult (mult A B) (inv_pos B HB)) (inv_pos B HB)).
  - exact (le_id_l A (mult (mult A B) (inv_pos B HB))
                     (mult (mult A B) (inv_pos B HB))
             (req_trans _ _ _
                (req_trans _ _ _
                   (req_sym _ _ (mult_one A))
                   (mtdc_mult_congr_l A (req_sym _ _ (inv_pos_correct B HB))))
                (mult_assoc A B (inv_pos B HB)))
             (le_refl (mult (mult A B) (inv_pos B HB)))).
  - exact (le_id_r (mult (mult A B) (inv_pos B HB))
                     (mult one (inv_pos B HB)) (inv_pos B HB)
             (mtdc_mult_one_l (inv_pos B HB))
             (le_mult_compat (mult A B) one (inv_pos B HB) HBp HAB)).
Defined.

(* ---- the tail-chain core of the k-selection (literal-face engine) ---- *)

Lemma mtdc_pow_tail :
  forall (kappa TV0 budget w : Real) (N : nat)
         (Hwb : lt zero (mult w budget)),
    lt zero w -> lt w one -> req kappa (req_minus one w) ->
    le zero TV0 -> le zero budget ->
    lt (mult TV0 (inv_pos (mult w budget) Hwb))
       (mtdc_scale (Datatypes.S N) one) ->
    sigT (fun k : nat => lt (mult (mtdc_r_pow kappa k) TV0) budget).
Proof.
  intros kappa TV0 budget w N Hwb Hw0 Hwlt1 Heqk Ha Hbudget0 HN.
  assert (Hwle : le zero w) by exact (lt_le_iff zero w (inl Hw0)).
  set (wb := mult w budget).
  set (invwb := inv_pos wb Hwb).
  set (Ms := mtdc_scale (Datatypes.S N) w).
  set (boost := plus one Ms).
  assert (Hboost0 : lt zero boost)
    by exact (mtdc_boost_pos w (Datatypes.S N) Hwle).
  set (invB := inv_pos boost Hboost0).
  assert (HinvB : lt zero invB) by exact (inv_pos_pos boost Hboost0).
  assert (Hstep : lt (mult (mult TV0 invwb) wb)
                       (mult (mtdc_scale (Datatypes.S N) one) wb))
    by exact (lt_mult_compat (mult TV0 invwb)
                (mtdc_scale (Datatypes.S N) one) wb HN Hwb).
  assert (HeqL : req (mult (mult TV0 invwb) wb) TV0)
    by exact (req_trans _ _ _
                (mult_comm (mult TV0 invwb) wb)
                (mtdc_mult_div wb TV0 Hwb)).
  assert (HeqR : req (mult (mtdc_scale (Datatypes.S N) one) wb)
                       (mult Ms budget))
    by exact (req_trans _ _ _
           (req_trans _ _ _
              (mtdc_scale_mult_distrib (Datatypes.S N) one wb)
              (mtdc_scale_congr (Datatypes.S N) (mult one wb) wb
                 (mtdc_mult_one_l wb)))
           (req_sym _ _ (mtdc_scale_mult_distrib (Datatypes.S N) w budget))).
  assert (Hb0 : lt TV0 (mult Ms budget)).
  { exact (lt_id_r TV0 (mult (mtdc_scale (Datatypes.S N) one) wb)
             (mult Ms budget) HeqR
             (lt_id_l TV0 (mult (mult TV0 invwb) wb)
                (mult (mtdc_scale (Datatypes.S N) one) wb)
                (req_sym _ _ HeqL) Hstep)). }
  assert (HeqBud : req (mult budget boost) (plus budget (mult Ms budget)))
    by exact (req_trans _ _ _
                (distrib budget one Ms)
                (req_trans _ _ _
                   (mtdc_plus_congr_r (mult budget Ms) (mult_one budget))
                   (mtdc_plus_congr_l budget (mult_comm budget Ms)))).
  assert (Hbud : lt TV0 (mult budget boost)).
  { exact (lt_id_r TV0 (plus (mult Ms budget) budget) (mult budget boost)
             (req_sym _ _ (req_trans _ _ _ HeqBud
                             (plus_comm budget (mult Ms budget))))
             (lt_le_trans TV0 (mult Ms budget)
                (plus (mult Ms budget) budget) Hb0
                (mtdc_le_plus_r (mult Ms budget) budget Hbudget0))). }
  exists (Datatypes.S N).
  assert (Heqp : req (mtdc_r_pow kappa (Datatypes.S N))
                       (mtdc_r_pow (req_minus one w) (Datatypes.S N)))
    by exact (mtdc_rpow_eq_compat kappa (req_minus one w) (Datatypes.S N) Heqk).
  assert (Hbern : le (mult (mtdc_r_pow (req_minus one w) (Datatypes.S N)) boost) one)
    by exact (mtdc_bernoulli_upper w (Datatypes.S N) Hw0 Hwlt1).
  assert (Hinvleg : le (mtdc_r_pow (req_minus one w) (Datatypes.S N)) invB)
    by exact (mtdc_le_inv (mtdc_r_pow (req_minus one w) (Datatypes.S N)) boost
                Hboost0 Hbern).
  apply (le_lt_trans _ (mult invB TV0) budget).
  + exact (le_id_l (mult (mtdc_r_pow kappa (Datatypes.S N)) TV0)
                     (mult (mtdc_r_pow (req_minus one w) (Datatypes.S N)) TV0)
                     (mult invB TV0)
             (mtdc_mult_congr_r TV0 Heqp)
             (le_mult_compat_weak (mtdc_r_pow (req_minus one w) (Datatypes.S N))
                invB TV0 Ha Hinvleg)).
  + exact (lt_id_r (mult invB TV0)
              (mult (mult budget boost) invB) budget
              (req_trans _ _ _
                 (mtdc_mult_congr_r invB (mult_comm budget boost))
                 (req_trans _ _ _
                    (req_sym _ _ (mult_assoc boost budget invB))
                    (mtdc_mult_div boost budget Hboost0)))
              (lt_id_l (mult invB TV0) (mult TV0 invB)
                 (mult (mult budget boost) invB)
                 (mult_comm invB TV0)
                 (lt_mult_compat TV0 (mult budget boost) invB Hbud HinvB))).
Defined.

Lemma mtdc_scale_eq_const : forall m : nat,
  req (mtdc_scale (Datatypes.S m) one) (real_const (Z.of_nat (Datatypes.S m) # 1)%Q).
Proof.
  intro m.
  apply (req_trans _ (mte_nat_to_R (Datatypes.S m))).
  - exact (mtdc_scale_nat_one (Datatypes.S m)).
  - exact (mte_nat_const_eq (Datatypes.S m)).
Defined.

(* ---- the World3 two-state faces, rebuilt on the literal face ---- *)

Definition mtdw_half : Real := inv_pos (plus one one) real_two_pos.

Lemma mtdw_hh_one : req (plus mtdw_half mtdw_half) one.
Proof.
  apply (req_trans _ (mult (plus one one) mtdw_half)).
  - exact (req_sym _ _ (mtdc_two_mult mtdw_half)).
  - exact (inv_pos_correct (plus one one) real_two_pos).
Defined.

Definition mtdw_sumf (f : bool -> Real) : Real := plus (f true) (f false).

Definition mtdw_mu0 (s : bool) : Real := if s then one else zero.
Definition mtdw_nu0 (s : bool) : Real := if s then zero else one.

Definition mtdw_dv (mu nu : bool -> Real) : Real := req_minus (mu true) (nu true).
Definition mtdw_df (mu nu : bool -> Real) : Real := req_minus (mu false) (nu false).

Definition mtdw_tv (mu nu : bool -> Real) : Real :=
  mult mtdw_half (mtdw_sumf (fun s : bool => abs (req_minus (mu s) (nu s)))).

Lemma mtdw_mu0_mass : req (mtdw_sumf mtdw_mu0) one.
Proof.
  exact (plus_zero one).
Defined.

Lemma mtdw_nu0_mass : req (mtdw_sumf mtdw_nu0) one.
Proof.
  exact (req_trans _ _ _ (plus_comm zero one) (plus_zero one)).
Defined.

Lemma mtdw_compl : forall mu : bool -> Real,
  req (mtdw_sumf mu) one -> req (mu false) (req_minus one (mu true)).
Proof.
  intros mu Hm. unfold mtdw_sumf in Hm.
  apply (mtdc_cancel_to_minus (mu false) (mu true) one).
  exact (req_trans (plus (mu false) (mu true)) (plus (mu true) (mu false)) one
           (plus_comm (mu false) (mu true)) Hm).
Defined.

Lemma mtdw_tv0_one : req (mtdw_tv mtdw_mu0 mtdw_nu0) one.
Proof.
  assert (Ha1 : req (abs (req_minus (mtdw_mu0 true) (mtdw_nu0 true))) one).
  { apply (req_trans _ (abs one)).
    - apply (req_abs_compat _ one).
      exact (req_trans _ _ _
               (req_trans _ _ _
                  (mtdc_plus_congr_l one (reqd_opp_zero))
                  (plus_zero one))
               (req_refl one)).
    - exact (abs_pos one one_pos). }
  assert (Ha2 : req (abs (req_minus (mtdw_mu0 false) (mtdw_nu0 false))) one).
  { apply (req_trans _ (abs (opp one))).
    - apply (req_abs_compat _ (opp one)).
      exact (req_trans (plus zero (opp one)) (plus (opp one) zero) (opp one)
               (plus_comm zero (opp one)) (plus_zero (opp one))).
    - exact (req_trans (abs (opp one)) (abs one) one
               (abs_opp one) (abs_pos one one_pos)). }
  apply (req_trans _ (mult mtdw_half (plus one one))).
  - exact (req_mult_compat mtdw_half mtdw_half
             (mtdw_sumf (fun s : bool => abs (req_minus (mtdw_mu0 s) (mtdw_nu0 s))))
             (plus one one)
             (req_refl mtdw_half)
             (req_plus_compat _ _ _ _ Ha1 Ha2)).
  - exact (req_trans (mult mtdw_half (plus one one))
                     (mult (plus one one) mtdw_half) one
           (mult_comm mtdw_half (plus one one))
           (inv_pos_correct (plus one one) real_two_pos)).
Defined.

Local Notation reqd_nat_to_R := mte_nat_to_R.
Local Notation reqd_nat_to_R_pos := mte_nat_to_R_S_pos.
Local Notation reqd_le_mult_nonneg_t12 := mtdc_le_mult_nonneg_t12.
Local Notation reqd_minus_compat := mtdc_minus_compat.
Local Notation req_two_mult := mtdc_two_mult.
Local Notation req_mult_one_l := mtdc_mult_one_l.
Local Notation req_le_mult_compat_r := mtdc_le_mult_compat_r.
Local Notation req_mult_cancel_l := mtdc_mult_cancel_l.
Local Notation req_inv_pos_mult_distr := mtdc_inv_pos_mult_distr.
Local Notation req_plus_swap_mid := mtdc_plus_swap_mid.
Local Notation req_minus_plus_congr_l := mtdc_minus_plus_congr_l.
Local Notation req_minus_factor_pt := mtdc_minus_factor_pt.
Local Notation req_minus_plus_distr := mtdc_minus_plus_distr.
Local Notation req_double_neg := real_opp_opp.
Local Notation req_opp_minus := mtdc_opp_minus.
Local Notation req_opp_plus := real_opp_plus.
Local Notation req_opp_mult_l := mtdc_mult_opp_l.
Local Notation req_opp_mult_r := mtdc_mult_opp_r.
Local Notation req_mult_minus_distr_l := mtdc_mult_minus_distr_l.
Local Notation cmk_le_plus_r := mtdc_le_plus_r.
Local Notation cmk_scale := mtdc_scale.
Local Notation cmk_r_pow := mtdc_r_pow.
Local Notation cmk_scale_S_pos := mtdc_scale_S_pos.
Local Notation cmk_boost_pos := mtdc_boost_pos.
Local Notation cmk_scale_congr := mtdc_scale_congr.
Local Notation cmk_scale_mult_distrib := mtdc_scale_mult_distrib.
Local Notation cmk_mult_congr_l := mtdc_mult_congr_l.
Local Notation cmk_mult_congr_r := mtdc_mult_congr_r.
Local Notation cmk_plus_congr_l := mtdc_plus_congr_l.
Local Notation cmk_plus_congr_r := mtdc_plus_congr_r.
Local Notation cmk_mult_one_l := mtdc_mult_one_l.
Local Notation cmk_mult_div := mtdc_mult_div.
Local Notation cmk_mult_swap := mtdc_mult_swap.
Local Notation cmk_mult_opp_r := mtdc_mult_opp_l.
Local Notation cmk_minus_plus_cancel := mtdc_minus_plus_cancel.
Local Notation cmk_minus_le := mtdc_minus_le.
Local Notation cmk_omd_lt_one := mtdc_omd_lt_one.
Local Notation cmk_rpow_eq_compat := mtdc_rpow_eq_compat.
Local Notation cmk_rpow_pos := mtdc_rpow_pos.
Local Notation cmk_bernoulli_cancel := mtdc_bernoulli_cancel.
Local Notation cmk_cancel_to_minus := mtdc_cancel_to_minus.
Local Notation cmk_ring_sc := mtdc_ring_sc.
Local Notation cmk_bernoulli_upper := mtdc_bernoulli_upper.
Local Notation cmk_le_inv := mtdc_le_inv.
Local Notation cmk_pow_tail := mtdc_pow_tail.
Local Notation mtw_half := mtdw_half.
Local Notation mtw_sumf := mtdw_sumf.
Local Notation mtw_mu0 := mtdw_mu0.
Local Notation mtw_nu0 := mtdw_nu0.
Local Notation mtw_tv := mtdw_tv.
Local Notation mtw_dv := mtdw_dv.
Local Notation mtw_df := mtdw_df.
Local Notation mtw_compl := mtdw_compl.
Local Notation mtw_minus_plus_r := mtdc_minus_plus_cancel.
Local Notation mtw_hh_one := mtdw_hh_one.
Local Notation mtw_tv0_one := mtdw_tv0_one.
Local Notation mtw_mu0_mass := mtdw_mu0_mass.
Local Notation mtw_nu0_mass := mtdw_nu0_mass.

(* ---- congruence and algebra twins (literal face) ---- *)

Print Assumptions mtdc_pow_tail.
Print Assumptions mtdc_bernoulli_upper.
Print Assumptions mtdw_tv0_one.
Print Assumptions mtdc_scale_eq_const.

(* temp/Delta/z/enum slots: the Fin-2 nondegenerate instance reading (cf2).    *)

Theorem loir_temp_pos : lt zero cf2_temp.
Proof.
  exact cf2_temp_pos.
Qed.

Theorem loir_Delta_pos : lt zero cf2_Delta.
Proof.
  exact cf2_Delta_pos.
Qed.

Theorem loir_z_lb : forall s s' : bool, le (opp cf2_Delta) (cf2_z s s').
Proof.
  exact cf2_z_lb.
Qed.

Theorem loir_z_ub : forall s s' : bool, le (cf2_z s s') cf2_Delta.
Proof.
  exact cf2_z_ub.
Qed.

(* enum slot nonemptiness as a Set sigT witness (InT carrier, witness true).   *)
Theorem loir_enum_nonempty : sigT (fun t : bool => InT t cf2_enum2).
Proof.
  exact (existT _ true (InT_here true (false :: nil))).
Qed.

(* sum_eq_list slot: list-folding realizability reading (abstract sum realized *)

Print Assumptions loir_bs_swap.
Print Assumptions loir_bs_abs.
Print Assumptions loir_bs_lpc.
Print Assumptions loir_expf_pos.
Print Assumptions loir_expf_zero.
Print Assumptions loir_expf_plus.
Print Assumptions loir_expf_mono_lt.
Print Assumptions loir_expf_mono_le.
Print Assumptions loir_temp_pos.
Print Assumptions loir_Delta_pos.
Print Assumptions loir_z_lb.
Print Assumptions loir_z_ub.
Print Assumptions loir_enum_nonempty.
Print Assumptions loir_sum_eq_list.
(* ================= Sec.2 mtdc_mult_distr_r family ================= *)
(* ================= Sec.1 mtdc_mult_distr_r family ================= *)
(* (the module re-import is superseded by the re-pin block above) *)

(* ===== Sec.0 instantiation dissolution and the ring bookkeeping bridge ===== *)
(* mtdc_mult_distr_r: one hop through the Setoid distrib field (comm+congr),   *)

Lemma mtdc_mult_distr_r : forall a b c : Real,
  req (mult (plus a b) c) (plus (mult a c) (mult b c)).
Proof.
  intros a b c.
  apply (req_trans _ (mult c (plus a b))).
  { exact (mult_comm (plus a b) c). }
  apply (req_trans _ (plus (mult c a) (mult c b))).
  { exact (distrib c a b). }
  exact (req_plus_compat (mult c a) (mult a c) (mult c b) (mult b c)
           (mult_comm c a) (mult_comm c b)).
Defined.

(* mtdc_inv2 certificate uniformly req_two_pos (see the certificate note).     *)

Definition mtdc_two : Real := plus one one.
Definition mtdc_inv2 : Real := inv_pos mtdc_two req_two_pos.
Definition mtdc_four : Real := plus mtdc_two mtdc_two.

(* export signature (vs the LoInflation variable order; sealed-block shape):   *)
(*   mtdc_lo_inflation lt_plus_compat_lt_le TV0 Htv0 budget Hbudget          *)
(*                     lo Hlo0 Hds1 Harch                                     *)

Section ConjBridge.

Variable lt_plus_compat_lt_le : forall a b c d : Real,
  lt a b -> le c d -> lt (plus a c) (plus b d).

Variable TV0 : Real.
Variable Htv0 : le zero TV0.
Variable budget : Real.
Variable Hbudget : lt zero budget.

Variable lo : Real.
Variable Hlo0 : lt zero lo.
Variable Hds1 : lt (mult lo lo) one.   (* delta* < 1: Doeblin certificate *)

Variable Harch : forall x : Real, le zero x ->
  sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one)).

Let Htwopos : lt zero mtdc_two := plus_positive one one one_pos one_pos.
Let Hfourpos : lt zero mtdc_four :=
  plus_positive mtdc_two mtdc_two Htwopos Htwopos.
Let inv4 := inv_pos mtdc_four Hfourpos.

Let loh := mult lo mtdc_inv2.
Let ds := mult lo lo.
Let ds2 := mult loh loh.
Let kap := req_minus one ds.
Let kap2 := req_minus one ds2.

Let Hds0 : lt zero ds := mult_positive lo lo Hlo0 Hlo0.
Let Hwb : lt zero (mult ds budget) :=
  mult_positive ds budget Hds0 Hbudget.
Let ub := mult TV0 (inv_pos (mult ds budget) Hwb).
(* certificate homology: the inv_pos_pos argument slot takes req_two_pos (delta). *)
Let Hlohalf0 : lt zero loh :=
  mult_positive lo mtdc_inv2 Hlo0 (inv_pos_pos mtdc_two req_two_pos).
Let Hds2_0 : lt zero ds2 := mult_positive loh loh Hlohalf0 Hlohalf0.
Let Hwb2 : lt zero (mult ds2 budget) :=
  mult_positive ds2 budget Hds2_0 Hbudget.
Let ub2 := mult TV0 (inv_pos (mult ds2 budget) Hwb2).


Lemma mtdc_le_one_four : le one mtdc_four.
Proof.
  apply (le_trans one (plus one one) mtdc_four).
  - exact (cmk_le_plus_r one one (lt_le_iff zero one (inl one_pos))).
  - exact (cmk_le_plus_r mtdc_two mtdc_two
             (le_id_l zero (plus zero zero) mtdc_two
                (req_sym _ _ (plus_zero zero))
                (le_plus_compat zero one zero one
                   (lt_le_iff zero one (inl one_pos))
                   (lt_le_iff zero one (inl one_pos))))).
Qed.


Lemma mtdc_inv2_two : req (mult mtdc_two mtdc_inv2) one.
Proof.
  exact (inv_pos_correct mtdc_two req_two_pos).
Qed.

Lemma mtdc_inv2_four_two : req (mult mtdc_inv2 mtdc_four) mtdc_two.
Proof.
  apply (req_trans _ (mult mtdc_four mtdc_inv2)).
  { exact (mult_comm mtdc_inv2 mtdc_four). }
  apply (req_trans _ (plus (mult mtdc_two mtdc_inv2)
                           (mult mtdc_two mtdc_inv2))).
  { exact (mtdc_mult_distr_r mtdc_two mtdc_two mtdc_inv2). }
  apply (req_trans _ (plus one one)).
  { exact (req_plus_compat (mult mtdc_two mtdc_inv2) one
                           (mult mtdc_two mtdc_inv2) one
             (inv_pos_correct mtdc_two req_two_pos)
             (inv_pos_correct mtdc_two req_two_pos)). }
  exact (req_refl (plus one one)).
Qed.

(*    mult_cancel_l -> req_mult_cancel_l; Id chains -> req_trans + congr) -- *)

Lemma mtdc_inv_wd : forall (a b : Real) (Ha : lt zero a) (Hb : lt zero b),
  req a b -> req (inv_pos a Ha) (inv_pos b Hb).
Proof.
  intros a b Ha Hb Hab.
  apply (req_mult_cancel_l b (inv_pos a Ha) (inv_pos b Hb) Hb).
  exact (req_trans _ _ _
           (req_trans _ _ _
              (cmk_mult_congr_r (inv_pos a Ha) (req_sym _ _ Hab))
              (inv_pos_correct a Ha))
           (req_sym _ _ (inv_pos_correct b Hb))).
Qed.

(*    loi_ds2_scale full chain H1-H6, id -> req mechanical renaming, ~35 lines) *)

Lemma mtdc_ds2_scale : req (mult mtdc_four ds2) ds.
Proof.
  assert (H1 : req (mult mtdc_four loh) (mult lo mtdc_two)).
  { exact (req_trans _ _ _
             (mult_assoc mtdc_four lo mtdc_inv2)
             (req_trans _ _ _
                (req_mult_compat (mult mtdc_four lo) (mult lo mtdc_four)
                                 mtdc_inv2 mtdc_inv2
                   (mult_comm mtdc_four lo) (req_refl mtdc_inv2))
                (req_trans _ _ _
                   (req_sym _ _ (mult_assoc lo mtdc_four mtdc_inv2))
                   (cmk_mult_congr_l lo
                      (req_trans _ _ _ (mult_comm mtdc_four mtdc_inv2)
                                       mtdc_inv2_four_two))))). }
  assert (H2 : req (mult mtdc_four (mult loh loh))
                  (mult (mult mtdc_four loh) loh)).
  { exact (mult_assoc mtdc_four loh loh). }
  assert (H3 : req (mult (mult mtdc_four loh) loh)
                  (mult (mult lo mtdc_two) loh)).
  { exact (req_mult_compat (mult mtdc_four loh) (mult lo mtdc_two)
                           loh loh H1 (req_refl loh)). }
  assert (H4 : req (mult (mult lo mtdc_two) loh)
                  (mult (mult (mult lo mtdc_two) lo) mtdc_inv2)).
  { exact (mult_assoc (mult lo mtdc_two) lo mtdc_inv2). }
  assert (H5 : req (mult (mult (mult lo mtdc_two) lo) mtdc_inv2)
                  (mult (mult (mult lo lo) mtdc_two) mtdc_inv2)).
  { exact (req_trans _ _ _
             (req_mult_compat (mult (mult lo mtdc_two) lo)
                              (mult lo (mult mtdc_two lo))
                              mtdc_inv2 mtdc_inv2
                (req_sym _ _ (mult_assoc lo mtdc_two lo))
                (req_refl mtdc_inv2))
             (req_mult_compat (mult lo (mult mtdc_two lo))
                              (mult (mult lo lo) mtdc_two)
                              mtdc_inv2 mtdc_inv2
                (req_trans _ _ _
                   (cmk_mult_congr_l lo (mult_comm mtdc_two lo))
                   (mult_assoc lo lo mtdc_two))
                (req_refl mtdc_inv2))). }
  assert (H6 : req (mult (mult (mult lo lo) mtdc_two) mtdc_inv2) ds).
  { exact (req_trans _ _ _
             (req_sym _ _ (mult_assoc (mult lo lo) mtdc_two mtdc_inv2))
             (req_trans _ _ _
                (cmk_mult_congr_l (mult lo lo) mtdc_inv2_two)
                (mult_one (mult lo lo)))). }
  exact (req_trans _ _ _ (req_trans _ _ _ (req_trans _ _ _ H2 H3) H4)
           (req_trans _ _ _ H5 H6)).
Qed.

(*    le_mult_compat_r to req_le_mult_compat_r) ---------- *)

Lemma mtdc_ds2_le_ds : le ds2 ds.
Proof.
  apply (le_trans ds2 (mult ds2 one) ds).
  - exact (le_id_r ds2 ds2 (mult ds2 one)
             (req_sym _ _ (mult_one ds2)) (le_refl ds2)).
  - apply (le_trans (mult ds2 one) (mult ds2 mtdc_four) ds).
    + exact (req_le_mult_compat_r ds2 one mtdc_four
               (lt_le_iff zero ds2 (inl Hds2_0)) mtdc_le_one_four).
    + exact (le_id_l (mult ds2 mtdc_four) ds ds
               (req_trans _ _ _ (mult_comm ds2 mtdc_four) mtdc_ds2_scale)
               (le_refl ds)).
Qed.


Lemma mtdc_ds2_lt_one : lt ds2 one.
Proof.
  exact (le_lt_trans ds2 ds one mtdc_ds2_le_ds Hds1).
Qed.

(*    inv_pos_mult_distr -> req_inv_pos_mult_distr, loi_inv_wd -> stub 5,     *)
(*    ums_mult_one_l -> cmk_mult_one_l, other names Setoid-same, ~40 lines) -- *)

Lemma mtdc_ub2_quad : req ub2 (mult mtdc_four ub).
Proof.
  assert (Hsplit : req (mult ds budget)
                       (mult mtdc_four (mult ds2 budget))).
  { exact (req_trans _ _ _
             (req_mult_compat ds (mult mtdc_four ds2) budget budget
                (req_sym _ _ mtdc_ds2_scale) (req_refl budget))
             (req_sym _ _ (mult_assoc mtdc_four ds2 budget))). }
  assert (Hbinv : req (inv_pos (mult ds budget) Hwb)
                      (mult inv4 (inv_pos (mult ds2 budget) Hwb2))).
  { exact (req_trans _ _ _
             (mtdc_inv_wd (mult ds budget)
                          (mult mtdc_four (mult ds2 budget))
                          Hwb
                          (mult_positive mtdc_four (mult ds2 budget)
                             Hfourpos Hwb2)
                          Hsplit)
             (req_inv_pos_mult_distr mtdc_four (mult ds2 budget)
                                     Hfourpos Hwb2)). }
  assert (Hub' : req ub (mult inv4 ub2)).
  { exact (req_trans _ _ _
             (cmk_mult_congr_l TV0 Hbinv)
             (req_trans _ _ _
                (mult_assoc TV0 inv4 (inv_pos (mult ds2 budget) Hwb2))
                (req_trans _ _ _
                   (req_mult_compat (mult TV0 inv4) (mult inv4 TV0)
                      (inv_pos (mult ds2 budget) Hwb2)
                      (inv_pos (mult ds2 budget) Hwb2)
                      (mult_comm TV0 inv4) (req_refl _))
                   (req_sym _ _ (mult_assoc inv4 TV0
                                   (inv_pos (mult ds2 budget) Hwb2)))))). }
  assert (Hfin : req (mult mtdc_four (mult inv4 ub2)) ub2).
  { exact (req_trans _ _ _
             (mult_assoc mtdc_four inv4 ub2)
             (req_trans _ _ _
                (req_mult_compat (mult mtdc_four inv4) one ub2 ub2
                   (inv_pos_correct mtdc_four Hfourpos) (req_refl ub2))
                (cmk_mult_one_l ub2))). }
  exact (req_sym _ _ (req_trans _ _ _
           (cmk_mult_congr_l mtdc_four Hub') Hfin)).
Qed.

(* ---------- stub-10 main theorem: inflation law (G4 normalized form: the    *)
(*    third leg takes the ub2 normalized form; pow_tail dissolves cmk_pow_tail *)

Theorem mtdc_lo_inflation :
  sigT (fun k1 : nat =>
    sigT (fun k2 : nat =>
      And (lt (mult (cmk_r_pow kap k1) TV0) budget)
        (And (lt (mult (cmk_r_pow kap2 k2) TV0) budget)
             (lt (mult mtdc_four ub2) (cmk_scale k2 one))))).
Proof.
  assert (Hub : le zero ub).
  { exact (le_id_l zero
             (mult zero (inv_pos (mult ds budget) Hwb))
             (mult TV0 (inv_pos (mult ds budget) Hwb))
             (req_sym _ _ (req_trans _ _ _
                (mult_comm zero (inv_pos (mult ds budget) Hwb))
                (mult_zero (inv_pos (mult ds budget) Hwb))))
             (le_mult_compat_weak zero TV0
                (inv_pos (mult ds budget) Hwb)
                (lt_le_iff zero (inv_pos (mult ds budget) Hwb)
                             (inl (inv_pos_pos (mult ds budget) Hwb)))
                Htv0)). }
  assert (Hub2 : le zero ub2).
  { exact (le_id_l zero
             (mult zero (inv_pos (mult ds2 budget) Hwb2))
             (mult TV0 (inv_pos (mult ds2 budget) Hwb2))
             (req_sym _ _ (req_trans _ _ _
                (mult_comm zero (inv_pos (mult ds2 budget) Hwb2))
                (mult_zero (inv_pos (mult ds2 budget) Hwb2))))
             (le_mult_compat_weak zero TV0
                (inv_pos (mult ds2 budget) Hwb2)
                (lt_le_iff zero (inv_pos (mult ds2 budget) Hwb2)
                             (inl (inv_pos_pos (mult ds2 budget) Hwb2)))
                Htv0)). }
  (* normalized-form nonneg leg: 0 <= 4*ub2 (4*ub2 = TV0*(4*inv(ds2*budget))) *)
  assert (Hub4 : le zero (mult mtdc_four ub2)).
  { assert (HX2p : lt zero (inv_pos (mult ds2 budget) Hwb2))
      by exact (inv_pos_pos (mult ds2 budget) Hwb2).
    assert (Hchain : req (mult mtdc_four ub2)
                         (mult TV0 (mult mtdc_four
                                       (inv_pos (mult ds2 budget) Hwb2)))).
    { exact (req_trans _ _ _
               (mult_assoc mtdc_four TV0
                  (inv_pos (mult ds2 budget) Hwb2))
               (req_trans _ _ _
                  (cmk_mult_congr_r (inv_pos (mult ds2 budget) Hwb2)
                     (mult_comm mtdc_four TV0))
                  (req_sym _ _ (mult_assoc TV0 mtdc_four
                                  (inv_pos (mult ds2 budget) Hwb2))))). }
    assert (Hub4' : le zero
               (mult TV0 (mult mtdc_four
                             (inv_pos (mult ds2 budget) Hwb2)))).
    { exact (le_id_l zero
               (mult zero (mult mtdc_four
                              (inv_pos (mult ds2 budget) Hwb2)))
               (mult TV0 (mult mtdc_four
                             (inv_pos (mult ds2 budget) Hwb2)))
               (req_sym _ _ (req_trans _ _ _
                  (mult_comm zero
                     (mult mtdc_four (inv_pos (mult ds2 budget) Hwb2)))
                  (mult_zero
                     (mult mtdc_four (inv_pos (mult ds2 budget) Hwb2)))))
               (le_mult_compat_weak zero TV0
                  (mult mtdc_four (inv_pos (mult ds2 budget) Hwb2))
                  (lt_le_iff zero
                     (mult mtdc_four (inv_pos (mult ds2 budget) Hwb2))
                     (inl (mult_positive mtdc_four
                            (inv_pos (mult ds2 budget) Hwb2)
                            Hfourpos HX2p)))
                  Htv0)). }
    exact (le_id_r zero
             (mult TV0 (mult mtdc_four (inv_pos (mult ds2 budget) Hwb2)))
             (mult mtdc_four ub2)
             (req_sym _ _ Hchain) Hub4'). }
  (* ub2 <= 4*ub2 (1 <= 4 stub-2 + weak mult monotonicity) *)
  assert (Hub2le : le ub2 (mult mtdc_four ub2)).
  { exact (le_id_l ub2 (mult one ub2) (mult mtdc_four ub2)
             (req_sym _ _ (cmk_mult_one_l ub2))
             (le_mult_compat_weak one mtdc_four ub2 Hub2
                mtdc_le_one_four)). }
  destruct (Harch ub Hub) as [N1 HN1].
  destruct (Harch (mult mtdc_four ub2) Hub4) as [N2 HN2].
  destruct (cmk_pow_tail kap TV0 budget ds N1 Hwb
              Hds0 Hds1 (req_refl kap) Htv0
              (lt_le_iff zero budget (inl Hbudget)) HN1) as [k1 Hk1].
  pose (Hp2 := cmk_pow_tail kap2 TV0 budget ds2 N2
                 Hwb2 Hds2_0 mtdc_ds2_lt_one (req_refl kap2) Htv0
                 (lt_le_iff zero budget (inl Hbudget))
                 (le_lt_trans ub2 (mult mtdc_four ub2)
                    (cmk_scale (Datatypes.S N2) one) Hub2le HN2)).
  exists k1. exists (projT1 Hp2). split.
  - exact Hk1.
  - split.
    + exact (projT2 Hp2).
    + exact HN2.
Defined.

End ConjBridge.

(* G2/G3 audit port: PA expected Closed (empty axiom face, Set-layer certificates) *)

Print Assumptions mtdc_lo_inflation.

(* ################ batch-2 assumption dissolution block (C2 register #10) #### *)
(* Supply for the two Section ConjBridge interface fields (lt_plus_compat_    *)
(*   lt_le and Harch): the section and the main signature unchanged; this     *)
(*   block gives the two front lemmas and the argument-free supplied form.   *)


(* lpc-slot front lemma: statement face identical to real_lt_plus_compat_     *)
(*   lt_le (the CW219 Real-layer product).                                    *)
Definition mtdc_lpc_supply : forall a b c d : Real,
  lt a b -> le c d -> lt (plus a c) (plus b d) :=
  real_lt_plus_compat_lt_le.

(* Arch-slot front lemma: statement face = the ConjBridge Harch slot (le case *)
(*   split). The strict branch is discharged from real_arch via the const    *)
(*   form of the in-file mtdc_scale; the nonstrict branch takes N := 0 and   *)
(*   closes on the strict positivity of (S 0)*1.                             *)
Theorem mtdc_harch_supply : forall x : Real, le zero x ->
  sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one)).
Proof.
  intros x Hx.
  destruct Hx as [Hlt | Heq].
  - destruct (real_arch x) as [n [H2n Hltc]].
    destruct n as [| m].
    + exfalso. inversion H2n.
    + exists m.
      exact (lt_id_r x (real_const (Z.of_nat (Datatypes.S m) # 1)%Q)
               (cmk_scale (Datatypes.S m) one)
               (req_sym _ _ (mtdc_scale_eq_const m)) Hltc).
  - exists (Datatypes.O).
    exact (lt_id_l x zero (cmk_scale (Datatypes.S Datatypes.O) one)
             (req_sym zero x Heq)
             (cmk_scale_S_pos one Datatypes.O one_pos)).
Qed.

(* signature-keeping supplied form: the argument-free form of the main piece *)
(*   -- lpc and Arch slots discharged by mtdc_lpc_supply / mtdc_harch_supply, *)
(*   remaining seven arguments explicit (type = the export conclusion).     *)
Definition mtdc_lo_inflation_supplied (TV0 : Real) (Htv0 : le zero TV0)
           (budget : Real) (Hbudget : lt zero budget)
           (lo : Real) (Hlo0 : lt zero lo) (Hds1 : lt (mult lo lo) one) :=
  mtdc_lo_inflation TV0 Htv0 budget Hbudget lo Hlo0 Hds1
                    mtdc_harch_supply.

(* ================= dissolution-block assumption audit (all Closed) ======== *)
Print Assumptions mtdc_lpc_supply.
Print Assumptions mtdc_harch_supply.
Print Assumptions mtdc_lo_inflation_supplied.
(* ================= Sec.2 mtd_natR_nonneg family ================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
Import ListNotations.
(* (the module re-import is superseded by the re-pin block above) *)

(* Sec.0 general small pieces: nat embedding nonneg, Q-layer transport kit     *)

Lemma mtd_natR_nonneg : forall n : nat, le zero (reqd_nat_to_R n).
Proof.
  intro n. induction n as [| n IH].
  - exact (le_refl zero).
  - exact (lt_le_iff zero (reqd_nat_to_R (Datatypes.S n))
             (inl (reqd_nat_to_R_pos n))).
Defined.

(* Q-layer Qlt/Qle transport under Qeq (stdlib Q_Setoid + Qlt_compat /
   Qle_comp instance rewriting in one shot; the Z-layer nia route dropped) *)

(* Qof_nat: zero hits in 9.1 stdlib and all dependency modules -- built here
   (Qmake over the Z.of_nat carrier; mtd_ prefix for collision safety). *)
Definition mtd_Qof_nat (n : nat) : Q := Qmake (Z.of_nat n) 1.

Lemma mtd_qlt_eq_r : forall u v w : Q, QeqT v w -> QltT u v -> QltT u w.
Proof.
  intros u v w Hvw Hlt.
  apply Qlt_to_QltT.
  assert (Hvwp : v == w) by exact (qeqT_imp_qeq v w Hvw).
  assert (Hltp : Qlt u v) by exact (QltT_to_Qlt u v Hlt).
  rewrite Hvwp in Hltp. exact Hltp.
Qed.

Lemma mtd_qlt_eq_l : forall u v w : Q, QeqT u v -> QltT v w -> QltT u w.
Proof.
  intros u v w Huv Hlt.
  apply Qlt_to_QltT.
  assert (Huvp : u == v) by exact (qeqT_imp_qeq u v Huv).
  assert (Hltp : Qlt v w) by exact (QltT_to_Qlt v w Hlt).
  rewrite <- Huvp in Hltp. exact Hltp.
Qed.

Lemma mtd_qle_eq_r : forall u v w : Q, QeqT v w -> QleT' u v -> QleT' u w.
Proof.
  intros u v w Hvw Hle.
  apply Qle_to_QleT'.
  assert (Hvwp : v == w) by exact (qeqT_imp_qeq v w Hvw).
  assert (Hlep : Qle u v) by exact (QleT'_to_Qle u v Hle).
  rewrite Hvwp in Hlep. exact Hlep.
Qed.

Lemma mtd_qle_eq_l : forall u v w : Q, QeqT u v -> QleT' v w -> QleT' u w.
Proof.
  intros u v w Huv Hle.
  apply Qle_to_QleT'.
  assert (Huvp : u == v) by exact (qeqT_imp_qeq u v Huv).
  assert (Hlep : Qle v w) by exact (QleT'_to_Qle v w Hle).
  rewrite <- Huvp in Hlep. exact Hlep.
Qed.

(* Qle plus positive: 0 <= p -> a <= a + p (Qplus_le_compat + Qplus_0_r; the
   Zpos(ad*pd) atom has no definitional chain, a nia blind spot) *)
Lemma mtd_qle_plus_pos_r : forall a p : Q, QleT' (0#1) p -> QleT' a (a + p).
Proof.
  intros a p Hp.
  apply Qle_to_QleT'.
  assert (Hpp : (0 <= p)%Q) by exact (QleT'_to_Qle (0#1) p Hp).
  apply (Qle_trans a (a + 0) (a + p)).
  - rewrite Qplus_0_r. apply Qle_refl.
  - exact (Qplus_le_compat a a 0 p (Qle_refl a) Hpp).
Qed.

(* Qlt right same-additive cancel: x+z < y+z -> x < y (stdlib Qplus_lt_l iff
   proj1 direct) *)
Lemma mtd_qlt_cancel_r : forall x y z : Q, QltT (x + z) (y + z) -> QltT x y.
Proof.
  intros x y z Hlt.
  apply Qlt_to_QltT.
  exact (proj1 (Qplus_lt_l x y z) (QltT_to_Qlt (x + z) (y + z) Hlt)).
Qed.

(* Q positive product: 0 < a -> 0 < b -> 0 < a*b *)
Lemma mtd_qpos_mult : forall a b : Q,
  QltT (0#1) a -> QltT (0#1) b -> QltT (0#1) (a * b).
Proof.
  intros a b HaT HbT.
  apply (mtd_qlt_eq_l 0 (0 * b) (a * b)).
  - apply qeq_imp_qeqT. ring.
  - apply Qlt_to_QltT.
    assert (Ha : (0 < a)%Q) by exact (QltT_to_Qlt (0#1) a HaT).
    assert (Hb : (0 < b)%Q) by exact (QltT_to_Qlt (0#1) b HbT).
    exact (Qmult_lt_compat_r 0 a b Hb Ha).
Qed.

(* Sec.0b Q-layer conversion small pieces: lia has no Q support (9.1 micromega
   has no ZifyQ) -- order pieces unfold to explicit Z chains or term combos. *)

Lemma mtd_Qof_nat_0 : forall n : nat, QleT' (0#1) (mtd_Qof_nat n).
Proof.
  intro n. apply Qle_to_QleT'.
  unfold Qle, mtd_Qof_nat. cbn [Qnum Qden].
  rewrite Z.mul_0_l, Z.mul_1_r.
  induction n as [| m IH].
  - change (Z.of_nat 0) with 0%Z. apply Z.le_refl.
  - rewrite Znat.Nat2Z.inj_succ.
    exact (Z.le_trans 0 (Z.of_nat m) (Z.succ (Z.of_nat m))
             IH (Z.le_succ_diag_r (Z.of_nat m))).
Qed.

Lemma mtd_Qof_nat_pos : forall n : nat, QltT (0#1) (mtd_Qof_nat (Datatypes.S n)).
Proof.
  intro n. apply Qlt_to_QltT.
  unfold Qlt, mtd_Qof_nat. cbn [Qnum Qden].
  rewrite Z.mul_0_l, Z.mul_1_r.
  change (Z.of_nat (Datatypes.S n)) with (Z.pos (Pos.of_succ_nat n)).
  apply Pos2Z.pos_is_pos.
Qed.

Lemma mtd_Qof_nat_le_S : forall n : nat,
  QltT (mtd_Qof_nat n) (mtd_Qof_nat (Datatypes.S n)).
Proof.
  intro n.
  apply (mtd_qlt_eq_r (mtd_Qof_nat n) (mtd_Qof_nat n + 1)
                      (mtd_Qof_nat (Datatypes.S n))).
  - apply qeq_imp_qeqT.
    unfold Qeq, Qplus, mtd_Qof_nat. cbn [Qnum Qden].
    rewrite !Z.mul_1_r, Znat.Nat2Z.inj_succ, Z.add_1_r. reflexivity.
  - apply (mtd_qlt_eq_l (mtd_Qof_nat n) (mtd_Qof_nat n + 0)
                        (mtd_Qof_nat n + 1)).
    + apply qeq_imp_qeqT. ring.
    + apply Qlt_to_QltT.
      assert (H01 : (0 < 1)%Q).
      { unfold Qlt. cbn [Qnum Qden].
        rewrite Z.mul_0_l, Z.mul_1_r. apply Pos2Z.pos_is_pos. }
      exact (proj2 (Qplus_lt_r 0 1 (mtd_Qof_nat n)) H01).
Qed.

Lemma mtd_Qof_nat_Sge1 : forall n : nat,
  QleT' (1#1) (mtd_Qof_nat (Datatypes.S n)).
Proof.
  intro n.
  apply (mtd_qle_eq_r 1 (mtd_Qof_nat n + 1) (mtd_Qof_nat (Datatypes.S n))).
  - apply qeq_imp_qeqT.
    unfold Qeq, Qplus, mtd_Qof_nat. cbn [Qnum Qden].
    rewrite !Z.mul_1_r, Znat.Nat2Z.inj_succ, Z.add_1_r. reflexivity.
  - apply (mtd_qle_eq_l 1 (1 + 0) (mtd_Qof_nat n + 1)).
    + apply qeq_imp_qeqT. ring.
    + apply (mtd_qle_eq_r (1 + 0) (1 + mtd_Qof_nat n) (mtd_Qof_nat n + 1)).
      * apply qeq_imp_qeqT. ring.
      * apply Qle_to_QleT'.
        exact (proj2 (Qplus_le_r 0 (mtd_Qof_nat n) 1)
                 (QleT'_to_Qle _ _ (mtd_Qof_nat_0 n))).
Qed.

(* b<1 -> 0<1-b (the Q-layer twin of the Real-side mtd_lt_one_minus) *)
Lemma mtd_qlt_one_minus : forall b : Q, QltT b (1#1) -> QltT (0#1) (1 - b).
Proof.
  intros b Hb.
  apply (mtd_qlt_cancel_r 0 (1 - b) b).
  apply (mtd_qlt_eq_l (0 + b) b ((1 - b) + b)).
  - apply qeq_imp_qeqT. ring.
  - apply (mtd_qlt_eq_r b 1 ((1 - b) + b)).
    + apply qeq_imp_qeqT. ring.
    + exact Hb.
Qed.

(* 0<b -> 1-b<1 (the Q-layer twin of the Real-side mtd_lt_minus_one) *)
Lemma mtd_qlt_minus_one : forall b : Q, QltT (0#1) b -> QltT (1 - b) (1#1).
Proof.
  intros b HbT.
  assert (Hb : (0 < b)%Q) by exact (QltT_to_Qlt (0#1) b HbT).
  apply (mtd_qlt_cancel_r (1 - b) 1 b).
  apply (mtd_qlt_eq_l ((1 - b) + b) 1 (1 + b)).
  - apply qeq_imp_qeqT. ring.
  - apply (mtd_qlt_eq_l 1 (1 + 0) (1 + b)).
    + apply qeq_imp_qeqT. ring.
    + apply Qlt_to_QltT. exact (proj2 (Qplus_lt_r 0 b 1) Hb).
Qed.

(* b<=1 -> 0<=1-b (Q-layer twin of mtd_le_one_minus; closes on Z after the
   change landing: simpl would expose Qsub's Z match structure to lia) *)
Lemma mtd_qle_one_minus : forall b : Q, QleT' b (1#1) -> QleT' (0#1) (1 - b).
Proof.
  intros b HT.
  apply Qle_to_QleT'.
  apply (proj1 (Qplus_le_r 0 (1 - b) b)).
  apply QleT'_to_Qle.
  apply (mtd_qle_eq_l (b + 0) b (b + (1 - b))).
  - apply qeq_imp_qeqT. ring.
  - apply (mtd_qle_eq_r b 1 (b + (1 - b))).
    + apply qeq_imp_qeqT. ring.
    + exact HT.
Qed.

(* Sec.1 G1: the Q-layer Bernoulli piece (transit form) and theorem A (unboundedness) *)

(* nat-exponent Q power (local carrier; stdlib Qpower is positive-form, the nat form is self-built and declared). *)
Fixpoint mtd_qpow (x : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | Datatypes.S m => x * mtd_qpow x m
  end.

(* G1 core: Bernoulli inequality (1-x)^n >= 1-n*x on 0<=x<=1 (Prop core) *)
Lemma mtd_qbern_prop : forall (n : nat) (x : Q),
  And (QleT' (0#1) x) (QleT' x (1#1)) ->
  QleT' (1 - mtd_Qof_nat n * x) (mtd_qpow (1 - x) n).
Proof.
  intro n. induction n as [| n IH]; intro x; intro HbT.
  - (* base step definitional reduction: both sides 1 at n=0; order refl *)
    apply Qle_to_QleT'.
    change (1 - mtd_Qof_nat 0 * x <= mtd_qpow (1 - x) 0)%Q
      with (1 - 0 * x <= 1)%Q.
    rewrite Qmult_0_l.
    apply Qle_refl.
  - assert (Hx0 : (0 <= x)%Q) by exact (QleT'_to_Qle _ _ (fst HbT)).
    assert (Hx1 : (x <= 1)%Q) by exact (QleT'_to_Qle _ _ (snd HbT)).
    assert (Hx1T : QleT' x (1#1)) by exact (snd HbT).
    assert (Hxx : (0 <= x * x)%Q) by exact (Qmult_le_0_compat x x Hx0 Hx0).
    assert (Hnx2 : (0 <= mtd_Qof_nat n * (x * x))%Q)
      by exact (Qmult_le_0_compat (mtd_Qof_nat n) (x * x)
                  (QleT'_to_Qle _ _ (mtd_Qof_nat_0 n)) Hxx).
    assert (Hnx2T : QleT' (0#1) (mtd_Qof_nat n * (x * x)))
      by exact (Qle_to_QleT' _ _ Hnx2).
    assert (HSn : (mtd_Qof_nat (Datatypes.S n) == mtd_Qof_nat n + 1)%Q).
    { (* successor identity: inj_succ and Z.add_1_r fold to the same term *)
      unfold Qeq, Qplus, mtd_Qof_nat. cbn [Qnum Qden].
      rewrite !Z.mul_1_r, Znat.Nat2Z.inj_succ, Z.add_1_r. reflexivity. }
    assert (Hmid : (1 - mtd_Qof_nat (Datatypes.S n) * x
                    <= (1 - x) * (1 - mtd_Qof_nat n * x))%Q).
    { rewrite HSn.
      apply QleT'_to_Qle.
      apply (mtd_qle_eq_r _ (1 - (mtd_Qof_nat n + 1) * x
                               + mtd_Qof_nat n * (x * x))).
      - apply qeq_imp_qeqT. ring.
      - exact (mtd_qle_plus_pos_r _ _ Hnx2T). }
    assert (Hmul0 : ((1 - mtd_Qof_nat n * x) * (1 - x)
                     <= mtd_qpow (1 - x) n * (1 - x))%Q).
    { exact (Qmult_le_compat_r (1 - mtd_Qof_nat n * x) (mtd_qpow (1 - x) n)
                               (1 - x) (QleT'_to_Qle _ _ (IH x HbT))
                               (QleT'_to_Qle _ _
                                  (mtd_qle_one_minus x Hx1T))). }
    assert (Hmul1 : ((1 - x) * (1 - mtd_Qof_nat n * x)
                     <= mtd_qpow (1 - x) n * (1 - x))%Q).
    { apply QleT'_to_Qle.
      apply (mtd_qle_eq_l ((1 - x) * (1 - mtd_Qof_nat n * x))
                          ((1 - mtd_Qof_nat n * x) * (1 - x))
                          (mtd_qpow (1 - x) n * (1 - x))).
      - apply qeq_imp_qeqT. ring.
      - exact (Qle_to_QleT' _ _ Hmul0). }
    assert (Hmul : ((1 - x) * (1 - mtd_Qof_nat n * x)
                    <= (1 - x) * mtd_qpow (1 - x) n)%Q).
    { apply QleT'_to_Qle.
      apply (mtd_qle_eq_r ((1 - x) * (1 - mtd_Qof_nat n * x))
                          (mtd_qpow (1 - x) n * (1 - x))
                          ((1 - x) * mtd_qpow (1 - x) n)).
      - apply qeq_imp_qeqT. ring.
      - exact (Qle_to_QleT' _ _ Hmul1). }
    apply Qle_to_QleT'.
    exact (Qle_trans _ _ _ Hmid Hmul).
Qed.

(* G1 delivery form: Bernoulli transit form (full QltT decision face) *)
Lemma mtd_qbernoulli : forall (n : nat) (x r : Q),
  QltT (0#1) x -> QltT x (1#1) -> QltT r (1 - mtd_Qof_nat n * x) ->
  QltT r (mtd_qpow (1 - x) n).
Proof.
  intros n x r Hx0 Hx1 Hr.
  assert (Hb : (0 <= x <= 1)%Q).
  { split.
    - exact (Qlt_le_weak _ _ (QltT_to_Qlt (0#1) x Hx0)).
    - exact (Qlt_le_weak _ _ (QltT_to_Qlt x (1#1) Hx1)). }
  apply Qlt_to_QltT.
  apply (Qlt_le_trans r (1 - mtd_Qof_nat n * x) (mtd_qpow (1 - x) n)).
  - exact (QltT_to_Qlt r (1 - mtd_Qof_nat n * x) Hr).
  - exact (QleT'_to_Qle _ _ (mtd_qbern_prop n x
               (pair (Qle_to_QleT' _ _ (proj1 Hb))
                     (Qle_to_QleT' _ _ (proj2 Hb))))).
Defined.

(* theorem A conjunction tail: the witness w triple characterization; the
   lower-bound chain is fully algebraic. Declared premises 0<r, Qof N<y. *)
Lemma mtd_q_tail : forall (N : nat) (lo0 r w q l02 y : Q),
  QltT (0#1) r -> QltT (0#1) q -> QeqT (q * y) (1 - r) -> QltT (0#1) y ->
  QleT' (1#1) y -> QltT (mtd_Qof_nat N) y ->
  QltT (0#1) w -> QleT' w q -> QleT' w l02 -> QltT l02 lo0 ->
  And (QltT (0#1) w) (And (QltT w lo0) (QltT r (mtd_qpow (1 - w * w) N))).
Proof.
  intros N lo0 r w q l02 y Hr0T Hq0T HqyT Hy0T Hy1T HyNT Hw0T HwqT HwlT HllT.
  assert (Hr0 : (0 < r)%Q) by exact (QltT_to_Qlt (0#1) r Hr0T).
  assert (Hq0 : (0 < q)%Q) by exact (QltT_to_Qlt (0#1) q Hq0T).
  assert (Hqy : q * y == 1 - r) by exact (qeqT_imp_qeq (q * y) (1 - r) HqyT).
  assert (Hy0 : (0 < y)%Q) by exact (QltT_to_Qlt (0#1) y Hy0T).
  assert (Hy1 : (1 <= y)%Q) by exact (QleT'_to_Qle (1#1) y Hy1T).
  assert (HyN : (mtd_Qof_nat N < y)%Q)
    by exact (QltT_to_Qlt (mtd_Qof_nat N) y HyNT).
  assert (Hw0 : (0 < w)%Q) by exact (QltT_to_Qlt (0#1) w Hw0T).
  assert (Hwq : (w <= q)%Q) by exact (QleT'_to_Qle w q HwqT).
  assert (Hwl : (w <= l02)%Q) by exact (QleT'_to_Qle w l02 HwlT).
  assert (Hll : (l02 < lo0)%Q) by exact (QltT_to_Qlt l02 lo0 HllT).
  assert (Hwy : (w * y <= 1 - r)%Q).
  { apply QleT'_to_Qle. apply (mtd_qle_eq_r _ (q * y) (1 - r) HqyT).
    exact (Qle_to_QleT' _ _
             (Qmult_le_compat_r w q y Hwq (Qlt_le_weak _ _ Hy0))). }
  assert (Hwd : (w <= 1 - r)%Q).
  { assert (Hqy0 : (0 < q * y)%Q)
      by exact (QltT_to_Qlt _ _ (mtd_qpos_mult q y Hq0T Hy0T)).
    assert (H1r0 : (0 < 1 - r)%Q).
    { apply QltT_to_Qlt. apply (mtd_qlt_eq_r _ _ _ HqyT).
      exact (Qlt_to_QltT _ _ Hqy0). }
    apply (proj1 (Qmult_le_r w (1 - r) y Hy0)).
    apply (Qle_trans (w * y) (1 - r) ((1 - r) * y)).
    - exact Hwy.
    - apply QleT'_to_Qle.
      apply (mtd_qle_eq_r (1 - r) (y * (1 - r)) ((1 - r) * y)).
      + apply qeq_imp_qeqT. ring.
      + apply (mtd_qle_eq_l (1 - r) (1 * (1 - r)) (y * (1 - r))).
        * apply qeq_imp_qeqT. ring.
        * exact (Qle_to_QleT' _ _
                   (Qmult_le_compat_r 1 y (1 - r) Hy1 (Qlt_le_weak _ _ H1r0))). }
  assert (Hw1 : (w < 1)%Q).
  { exact (Qle_lt_trans w (1 - r) 1 Hwd
             (QltT_to_Qlt _ _ (mtd_qlt_minus_one r Hr0T))). }
  assert (Hw2 : (0 < w * w)%Q)
    by exact (QltT_to_Qlt _ _ (mtd_qpos_mult w w Hw0T Hw0T)).
  assert (Hww1 : (w * w < 1)%Q).
  { apply (Qlt_trans (w * w) w 1).
    - apply QltT_to_Qlt. apply (mtd_qlt_eq_r (w * w) (1 * w) w).
      + apply qeq_imp_qeqT. ring.
      + exact (Qlt_to_QltT _ _ (Qmult_lt_compat_r w 1 w Hw0 Hw1)).
    - exact Hw1. }
  assert (Hwwlew : (w * w <= w)%Q).
  { apply QleT'_to_Qle. apply (mtd_qle_eq_r (w * w) (1 * w) w).
    - apply qeq_imp_qeqT. ring.
    - exact (Qle_to_QleT' _ _
               (Qmult_le_compat_r w 1 w (Qlt_le_weak _ _ Hw1)
                  (Qlt_le_weak _ _ Hw0))). }
  assert (HNwle : (mtd_Qof_nat N * (w * w) <= mtd_Qof_nat N * w)%Q).
  { apply QleT'_to_Qle.
    apply (mtd_qle_eq_r (mtd_Qof_nat N * (w * w))
                        (w * mtd_Qof_nat N) (mtd_Qof_nat N * w)).
    - apply qeq_imp_qeqT. ring.
    - apply (mtd_qle_eq_l (mtd_Qof_nat N * (w * w))
                          ((w * w) * mtd_Qof_nat N)
                          (w * mtd_Qof_nat N)).
      + apply qeq_imp_qeqT. ring.
      + exact (Qle_to_QleT' _ _
                 (Qmult_le_compat_r (w * w) w (mtd_Qof_nat N)
                    Hwwlew (QleT'_to_Qle _ _ (mtd_Qof_nat_0 N)))). }
  assert (HNlt : (mtd_Qof_nat N * w < 1 - r)%Q).
  { assert (HNq : (mtd_Qof_nat N * w <= mtd_Qof_nat N * q)%Q).
    { assert (H1 : (w * mtd_Qof_nat N <= q * mtd_Qof_nat N)%Q).
      { exact (Qmult_le_compat_r w q (mtd_Qof_nat N) Hwq
                 (QleT'_to_Qle _ _ (mtd_Qof_nat_0 N))). }
      apply QleT'_to_Qle.
      apply (mtd_qle_eq_r (mtd_Qof_nat N * w)
                          (q * mtd_Qof_nat N) (mtd_Qof_nat N * q)).
      - apply qeq_imp_qeqT. ring.
      - apply (mtd_qle_eq_l (mtd_Qof_nat N * w) (w * mtd_Qof_nat N)
                            (q * mtd_Qof_nat N)).
        + apply qeq_imp_qeqT. ring.
        + exact (Qle_to_QleT' _ _ H1). }
    assert (HNq2 : (mtd_Qof_nat N * q < y * q)%Q).
    { apply (Qmult_lt_compat_r (mtd_Qof_nat N) y q Hq0).
      exact HyN. }
    apply QltT_to_Qlt.
    apply (mtd_qlt_eq_r (mtd_Qof_nat N * w) (y * q) (1 - r)).
    - apply qeq_imp_qeqT. rewrite Qmult_comm. exact Hqy.
    - apply Qlt_to_QltT.
      exact (Qle_lt_trans (mtd_Qof_nat N * w) (mtd_Qof_nat N * q)
               (y * q) HNq HNq2). }
  assert (Hr' : (r < 1 - mtd_Qof_nat N * (w * w))%Q).
  { assert (HNlt2 : (mtd_Qof_nat N * (w * w) < 1 - r)%Q).
    { exact (Qle_lt_trans (mtd_Qof_nat N * (w * w)) (mtd_Qof_nat N * w)
                          (1 - r) HNwle HNlt). }
    assert (Hlt1 : (mtd_Qof_nat N * (w * w) + r < (1 - r) + r)%Q).
    { exact (proj2 (Qplus_lt_l (mtd_Qof_nat N * (w * w)) (1 - r) r) HNlt2). }
    assert (Hlt2 : (mtd_Qof_nat N * (w * w) + r < 1)%Q).
    { apply QltT_to_Qlt. apply (mtd_qlt_eq_r _ ((1 - r) + r) 1).
      - apply qeq_imp_qeqT. ring.
      - exact (Qlt_to_QltT _ _ Hlt1). }
    assert (Hlt3 : (mtd_Qof_nat N * (w * w) + r
                    < (1 - mtd_Qof_nat N * (w * w))
                      + mtd_Qof_nat N * (w * w))%Q).
    { apply QltT_to_Qlt.
      apply (mtd_qlt_eq_r _ 1 ((1 - mtd_Qof_nat N * (w * w))
                                 + mtd_Qof_nat N * (w * w))).
      - apply qeq_imp_qeqT. ring.
      - exact (Qlt_to_QltT _ _ Hlt2). }
    apply QltT_to_Qlt.
    apply (mtd_qlt_cancel_r r (1 - mtd_Qof_nat N * (w * w))
              (mtd_Qof_nat N * (w * w))).
    apply (mtd_qlt_eq_l (r + mtd_Qof_nat N * (w * w))
                        (mtd_Qof_nat N * (w * w) + r)
                        ((1 - mtd_Qof_nat N * (w * w))
                          + mtd_Qof_nat N * (w * w))).
    - apply qeq_imp_qeqT. ring.
    - exact (Qlt_to_QltT _ _ Hlt3). }
  split.
  - exact Hw0T.
  - split.
    + exact (Qlt_to_QltT _ _ (Qle_lt_trans w l02 lo0 Hwl Hll)).
    + apply Qlt_to_QltT.
      exact (Qlt_le_trans r (1 - mtd_Qof_nat N * (w * w))
               (mtd_qpow (1 - w * w) N) Hr'
               (QleT'_to_Qle _ _ (mtd_qbern_prop N (w * w)
                  (pair (Qle_to_QleT' _ _ (Qlt_le_weak _ _ Hw2))
                        (Qle_to_QleT' _ _ (Qlt_le_weak _ _ Hww1)))))).
Qed.

(* theorem A: Q-layer Doeblin bound unboundedness (QltT witness form).
   witness lo := the Qle_bool decidable split:
     q := (1-r)*inv(mtd_Qof_nat (S N)), l02 := (1/2)*lo0;
     lo := if Qle_bool q l02 then q else l02. *)
Theorem mtd_q_doeblin_unbounded :
  forall (N : nat) (lo0 r : Q),
    QltT (0#1) lo0 -> QltT (0#1) r -> QltT r (1#1) ->
    sigT (fun lo : Q =>
      And (QltT (0#1) lo) (And (QltT lo lo0)
        (QltT r (mtd_qpow (1 - lo * lo) N)))).
Proof.
  intros N lo0 r Hlo0 Hr Hr1.
  assert (Hr0 : (0 < r)%Q) by exact (QltT_to_Qlt (0#1) r Hr).
  set (y := mtd_Qof_nat (Datatypes.S N)).
  assert (Hy0 : (0 < y)%Q)
    by exact (QltT_to_Qlt _ _ (mtd_Qof_nat_pos N)).
  assert (Hy1 : (1 <= y)%Q)
    by exact (QleT'_to_Qle _ _ (mtd_Qof_nat_Sge1 N)).
  assert (HyN : (mtd_Qof_nat N < y)%Q)
    by exact (QltT_to_Qlt _ _ (mtd_Qof_nat_le_S N)).
  assert (Hyn0 : ~ (y == 0)%Q).
  { intro E. apply (Qlt_not_eq 0 y Hy0). exact (Qeq_sym _ _ E). }
  assert (Hinv0 : (0 < / y)%Q) by exact (Qinv_lt_0_compat y Hy0).
  assert (Hd0 : (0 < (1 - r))%Q)
    by exact (QltT_to_Qlt _ _ (mtd_qlt_one_minus r Hr1)).
  set (q := (1 - r) * / y).
  assert (Hq0 : (0 < q)%Q)
    by exact (QltT_to_Qlt _ _ (mtd_qpos_mult (1 - r) (/ y)
                                   (Qlt_to_QltT _ _ Hd0)
                                   (Qlt_to_QltT _ _ Hinv0))).
  assert (Hqy : q * y == 1 - r).
  { unfold q. rewrite <- (Qmult_assoc (1 - r) (/ y) y).
    rewrite (Qmult_comm (/ y) y).
    rewrite (Qmult_inv_r y Hyn0).
    ring. }
  set (l02 := (1#2) * lo0).
  assert (Hl020 : (0 < l02)%Q).
  { apply QltT_to_Qlt. apply (mtd_qpos_mult (1#2) lo0).
    - apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden].
      rewrite Z.mul_0_l, Z.mul_1_r.
      exact (Pos2Z.pos_is_pos 1).
    - exact Hlo0. }
  assert (Hl02lt : (l02 < lo0)%Q).
  { apply QltT_to_Qlt. apply (mtd_qlt_eq_r l02 (1 * lo0) lo0).
    - apply qeq_imp_qeqT. ring.
    - apply Qlt_to_QltT.
      assert (Hh : ((1#2) < 1)%Q)
        by (unfold Qlt; cbn [Qnum Qden];
            rewrite Z.mul_1_r, Z.mul_1_l; exact (Z.lt_succ_diag_r 1)).
      exact (Qmult_lt_compat_r (1#2) 1 lo0
               (QltT_to_Qlt (0#1) lo0 Hlo0) Hh). }
  destruct (Qle_bool q l02) eqn:E.
  - (* true branch: witness q *)
    assert (Hql : (q <= l02)%Q).
    { unfold Qle_bool in E. unfold Qle.
      apply (proj1 (Z.leb_le _ _)). exact E. }
    exact (existT _ q (mtd_q_tail N lo0 r q q l02 y
                           (Qlt_to_QltT _ _ Hr0) (Qlt_to_QltT _ _ Hq0)
                           (qeq_imp_qeqT _ _ Hqy) (Qlt_to_QltT _ _ Hy0)
                           (Qle_to_QleT' _ _ Hy1) (Qlt_to_QltT _ _ HyN)
                           (Qlt_to_QltT _ _ Hq0)
                           (Qle_to_QleT' _ _ (Qle_refl q))
                           (Qle_to_QleT' _ _ Hql) (Qlt_to_QltT _ _ Hl02lt))).
  - (* false branch: witness l02 (then l02 < q) *)
    assert (Hlq : (l02 < q)%Q).
    { unfold Qle_bool in E. apply Z.leb_gt in E. unfold Qlt. exact E. }
    exact (existT _ l02 (mtd_q_tail N lo0 r l02 q l02 y
                             (Qlt_to_QltT _ _ Hr0) (Qlt_to_QltT _ _ Hq0)
                             (qeq_imp_qeqT _ _ Hqy) (Qlt_to_QltT _ _ Hy0)
                             (Qle_to_QleT' _ _ Hy1) (Qlt_to_QltT _ _ HyN)
                             (Qlt_to_QltT _ _ Hl020)
                             (Qle_to_QleT' _ _ (Qlt_le_weak _ _ Hlq))
                             (Qle_to_QleT' _ _ (Qle_refl l02))
                             (Qlt_to_QltT _ _ Hl02lt))).
Defined.

(* Sec.2 Real-layer order small pieces (strictness transport + Bernoulli plus)  *)

(* the class field (req/le/lt over the RealEnhancedReal instance) and the
   concrete real_eq/real_le/real_lt faces are definitionally interconvertible
   (instance fields req:=real_eq / le:=real_le / lt:=real_lt); bridges below. *)
Lemma mtd_req_real_eq : forall a b : Real, req a b -> real_eq a b.
Proof. intros a b H. exact H. Defined.

Lemma mtd_real_eq_req : forall a b : Real, real_eq a b -> req a b.
Proof. intros a b H. exact H. Defined.

Lemma mtd_le_real_le : forall a b : Real, le a b -> real_le a b.
Proof. intros a b H. exact H. Defined.

Lemma mtd_real_le_le : forall a b : Real, real_le a b -> le a b.
Proof. intros a b H. exact H. Defined.

Lemma mtd_lt_real_lt : forall a b : Real, lt a b -> real_lt a b.
Proof. intros a b H. exact H. Defined.

Lemma mtd_real_lt_lt : forall a b : Real, real_lt a b -> lt a b.
Proof. intros a b H. exact H. Defined.

(* lt re-endpoint (req carried) *)
Lemma mtd_lt_req_l : forall a b c : Real, req a b -> lt b c -> lt a c.
Proof.
  intros a b c Hab Hlt. exact (lt_id_l a b c Hab Hlt).
Defined.

Lemma mtd_lt_req_r : forall a b c : Real, lt a b -> req b c -> lt a c.
Proof.
  intros a b c Hlt Hbc. exact (lt_id_r a b c Hbc Hlt).
Defined.

(* 1 - b > 0 (from b < 1) *)
Lemma mtd_lt_one_minus : forall b : Real, lt b one -> lt zero (req_minus one b).
Proof.
  intro b. intro Hb.
  exact (lt_id_l zero (plus b (opp b)) (req_minus one b)
           (req_sym (plus b (opp b)) zero (plus_opp b))
           (mte_lt_plus_r b one (opp b) Hb)).
Defined.

(* 1 - b < 1 (from 0 < b) *)
Lemma mtd_lt_minus_one : forall b : Real, lt zero b -> lt (req_minus one b) one.
Proof.
  intro b. intro Hb.
  apply (lt_id_r (req_minus one b) (plus (req_minus one b) b) one
           (mtw_minus_plus_r one b)).
  apply (lt_id_r (req_minus one b) (plus b (req_minus one b))
                 (plus (req_minus one b) b)
           (plus_comm b (req_minus one b))).
  apply (lt_id_l (req_minus one b) (plus zero (req_minus one b))
                 (plus b (req_minus one b))
           (req_sym (plus zero (req_minus one b)) (req_minus one b)
              (req_plus_zero_l (req_minus one b)))).
  exact (mte_lt_plus_r zero b (req_minus one b) Hb).
Defined.

(* 0 <= 1 - x (from x <= 1; le_plus_cancel_l absent at this spot in the
   library -- built from the class-field lt_le_iff + le_id_r combination) *)
Lemma mtd_le_one_minus : forall x : Real, le x one -> le zero (req_minus one x).
Proof.
  intro x. intro H.
  destruct H as [Hlt | Heq].
  - exact (lt_le_iff _ _ (inl (mtd_lt_one_minus x Hlt))).
  - apply (le_id_r zero zero (req_minus one x)).
    + exact (req_sym (req_minus one x) zero
               (req_trans (req_minus one x) (plus x (opp x)) zero
                  (req_sym (plus x (opp x)) (req_minus one x)
                     (req_plus_compat x one (opp x) (opp x) Heq
                        (req_refl (opp x))))
                  (plus_opp x))).
    + exact (le_refl zero).
Defined.

(* Real-layer lt right same-additive cancel (eps layer, mte_lt_plus_r mirror) *)
Lemma mtd_rlt_cancel_r : forall a b c : Real,
  lt (plus a c) (plus b c) -> lt a b.
Proof.
  intros a b c Hlt. destruct Hlt as [eps [Heps [N HN]]].
  unfold real_lt. exists eps. split.
  - exact Heps.
  - exists N. intros n Hn.
    assert (Hpt : QeqT (projT1 (real_plus b c) n
                        - projT1 (real_plus a c) n)
                       (projT1 b n - projT1 a n)).
    { apply qeq_imp_qeqT.
      assert (Ha : projT1 (real_plus a c) n == projT1 a n + projT1 c n)
        by exact (qeqT_imp_qeq _ _ (real_plus_proj a c n)).
      assert (Hb : projT1 (real_plus b c) n == projT1 b n + projT1 c n)
        by exact (qeqT_imp_qeq _ _ (real_plus_proj b c n)).
      rewrite Hb, Ha. field. }
    exact (mtd_qlt_eq_r eps
             (projT1 (real_plus b c) n - projT1 (real_plus a c) n)
             (projT1 b n - projT1 a n) Hpt (HN n Hn)).
Qed.

(* (S n) embedding multiplication: (S n) * x == x + n * x *)
Lemma mtd_Snat_mult : forall (n : nat) (x : Real),
  req (mult (reqd_nat_to_R (Datatypes.S n)) x)
      (plus x (mult (reqd_nat_to_R n) x)).
Proof.
  intros n x.
  exact (req_trans (mult (plus one (reqd_nat_to_R n)) x)
                   (mult x (plus one (reqd_nat_to_R n)))
                   (plus x (mult (reqd_nat_to_R n) x))
    (mult_comm (plus one (reqd_nat_to_R n)) x)
    (req_trans (mult x (plus one (reqd_nat_to_R n)))
               (plus (mult x one) (mult x (reqd_nat_to_R n)))
               (plus x (mult (reqd_nat_to_R n) x))
      (distrib x one (reqd_nat_to_R n))
      (req_plus_compat (mult x one) x
                       (mult x (reqd_nat_to_R n))
                       (mult (reqd_nat_to_R n) x)
         (mult_one x) (mult_comm x (reqd_nat_to_R n))))).
Defined.

(* power nonneg ((1-x) carrier; statement-face fix: premise 0 <= 1-x (the old
   0 <= x made it false for x>1); self-consistent, call sites unchanged) *)
Lemma mtd_rpow_nonneg : forall (n : nat) (x : Real),
  le zero (req_minus one x) -> le zero (req_r_pow (req_minus one x) n).
Proof.
  intro n. induction n as [| n IH]; intros x Hx.
  - exact (lt_le_iff zero one (inl one_pos)).
  - exact (reqd_le_mult_nonneg_t12 (req_minus one x)
             (req_r_pow (req_minus one x) n) Hx (IH x Hx)).
Defined.

Lemma mtd_rpow_le_one : forall (n : nat) (x : Real),
  le zero x -> le x one -> le (req_r_pow (req_minus one x) n) one.
Proof.
  intro n. induction n as [| n IH]; intros x Hx0 Hx1.
  - exact (le_refl one).
  - assert (HP0 : le zero (req_minus one x)) by exact (mtd_le_one_minus x Hx1).
    assert (HP1 : le (req_minus one x) one).
    { apply (mte_le_congr_r (req_minus one x) (plus (req_minus one x) x) one).
      - apply (mte_le_congr_l (req_minus one x)
                              (plus (req_minus one x) zero)
                              (plus (req_minus one x) x)).
        + exact (req_sym (plus (req_minus one x) zero) (req_minus one x)
                   (plus_zero (req_minus one x))).
        + exact (mte_le_plus_compat (req_minus one x) (req_minus one x)
                       zero x (real_le_refl (req_minus one x)) Hx0).
      - exact (mtw_minus_plus_r one x). }
    eapply S02_CauchyComplete.real_le_trans.
    + exact (req_le_mult_compat_r (req_minus one x)
               (req_r_pow (req_minus one x) n) one HP0 (IH x Hx0 Hx1)).
    + apply (le_id_l (mult (req_minus one x) one) (req_minus one x) one
               (mult_one (req_minus one x)) HP1).
Defined.

(* Bernoulli plus form: (1-x)^n + n*x >= 1 (0<=x<=1) *)
Lemma mtd_rbern_plus : forall (n : nat) (x : Real),
  le zero x -> le x one ->
  le one (plus (req_r_pow (req_minus one x) n) (mult (reqd_nat_to_R n) x)).
Proof.
  intro n. induction n as [| n IH]; intros x Hx0 Hx1.
  - apply (mte_le_congr_l one
             (plus one (mult (reqd_nat_to_R 0) x))
             (plus (req_r_pow (req_minus one x) 0)
                   (mult (reqd_nat_to_R 0) x))).
    + exact (mtd_req_real_eq one (plus one (mult (reqd_nat_to_R 0) x))
        (req_sym (plus one (mult (reqd_nat_to_R 0) x)) one
           (req_trans (plus one (mult (reqd_nat_to_R 0) x))
                      (plus one zero) one
              (req_plus_compat one one (mult (reqd_nat_to_R 0) x) zero
                 (req_refl one)
                 (req_trans (mult (reqd_nat_to_R 0) x)
                            (mult x (reqd_nat_to_R 0)) zero
                    (mult_comm (reqd_nat_to_R 0) x)
                    (mult_zero x)))
              (plus_zero one)))).
    + exact (mtd_real_le_le (plus one (mult (reqd_nat_to_R 0) x))
               (plus (req_r_pow (req_minus one x) 0)
                     (mult (reqd_nat_to_R 0) x))
               (real_le_refl (plus one (mult (reqd_nat_to_R 0) x)))).
  - assert (HP0 : le zero (req_minus one x)) by exact (mtd_le_one_minus x Hx1).
    assert (HP1 : le (req_minus one x) one).
    { apply (mte_le_congr_r (req_minus one x) (plus (req_minus one x) x) one).
      - apply (mte_le_congr_l (req_minus one x)
                              (plus (req_minus one x) zero)
                              (plus (req_minus one x) x)).
        + exact (req_sym (plus (req_minus one x) zero) (req_minus one x)
                   (plus_zero (req_minus one x))).
        + exact (mte_le_plus_compat (req_minus one x) (req_minus one x)
                       zero x (real_le_refl (req_minus one x)) Hx0).
      - exact (mtw_minus_plus_r one x). }
    assert (HX1 : le (req_r_pow (req_minus one x) n) one).
    { exact (mtd_rpow_le_one n x Hx0 Hx1). }
    assert (HXx : le (mult (req_r_pow (req_minus one x) n) x) x).
    { exact (mte_le_congr_l
               (mult (req_r_pow (req_minus one x) n) x)
               (mult x (req_r_pow (req_minus one x) n)) x
               (mult_comm (req_r_pow (req_minus one x) n) x)
               (mte_le_congr_r (mult x (req_r_pow (req_minus one x) n))
                               (mult x one) x
                  (req_le_mult_compat_r x (req_r_pow (req_minus one x) n) one
                     Hx0 HX1)
                  (mult_one x))). }
    assert (HXle : le (req_r_pow (req_minus one x) n)
                      (plus (mult (req_minus one x)
                                  (req_r_pow (req_minus one x) n)) x)).
    { apply (mte_le_congr_l (req_r_pow (req_minus one x) n)
               (mult (req_r_pow (req_minus one x) n)
                     (plus (req_minus one x) x))
               (plus (mult (req_minus one x)
                           (req_r_pow (req_minus one x) n)) x)).
      - exact (req_trans (req_r_pow (req_minus one x) n)
                 (mult (req_r_pow (req_minus one x) n) one)
                 (mult (req_r_pow (req_minus one x) n)
                       (plus (req_minus one x) x))
            (req_sym (mult (req_r_pow (req_minus one x) n) one)
                     (req_r_pow (req_minus one x) n)
                     (mult_one (req_r_pow (req_minus one x) n)))
            (req_mult_compat (req_r_pow (req_minus one x) n)
                             (req_r_pow (req_minus one x) n)
                             one (plus (req_minus one x) x)
                             (req_refl (req_r_pow (req_minus one x) n))
                             (req_sym (plus (req_minus one x) x) one
                                (mtw_minus_plus_r one x)))).
      - exact (mte_le_congr_l (mult (req_r_pow (req_minus one x) n)
                                    (plus (req_minus one x) x))
                              (plus (mult (req_r_pow (req_minus one x) n)
                                          (req_minus one x))
                                    (mult (req_r_pow (req_minus one x) n) x))
                              (plus (mult (req_minus one x)
                                          (req_r_pow (req_minus one x) n)) x)
                   (distrib (req_r_pow (req_minus one x) n)
                            (req_minus one x) x)
                   (mte_le_congr_l
                      (plus (mult (req_r_pow (req_minus one x) n)
                                  (req_minus one x))
                            (mult (req_r_pow (req_minus one x) n) x))
                      (plus (mult (req_minus one x)
                                  (req_r_pow (req_minus one x) n))
                            (mult (req_r_pow (req_minus one x) n) x))
                      (plus (mult (req_minus one x)
                                  (req_r_pow (req_minus one x) n)) x)
                      (req_plus_compat
                         (mult (req_r_pow (req_minus one x) n) (req_minus one x))
                         (mult (req_minus one x) (req_r_pow (req_minus one x) n))
                         (mult (req_r_pow (req_minus one x) n) x)
                         (mult (req_r_pow (req_minus one x) n) x)
                         (mult_comm (req_r_pow (req_minus one x) n)
                                    (req_minus one x))
                         (req_refl (mult (req_r_pow (req_minus one x) n) x)))
                      (le_plus_compat (mult (req_minus one x)
                                            (req_r_pow (req_minus one x) n))
                                      (mult (req_minus one x)
                                            (req_r_pow (req_minus one x) n))
                                      (mult (req_r_pow (req_minus one x) n) x)
                                      x
                         (le_refl (mult (req_minus one x)
                                        (req_r_pow (req_minus one x) n)))
                         HXx))). }
    eapply S02_CauchyComplete.real_le_trans.
    + exact (le_trans one
             (plus (req_r_pow (req_minus one x) n)
                   (mult (reqd_nat_to_R n) x))
             (plus (plus (mult (req_minus one x)
                                 (req_r_pow (req_minus one x) n)) x)
                   (mult (reqd_nat_to_R n) x))
          (IH x Hx0 Hx1)
          (le_plus_compat (req_r_pow (req_minus one x) n)
                          (plus (mult (req_minus one x)
                                      (req_r_pow (req_minus one x) n)) x)
                          (mult (reqd_nat_to_R n) x)
                          (mult (reqd_nat_to_R n) x)
                     HXle
                     (le_refl (mult (reqd_nat_to_R n) x)))).
    + exact (mte_le_congr_l
               (plus (plus (mult (req_minus one x)
                                   (req_r_pow (req_minus one x) n)) x)
                     (mult (reqd_nat_to_R n) x))
               (plus (mult (req_minus one x)
                           (req_r_pow (req_minus one x) n))
                     (plus x (mult (reqd_nat_to_R n) x)))
               (plus (mult (req_minus one x)
                           (req_r_pow (req_minus one x) n))
                     (mult (reqd_nat_to_R (Datatypes.S n)) x))
               (req_sym (plus (mult (req_minus one x)
                                    (req_r_pow (req_minus one x) n))
                              (plus x (mult (reqd_nat_to_R n) x)))
                        (plus (plus (mult (req_minus one x)
                                            (req_r_pow (req_minus one x) n)) x)
                              (mult (reqd_nat_to_R n) x))
                   (plus_assoc (mult (req_minus one x)
                                     (req_r_pow (req_minus one x) n))
                               x (mult (reqd_nat_to_R n) x)))
               (inr (req_plus_compat
                  (mult (req_minus one x) (req_r_pow (req_minus one x) n))
                  (mult (req_minus one x) (req_r_pow (req_minus one x) n))
                  (plus x (mult (reqd_nat_to_R n) x))
                  (mult (reqd_nat_to_R (Datatypes.S n)) x)
                  (req_refl (mult (req_minus one x)
                                  (req_r_pow (req_minus one x) n)))
                  (req_sym (mult (reqd_nat_to_R (Datatypes.S n)) x)
                           (plus x (mult (reqd_nat_to_R n) x))
                           (mtd_Snat_mult n x))))).
Defined.

(* le right same-additive cancel (le_plus_cancel_l absent at this spot --
   built from le_plus_compat + plus_assoc/plus_opp/plus_zero transport) *)
Lemma mtd_le_cancel_r : forall a b c : Real,
  le (plus a c) (plus b c) -> le a b.
Proof.
  intros a b c H.
  assert (H1 : le (plus (plus a c) (opp c)) (plus (plus b c) (opp c))).
  { exact (le_plus_compat (plus a c) (plus b c) (opp c) (opp c)
             H (le_refl (opp c))). }
  apply (le_id_l a (plus (plus a c) (opp c)) b).
  - exact (req_sym (plus (plus a c) (opp c)) a
             (req_trans (plus (plus a c) (opp c))
                        (plus a (plus c (opp c)))
                        a
                (req_sym (plus a (plus c (opp c)))
                         (plus (plus a c) (opp c))
                    (plus_assoc a c (opp c)))
                (req_trans (plus a (plus c (opp c)))
                           (plus a zero)
                           a
                    (req_plus_compat a a (plus c (opp c)) zero
                       (req_refl a) (plus_opp c))
                    (plus_zero a)))).
  - exact (le_id_r (plus (plus a c) (opp c))
                   (plus (plus b c) (opp c)) b
              (req_trans (plus (plus b c) (opp c))
                         (plus b (plus c (opp c)))
                         b
                  (req_sym (plus b (plus c (opp c)))
                           (plus (plus b c) (opp c))
                      (plus_assoc b c (opp c)))
                  (req_trans (plus b (plus c (opp c)))
                             (plus b zero)
                             b
                      (req_plus_compat b b (plus c (opp c)) zero
                         (req_refl b) (plus_opp c))
                      (plus_zero b)))
              H1).
Defined.

(* Bernoulli minus form (delivery): (1-x)^n >= 1-n*x *)
Lemma mtd_rbern : forall (n : nat) (x : Real),
  le zero x -> le x one ->
  le (req_minus one (mult (reqd_nat_to_R n) x))
     (req_r_pow (req_minus one x) n).
Proof.
  intros n x Hx0 Hx1.
  apply (mtd_le_cancel_r (req_minus one (mult (reqd_nat_to_R n) x))
                         (req_r_pow (req_minus one x) n)
                         (mult (reqd_nat_to_R n) x)).
  exact (mte_le_congr_l
     (plus (req_minus one (mult (reqd_nat_to_R n) x))
           (mult (reqd_nat_to_R n) x))
     one
     (plus (req_r_pow (req_minus one x) n)
           (mult (reqd_nat_to_R n) x))
     (mtw_minus_plus_r one (mult (reqd_nat_to_R n) x))
     (mtd_rbern_plus n x Hx0 Hx1)).
Defined.

(* Sec.3 G2+G3: argumentized two-state kernel (offset lo^2/2) + exact power law *)

Section mtd_param.

Variable lo : Real.
Hypothesis Hlo0 : lt zero lo.
Hypothesis Hlo1 : lt lo one.

Let ds := mult lo lo.
Let Hdsle : le ds lo :=
  mte_le_congr_r (mult lo lo) (mult lo one) lo
    (req_le_mult_compat_r lo lo one (lt_le_iff zero lo (inl Hlo0))
       (lt_le_iff lo one (inl Hlo1)))
    (mult_one lo).
Let Hds1 : lt ds one := le_lt_trans ds lo one Hdsle Hlo1.
Let Hc0 : lt zero (req_minus one ds) := mtd_lt_one_minus ds Hds1.

Definition mtd_w : Real := mult ds mtw_half.

Definition mtd_K (s s' : bool) : Real :=
  if s then (if s' then req_minus one mtd_w else mtd_w)
       else (if s' then mtd_w else req_minus one mtd_w).

Definition mtd_step (mu : bool -> Real) (s' : bool) : Real :=
  plus (mult (mu true) (mtd_K true s')) (mult (mu false) (mtd_K false s')).

Fixpoint mtd_titer (n : nat) (mu : bool -> Real) : bool -> Real :=
  match n with
  | O => mu
  | Datatypes.S m => mtd_step (mtd_titer m mu)
  end.

Lemma mtd_row_t : req (plus (mtd_K true true) (mtd_K true false)) one.
Proof. unfold mtd_K. exact (mtw_minus_plus_r one mtd_w). Defined.

Lemma mtd_row_f : req (plus (mtd_K false true) (mtd_K false false)) one.
Proof.
  unfold mtd_K.
  apply (req_trans (plus mtd_w (req_minus one mtd_w))
                   (plus (req_minus one mtd_w) mtd_w) one).
  - exact (plus_comm mtd_w (req_minus one mtd_w)).
  - exact (mtw_minus_plus_r one mtd_w).
Defined.

(* mass conservation (argumentized line translation of World3 mtw_mass_iter) *)
Lemma mtd_mass_iter : forall (n : nat) (mu : bool -> Real),
  req (mtw_sumf mu) one -> req (mtw_sumf (mtd_titer n mu)) one.
Proof.
  intro n. induction n as [| n IH]; intros mu Hm.
  - exact Hm.
  - unfold mtw_sumf in *; unfold mtd_step.
    apply (req_trans
             (plus (plus (mult (mtd_titer n mu true) (mtd_K true true))
                         (mult (mtd_titer n mu false) (mtd_K false true)))
                   (plus (mult (mtd_titer n mu true) (mtd_K true false))
                         (mult (mtd_titer n mu false) (mtd_K false false))))
             (plus (plus (mult (mtd_titer n mu true) (mtd_K true true))
                         (mult (mtd_titer n mu true) (mtd_K true false)))
                   (plus (mult (mtd_titer n mu false) (mtd_K false true))
                         (mult (mtd_titer n mu false) (mtd_K false false))))
             one).
    + exact (req_plus_swap_mid
               (mult (mtd_titer n mu true) (mtd_K true true))
               (mult (mtd_titer n mu false) (mtd_K false true))
               (mult (mtd_titer n mu true) (mtd_K true false))
               (mult (mtd_titer n mu false) (mtd_K false false))).
    + apply (req_trans
               (plus (plus (mult (mtd_titer n mu true) (mtd_K true true))
                           (mult (mtd_titer n mu true) (mtd_K true false)))
                     (plus (mult (mtd_titer n mu false) (mtd_K false true))
                           (mult (mtd_titer n mu false) (mtd_K false false))))
               (plus (mult (mtd_titer n mu true)
                           (plus (mtd_K true true) (mtd_K true false)))
                     (mult (mtd_titer n mu false)
                           (plus (mtd_K false true) (mtd_K false false))))
               one).
      * exact (req_plus_compat
                 (plus (mult (mtd_titer n mu true) (mtd_K true true))
                       (mult (mtd_titer n mu true) (mtd_K true false)))
                 (mult (mtd_titer n mu true)
                       (plus (mtd_K true true) (mtd_K true false)))
                 (plus (mult (mtd_titer n mu false) (mtd_K false true))
                       (mult (mtd_titer n mu false) (mtd_K false false)))
                 (mult (mtd_titer n mu false)
                       (plus (mtd_K false true) (mtd_K false false)))
                 (req_sym
                    (mult (mtd_titer n mu true)
                          (plus (mtd_K true true) (mtd_K true false)))
                    (plus (mult (mtd_titer n mu true) (mtd_K true true))
                          (mult (mtd_titer n mu true) (mtd_K true false)))
                    (distrib (mtd_titer n mu true) (mtd_K true true)
                             (mtd_K true false)))
                 (req_sym
                    (mult (mtd_titer n mu false)
                          (plus (mtd_K false true) (mtd_K false false)))
                    (plus (mult (mtd_titer n mu false) (mtd_K false true))
                          (mult (mtd_titer n mu false) (mtd_K false false)))
                    (distrib (mtd_titer n mu false) (mtd_K false true)
                             (mtd_K false false)))).
      * apply (req_trans
                 (plus (mult (mtd_titer n mu true)
                             (plus (mtd_K true true) (mtd_K true false)))
                       (mult (mtd_titer n mu false)
                             (plus (mtd_K false true) (mtd_K false false))))
                 (plus (mult (mtd_titer n mu true) one)
                       (mult (mtd_titer n mu false) one))
                 one).
        -- exact (req_plus_compat
                    (mult (mtd_titer n mu true)
                          (plus (mtd_K true true) (mtd_K true false)))
                    (mult (mtd_titer n mu true) one)
                    (mult (mtd_titer n mu false)
                          (plus (mtd_K false true) (mtd_K false false)))
                    (mult (mtd_titer n mu false) one)
                    (req_mult_compat (mtd_titer n mu true)
                                     (mtd_titer n mu true)
                                     (plus (mtd_K true true) (mtd_K true false))
                                     one
                                     (req_refl (mtd_titer n mu true))
                                     mtd_row_t)
                    (req_mult_compat (mtd_titer n mu false)
                                     (mtd_titer n mu false)
                                     (plus (mtd_K false true)
                                           (mtd_K false false))
                                     one
                                     (req_refl (mtd_titer n mu false))
                                     mtd_row_f)).
        -- apply (req_trans
                    (plus (mult (mtd_titer n mu true) one)
                          (mult (mtd_titer n mu false) one))
                    (plus (mtd_titer n mu true) (mtd_titer n mu false)) one).
           ++ exact (req_plus_compat
                       (mult (mtd_titer n mu true) one)
                       (mtd_titer n mu true)
                       (mult (mtd_titer n mu false) one)
                       (mtd_titer n mu false)
                       (mult_one (mtd_titer n mu true))
                       (mult_one (mtd_titer n mu false))).
           ++ exact (IH mu Hm).
Defined.

(* difference sign-flip correspondence (World3 mtw_df_opp_dv translation) *)
Lemma mtd_df_opp_dv : forall n : nat,
  req (mtw_df (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))
      (opp (mtw_dv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))).
Proof.
  intro n.
  assert (HX : req ((mtd_titer n mtw_mu0) false)
                   (req_minus one ((mtd_titer n mtw_mu0) true))).
  { exact (mtw_compl (mtd_titer n mtw_mu0)
             (mtd_mass_iter n mtw_mu0 mtw_mu0_mass)). }
  assert (HY : req ((mtd_titer n mtw_nu0) false)
                   (req_minus one ((mtd_titer n mtw_nu0) true))).
  { exact (mtw_compl (mtd_titer n mtw_nu0)
             (mtd_mass_iter n mtw_nu0 mtw_nu0_mass)). }
  apply (req_trans (req_minus ((mtd_titer n mtw_mu0) false)
                              ((mtd_titer n mtw_nu0) false))
                   (req_minus (req_minus one ((mtd_titer n mtw_mu0) true))
                              (req_minus one ((mtd_titer n mtw_nu0) true)))
                   (opp (req_minus ((mtd_titer n mtw_mu0) true)
                                   ((mtd_titer n mtw_nu0) true)))).
  - exact (reqd_minus_compat ((mtd_titer n mtw_mu0) false)
             (req_minus one ((mtd_titer n mtw_mu0) true))
             ((mtd_titer n mtw_nu0) false)
             (req_minus one ((mtd_titer n mtw_nu0) true)) HX HY).
  - apply (req_trans
              (req_minus (req_minus one ((mtd_titer n mtw_mu0) true))
                         (req_minus one ((mtd_titer n mtw_nu0) true)))
              (req_minus (opp ((mtd_titer n mtw_mu0) true))
                         (opp ((mtd_titer n mtw_nu0) true)))
              (opp (req_minus ((mtd_titer n mtw_mu0) true)
                              ((mtd_titer n mtw_nu0) true)))).
    + exact (req_minus_plus_congr_l one
               (opp ((mtd_titer n mtw_mu0) true))
               (opp ((mtd_titer n mtw_nu0) true))).
    + apply (req_trans
               (req_minus (opp ((mtd_titer n mtw_mu0) true))
                          (opp ((mtd_titer n mtw_nu0) true)))
               (plus (opp ((mtd_titer n mtw_mu0) true))
                     ((mtd_titer n mtw_nu0) true))
               (opp (req_minus ((mtd_titer n mtw_mu0) true)
                               ((mtd_titer n mtw_nu0) true)))).
      * exact (req_plus_compat (opp ((mtd_titer n mtw_mu0) true))
                  (opp ((mtd_titer n mtw_mu0) true))
                  (opp (opp ((mtd_titer n mtw_nu0) true)))
                  ((mtd_titer n mtw_nu0) true)
                  (req_refl (opp ((mtd_titer n mtw_mu0) true)))
                  (req_double_neg ((mtd_titer n mtw_nu0) true))).
      * exact (req_sym (opp (req_minus ((mtd_titer n mtw_mu0) true)
                                       ((mtd_titer n mtw_nu0) true)))
                       (plus (opp ((mtd_titer n mtw_mu0) true))
                             ((mtd_titer n mtw_nu0) true))
                       (req_opp_minus ((mtd_titer n mtw_mu0) true)
                                      ((mtd_titer n mtw_nu0) true))).
Defined.

(* single-step difference coupling (generic, kernel mtd_K) *)
Lemma mtd_dv_step_gen : forall x y : bool -> Real,
  req (mtw_dv (mtd_step x) (mtd_step y))
      (plus (mult (mtw_dv x y) (mtd_K true true))
            (mult (mtw_df x y) (mtd_K false true))).
Proof.
  intros x y. unfold mtw_dv, mtw_df, mtd_step.
  apply (req_trans
           (req_minus (plus (mult (x true) (mtd_K true true))
                            (mult (x false) (mtd_K false true)))
                      (plus (mult (y true) (mtd_K true true))
                            (mult (y false) (mtd_K false true))))
           (plus (req_minus (mult (x true) (mtd_K true true))
                            (mult (y true) (mtd_K true true)))
                 (req_minus (mult (x false) (mtd_K false true))
                            (mult (y false) (mtd_K false true))))
           (plus (mult (req_minus (x true) (y true)) (mtd_K true true))
                 (mult (req_minus (x false) (y false)) (mtd_K false true)))).
  - exact (req_minus_plus_distr (mult (x true) (mtd_K true true))
             (mult (x false) (mtd_K false true))
             (mult (y true) (mtd_K true true))
             (mult (y false) (mtd_K false true))).
  - exact (req_plus_compat
             (req_minus (mult (x true) (mtd_K true true))
                        (mult (y true) (mtd_K true true)))
             (mult (req_minus (x true) (y true)) (mtd_K true true))
             (req_minus (mult (x false) (mtd_K false true))
                        (mult (y false) (mtd_K false true)))
             (mult (req_minus (x false) (y false)) (mtd_K false true))
             (req_minus_factor_pt (x true) (y true) (mtd_K true true))
             (req_minus_factor_pt (x false) (y false) (mtd_K false true))).
Defined.

(* coefficient identity: (1-w) - w == 1 - lo^2 (w := lo^2/2) *)
Lemma mtd_diag_minus_off :
  req (req_minus (mtd_K true true) (mtd_K false true)) (req_minus one ds).
Proof.
  apply (req_trans (plus (plus one (opp mtd_w)) (opp mtd_w))
                   (plus one (opp (plus mtd_w mtd_w))) (req_minus one ds)).
  - exact (req_trans (plus (plus one (opp mtd_w)) (opp mtd_w))
                     (plus one (plus (opp mtd_w) (opp mtd_w)))
                     (plus one (opp (plus mtd_w mtd_w)))
              (req_sym (plus one (plus (opp mtd_w) (opp mtd_w)))
                       (plus (plus one (opp mtd_w)) (opp mtd_w))
                  (plus_assoc one (opp mtd_w) (opp mtd_w)))
              (req_plus_compat one one
                  (plus (opp mtd_w) (opp mtd_w))
                  (opp (plus mtd_w mtd_w))
                  (req_refl one)
                  (req_sym (opp (plus mtd_w mtd_w))
                           (plus (opp mtd_w) (opp mtd_w))
                      (req_opp_plus mtd_w mtd_w)))).
  - apply (req_plus_compat one one (opp (plus mtd_w mtd_w)) (opp ds)
             (req_refl one)
             (req_opp_compat (plus mtd_w mtd_w) ds
                (req_trans (plus mtd_w mtd_w)
                           (mult ds (plus mtw_half mtw_half)) ds
                  (req_sym (mult ds (plus mtw_half mtw_half))
                           (plus mtd_w mtd_w)
                           (distrib ds mtw_half mtw_half))
                  (req_trans (mult ds (plus mtw_half mtw_half))
                             (mult ds one) ds
                    (req_mult_compat ds ds (plus mtw_half mtw_half) one
                       (req_refl ds) mtw_hh_one)
                    (mult_one ds))))).
Defined.

(* constant tail: h*(1-w) - h*w == (1-lo^2)*h *)
Lemma mtd_h_coeff : forall h : Real,
  req (plus (mult h (mtd_K true true)) (opp (mult h (mtd_K false true))))
      (mult (req_minus one ds) h).
Proof.
  intro h.
  apply (req_trans
           (plus (mult h (mtd_K true true))
                 (opp (mult h (mtd_K false true))))
           (mult h (req_minus (mtd_K true true) (mtd_K false true)))
           (mult (req_minus one ds) h)).
  - exact (req_sym
             (mult h (req_minus (mtd_K true true) (mtd_K false true)))
             (req_minus (mult h (mtd_K true true))
                        (mult h (mtd_K false true)))
             (req_mult_minus_distr_l h (mtd_K true true)
                (mtd_K false true))).
  - exact (req_trans (mult h (req_minus (mtd_K true true) (mtd_K false true)))
                     (mult h (req_minus one ds))
                     (mult (req_minus one ds) h)
              (req_mult_compat h h
                 (req_minus (mtd_K true true) (mtd_K false true))
                 (req_minus one ds)
                 (req_refl h) mtd_diag_minus_off)
              (mult_comm h (req_minus one ds))).
Defined.

Lemma mtd_rpow_pos : forall n : nat,
  lt zero (req_r_pow (req_minus one ds) n).
Proof.
  intro n. induction n as [| n IH].
  - exact one_pos.
  - exact (mult_positive (req_minus one ds)
             (req_r_pow (req_minus one ds) n) Hc0 IH).
Defined.

(* main induction: dv(n) == (1-lo^2)^n (World3 mtw_dv_iter translation) *)
Lemma mtd_dv_iter : forall n : nat,
  req (mtw_dv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))
      (req_r_pow (req_minus one ds) n).
Proof.
  intro n. induction n as [| n IH].
  - exact (req_trans (plus one (opp zero)) (plus one zero) one
             (req_plus_compat one one (opp zero) zero
                (req_refl one) reqd_opp_zero)
             (plus_zero one)).
  - assert (Hdf : req (mtw_df (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))
                      (opp (req_r_pow (req_minus one ds) n))).
    { exact (req_trans
               (mtw_df (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))
               (opp (mtw_dv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0)))
               (opp (req_r_pow (req_minus one ds) n))
             (mtd_df_opp_dv n)
             (req_opp_compat (mtw_dv (mtd_titer n mtw_mu0)
                                     (mtd_titer n mtw_nu0))
                             (req_r_pow (req_minus one ds) n) IH)). }
    apply (req_trans
             (mtw_dv (mtd_titer (Datatypes.S n) mtw_mu0)
                     (mtd_titer (Datatypes.S n) mtw_nu0))
             (plus (mult (mtw_dv (mtd_titer n mtw_mu0)
                                 (mtd_titer n mtw_nu0))
                         (mtd_K true true))
                   (mult (mtw_df (mtd_titer n mtw_mu0)
                                 (mtd_titer n mtw_nu0))
                         (mtd_K false true)))
             (req_r_pow (req_minus one ds) (Datatypes.S n))).
    + exact (mtd_dv_step_gen (mtd_titer n mtw_mu0)
               (mtd_titer n mtw_nu0)).
    + apply (req_trans
               (plus (mult (mtw_dv (mtd_titer n mtw_mu0)
                                   (mtd_titer n mtw_nu0))
                           (mtd_K true true))
                     (mult (mtw_df (mtd_titer n mtw_mu0)
                                   (mtd_titer n mtw_nu0))
                           (mtd_K false true)))
               (plus (mult (req_r_pow (req_minus one ds) n)
                           (mtd_K true true))
                     (opp (mult (req_r_pow (req_minus one ds) n)
                                (mtd_K false true))))
               (req_r_pow (req_minus one ds) (Datatypes.S n))).
      * exact (req_plus_compat
                 (mult (mtw_dv (mtd_titer n mtw_mu0)
                               (mtd_titer n mtw_nu0))
                       (mtd_K true true))
                 (mult (req_r_pow (req_minus one ds) n) (mtd_K true true))
                 (mult (mtw_df (mtd_titer n mtw_mu0)
                               (mtd_titer n mtw_nu0))
                       (mtd_K false true))
                 (opp (mult (req_r_pow (req_minus one ds) n)
                            (mtd_K false true)))
                 (req_mult_compat
                    (mtw_dv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))
                    (req_r_pow (req_minus one ds) n)
                    (mtd_K true true) (mtd_K true true)
                    IH (req_refl (mtd_K true true)))
                 (req_trans
                    (mult (mtw_df (mtd_titer n mtw_mu0)
                                  (mtd_titer n mtw_nu0))
                          (mtd_K false true))
                    (mult (opp (req_r_pow (req_minus one ds) n))
                          (mtd_K false true))
                    (opp (mult (req_r_pow (req_minus one ds) n)
                               (mtd_K false true)))
                    (req_mult_compat
                       (mtw_df (mtd_titer n mtw_mu0)
                               (mtd_titer n mtw_nu0))
                       (opp (req_r_pow (req_minus one ds) n))
                       (mtd_K false true) (mtd_K false true)
                       Hdf (req_refl (mtd_K false true)))
                    (req_opp_mult_r (req_r_pow (req_minus one ds) n)
                                    (mtd_K false true)))).
      * exact (mtd_h_coeff (req_r_pow (req_minus one ds) n)).
Defined.

(* exact power law: TV(n) == (1-lo^2)^n * TV0 (World3 mtw_tv_exact_iter) *)
Theorem mtd_tv_exact_iter : forall n : nat,
  req (mtw_tv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))
      (mult (req_r_pow (req_minus one ds) n) (mtw_tv mtw_mu0 mtw_nu0)).
Proof.
  intro n.
  assert (Ha1 : req (abs (mtw_dv (mtd_titer n mtw_mu0)
                                (mtd_titer n mtw_nu0)))
                    (req_r_pow (req_minus one ds) n)).
  { exact (req_trans
             (abs (mtw_dv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0)))
             (abs (req_r_pow (req_minus one ds) n))
             (req_r_pow (req_minus one ds) n)
             (req_abs_compat (mtw_dv (mtd_titer n mtw_mu0)
                                     (mtd_titer n mtw_nu0))
                             (req_r_pow (req_minus one ds) n)
                             (mtd_dv_iter n))
             (abs_pos (req_r_pow (req_minus one ds) n)
                      (mtd_rpow_pos n))). }
  assert (Ha2 : req (abs (mtw_df (mtd_titer n mtw_mu0)
                                (mtd_titer n mtw_nu0)))
                    (req_r_pow (req_minus one ds) n)).
  { exact (req_trans
             (abs (mtw_df (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0)))
             (abs (opp (req_r_pow (req_minus one ds) n)))
             (req_r_pow (req_minus one ds) n)
             (req_abs_compat (mtw_df (mtd_titer n mtw_mu0)
                                     (mtd_titer n mtw_nu0))
                             (opp (req_r_pow (req_minus one ds) n))
                             (req_trans
                                (mtw_df (mtd_titer n mtw_mu0)
                                        (mtd_titer n mtw_nu0))
                                (opp (mtw_dv (mtd_titer n mtw_mu0)
                                             (mtd_titer n mtw_nu0)))
                                (opp (req_r_pow (req_minus one ds) n))
                                (mtd_df_opp_dv n)
                                (req_opp_compat
                                   (mtw_dv (mtd_titer n mtw_mu0)
                                           (mtd_titer n mtw_nu0))
                                   (req_r_pow (req_minus one ds) n)
                                   (mtd_dv_iter n))))
             (req_trans (abs (opp (req_r_pow (req_minus one ds) n)))
                        (abs (req_r_pow (req_minus one ds) n))
                        (req_r_pow (req_minus one ds) n)
                (abs_opp (req_r_pow (req_minus one ds) n))
                (abs_pos (req_r_pow (req_minus one ds) n)
                         (mtd_rpow_pos n)))). }
  apply (req_trans (mtw_tv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))
                   (mult mtw_half
                         (plus (req_r_pow (req_minus one ds) n)
                               (req_r_pow (req_minus one ds) n)))
                   (mult (req_r_pow (req_minus one ds) n)
                         (mtw_tv mtw_mu0 mtw_nu0))).
  - exact (req_mult_compat mtw_half mtw_half
             (mtw_sumf (fun s : bool =>
                   abs (req_minus (mtd_titer n mtw_mu0 s)
                                  (mtd_titer n mtw_nu0 s))))
             (plus (req_r_pow (req_minus one ds) n)
                   (req_r_pow (req_minus one ds) n))
             (req_refl mtw_half)
             (req_plus_compat
                (abs (req_minus (mtd_titer n mtw_mu0 true)
                                (mtd_titer n mtw_nu0 true)))
                (req_r_pow (req_minus one ds) n)
                (abs (req_minus (mtd_titer n mtw_mu0 false)
                                (mtd_titer n mtw_nu0 false)))
                (req_r_pow (req_minus one ds) n) Ha1 Ha2)).
  - apply (req_trans
             (mult mtw_half
                   (plus (req_r_pow (req_minus one ds) n)
                         (req_r_pow (req_minus one ds) n)))
             (mult mtw_half
                   (mult (plus one one) (req_r_pow (req_minus one ds) n)))
             (mult (req_r_pow (req_minus one ds) n)
                   (mtw_tv mtw_mu0 mtw_nu0))).
    + exact (req_mult_compat mtw_half mtw_half
               (plus (req_r_pow (req_minus one ds) n)
                     (req_r_pow (req_minus one ds) n))
               (mult (plus one one) (req_r_pow (req_minus one ds) n))
               (req_refl mtw_half)
               (req_sym (mult (plus one one)
                              (req_r_pow (req_minus one ds) n))
                        (plus (req_r_pow (req_minus one ds) n)
                              (req_r_pow (req_minus one ds) n))
                        (req_two_mult (req_r_pow (req_minus one ds) n)))).
    + apply (req_trans
               (mult mtw_half
                     (mult (plus one one)
                           (req_r_pow (req_minus one ds) n)))
               (mult (mult mtw_half (plus one one))
                     (req_r_pow (req_minus one ds) n))
               (mult (req_r_pow (req_minus one ds) n)
                     (mtw_tv mtw_mu0 mtw_nu0))).
      * exact (mult_assoc mtw_half (plus one one)
                 (req_r_pow (req_minus one ds) n)).
      * apply (req_trans
                 (mult (mult mtw_half (plus one one))
                       (req_r_pow (req_minus one ds) n))
                 (mult one (req_r_pow (req_minus one ds) n))
                 (mult (req_r_pow (req_minus one ds) n)
                       (mtw_tv mtw_mu0 mtw_nu0))).
        -- exact (req_mult_compat (mult mtw_half (plus one one)) one
                     (req_r_pow (req_minus one ds) n)
                     (req_r_pow (req_minus one ds) n)
                     (req_trans (mult mtw_half (plus one one))
                                (mult (plus one one) mtw_half) one
                        (mult_comm mtw_half (plus one one))
                        (inv_pos_correct (plus one one) req_two_pos))
                     (req_refl (req_r_pow (req_minus one ds) n))).
        -- exact (req_trans (mult one (req_r_pow (req_minus one ds) n))
                            (req_r_pow (req_minus one ds) n)
                            (mult (req_r_pow (req_minus one ds) n)
                                  (mtw_tv mtw_mu0 mtw_nu0))
                     (req_mult_one_l (req_r_pow (req_minus one ds) n))
                     (req_sym (mult (req_r_pow (req_minus one ds) n)
                                    (mtw_tv mtw_mu0 mtw_nu0))
                              (req_r_pow (req_minus one ds) n)
                         (req_trans (mult (req_r_pow (req_minus one ds) n)
                                          (mtw_tv mtw_mu0 mtw_nu0))
                                    (mult (req_r_pow (req_minus one ds) n) one)
                                    (req_r_pow (req_minus one ds) n)
                              (req_mult_compat (req_r_pow (req_minus one ds) n)
                                               (req_r_pow (req_minus one ds) n)
                                               (mtw_tv mtw_mu0 mtw_nu0) one
                                               (req_refl (req_r_pow (req_minus one ds) n))
                                               mtw_tv0_one)
                              (mult_one (req_r_pow (req_minus one ds) n))))).
Defined.

(* budget lower bound (World3 mtw_no_mixing_below translation, shaped) *)
Theorem mtd_no_mixing_below : forall (n : nat) (B : Real),
  lt B (mult (req_r_pow (req_minus one ds) n) (mtw_tv mtw_mu0 mtw_nu0)) ->
  lt B (mtw_tv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0)).
Proof.
  intros n B H.
  exact (lt_id_r B (mult (req_r_pow (req_minus one ds) n)
                        (mtw_tv mtw_mu0 mtw_nu0))
                  (mtw_tv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))
          (req_sym (mtw_tv (mtd_titer n mtw_mu0) (mtd_titer n mtw_nu0))
                   (mult (req_r_pow (req_minus one ds) n)
                         (mtw_tv mtw_mu0 mtw_nu0))
                   (mtd_tv_exact_iter n)) H).
Defined.

End mtd_param.

(* Sec.4 main piece: mtd_unbounded (mixing time unbounded as lo -> 0, nat witness) *)

Theorem mtd_unbounded :
  forall (N : nat) (budget : Real),
    lt zero budget -> lt budget one ->
    sigT (fun lo : Real =>
      And (lt zero lo) (And (lt lo one)
        (lt budget (mtw_tv (mtd_titer lo N mtw_mu0)
                           (mtd_titer lo N mtw_nu0))))).
Proof.
  intros N budget H0 H1.
  assert (Hd0 : lt zero (req_minus one budget)) by exact (mtd_lt_one_minus budget H1).
  assert (Hd1 : lt (req_minus one budget) one) by exact (mtd_lt_minus_one budget H0).
  set (y := reqd_nat_to_R (Datatypes.S N)).
  assert (Hy : lt zero y) by exact (reqd_nat_to_R_pos N).
  assert (Hdlo : le zero (req_minus one budget))
    by exact (lt_le_iff zero (req_minus one budget) (inl Hd0)).
  set (lw := mult (req_minus one budget) (inv_pos y Hy)).
  assert (Hw0 : lt zero lw).
  { exact (mult_positive (req_minus one budget) (inv_pos y Hy)
             Hd0 (inv_pos_pos y Hy)). }
  assert (Hwy : req (mult lw y) (req_minus one budget)).
  { unfold lw. apply (req_trans (mult (mult (req_minus one budget) (inv_pos y Hy)) y)
                                (mult (req_minus one budget) (mult (inv_pos y Hy) y))
                                (req_minus one budget)).
    - exact (req_sym (mult (req_minus one budget) (mult (inv_pos y Hy) y))
                     (mult (mult (req_minus one budget) (inv_pos y Hy)) y)
                (mult_assoc (req_minus one budget) (inv_pos y Hy) y)).
    - apply (req_trans (mult (req_minus one budget) (mult (inv_pos y Hy) y))
                       (mult (req_minus one budget) one)
                       (req_minus one budget)).
      + exact (req_mult_compat (req_minus one budget) (req_minus one budget)
                  (mult (inv_pos y Hy) y) one
                  (req_refl (req_minus one budget))
                  (req_trans (mult (inv_pos y Hy) y)
                             (mult y (inv_pos y Hy)) one
                        (mult_comm (inv_pos y Hy) y)
                        (inv_pos_correct y Hy))).
      + exact (mult_one (req_minus one budget)). }
  assert (H1y : le one y).
  { apply (mte_le_congr_r one (plus one (reqd_nat_to_R N)) y).
    - apply (mte_le_congr_l one (plus one zero) (plus one (reqd_nat_to_R N))).
      + exact (req_sym (plus one zero) one (plus_zero one)).
      + exact (mte_le_plus_compat one one zero (reqd_nat_to_R N)
                   (real_le_refl one) (mtd_natR_nonneg N)).
    - exact (req_refl y). }
  assert (Hwle : le lw (req_minus one budget)).
  { apply (mte_le_congr_l lw (mult lw one) (req_minus one budget)
             (mtd_req_real_eq lw (mult lw one)
                (req_sym (mult lw one) lw (mult_one lw)))).
    exact (mte_le_congr_r (mult lw one) (mult lw y) (req_minus one budget)
             (req_le_mult_compat_r lw one y (lt_le_iff zero lw (inl Hw0)) H1y)
             Hwy). }
  assert (Hw1 : lt lw one).
  { exact (le_lt_trans lw (req_minus one budget) one Hwle Hd1). }
  assert (Hwwle : le (mult lw lw) lw).
  { exact (mte_le_congr_r (mult lw lw) (mult lw one) lw
             (req_le_mult_compat_r lw lw one
                (lt_le_iff zero lw (inl Hw0)) (lt_le_iff lw one (inl Hw1)))
             (mult_one lw)). }
  assert (Hds1 : lt (mult lw lw) one).
  { exact (le_lt_trans (mult lw lw) lw one Hwwle Hw1). }
  assert (HNlt : lt (mult (reqd_nat_to_R N) lw) (req_minus one budget)).
  { assert (HA : req (mult (reqd_nat_to_R N) lw)
                     (mult lw (reqd_nat_to_R N)))
      by exact (mult_comm (reqd_nat_to_R N) lw).
    assert (HB : lt (mult lw (reqd_nat_to_R N)) (mult lw y))
      by exact (real_mult_lt_compat_l (reqd_nat_to_R N) y lw
                  (mte_lt_plus_one (reqd_nat_to_R N))
                  Hw0).
    exact (lt_id_r (mult (reqd_nat_to_R N) lw) (mult lw y)
             (req_minus one budget) Hwy
      (lt_id_l (mult (reqd_nat_to_R N) lw)
               (mult lw (reqd_nat_to_R N)) (mult lw y) HA HB)). }
  assert (HNds_lt : lt (mult (reqd_nat_to_R N) (mult lw lw))
                       (req_minus one budget)).
  { exact (le_lt_trans (mult (reqd_nat_to_R N) (mult lw lw))
             (mult (reqd_nat_to_R N) lw) (req_minus one budget)
             (req_le_mult_compat_r (reqd_nat_to_R N) (mult lw lw) lw
                (mtd_natR_nonneg N) Hwwle)
             HNlt). }
  assert (Hbern : le (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))
                     (req_r_pow (req_minus one (mult lw lw)) N)).
  { exact (mtd_rbern N (mult lw lw)
             (lt_le_iff zero (mult lw lw) (inl (mult_positive lw lw Hw0 Hw0)))
             (lt_le_iff (mult lw lw) one (inl Hds1))). }
  assert (Hlt1 : lt (plus (mult (reqd_nat_to_R N) (mult lw lw)) budget) one).
  { assert (HC : lt (plus (mult (reqd_nat_to_R N) (mult lw lw)) budget)
                    (plus (req_minus one budget) budget))
      by exact (mte_lt_plus_r (mult (reqd_nat_to_R N) (mult lw lw))
                              (req_minus one budget) budget HNds_lt).
    assert (HD : req (plus (req_minus one budget) budget) one)
      by exact (mtw_minus_plus_r one budget).
    exact (lt_id_r (plus (mult (reqd_nat_to_R N) (mult lw lw)) budget)
             (plus (req_minus one budget) budget) one HD HC). }
  assert (Hlt2 : lt (plus budget (mult (reqd_nat_to_R N) (mult lw lw)))
                    (plus (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))
                          (mult (reqd_nat_to_R N) (mult lw lw)))).
  { assert (HE : req (plus budget (mult (reqd_nat_to_R N) (mult lw lw)))
                     (plus (mult (reqd_nat_to_R N) (mult lw lw)) budget))
      by exact (plus_comm budget (mult (reqd_nat_to_R N) (mult lw lw))).
    assert (HG : req one (plus (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))
                           (mult (reqd_nat_to_R N) (mult lw lw))))
      by exact (req_sym (plus (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))
                           (mult (reqd_nat_to_R N) (mult lw lw)))
                  one
                  (mtw_minus_plus_r one (mult (reqd_nat_to_R N) (mult lw lw)))).
    assert (HH : lt (plus (mult (reqd_nat_to_R N) (mult lw lw)) budget) one)
      by exact Hlt1.
    assert (HI : lt (plus (mult (reqd_nat_to_R N) (mult lw lw)) budget)
                    (plus (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))
                          (mult (reqd_nat_to_R N) (mult lw lw))))
      by exact (lt_id_r (plus (mult (reqd_nat_to_R N) (mult lw lw)) budget) one
                  (plus (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))
                        (mult (reqd_nat_to_R N) (mult lw lw))) HG HH).
    exact (lt_id_l (plus budget (mult (reqd_nat_to_R N) (mult lw lw)))
             (plus (mult (reqd_nat_to_R N) (mult lw lw)) budget)
             (plus (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))
                   (mult (reqd_nat_to_R N) (mult lw lw))) HE HI). }
  assert (Hbud : lt budget
                   (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))).
  { exact (mtd_rlt_cancel_r budget
             (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))
             (mult (reqd_nat_to_R N) (mult lw lw)) Hlt2). }
  assert (Hbelow : lt budget
                    (mult (req_r_pow (req_minus one (mult lw lw)) N)
                          (mtw_tv mtw_mu0 mtw_nu0))).
  { apply (lt_id_r budget (req_r_pow (req_minus one (mult lw lw)) N)
             (mult (req_r_pow (req_minus one (mult lw lw)) N)
                   (mtw_tv mtw_mu0 mtw_nu0))).
    - assert (HI1 : req (mult (req_r_pow (req_minus one (mult lw lw)) N)
                                 (mtw_tv mtw_mu0 mtw_nu0))
                           (mult (req_r_pow (req_minus one (mult lw lw)) N)
                                 one))
        by exact (req_mult_compat (req_r_pow (req_minus one (mult lw lw)) N)
                    (req_r_pow (req_minus one (mult lw lw)) N)
                    (mtw_tv mtw_mu0 mtw_nu0) one
                    (req_refl (req_r_pow (req_minus one (mult lw lw)) N))
                    mtw_tv0_one).
      assert (HI2 : req (mult (req_r_pow (req_minus one (mult lw lw)) N) one)
                          (req_r_pow (req_minus one (mult lw lw)) N))
        by exact (mult_one (req_r_pow (req_minus one (mult lw lw)) N)).
      exact (req_sym
               (mult (req_r_pow (req_minus one (mult lw lw)) N)
                     (mtw_tv mtw_mu0 mtw_nu0))
               (req_r_pow (req_minus one (mult lw lw)) N)
          (req_trans (mult (req_r_pow (req_minus one (mult lw lw)) N)
                           (mtw_tv mtw_mu0 mtw_nu0))
                     (mult (req_r_pow (req_minus one (mult lw lw)) N) one)
                     (req_r_pow (req_minus one (mult lw lw)) N) HI1 HI2)).
    - exact (mte_lt_le_trans budget
               (req_minus one (mult (reqd_nat_to_R N) (mult lw lw)))
               (req_r_pow (req_minus one (mult lw lw)) N)
               Hbud Hbern). }
  exists lw. split.
  - exact Hw0.
  - split.
    + exact Hw1.
    + exact (mtd_no_mixing_below lw Hw0 Hw1 N budget Hbelow).
Defined.

(* Sec.5 G4: conjunction close (B-side lower bound x C-side inflation, shared lo) *)

(* lpc self-proved in-file (via mte_lt_plus_r; zero interface argument slot) *)
Definition mtd_lpc : forall a b c d : Real,
  lt a b -> le c d -> lt (plus a c) (plus b d).
Proof.
  intros a b c d Hlt Hle. destruct Hle as [Hlt2 | Heq].
  - exact (real_lt_plus_compat a b c d Hlt Hlt2).
  - exact (lt_id_r (plus a c) (plus b c) (plus b d)
             (req_plus_compat b b c d (req_refl b) Heq)
             (mte_lt_plus_r a b c Hlt)).
Defined.

Definition mtd_inv2 : Real := inv_pos (plus one one) req_two_pos.
Definition mtd_four : Real := plus (plus one one) (plus one one).
Definition mtd_loh (l : Real) : Real := mult l mtd_inv2.

(*   (the bridge lemma mtdc_lo_inflation lives in the ConjBridge section) on *)
(*   the shared witness lo: 3 families, 6 carrier renames                    *)
(*   (ums_scale to cmk_scale x2, r_pow to cmk_r_pow x2, minus to req_minus x2) *)
(*   minimal statement-face renaming, zero semantic deformation; the two     *)
(*   main pieces mtd_unbounded / mtd_q_doeblin_unbounded statement faces    *)
(*   untouched.                                                             *)
Theorem mtd_unbounded_conj :
  forall (N : nat) (TV0 : Real) (Htv0 : le zero TV0)
         (budget : Real) (Hbudget : lt zero budget) (Hb1 : lt budget one)
         (Harch : forall x : Real, le zero x ->
                    sigT (fun M : nat => lt x (cmk_scale (Datatypes.S M) one))),
  sigT (fun lo : Real =>
    And (lt zero lo) (And (lt lo one)
      (And (lt budget (mtw_tv (mtd_titer lo N mtw_mu0)
                              (mtd_titer lo N mtw_nu0)))
        (forall (Hlo0 : lt zero lo) (Hds1 : lt (mult lo lo) one),
          sigT (fun k1 : nat => sigT (fun k2 : nat =>
            And (lt (mult (cmk_r_pow (req_minus one (mult lo lo)) k1) TV0) budget)
              (And (lt (mult (cmk_r_pow (req_minus one
                              (mult (mtd_loh lo) (mtd_loh lo))) k2) TV0)
                      budget)
                   (lt (mult mtd_four
                          (mult TV0
                             (inv_pos
                                (mult (mult (mtd_loh lo) (mtd_loh lo)) budget)
                                (mult_positive
                                   (mult (mtd_loh lo) (mtd_loh lo)) budget
                                   (mult_positive (mtd_loh lo) (mtd_loh lo)
                                      (mult_positive lo mtd_inv2 Hlo0
                                         (inv_pos_pos (plus one one)
                                            req_two_pos))
                                      (mult_positive lo mtd_inv2 Hlo0
                                         (inv_pos_pos (plus one one)
                                            req_two_pos)))
                                   Hbudget))))
                       (cmk_scale k2 one))))))))).
Proof.
  intros N TV0 Htv0 budget Hbudget Hb1 Harch.
  destruct (mtd_unbounded N budget Hbudget Hb1) as [lw [Hw0 [Hw1 HtvN]]].
  exists lw. split.
  - exact Hw0.
  - split.
    + exact Hw1.
    + split.
      * exact HtvN.
      * intros Hlo0 Hds1.
        exact (mtdc_lo_inflation TV0 Htv0 budget Hbudget
                  lw Hlo0 Hds1 Harch).
Defined.

(* axiom-face self-check: main piece Closed (zero new assumptions) audit face *)

Print Assumptions mtd_qbernoulli.
Print Assumptions mtd_q_doeblin_unbounded.
Print Assumptions mtd_rbern.
Print Assumptions mtd_tv_exact_iter.
Print Assumptions mtd_no_mixing_below.
Print Assumptions mtd_unbounded.
Print Assumptions mtd_lpc.
Print Assumptions mtd_unbounded_conj.
