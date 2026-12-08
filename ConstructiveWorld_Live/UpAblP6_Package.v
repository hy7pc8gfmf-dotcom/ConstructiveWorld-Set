(* ========================================================================= *)
(* Module   : UpAblP6_Package                                               *)
(* Mission. Assembly totals for the paper-six ablation family: (a) the      *)
(*          temperature-parameterized full supply theorem over the          *)
(*          temperature nodes and the two Gibbs temperature instances;      *)
(*          (b) the entropy-split coverage totals (eleven clauses, ten      *)
(*          one-line corollaries plus a completeness pack); (c) the         *)
(*          dependency module family totals (abstract interface face and   *)
(*          concrete instance face); (d) campaign supply closure, five      *)
(*          supports in v1 and nine supports in the v2 section.             *)
(* Dependencies. The S01-S15 line modules and the UpReq/UpReal supply       *)
(*          modules; the fa56 carrier pair, the gradient sign Q decider,    *)
(*          the identification class pair and the eight ablation pieces;    *)
(*          the toy reference, attention cap, quantified second law and     *)
(*          weak triangle pieces; Stdlib QArith_base/Qring/Qabs/List.       *)
(* References. The Main-line assembly source of the same stem; statement    *)
(*          faces conserved byte-for-byte except the carrier re-points      *)
(*          listed under Constructivity.                                    *)
(* Constructivity. Every conclusion face is Set-carried: conjunctions by    *)
(*          sigT; the rational decay pin on the decidable QleT' face        *)
(*          (stdlib Qle is Prop); concrete order pins on real_lt/real_le;   *)
(*          And/Not on the Set-sorted aliases; identification components    *)
(*          with explicit req/lt arguments; w_T named through its owning    *)
(*          module. Zero axioms, zero admits, zero classical imports;       *)
(*          every proof closes Defined (Set-valued faces, no Qed).          *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                   *)
(*          UpAblP6_Package.v; tail audit prints one assumption check per   *)
(*          face for all twenty (expected closed under the global context). *)
(* ========================================================================= *)

From Stdlib Require Import QArith_base Qring Qabs List.
Import ListNotations.

(* ---------- dependency face (explicit; imports are not re-exported) ----- *)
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

(* ---------- the seven ablation pieces plus the paper-six source module --- *)
Require Import UpAblP6_GibbsFamilyExt.
Require Import UpAblP6_TempDefs.
Require Import UpAblP6_EntropyMonoSplit_B.
Require Import UpAblP6_S5SlotWire.
Require Import UpAblP6_ZPosLowRef.
Require Import UpAblP6_ConcMixSelFeed.
Require Import FepIdConsume.

(* ---------- v2 dependency additions (explicit; carrier faces) ------------ *)
Require Import UpAblP6_EntropyMonoSplit_C.
Require Import Arch_ToyR_02.
Require Import UpAblP6_SecondLaw_two_state.
Require Import fka_weak_triangle_ref.
Require Import AttnHardLimit218.
Require Import UpReqAttnUniformLimit.
Require Import SecondLawQuantified.

(* ===================================================================== *)
(* Face (a): the temperature-parameterized full supply theorem. The      *)
(*   temperature nodes uap6t_* supply every field at any positive        *)
(*   temperature and any energy; the two Gibbs family temperature        *)
(*   instances (beta=1 in the Le-boolean form, beta=2 in the eps form)   *)
(*   sit on the same axis; seven components packed by sigT, each one     *)
(*   pointing at the genuine upstream discharge.                         *)
(* ===================================================================== *)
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
Defined.

(* ===================================================================== *)
(* Face (b): the EntropyMonoSplit coverage totals. The three shorthand   *)
(*   clauses are covered by the rebuilt positivity witness; the eight    *)
(*   theorem clauses are covered one-for-one; a completeness pack        *)
(*   closes the face.                                                    *)
(* ===================================================================== *)

(* Cover of clause 1/2 (shorthand slots): pointwise positivity of the    *)
(*   rebuilt Boltzmann distance slot, given by the upstream lemma.       *)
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
Defined.

(* Cover of clause 4: the A-piece upstream direct restatement. *)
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
Defined.

(* Cover of clause 5: the independent equality-to-order chain. *)
Corollary uapkg6_ems_cov_diff_ge_zero :
  forall a b : Real,
    real_le a b -> real_le real_zero (real_plus b (real_opp a)).
Proof.
  exact uap63_diff_ge_zero_indep.
Defined.

(* Cover of clause 6: the generic plus-eps form. *)
Corollary uapkg6_ems_cov_plus_eps :
  forall X eps : Real,
    real_le real_zero X -> real_lt real_zero eps ->
    real_le real_zero (real_plus X eps).
Proof.
  exact uap63_plus_eps_updirect.
Defined.

(* Cover of clause 7: the B-piece mirror substitution, all sixteen       *)
(*   arguments explicit at the star temperature.                         *)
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
Defined.

(* Cover of clause 9: the zero-premise peak-temperature closure. *)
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
Defined.

(* Cover of clause 8: certificate slot one loaded explicitly. *)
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
Defined.

(* Cover of clause 10: certificate slot two loaded, KL-v first, order    *)
(*   kept as upstream.                                                   *)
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
Defined.

(* Cover of clause 11: certificate slot three loaded, KL-u first dual. *)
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
Defined.

(* Face (b) closure: the completeness pack (five sigT layers); the two   *)
(*   independent chains and the B-piece rebuilt chain stand side by      *)
(*   side, plus the composed clause 5 after clause 6 lemma.              *)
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
Defined.

(* ===================================================================== *)
(* Face (c): the dependency module family totals. The abstract interface *)
(*   face works over any enhanced real carrier with a decidable order;   *)
(*   the concrete instance face gathers the rational decay pin, the      *)
(*   concrete order pin, the boolean fold evaluation and the Gibbs       *)
(*   thermo sum positivity at the concrete Cauchy-real instance.         *)
(* ===================================================================== *)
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
  exact (existT _
           uassw_covariance_unit_pos
           (existT _
              uassw_entropy_production_unit
              (fun (a b c d : R) (Ha : lt zero a) (Hb : lt zero b)
                     (Hab : lt a b) (Hcd : le c d) =>
                 uazlr_lf4_plus_inv_chain a b c d Ha Hb Hab Hcd))).
Defined.

End Uapkg6FeedRI.

(* The concrete instance face: statement carriers written on the global  *)
(*   Set-sorted order faces; the rational pin carries QleT'.             *)
Open Scope Q_scope.
Theorem uapkg6_feeder_concrete_faces :
  {_ : QleT' (Qabs (gsq_grad (1#2)
                   (gsq_iter (1#2) (1#2) (O + Datatypes.S O) (1#2))))
           (gsq_pow (gsq_kappa (1#2) (1#2)) (Datatypes.S O)
              * Qabs (gsq_grad (1#2)
                        (gsq_iter (1#2) (1#2) O (1#2)))) &
   {_ : real_le real_zero real_one &
   {_ : Id (csm_sumf bool uacms_en_bool (fun _ : bool => real_one))
           (real_plus real_one (real_plus real_one real_zero)) &
        real_lt real_zero (@UpReqAttnGibbs.Z_thermo_r unit
                   (@sumd_sumf unit (tt :: Datatypes.nil)%list)
                   real_one real_lt_zero_one
                   (fun _ : unit => real_one))}}}.
Proof.
  exact (existT _
           uassw_full_sign_decay_half
           (existT _
              uacms_zero_le_one
              (existT _ uacms_sumf_bool_eval uazlr_zsf_gibbs_thermo_r_unit))).
Defined.
Close Scope Q_scope.

(* ===================================================================== *)
(* Face (d): the campaign supply closure corollary, five supports: the   *)
(*   symmetric Jeffreys temperature face, the two temperature node       *)
(*   supplies, the concrete identification consumption face, the         *)
(*   composed clause 5 after clause 6 chain, and the concrete order      *)
(*   pin.                                                                *)
(* ===================================================================== *)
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
                          uacms_zero_le_one)))).
Defined.

(* ===================================================================== *)
(* v2 assembly section (pure addition; the v1 faces above are untouched). *)
(*   It completes the assembly with four more pieces: the entropy split  *)
(*   C completeness muster, the strict-tier uniform limit supplies, the  *)
(*   two-state second law face with its closed anchors, and the weak     *)
(*   triangle loading plus the nine-support campaign upgrade.            *)
(* ===================================================================== *)

(* The entropy split C muster: the five-component completeness citation. *)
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
Defined.

(* The strict-tier uniform limit supply pack: gamma positivity, the gap  *)
(*   order face, and the strict first cut on the true point x=false.     *)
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
                             (S13_NLiveAudit.w_T bool pa6ul_vocab
                                pa6ul_vocab_ne pa6ul_z T Ht x)))
                      pa6ul_vocab)
                   eps)))}}.
Proof.
  exact (existT _
           pa6ul_gamma_pos_supply
           (existT _ pa6ul_gap_le_supply pa6ul_strict_first_cut)).
Defined.

(* The two-state second law face: full-argument citation of the eps      *)
(*   form over the two-state sum.                                        *)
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
Defined.

(* The closed anchor form: zero-premise instance at the unit temperature *)
(*   with the Boltzmann distribution itself, packing both directions.    *)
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
Defined.

(* ===================================================================== *)
(* The weak triangle loading and the campaign upgrade: this section      *)
(*   follows the landed section pattern with the carrier context and     *)
(*   the bare-name local bindings.                                       *)
(* ===================================================================== *)
Section Uapkg6V2Fka.

Context {RI : RealInterfaceEnhanced}.
Context {DO : DecidableOrder RI}.
Local Existing Instance RI_base.

Let R := @S01_BaseRing.R RI.
Let le := @S01_BaseRing.le RI.
Let mult := @S01_BaseRing.mult RI.
Let plus := @S01_BaseRing.plus RI.

(* The binary Gram kernel loading face, clean form, full arguments. *)
Corollary uapkg6v2_fka_gram_face :
  forall a b c d : R,
    le (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))
       (mult (plus (mult a a) (mult b b)) (plus (mult c c) (mult d d))).
Proof.
  intros a b c d.
  exact (@fka_weak_triangle_ref RI DO a b c d).
Defined.

(* The nine-support campaign upgrade: each support points at the         *)
(*   genuine upstream discharge, so a misplaced component face fails    *)
(*   type checking.                                                      *)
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
                 (existT _ uacms_zero_le_one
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
Defined.

End Uapkg6V2Fka.

(* ===================================================================== *)
(* Assumption audit: one line per face of this piece.                    *)
(* ===================================================================== *)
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
Print Assumptions uapkg6v2_emsc_muster_total.
Print Assumptions uapkg6v2_unilim_strict_supply.
Print Assumptions uapkg6v2_ts_second_law_face.
Print Assumptions uapkg6v2_ts_anchor_two_side.
Print Assumptions uapkg6v2_fka_gram_face.
Print Assumptions uapkg6v2_campaign_supply_closed_v2.
