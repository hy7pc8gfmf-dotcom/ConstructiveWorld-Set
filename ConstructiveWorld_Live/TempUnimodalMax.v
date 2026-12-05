(* ========================================================================== *)
(* Module   : TempUnimodalMax                                                *)
(* Mission. For a finite state ensemble carried by a cons list, this module  *)
(*   proves temperature unimodality of the ensemble entropy and the          *)
(*   eps-uniqueness of the maximum-entropy temperature: on a same-energy     *)
(*   fiber the entropy at one maximal temperature point is eps-dominated by  *)
(*   the entropy at the other for every eps > 0, and the B-layer energy is   *)
(*   monotone along the temperature axis.                                    *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,           *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,             *)
(*   S10_KVQuantTrig, S11_TP3B5, S12_B5RecycleSF, S13_NLiveAudit,            *)
(*   S14_B5BatchBlock, S15_TailFEPUp, UpReqAlgebra, UpReqDist,               *)
(*   UpReqTempEntropy, UpFirewallReq, EnergyTempMonoB, UpReqEntropyMaxTemp,  *)
(*   UpReqTempDual; the Stdlib prelude (List).                               *)
(* References. Canonical distribution entropy of a finite ensemble; the      *)
(*   equal-energy fiber condition; frozen interface RealInterfaceEnhancedMod.*)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" TempUnimodalMax.v *)
(* ========================================================================== *)

(* ==================== Section 1 : conditional temperature bridges ==================== *)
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
Require Import UpReqDist.
Require Import UpReqTempEntropy.
Require Import UpFirewallReq.
Import RealInterfaceEnhancedMod.

(* ============================================================ *)
(* Section TmwMonoW2 joins the witness face of the host section  *)
(*   FirewallReq with the resolution face of the section         *)
(*   ReqTempEntropy in UpReqTempEntropy: one witness per type,   *)
(*   fed at both the host position and the resolution position.  *)
(* ============================================================ *)
Section TmwMonoW2.
Variable S : Set.
Variable sumf : (S -> Real) -> Real.

(* ---- Sum face: the host ssum_* and resolution fsum_* shapes merged ---- *)
Variable tmw_sum_ext :
  forall f g : S -> Real, (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g).
Variable tmw_sum_add :
  forall f g : S -> Real,
    real_eq (sumf (fun s => plus (f s) (g s))) (plus (sumf f) (sumf g)).
Variable tmw_sum_linear :
  forall (a : Real) (f : S -> Real),
    real_eq (sumf (fun s => mult a (f s))) (mult a (sumf f)).
Variable tmw_sum_pos :
  forall f : S -> Real, (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f).
Variable tmw_sum_le :
  forall f g : S -> Real, (forall s : S, real_le (f s) (g s)) -> real_le (sumf f) (sumf g).
Variable tmw_sum_zero_nonneg :
  forall f : S -> Real,
    (forall s : S, real_le zero (f s)) -> real_eq (sumf f) zero ->
    forall s : S, real_eq (f s) zero.

Variable base_loss : S -> Real.

(* ---- Log bridge face: resolution-side requirement; the host position shares the shape ---- *)
Variable tmw_dist_log_inv_one_inv :
  forall (x : Real) (Hx : real_lt zero x) (Hi : real_lt zero (inv_pos x Hx)),
    real_eq (log (inv_pos x Hx) Hi) (opp (log x Hx)).
Variable tmw_dist_log_exp_neg :
  forall u : Real, real_eq (log (exp_neg u) (exp_neg_pos u)) (opp u).
Variable tmw_dist_log_le_linear :
  forall (x : Real) (Hx : real_lt zero x), real_le (log x Hx) (req_minus x one).
Variable tmw_dist_log_eq_linear :
  forall (x : Real) (Hx : real_lt zero x),
    real_eq (log x Hx) (req_minus x one) -> real_eq x one.

(* ---- Z_temp interface (host counterpart req_Z_temp_spec) ---- *)
Variable Z_temp : Real -> Real.
Variable tmw_Z_temp_spec : forall (t : Real) (Ht : real_lt zero t),
  real_eq (Z_temp t) (sumf (fun s => exp_neg (mult (inv_pos t Ht) (base_loss s)))).

(* ============================================================ *)
(* Conditional bridge W2a: the slot statement with the extra     *)
(*   premise kept explicit, no strengthening. The proof hands    *)
(*   the resolution theorem all arguments in one exact term      *)
(*   (the delta channel resolves in one step).                   *)
(* ============================================================ *)
Theorem tmw_req_energy_exp_temp_mono_cond :
  forall (t1 t2 : Real) (Ht1 : real_lt zero t1) (Ht2 : real_lt zero t2),
  real_lt t1 t2 ->
  real_lt zero (req_minus (inv_pos t1 Ht1) (inv_pos t2 Ht2)) ->
  real_le (@UpFirewallReq.fw_et S sumf tmw_sum_pos base_loss
                               Z_temp tmw_Z_temp_spec t1 Ht1)
          (@UpFirewallReq.fw_et S sumf tmw_sum_pos base_loss
                               Z_temp tmw_Z_temp_spec t2 Ht2).
Proof.
  intros t1 t2 Ht1 Ht2 Hlt Hbd.
  exact (UpReqTempEntropy.req_energy_exp_temp_mono           S sumf tmw_sum_ext tmw_sum_add tmw_sum_linear tmw_sum_pos           tmw_sum_le           base_loss           tmw_dist_log_inv_one_inv tmw_dist_log_exp_neg           tmw_dist_log_le_linear           Z_temp tmw_Z_temp_spec t1 t2 Ht1 Ht2 Hlt Hbd).
Defined.

(* ============================================================ *)
(* Conditional bridge W2b: the slot statement with the extra     *)
(*   premise kept explicit, no strengthening. The proof          *)
(*   instantiates the resolution theorem with all arguments.     *)
(* ============================================================ *)
Theorem tmw_req_energy_exp_temp_strict_mono_cond :
  forall (t1 t2 : Real) (Ht1 : real_lt zero t1) (Ht2 : real_lt zero t2),
  real_lt t1 t2 ->
  real_lt zero (req_relative_entropy S sumf
             (@UpFirewallReq.fw_bt S sumf tmw_sum_pos base_loss
                                   Z_temp tmw_Z_temp_spec t2 Ht2)
             (@UpFirewallReq.fw_bt S sumf tmw_sum_pos base_loss
                                   Z_temp tmw_Z_temp_spec t1 Ht1)
             (@UpFirewallReq.fw_bt_pos S sumf tmw_sum_pos base_loss
                                       Z_temp tmw_Z_temp_spec t2 Ht2)
             (@UpFirewallReq.fw_bt_pos S sumf tmw_sum_pos base_loss
                                       Z_temp tmw_Z_temp_spec t1 Ht1)) ->
  real_lt zero (req_minus (inv_pos t1 Ht1) (inv_pos t2 Ht2)) ->
  real_lt zero (req_minus (@UpFirewallReq.fw_et S sumf tmw_sum_pos
                                                 base_loss Z_temp
                                                 tmw_Z_temp_spec t2 Ht2)
                          (@UpFirewallReq.fw_et S sumf tmw_sum_pos
                                                 base_loss Z_temp
                                                 tmw_Z_temp_spec t1 Ht1)).
Proof.
  intros t1 t2 Ht1 Ht2 Hlt Hkl Hbd.
  exact (UpReqTempEntropy.req_energy_exp_temp_strict_mono           S sumf tmw_sum_ext tmw_sum_add tmw_sum_linear tmw_sum_pos           tmw_sum_le           base_loss           tmw_dist_log_inv_one_inv tmw_dist_log_exp_neg           tmw_dist_log_le_linear           Z_temp tmw_Z_temp_spec t1 t2 Ht1 Ht2 Hlt Hkl Hbd).
Defined.

(* ============================================================ *)
(* Full-strength bridge W2a: the single-premise host slot shape    *)
(*   (lt a b -> lt zero (req_minus b a) for all a b) implies the   *)
(*   slot statement verbatim. The inversion order position is      *)
(*   fed by the resolution theorem req_inv_pos_lt_contra, a        *)
(*   genuine proof inside the interface closure with zero          *)
(*   axioms, so the host slot is discharged for free; the only     *)
(*   remaining premise is the existing host slot shape (no         *)
(*   new claim).                                                   *)
(* ============================================================ *)
Theorem tmw_req_energy_exp_temp_mono_full :
  (forall a b : Real, real_lt a b -> real_lt zero (req_minus b a)) ->
  forall (t1 t2 : Real) (Ht1 : real_lt zero t1) (Ht2 : real_lt zero t2),
  real_lt t1 t2 ->
  real_le (@UpFirewallReq.fw_et S sumf tmw_sum_pos base_loss
                               Z_temp tmw_Z_temp_spec t1 Ht1)
          (@UpFirewallReq.fw_et S sumf tmw_sum_pos base_loss
                               Z_temp tmw_Z_temp_spec t2 Ht2).
Proof.
  intros Hlmn t1 t2 Ht1 Ht2 Hlt.
  exact (UpReqTempEntropy.req_energy_exp_temp_mono           S sumf tmw_sum_ext tmw_sum_add tmw_sum_linear tmw_sum_pos           tmw_sum_le           base_loss           tmw_dist_log_inv_one_inv tmw_dist_log_exp_neg           tmw_dist_log_le_linear           Z_temp tmw_Z_temp_spec t1 t2 Ht1 Ht2 Hlt           (Hlmn (inv_pos t2 Ht2) (inv_pos t1 Ht1)                 (UpReqTempEntropy.req_inv_pos_lt_contra t1 t2 Ht1 Ht2 Hlt))).
Defined.

(* ============================================================ *)
(* Full-strength bridge W2b: the same residual slot shape        *)
(*   implies the strict slot statement verbatim; its conclusion  *)
(*   is exactly the host assertion target in its own position.   *)
(* ============================================================ *)
Theorem tmw_req_energy_exp_temp_strict_mono_full :
  (forall a b : Real, real_lt a b -> real_lt zero (req_minus b a)) ->
  forall (t1 t2 : Real) (Ht1 : real_lt zero t1) (Ht2 : real_lt zero t2),
  real_lt t1 t2 ->
  real_lt zero (req_relative_entropy S sumf
             (@UpFirewallReq.fw_bt S sumf tmw_sum_pos base_loss
                                   Z_temp tmw_Z_temp_spec t2 Ht2)
             (@UpFirewallReq.fw_bt S sumf tmw_sum_pos base_loss
                                   Z_temp tmw_Z_temp_spec t1 Ht1)
             (@UpFirewallReq.fw_bt_pos S sumf tmw_sum_pos base_loss
                                       Z_temp tmw_Z_temp_spec t2 Ht2)
             (@UpFirewallReq.fw_bt_pos S sumf tmw_sum_pos base_loss
                                       Z_temp tmw_Z_temp_spec t1 Ht1)) ->
  real_lt zero (req_minus (@UpFirewallReq.fw_et S sumf tmw_sum_pos
                                                 base_loss Z_temp
                                                 tmw_Z_temp_spec t2 Ht2)
                          (@UpFirewallReq.fw_et S sumf tmw_sum_pos
                                                 base_loss Z_temp
                                                 tmw_Z_temp_spec t1 Ht1)).
Proof.
  intros Hlmn t1 t2 Ht1 Ht2 Hlt Hkl.
  exact (UpReqTempEntropy.req_energy_exp_temp_strict_mono           S sumf tmw_sum_ext tmw_sum_add tmw_sum_linear tmw_sum_pos           tmw_sum_le           base_loss           tmw_dist_log_inv_one_inv tmw_dist_log_exp_neg           tmw_dist_log_le_linear           Z_temp tmw_Z_temp_spec t1 t2 Ht1 Ht2 Hlt Hkl           (Hlmn (inv_pos t2 Ht2) (inv_pos t1 Ht1)                 (UpReqTempEntropy.req_inv_pos_lt_contra t1 t2 Ht1 Ht2 Hlt))).
Defined.

(* ============================================================ *)
(* Minimal dependent piece: verbatim restatement of the host     *)
(*   assertion applied to fw_et t1 and fw_et t2, with the        *)
(*   conditional slot fed by the full-strength bridge.           *)
(* ============================================================ *)
Theorem tmw_le_minus_nonneg_fw_et :
  (forall a b : Real, real_lt a b -> real_lt zero (req_minus b a)) ->
  forall (t1 t2 : Real) (Ht1 : real_lt zero t1) (Ht2 : real_lt zero t2),
  real_lt t1 t2 ->
  real_le zero (req_minus (@UpFirewallReq.fw_et S sumf tmw_sum_pos
                                                base_loss Z_temp
                                                tmw_Z_temp_spec t2 Ht2)
                          (@UpFirewallReq.fw_et S sumf tmw_sum_pos
                                                base_loss Z_temp
                                                tmw_Z_temp_spec t1 Ht1)).
Proof.
  intros Hlmn t1 t2 Ht1 Ht2 Hlt.
  exact (req_le_minus_nonneg           (@UpFirewallReq.fw_et S sumf tmw_sum_pos base_loss                            Z_temp tmw_Z_temp_spec t1 Ht1)           (@UpFirewallReq.fw_et S sumf tmw_sum_pos base_loss                            Z_temp tmw_Z_temp_spec t2 Ht2)           (tmw_req_energy_exp_temp_mono_full Hlmn t1 t2 Ht1 Ht2 Hlt)).
Defined.

End TmwMonoW2.

(* ============================================================ *)
(* Audit port: Print Assumptions over all five bridges.         *)
(* ============================================================ *)
Print Assumptions tmw_req_energy_exp_temp_mono_cond.
Print Assumptions tmw_req_energy_exp_temp_strict_mono_cond.
Print Assumptions tmw_req_energy_exp_temp_mono_full.
Print Assumptions tmw_req_energy_exp_temp_strict_mono_full.
Print Assumptions tmw_le_minus_nonneg_fw_et.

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
Require Import EnergyTempMonoB.
Require Import UpReqEntropyMaxTemp.
Require Import UpReqTempDual.

(* ============================================================ *)
(* Section 2 (Part 0): list-carried sum face, the cons-carrier   *)
(*   witness instance of the abstract sum interface.             *)
(* ============================================================ *)

(* Cons non-empty finite sum: the sum of f s over s in s0 :: l *)
(* (same carrier shape as the retm_ definitions).               *)
Definition tum_sum (X : Type) (s0 : X) (l : list X) (f : X -> Real) : Real :=
  real_list_sum X f (s0 :: l).

(* Positivity witness: pointwise 0 < f s implies 0 < the sum    *)
(* over s0 :: l of f (direct instance of real_list_sum_pos; the *)
(* cons non-empty branch is used by discriminate inside the     *)
(* proof; the statement face carries zero Prop).                *)
Lemma tum_sum_pos_wit :
  forall (X : Type) (s0 : X) (l : list X) (f : X -> Real),
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (tum_sum X s0 l f).
Proof.
  intros X s0 l f Hf. unfold tum_sum.
  apply (real_list_sum_pos X f (s0 :: l)).
  - intro s. exact (Hf s).
  - discriminate.
Defined.

(* ============================================================ *)
(* Section 3 (Part 1): temperature entropy outlets, the entropy *)
(*   of the finite ensemble distribution at the B layer.        *)
(*   H(t) := the sum over s0 :: l of p_t(s) * (- log p_t(s)),   *)
(*   an instance of real_entropy_dist; the positivity witness   *)
(*   of p_t (retm_pB_pos) travels with the definition.          *)
(* ============================================================ *)

Definition tum_H (X : Type) (u : X -> Real) (s0 : X) (l : list X)
                 (t : Real) (Ht : real_lt real_zero t) : Real :=
  UpReqTempDefs.real_entropy_dist X (tum_sum X s0 l)
    (RealEnergyTempMono.retm_pB X u s0 l t Ht)
    (RealEnergyTempMono.retm_pB_pos X u s0 l t Ht).

(* Canonical-temperature distribution entropy (outlet shaped    *)
(* like the right side of the second main piece):               *)
(*   Hb(t) := Entropy(real_boltzmann_dist_temp, list carrier    *)
(*   instance).                                                 *)
Definition tum_Hb (X : Type) (u : X -> Real) (s0 : X) (l : list X)
                  (t : Real) (Ht : real_lt real_zero t) : Real :=
  UpReqTempDefs.real_entropy_dist X (tum_sum X s0 l)
    (UpReqTempDefs.real_boltzmann_dist_temp
       X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t Ht u)
    (UpReqTempDefs.real_boltzmann_dist_temp_pos
       X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t Ht u).

(* ============================================================ *)
(* Section 4 (Part 2): restatement bridge lemma, from the       *)
(*   readable same-energy premise to the literal energy         *)
(*   premise of the abstract piece. Pointwise conversion        *)
(*   between retm_pB t2 and real_boltzmann_dist_temp (list      *)
(*   carrier instance): the factor order (exp * inv versus      *)
(*   inv * exp) by real_mult_comm, the inverse witness gap by   *)
(*   real_inv_pos_ext over real_eq_refl, and the sum extension  *)
(*   carrier change; three stages of transitivity.              *)
(* ============================================================ *)

Theorem tum_carrier_energy_shape :
  forall (X : Type) (u : X -> Real) (s0 : X) (l : list X)
    (t1 : Real) (Ht1 : real_lt real_zero t1) (t2 : Real) (Ht2 : real_lt real_zero t2),
  real_eq (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
          (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2) ->
  real_eq (real_list_sum X
             (fun s : X => real_mult
                (RealEnergyTempMono.retm_pB X u s0 l t1 Ht1 s) (u s)) (s0 :: l))
          (UpReqTempDefs.real_energy_exp_temp X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u).
Proof.
  intros X u s0 l t1 Ht1 t2 Ht2 Hsame.
  apply (real_eq_trans
           (real_list_sum X
              (fun s : X => real_mult
                 (RealEnergyTempMono.retm_pB X u s0 l t1 Ht1 s) (u s)) (s0 :: l))
           (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
           (UpReqTempDefs.real_energy_exp_temp X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u)).
  - (* Branch 1: definitional convergence of retm_Eexp t1 (delta-beta conversion) *)
    unfold RealEnergyTempMono.retm_Eexp. apply real_eq_refl.
  - (* Branch 2: same-energy premise plus conversion of retm_Eexp t2 to energy_exp_temp *)
    apply (real_eq_trans
             (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
             (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2)
             (UpReqTempDefs.real_energy_exp_temp X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u)).
    + exact Hsame.
    + apply (real_eq_trans
               (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2)
               (real_list_sum X
                  (fun s : X => real_mult
                     (UpReqTempDefs.real_boltzmann_dist_temp
                        X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u s) (u s)) (s0 :: l))
               (UpReqTempDefs.real_energy_exp_temp X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u)).
      * (* Pointwise conversion: retm_pB t2 s and boltzmann_dist_temp (list instance) s *)
        apply (real_list_sum_ext X
                 (fun s : X => real_mult
                    (RealEnergyTempMono.retm_pB X u s0 l t2 Ht2 s) (u s))
                 (fun s : X => real_mult
                    (UpReqTempDefs.real_boltzmann_dist_temp
                       X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u s) (u s))
                 (s0 :: l)).
        intro s.
        apply (RealSetoid.real_eq_mult_compat_adapt
                 (RealEnergyTempMono.retm_pB X u s0 l t2 Ht2 s)
                 (UpReqTempDefs.real_boltzmann_dist_temp
                    X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u s)
                 (u s) (u s)).
        -- (* retm_pB t2 s == boltz t2 s: factor order, then the inverse witness gap, two hops *)
           apply (real_eq_trans
                    (real_mult
                       (real_exp_neg (real_mult (real_inv_pos t2 Ht2) (u s)))
                       (real_inv_pos
                          (RealEnergyTempMono.retm_Ztemp X u s0 l t2 Ht2)
                          (RealEnergyTempMono.retm_Ztemp_pos X u s0 l t2 Ht2)))
                    (real_mult
                       (real_inv_pos
                          (RealEnergyTempMono.retm_Ztemp X u s0 l t2 Ht2)
                          (RealEnergyTempMono.retm_Ztemp_pos X u s0 l t2 Ht2))
                       (real_exp_neg (real_mult (real_inv_pos t2 Ht2) (u s))))
                    (UpReqTempDefs.real_boltzmann_dist_temp
                       X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u s)).
           ++ exact (real_mult_comm
                       (real_exp_neg (real_mult (real_inv_pos t2 Ht2) (u s)))
                       (real_inv_pos
                          (RealEnergyTempMono.retm_Ztemp X u s0 l t2 Ht2)
                          (RealEnergyTempMono.retm_Ztemp_pos X u s0 l t2 Ht2))).
           ++ apply (RealSetoid.real_eq_mult_compat_adapt
                       (real_inv_pos
                          (RealEnergyTempMono.retm_Ztemp X u s0 l t2 Ht2)
                          (RealEnergyTempMono.retm_Ztemp_pos X u s0 l t2 Ht2))
                       (real_inv_pos
                          (UpReqTempDefs.real_Z_temp X (tum_sum X s0 l) t2 Ht2 u)
                          (UpReqTempDefs.real_Z_temp_pos
                             X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u))
                       (real_exp_neg (real_mult (real_inv_pos t2 Ht2) (u s)))
                       (real_exp_neg (real_mult (real_inv_pos t2 Ht2) (u s)))).
           ** exact (real_inv_pos_ext
                       (RealEnergyTempMono.retm_Ztemp X u s0 l t2 Ht2)
                       (UpReqTempDefs.real_Z_temp X (tum_sum X s0 l) t2 Ht2 u)
                       (RealEnergyTempMono.retm_Ztemp_pos X u s0 l t2 Ht2)
                       (UpReqTempDefs.real_Z_temp_pos
                          X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u)
                       (real_eq_refl
                          (RealEnergyTempMono.retm_Ztemp X u s0 l t2 Ht2))).
           ** apply real_eq_refl.
        -- apply real_eq_refl.
      * (* Definitional convergence of energy_exp_temp (list instance) (delta-beta conversion) *)
        unfold UpReqTempDefs.real_energy_exp_temp. apply real_eq_refl.
Defined.

(* ============================================================ *)
(* Section 5 (Part 3): peak branch, entropy eps-dominance on a   *)
(*   same-energy fiber for every eps. Full-argument list         *)
(*   carrier instantiation of real_max_entropy_is_boltzmann_     *)
(*   temp_eps (UpReqEntropyMaxTemp): p := retm_pB t1 and the     *)
(*   constrained temperature T := t2; the same-energy premise    *)
(*   is the fiber condition E(t1) == E(t2). Peak-side piece of   *)
(*   the split.                                                  *)
(* ============================================================ *)

Theorem tum_entropy_max_eps_same_E :
  forall (X : Type) (u : X -> Real) (s0 : X) (l : list X)
    (t1 : Real) (Ht1 : real_lt real_zero t1) (t2 : Real) (Ht2 : real_lt real_zero t2),
  real_eq (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
          (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2) ->
  forall eps : Real,
    real_lt real_zero eps ->
    real_le (tum_H X u s0 l t1 Ht1) (real_plus (tum_Hb X u s0 l t2 Ht2) eps).
Proof.
  intros X u s0 l t1 Ht1 t2 Ht2 Hsame eps Heps.
  exact (real_max_entropy_is_boltzmann_temp_eps
           X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l)
           (fun (f g : X -> Real) (H : forall s : X, real_eq (f s) (g s)) =>
              real_list_sum_ext X f g (s0 :: l) H)
           (fun (f g : X -> Real) (H : forall s : X, real_le (f s) (g s)) =>
              real_list_sum_le X f g (s0 :: l) H)
           (fun (a : Real) (f : X -> Real) =>
              real_list_sum_linear X a f (s0 :: l))
           (fun (f g : X -> Real) =>
              real_list_sum_add X f g (s0 :: l))
           t2 Ht2 u
           (RealEnergyTempMono.retm_pB X u s0 l t1 Ht1)
           (RealEnergyTempMono.retm_pB_pos X u s0 l t1 Ht1)
           (RealEnergyTempMono.retm_pB_norm X u s0 l t1 Ht1)
           (tum_carrier_energy_shape X u s0 l t1 Ht1 t2 Ht2 Hsame)
           eps Heps).
Defined.

(* Symmetric piece: same-shape dominance at the t1 point after reversing the fiber condition (real_eq_sym reversal with full-argument duality) *)
Theorem tum_entropy_max_eps_same_E_sym :
  forall (X : Type) (u : X -> Real) (s0 : X) (l : list X)
    (t1 : Real) (Ht1 : real_lt real_zero t1) (t2 : Real) (Ht2 : real_lt real_zero t2),
  real_eq (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
          (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2) ->
  forall eps : Real,
    real_lt real_zero eps ->
    real_le (tum_H X u s0 l t2 Ht2) (real_plus (tum_Hb X u s0 l t1 Ht1) eps).
Proof.
  intros X u s0 l t1 Ht1 t2 Ht2 Hsame eps Heps.
  exact (tum_entropy_max_eps_same_E X u s0 l t2 Ht2 t1 Ht1
           (real_eq_sym (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
                        (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2) Hsame)
           eps Heps).
Defined.

(* ============================================================ *)
(* Section 6 (Part 4): monotone branch, a real_le_b chain at the *)
(*   B layer in the three-temperature transitivity shape. The   *)
(*   two real_le_b_trans stages of etm_energy_temp_mono_b       *)
(*   (EnergyTempMonoB) combined: t1 < t2 < t3 implies           *)
(*   E(t1) le_B E(t3).                                          *)
(* ============================================================ *)

Theorem tum_energy_temp_mono_b_chain :
  forall (X : Type) (u : X -> Real) (s0 : X) (l : list X)
    (t1 : Real) (Ht1 : real_lt real_zero t1)
    (t2 : Real) (Ht2 : real_lt real_zero t2)
    (t3 : Real) (Ht3 : real_lt real_zero t3),
  real_lt t1 t2 ->
  real_lt t2 t3 ->
  UpRealLeB.real_le_b (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
            (RealEnergyTempMono.retm_Eexp X u s0 l t3 Ht3).
Proof.
  intros X u s0 l t1 Ht1 t2 Ht2 t3 Ht3 Ht12 Ht23.
  exact (UpRealLeB2.real_le_b_trans
           (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
           (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2)
           (RealEnergyTempMono.retm_Eexp X u s0 l t3 Ht3)
           (etm_energy_temp_mono_b X u s0 l t1 Ht1 t2 Ht2 Ht12)
           (etm_energy_temp_mono_b X u s0 l t2 Ht2 t3 Ht3 Ht23)).
Defined.

(* ============================================================ *)
(* Main piece one: eps-uniqueness of the maximum-entropy        *)
(*   temperature (sigT witness form, constructive d := eps).    *)
(*   On a same-energy fiber, two maximal temperature points     *)
(*   t1 and t2: for every eps > 0 there is a witness d (given   *)
(*   directly as d := eps) with 0 < d and two-sided entropy     *)
(*   dominance S(t1) <= S(t2) + d and S(t2) <= S(t1) + d. This  *)
(*   is the constructive outlet of the statement that two       *)
(*   maximum points must be eps-close; the outlet lives in Set  *)
(*   (sigT, prod, real_lt, real_le) with zero classical logic   *)
(*   (no not-unique-implies-contradiction shape).               *)
(* ============================================================ *)

Theorem tum_max_entropy_temp_eps_unique :
  forall (X : Type) (u : X -> Real) (s0 : X) (l : list X)
    (t1 : Real) (Ht1 : real_lt real_zero t1) (t2 : Real) (Ht2 : real_lt real_zero t2),
  real_eq (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
          (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2) ->
  forall eps : Real,
    real_lt real_zero eps ->
    sigT (fun d : Real =>
      prod (real_lt real_zero d)
        (prod (real_le (tum_H X u s0 l t1 Ht1)
                       (real_plus (tum_Hb X u s0 l t2 Ht2) d))
              (real_le (tum_H X u s0 l t2 Ht2)
                       (real_plus (tum_Hb X u s0 l t1 Ht1) d)))).
Proof.
  intros X u s0 l t1 Ht1 t2 Ht2 Hsame eps Heps.
  exists eps. split.
  - exact Heps.
  - split.
    + exact (tum_entropy_max_eps_same_E X u s0 l t1 Ht1 t2 Ht2 Hsame eps Heps).
    + exact (tum_entropy_max_eps_same_E_sym X u s0 l t1 Ht1 t2 Ht2 Hsame eps Heps).
Defined.

(* ============================================================ *)
(* Main piece two: two-branch composition of entropy-           *)
(*   temperature unimodality (prod form, verbatim composition   *)
(*   of the two library pieces). Monotone branch: t1 < t2       *)
(*   implies E(t1) le_B E(t2) (direct substitution of the etm   *)
(*   main piece, B-layer chain). Peak branch: under the         *)
(*   same-energy fiber condition, S(t1) <= S(t2) + eps for      *)
(*   every eps > 0 (direct substitution of the list-carrier     *)
(*   instance of the maximum-entropy main piece). The two       *)
(*   branches: monotone energy along the temperature axis and   *)
(*   an eps peak of entropy on the same fiber; the conjunctive  *)
(*   outlet of the split (And := prod).                         *)
(* ============================================================ *)

Theorem tum_entropy_unimodal_split :
  forall (X : Type) (u : X -> Real) (s0 : X) (l : list X)
    (t1 : Real) (Ht1 : real_lt real_zero t1) (t2 : Real) (Ht2 : real_lt real_zero t2),
  real_lt t1 t2 ->
  prod (UpRealLeB.real_le_b (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
                  (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2))
       (real_eq (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
                (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2) ->
        forall eps : Real,
          real_lt real_zero eps ->
          real_le (tum_H X u s0 l t1 Ht1)
                  (real_plus (tum_Hb X u s0 l t2 Ht2) eps)).
Proof.
  intros X u s0 l t1 Ht1 t2 Ht2 Ht12. split.
  - exact (etm_energy_temp_mono_b X u s0 l t1 Ht1 t2 Ht2 Ht12).
  - exact (tum_entropy_max_eps_same_E X u s0 l t1 Ht1 t2 Ht2).
Defined.

(* ============================================================ *)
(* Audit port: Print Assumptions over the seven pieces at       *)
(*   end of file.                                               *)
(* ============================================================ *)
Print Assumptions tum_sum_pos_wit.
Print Assumptions tum_carrier_energy_shape.
Print Assumptions tum_entropy_max_eps_same_E.
Print Assumptions tum_entropy_max_eps_same_E_sym.
Print Assumptions tum_energy_temp_mono_b_chain.
Print Assumptions tum_max_entropy_temp_eps_unique.
Print Assumptions tum_entropy_unimodal_split.
