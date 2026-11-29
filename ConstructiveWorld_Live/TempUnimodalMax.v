(* ========================================================================= *)
(* TempUnimodalMax -- temperature unimodality, max-entropy eps-uniqueness.  *)
(* Mission. (i) conditional, full-strength, and strict monotonicity of the   *)
(*   temperature-scaled expected-energy family (strictness under a positive  *)
(*   relative-entropy premise) plus the nonneg-gap corollary, at the         *)
(*   interface face with all slots explicit; (ii) on a same-energy fiber     *)
(*   the entropy of any admissible distribution is eps-dominated by the      *)
(*   canonical Boltzmann entropy, giving the sigT witness form of            *)
(*   eps-uniqueness (d := eps) over the list carrier; (iii) the split        *)
(*   statement joining the Bishop-order energy chain with the entropy peak.  *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp; UpReqAlgebra, UpReqDist,       *)
(*   UpReqTempEntropy, UpFirewallReq, UpRealLeB, UpRealLeB2,                 *)
(*   RealEnergyTempMono, UpReqTempDefs, EnergyTempMonoB,                     *)
(*   UpReqEntropyMaxTemp, G05_LogSmall.                                      *)
(* References. req_energy_exp_temp_mono/_strict_mono, req_inv_pos_lt_contra  *)
(*   @UpReqTempEntropy; fw_et/fw_bt/fw_bt_pos @UpFirewallReq;                *)
(*   real_max_entropy_is_boltzmann_temp_eps @UpReqEntropyMaxTemp;            *)
(*   etm_energy_temp_mono_b @EnergyTempMonoB; real_log_le_linear_B           *)
(*   @UpRealLeB; real_lt_opp_plus @S07; logd_log_inv_one_inv_real,           *)
(*   logd_log_exp_neg_real @G05_LogSmall.                                    *)
(* Constructivity. Statement faces are all Set-carried (real_lt/real_le/     *)
(*   real_eq are Set-valued; the sigT witness embeds only Set faces, no      *)
(*   Prop component); zero axioms, zero admits; every proof closes           *)
(*   transparent; one premise is kept verbatim as a statement premise,       *)
(*   never an axiom: the Or-form log-linear face log x <= x - 1, an          *)
(*   order-gap face on record (its Bishop per-eps form is proven); the       *)
(*   inv-diff premise is discharged in-proof; generic sum lemmas enter via   *)
(*   concrete-carrier specialization Definitions.                            *)
(* Build. rocq c -native-compiler no -q -Q <live root> "" TempUnimodalMax.v  *)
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
Require Import UpReqAlgebra.
Require Import UpReqDist.
Require Import UpReqTempEntropy.
Require Import UpFirewallReq.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import RealEnergyTempMono.
Require Import UpReqTempDefs.
Require Import EnergyTempMonoB.
Require Import UpReqEntropyMaxTemp.
Require Import G05_LogSmall.

(* ========================================================================= *)
(* Part 1: temperature monotonicity of the expected-energy family, at the   *)
(*   interface face. Every interface slot of the source statement appears   *)
(*   as an explicitly named theorem premise.                                *)
(* ========================================================================= *)

Theorem tmw_req_energy_exp_temp_mono_cond :
  forall (S : Set) (sumf : (S -> Real) -> Real)
    (Hsum_ext : forall f g : S -> Real,
      (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g))
    (Hsum_add : forall f g : S -> Real,
      real_eq (sumf (fun s => real_plus (f s) (g s)))
              (real_plus (sumf f) (sumf g)))
    (Hsum_linear : forall (a : Real) (f : S -> Real),
      real_eq (sumf (fun s => real_mult a (f s))) (real_mult a (sumf f)))
    (Hsum_pos : forall f : S -> Real,
      (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (sumf f))
    (Hsum_le : forall f g : S -> Real,
      (forall s : S, real_le (f s) (g s)) -> real_le (sumf f) (sumf g))
    (base_loss : S -> Real) (Z_temp : Real -> Real)
    (HZspec : forall (t : Real) (Ht : real_lt real_zero t),
      real_eq (Z_temp t)
        (sumf (fun s => real_exp_neg (real_mult (real_inv_pos t Ht) (base_loss s)))))
    (Hloglin : forall (x : Real) (Hx : real_lt real_zero x),
      real_le (real_log x Hx) (real_plus x (real_opp real_one)))
    (t1 t2 : Real) (Ht1 : real_lt real_zero t1) (Ht2 : real_lt real_zero t2),
  real_lt t1 t2 ->
  real_lt real_zero (req_minus (real_inv_pos t1 Ht1) (real_inv_pos t2 Ht2)) ->
  real_le (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)
          (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2).
Proof.
  intros S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le
         base_loss Z_temp HZspec Hloglin t1 t2 Ht1 Ht2 Hlt Hbd.
  exact (UpReqTempEntropy.req_energy_exp_temp_mono
           S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le base_loss
           logd_log_inv_one_inv_real logd_log_exp_neg_real Hloglin
           Z_temp HZspec t1 t2 Ht1 Ht2 Hlt Hbd).
Defined.

Theorem tmw_req_energy_exp_temp_strict_mono_cond :
  forall (S : Set) (sumf : (S -> Real) -> Real)
    (Hsum_ext : forall f g : S -> Real,
      (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g))
    (Hsum_add : forall f g : S -> Real,
      real_eq (sumf (fun s => real_plus (f s) (g s)))
              (real_plus (sumf f) (sumf g)))
    (Hsum_linear : forall (a : Real) (f : S -> Real),
      real_eq (sumf (fun s => real_mult a (f s))) (real_mult a (sumf f)))
    (Hsum_pos : forall f : S -> Real,
      (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (sumf f))
    (Hsum_le : forall f g : S -> Real,
      (forall s : S, real_le (f s) (g s)) -> real_le (sumf f) (sumf g))
    (base_loss : S -> Real) (Z_temp : Real -> Real)
    (HZspec : forall (t : Real) (Ht : real_lt real_zero t),
      real_eq (Z_temp t)
        (sumf (fun s => real_exp_neg (real_mult (real_inv_pos t Ht) (base_loss s)))))
    (Hloglin : forall (x : Real) (Hx : real_lt real_zero x),
      real_le (real_log x Hx) (real_plus x (real_opp real_one)))
    (t1 t2 : Real) (Ht1 : real_lt real_zero t1) (Ht2 : real_lt real_zero t2),
  real_lt t1 t2 ->
  real_lt real_zero
    (UpReqDist.req_relative_entropy S sumf
       (@UpFirewallReq.fw_bt S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2)
       (@UpFirewallReq.fw_bt S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)
       (@UpFirewallReq.fw_bt_pos S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2)
       (@UpFirewallReq.fw_bt_pos S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)) ->
  real_lt real_zero (req_minus (real_inv_pos t1 Ht1) (real_inv_pos t2 Ht2)) ->
  real_lt real_zero
    (req_minus (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2)
               (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)).
Proof.
  intros S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le
         base_loss Z_temp HZspec Hloglin t1 t2 Ht1 Ht2 Hlt Hkl Hbd.
  exact (UpReqTempEntropy.req_energy_exp_temp_strict_mono
           S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le base_loss
           logd_log_inv_one_inv_real logd_log_exp_neg_real Hloglin
           Z_temp HZspec t1 t2 Ht1 Ht2 Hlt Hkl Hbd).
Defined.

Theorem tmw_req_energy_exp_temp_mono_full :
  forall (S : Set) (sumf : (S -> Real) -> Real)
    (Hsum_ext : forall f g : S -> Real,
      (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g))
    (Hsum_add : forall f g : S -> Real,
      real_eq (sumf (fun s => real_plus (f s) (g s)))
              (real_plus (sumf f) (sumf g)))
    (Hsum_linear : forall (a : Real) (f : S -> Real),
      real_eq (sumf (fun s => real_mult a (f s))) (real_mult a (sumf f)))
    (Hsum_pos : forall f : S -> Real,
      (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (sumf f))
    (Hsum_le : forall f g : S -> Real,
      (forall s : S, real_le (f s) (g s)) -> real_le (sumf f) (sumf g))
    (base_loss : S -> Real) (Z_temp : Real -> Real)
    (HZspec : forall (t : Real) (Ht : real_lt real_zero t),
      real_eq (Z_temp t)
        (sumf (fun s => real_exp_neg (real_mult (real_inv_pos t Ht) (base_loss s)))))
    (Hloglin : forall (x : Real) (Hx : real_lt real_zero x),
      real_le (real_log x Hx) (real_plus x (real_opp real_one)))
    (t1 t2 : Real) (Ht1 : real_lt real_zero t1) (Ht2 : real_lt real_zero t2),
  real_lt t1 t2 ->
  real_le (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)
          (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2).
Proof.
  intros S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le
         base_loss Z_temp HZspec Hloglin t1 t2 Ht1 Ht2 Hlt.
  exact (UpReqTempEntropy.req_energy_exp_temp_mono
           S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le base_loss
           logd_log_inv_one_inv_real logd_log_exp_neg_real Hloglin
           Z_temp HZspec t1 t2 Ht1 Ht2 Hlt
           (real_lt_opp_plus (real_inv_pos t2 Ht2) (real_inv_pos t1 Ht1)
              (UpReqTempEntropy.req_inv_pos_lt_contra t1 t2 Ht1 Ht2 Hlt))).
Defined.

Theorem tmw_req_energy_exp_temp_strict_mono_full :
  forall (S : Set) (sumf : (S -> Real) -> Real)
    (Hsum_ext : forall f g : S -> Real,
      (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g))
    (Hsum_add : forall f g : S -> Real,
      real_eq (sumf (fun s => real_plus (f s) (g s)))
              (real_plus (sumf f) (sumf g)))
    (Hsum_linear : forall (a : Real) (f : S -> Real),
      real_eq (sumf (fun s => real_mult a (f s))) (real_mult a (sumf f)))
    (Hsum_pos : forall f : S -> Real,
      (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (sumf f))
    (Hsum_le : forall f g : S -> Real,
      (forall s : S, real_le (f s) (g s)) -> real_le (sumf f) (sumf g))
    (base_loss : S -> Real) (Z_temp : Real -> Real)
    (HZspec : forall (t : Real) (Ht : real_lt real_zero t),
      real_eq (Z_temp t)
        (sumf (fun s => real_exp_neg (real_mult (real_inv_pos t Ht) (base_loss s)))))
    (Hloglin : forall (x : Real) (Hx : real_lt real_zero x),
      real_le (real_log x Hx) (real_plus x (real_opp real_one)))
    (t1 t2 : Real) (Ht1 : real_lt real_zero t1) (Ht2 : real_lt real_zero t2),
  real_lt t1 t2 ->
  real_lt real_zero
    (UpReqDist.req_relative_entropy S sumf
       (@UpFirewallReq.fw_bt S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2)
       (@UpFirewallReq.fw_bt S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)
       (@UpFirewallReq.fw_bt_pos S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2)
       (@UpFirewallReq.fw_bt_pos S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)) ->
  real_lt real_zero
    (req_minus (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2)
               (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)).
Proof.
  intros S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le
         base_loss Z_temp HZspec Hloglin t1 t2 Ht1 Ht2 Hlt Hkl.
  exact (UpReqTempEntropy.req_energy_exp_temp_strict_mono
           S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le base_loss
           logd_log_inv_one_inv_real logd_log_exp_neg_real Hloglin
           Z_temp HZspec t1 t2 Ht1 Ht2 Hlt Hkl
           (real_lt_opp_plus (real_inv_pos t2 Ht2) (real_inv_pos t1 Ht1)
              (UpReqTempEntropy.req_inv_pos_lt_contra t1 t2 Ht1 Ht2 Hlt))).
Defined.

Theorem tmw_le_minus_nonneg_fw_et :
  forall (S : Set) (sumf : (S -> Real) -> Real)
    (Hsum_ext : forall f g : S -> Real,
      (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g))
    (Hsum_add : forall f g : S -> Real,
      real_eq (sumf (fun s => real_plus (f s) (g s)))
              (real_plus (sumf f) (sumf g)))
    (Hsum_linear : forall (a : Real) (f : S -> Real),
      real_eq (sumf (fun s => real_mult a (f s))) (real_mult a (sumf f)))
    (Hsum_pos : forall f : S -> Real,
      (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (sumf f))
    (Hsum_le : forall f g : S -> Real,
      (forall s : S, real_le (f s) (g s)) -> real_le (sumf f) (sumf g))
    (base_loss : S -> Real) (Z_temp : Real -> Real)
    (HZspec : forall (t : Real) (Ht : real_lt real_zero t),
      real_eq (Z_temp t)
        (sumf (fun s => real_exp_neg (real_mult (real_inv_pos t Ht) (base_loss s)))))
    (Hloglin : forall (x : Real) (Hx : real_lt real_zero x),
      real_le (real_log x Hx) (real_plus x (real_opp real_one)))
    (t1 t2 : Real) (Ht1 : real_lt real_zero t1) (Ht2 : real_lt real_zero t2),
  real_lt t1 t2 ->
  real_le real_zero
    (req_minus (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2)
               (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)).
Proof.
  intros S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le
         base_loss Z_temp HZspec Hloglin t1 t2 Ht1 Ht2 Hlt.
  exact (req_le_minus_nonneg
           (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t1 Ht1)
           (@UpFirewallReq.fw_et S sumf Hsum_pos base_loss Z_temp HZspec t2 Ht2)
           (tmw_req_energy_exp_temp_mono_full
              S sumf Hsum_ext Hsum_add Hsum_linear Hsum_pos Hsum_le
              base_loss Z_temp HZspec Hloglin t1 t2 Ht1 Ht2 Hlt)).
Defined.

(* ============================================================ *)
(* Part 2: the concrete list carrier. The cons sum, its four algebraic      *)
(*   witnesses, the positivity witness, and the two entropy outlets.        *)
(* ============================================================ *)

Definition tum_sum (X : Type) (s0 : X) (l : list X) (f : X -> Real) : Real :=
  real_list_sum X f (s0 :: l).

Definition tum_sum_ext (X : Type) (s0 : X) (l : list X)
  : forall (f g : X -> Real),
    (forall s : X, real_eq (f s) (g s)) ->
    real_eq (tum_sum X s0 l f) (tum_sum X s0 l g)
  := fun f g H => real_list_sum_ext X f g (s0 :: l) H.

Definition tum_sum_add (X : Type) (s0 : X) (l : list X)
  : forall f g : X -> Real,
    real_eq (tum_sum X s0 l (fun s => real_plus (f s) (g s)))
            (real_plus (tum_sum X s0 l f) (tum_sum X s0 l g))
  := fun f g => real_list_sum_add X f g (s0 :: l).

Definition tum_sum_linear (X : Type) (s0 : X) (l : list X)
  : forall (a : Real) (f : X -> Real),
    real_eq (tum_sum X s0 l (fun s => real_mult a (f s)))
            (real_mult a (tum_sum X s0 l f))
  := fun a f => real_list_sum_linear X a f (s0 :: l).

Definition tum_sum_le (X : Type) (s0 : X) (l : list X)
  : forall f g : X -> Real,
    (forall s : X, real_le (f s) (g s)) ->
    real_le (tum_sum X s0 l f) (tum_sum X s0 l g)
  := fun f g H => real_list_sum_le X f g (s0 :: l) H.

Theorem tum_sum_pos_wit :
  forall (X : Type) (s0 : X) (l : list X) (f : X -> Real),
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (tum_sum X s0 l f).
Proof.
  intros X s0 l f Hf. unfold tum_sum.
  apply (real_list_sum_pos X f (s0 :: l)).
  - intro s. exact (Hf s).
  - discriminate.
Defined.

Definition tum_H (X : Type) (u : X -> Real) (s0 : X) (l : list X)
                 (t : Real) (Ht : real_lt real_zero t) : Real :=
  UpReqTempDefs.real_entropy_dist X (tum_sum X s0 l)
    (RealEnergyTempMono.retm_pB X u s0 l t Ht)
    (RealEnergyTempMono.retm_pB_pos X u s0 l t Ht).

Definition tum_Hb (X : Type) (u : X -> Real) (s0 : X) (l : list X)
                  (t : Real) (Ht : real_lt real_zero t) : Real :=
  UpReqTempDefs.real_entropy_dist X (tum_sum X s0 l)
    (UpReqTempDefs.real_boltzmann_dist_temp
       X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t Ht u)
    (UpReqTempDefs.real_boltzmann_dist_temp_pos
       X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t Ht u).

(* ============================================================ *)
(* Part 3: the shape bridge: the abstract-carrier expected energy of the    *)
(*   source family coincides with the canonical temperature outlet at the   *)
(*   list carrier, given the same-energy fiber premise.                     *)
(* ============================================================ *)

Theorem tum_carrier_energy_shape :
  forall (X : Type) (u : X -> Real) (s0 : X) (l : list X)
    (t1 : Real) (Ht1 : real_lt real_zero t1) (t2 : Real) (Ht2 : real_lt real_zero t2),
  real_eq (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
          (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2) ->
  real_eq (real_list_sum X
             (fun s : X => real_mult
                (RealEnergyTempMono.retm_pB X u s0 l t1 Ht1 s) (u s)) (s0 :: l))
          (UpReqTempDefs.real_energy_exp_temp
             X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u).
Proof.
  intros X u s0 l t1 Ht1 t2 Ht2 Hsame.
  apply (real_eq_trans
           (real_list_sum X
              (fun s : X => real_mult
                 (RealEnergyTempMono.retm_pB X u s0 l t1 Ht1 s) (u s)) (s0 :: l))
           (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
           (UpReqTempDefs.real_energy_exp_temp
              X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u)).
  - unfold RealEnergyTempMono.retm_Eexp. apply real_eq_refl.
  - apply (real_eq_trans
             (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
             (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2)
             (UpReqTempDefs.real_energy_exp_temp
                X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u)).
    + exact Hsame.
    + apply (real_eq_trans
               (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2)
               (real_list_sum X
                  (fun s : X => real_mult
                     (UpReqTempDefs.real_boltzmann_dist_temp
                        X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u s) (u s)) (s0 :: l))
               (UpReqTempDefs.real_energy_exp_temp
                  X (tum_sum X s0 l) (tum_sum_pos_wit X s0 l) t2 Ht2 u)).
      * apply (real_list_sum_ext X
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
        -- apply (real_eq_trans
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
      * unfold UpReqTempDefs.real_energy_exp_temp. apply real_eq_refl.
Defined.

(* ============================================================ *)
(* Part 4: the same-fiber entropy peak and its consequences.                *)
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
           (tum_sum_ext X s0 l)
           (tum_sum_le X s0 l)
           (tum_sum_linear X s0 l)
           (tum_sum_add X s0 l)
           t2 Ht2 u
           (RealEnergyTempMono.retm_pB X u s0 l t1 Ht1)
           (RealEnergyTempMono.retm_pB_pos X u s0 l t1 Ht1)
           (RealEnergyTempMono.retm_pB_norm X u s0 l t1 Ht1)
           (tum_carrier_energy_shape X u s0 l t1 Ht1 t2 Ht2 Hsame)
           eps Heps).
Defined.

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

Theorem tum_energy_temp_mono_b_chain :
  forall (X : Type) (u : X -> Real) (s0 : X) (l : list X)
    (t1 : Real) (Ht1 : real_lt real_zero t1)
    (t2 : Real) (Ht2 : real_lt real_zero t2)
    (t3 : Real) (Ht3 : real_lt real_zero t3),
  real_lt t1 t2 ->
  real_lt t2 t3 ->
  real_le_b (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
            (RealEnergyTempMono.retm_Eexp X u s0 l t3 Ht3).
Proof.
  intros X u s0 l t1 Ht1 t2 Ht2 t3 Ht3 Ht12 Ht23.
  exact (real_le_b_trans
           (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
           (RealEnergyTempMono.retm_Eexp X u s0 l t2 Ht2)
           (RealEnergyTempMono.retm_Eexp X u s0 l t3 Ht3)
           (etm_energy_temp_mono_b X u s0 l t1 Ht1 t2 Ht2 Ht12)
           (etm_energy_temp_mono_b X u s0 l t2 Ht2 t3 Ht3 Ht23)).
Defined.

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

Theorem tum_entropy_unimodal_split :
  forall (X : Type) (u : X -> Real) (s0 : X) (l : list X)
    (t1 : Real) (Ht1 : real_lt real_zero t1) (t2 : Real) (Ht2 : real_lt real_zero t2),
  real_lt t1 t2 ->
  prod (real_le_b (RealEnergyTempMono.retm_Eexp X u s0 l t1 Ht1)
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
(* Assumption audit: one line per theorem, all expected Closed.             *)
(* ============================================================ *)

Print Assumptions tmw_req_energy_exp_temp_mono_cond.
Print Assumptions tmw_req_energy_exp_temp_strict_mono_cond.
Print Assumptions tmw_req_energy_exp_temp_mono_full.
Print Assumptions tmw_req_energy_exp_temp_strict_mono_full.
Print Assumptions tmw_le_minus_nonneg_fw_et.
Print Assumptions tum_sum_pos_wit.
Print Assumptions tum_carrier_energy_shape.
Print Assumptions tum_entropy_max_eps_same_E.
Print Assumptions tum_entropy_max_eps_same_E_sym.
Print Assumptions tum_energy_temp_mono_b_chain.
Print Assumptions tum_max_entropy_temp_eps_unique.
Print Assumptions tum_entropy_unimodal_split.
