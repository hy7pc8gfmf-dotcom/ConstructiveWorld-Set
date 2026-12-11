(* ========================================================================= *)
(* Module      : UpAblMetaEngine_mxml_sub2                                   *)
(* Mission.    slm segment of the mxml mixing-and-refutation family: the     *)
(*             abstract slack combination theorem (budget halving joins     *)
(*             the geometric half and the linear half) with the cf2         *)
(*             relaxation selection mixing faces and the full cf2 mixing    *)
(*             theorem. Consumes external cf2_*/req_r_pow faces.            *)
(* Source.     ConstructiveWorld_Live/UpAblMetaEngine.v lines 3858-4088;     *)
(*             statement and proof bodies carried verbatim with all fixes.   *)
(* Dependencies. Stdlib List; S01_BaseRing through S15_TailFEPUp,           *)
(*             UpReqExpPos, UpAblZposReal, UpReqAlgebra, UpReqDist,          *)
(*             UpReqSampling, UpTVDoeblin, UpReqIterGeomRate,                *)
(*             UpReqConcFin2, UpReqMixingTime; sibling leaves: none.        *)
(* References. cf2_inv_two, cf2_le_mult_one, cf2_mult_one_l,                *)
(*             cf2_inv_cancel, cf2_two_inv_budget, cf2_lt_plus_compat_lt_le, *)
(*             cf2_inv2_lt_one, cf2_omd/_pos/_delta_star/_ds_pos,           *)
(*             cf2_aux_ds_omd, cf2_tv*/mu0/nu0/titer (UpReqConcFin2);       *)
(*             req_r_pow (UpReqAlgebra); reqd_nat_to_R(_pos) (UpReqDist);   *)
(*             mix_k_select (UpReqMixingTime); igr_lt_plus_r                *)
(*             (UpReqIterGeomRate).                                         *)
(* Constructivity. every Print Assumptions anchor is axiom-free: the        *)
(*             six PA faces read Closed under the global context in the     *)
(*             r1 build log; the informative selection faces close in      *)
(*             Defined (sigT witnesses); statement faces stay Set-carried. *)
(* Statement-face note: every le/lt/req in the statement faces is written   *)
(*             at the concrete carriers real_le/real_lt/real_eq; the        *)
(*             RealEnhancedReal instance binds the interface relation       *)
(*             fields to exactly these carriers (le := real_le,             *)
(*             lt := real_lt, req := real_eq, S07_RealSetoidExpLog), so     *)
(*             the faces are unfold-identical and the proof bodies carry    *)
(*             over verbatim; the extraction face reads magic-free and      *)
(*             erasure-free (zero Obj.magic, zero missing names).           *)
(* Build.      rocq c -native-compiler no -Q <Live-tree> "" under the       *)
(*             thermal-guard wrapper; compilation is run by the main loop,  *)
(*             not by the leaf seat.                                        *)
(* ========================================================================= *)

(* ---- abstract slack combination theorem: budget halving joins the geometric half and the linear half ---- *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import UpReqExpPos.
Require Import UpAblZposReal.
From Stdlib Require Import List.
Import RealInterfaceEnhancedMod.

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
Require Import UpReqDist.
Require Import UpReqSampling.
Require Import UpTVDoeblin.
Require Import UpReqIterGeomRate.
Require Import UpReqConcFin2.
Require Import UpReqMixingTime.
Import RealInterfaceEnhancedMod.

Lemma slm_pow_mult_nonneg : forall (kappa A : Real),
  real_le zero kappa -> real_le kappa one -> real_le zero A ->
  forall (n : nat), real_le zero (mult (req_r_pow kappa n) A).
Proof.
  intros kappa A Hk0 Hk1 HA n.
  induction n as [| m IH].
  - exact (le_id_r zero A (mult (req_r_pow kappa 0%nat) A)
             (req_sym _ _ (cf2_mult_one_l A)) HA).
  - assert (Hmid : le (mult kappa (mult (req_r_pow kappa m) A))
                      (mult (req_r_pow kappa m) A))
      by (exact (cf2_le_mult_one kappa (mult (req_r_pow kappa m) A) IH Hk1)).
    assert (Hz : le zero (mult kappa (mult (req_r_pow kappa m) A)))
      by (exact (le_id_l zero (mult zero (mult (req_r_pow kappa m) A))
                   (mult kappa (mult (req_r_pow kappa m) A))
                   (req_sym _ _
                      (req_trans (mult zero (mult (req_r_pow kappa m) A))
                                 (mult (mult (req_r_pow kappa m) A) zero)
                                 zero
                                 (mult_comm zero
                                    (mult (req_r_pow kappa m) A))
                                 (mult_zero (mult (req_r_pow kappa m) A))))
                   (le_mult_compat_weak zero kappa
                      (mult (req_r_pow kappa m) A) IH Hk0))).
    exact (le_id_r zero (mult kappa (mult (req_r_pow kappa m) A))
             (mult (mult kappa (req_r_pow kappa m)) A)
             (mult_assoc kappa (req_r_pow kappa m) A) Hz).
Qed.

Lemma slm_rpow_tvpow : forall (kappa : Real) (n : nat),
  real_eq (req_r_pow kappa n) (tv_rpow kappa n).
Proof.
  intros kappa n.
  induction n as [| m IH].
  - exact (req_refl (tv_rpow kappa 0%nat)).
  - exact (req_mult_compat kappa kappa (req_r_pow kappa m)
             (tv_rpow kappa m) (req_refl kappa) IH).
Qed.

Theorem slm_slack_select : forall (rate : nat -> Real) (kappa A budget : Real),
  real_lt zero kappa -> real_lt kappa one ->
  real_le zero A -> real_lt zero budget ->
  (forall (n : nat) (eps : Real), real_lt zero eps ->
     real_le (rate n) (plus (mult (req_r_pow kappa n) A)
                       (mult (reqd_nat_to_R n) eps))) ->
  sigT (fun k : nat => real_lt (rate (Datatypes.S k)) budget).
Proof.
  intros rate kappa A budget Hk1 Hk2 HA Hbudget Hsl.
  assert (Hk0 : real_le zero kappa)
    by (exact (lt_le_iff zero kappa (inl Hk1))).
  assert (Hk2le : real_le kappa one)
    by (exact (lt_le_iff kappa one (inl Hk2))).
  assert (Hinv2pos : real_lt zero cf2_inv_two)
    by (exact (inv_pos_pos (plus one one) req_two_pos)).
  assert (HX0 : real_lt zero (mult cf2_inv_two budget))
    by (exact (mult_positive cf2_inv_two budget Hinv2pos Hbudget)).
  assert (HY0 : real_lt zero (mult cf2_inv_two (mult cf2_inv_two budget)))
    by (exact (mult_positive cf2_inv_two (mult cf2_inv_two budget)
                Hinv2pos HX0)).
  
  destruct (mix_k_select kappa A (mult cf2_inv_two budget) Hk1 Hk2 HA HX0)
    as [kg Hkg].
  
  assert (HkgI : real_lt (mult (req_r_pow kappa kg) A)
                    (mult cf2_inv_two budget)).
  { exact (req_lt_compat (mult (tv_rpow kappa kg) A)
             (mult (req_r_pow kappa kg) A)
             (mult cf2_inv_two budget) (mult cf2_inv_two budget)
             (req_mult_compat (tv_rpow kappa kg) (req_r_pow kappa kg) A A
                (req_sym _ _ (slm_rpow_tvpow kappa kg)) (req_refl A))
             (req_refl (mult cf2_inv_two budget))
             Hkg). }
  
  assert (Hshr : real_le (mult (req_r_pow kappa (Datatypes.S kg)) A)
                    (mult (req_r_pow kappa kg) A)).
  { exact (le_id_l (mult (mult kappa (req_r_pow kappa kg)) A)
             (mult kappa (mult (req_r_pow kappa kg) A))
             (mult (req_r_pow kappa kg) A)
             (req_sym _ _ (mult_assoc kappa (req_r_pow kappa kg) A))
             (cf2_le_mult_one kappa (mult (req_r_pow kappa kg) A)
                (slm_pow_mult_nonneg kappa A Hk0 Hk2le HA kg) Hk2le)). }
  assert (Hgeolt : real_lt (mult (req_r_pow kappa (Datatypes.S kg)) A)
                      (mult cf2_inv_two budget))
    by (exact (le_lt_trans _ _ _ Hshr HkgI)).

  assert (Heps : real_lt zero (mult (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                          (reqd_nat_to_R_pos kg))
                               (mult cf2_inv_two (mult cf2_inv_two budget))))
    by (exact (mult_positive (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                       (reqd_nat_to_R_pos kg))
                             (mult cf2_inv_two (mult cf2_inv_two budget))
                             (inv_pos_pos (reqd_nat_to_R (Datatypes.S kg))
                                          (reqd_nat_to_R_pos kg))
                             HY0)).
  assert (Hiter : real_le (rate (Datatypes.S kg))
                    (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                          (mult cf2_inv_two (mult cf2_inv_two budget)))).
  { exact (le_id_r (rate (Datatypes.S kg))
             (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                   (mult (reqd_nat_to_R (Datatypes.S kg))
                      (mult (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                     (reqd_nat_to_R_pos kg))
                            (mult cf2_inv_two (mult cf2_inv_two budget)))))
             (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
             (req_plus_compat
                (mult (req_r_pow kappa (Datatypes.S kg)) A)
                (mult (req_r_pow kappa (Datatypes.S kg)) A)
                (mult (reqd_nat_to_R (Datatypes.S kg))
                   (mult (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                  (reqd_nat_to_R_pos kg))
                         (mult cf2_inv_two (mult cf2_inv_two budget))))
                (mult cf2_inv_two (mult cf2_inv_two budget))
                (req_refl (mult (req_r_pow kappa (Datatypes.S kg)) A))
                (cf2_inv_cancel (mult cf2_inv_two (mult cf2_inv_two budget))
                   kg))
             (Hsl (Datatypes.S kg) _ Heps)). }
  
  assert (HYX : real_lt (mult cf2_inv_two (mult cf2_inv_two budget))
                   (mult cf2_inv_two budget)).
  { exact (lt_id_r (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult one (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             (cf2_mult_one_l (mult cf2_inv_two budget))
             (lt_mult_compat cf2_inv_two one (mult cf2_inv_two budget)
                HX0 cf2_inv2_lt_one)). }
  assert (Hcomb : real_lt (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                           (mult cf2_inv_two (mult cf2_inv_two budget)))
                     (plus (mult cf2_inv_two budget)
                           (mult cf2_inv_two budget))).
  { exact (cf2_lt_plus_compat_lt_le
             (mult (req_r_pow kappa (Datatypes.S kg)) A)
             (mult cf2_inv_two budget)
             (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             Hgeolt (lt_le_iff (mult cf2_inv_two (mult cf2_inv_two budget))
                        (mult cf2_inv_two budget) (inl HYX))). }
  exact (existT (fun k : nat => real_lt (rate (Datatypes.S k)) budget)
           kg
           (le_lt_trans (rate (Datatypes.S kg))
              (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                    (mult cf2_inv_two (mult cf2_inv_two budget)))
              budget Hiter
              (lt_id_r (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                             (mult cf2_inv_two (mult cf2_inv_two budget)))
                       (plus (mult cf2_inv_two budget)
                             (mult cf2_inv_two budget))
                       budget (cf2_two_inv_budget budget) Hcomb))).
Defined.

Corollary slm_slack_select_le :
  forall (rate : nat -> Real) (kappa A budget : Real),
  real_lt zero kappa -> real_lt kappa one ->
  real_le zero A -> real_lt zero budget ->
  (forall (n : nat) (eps : Real), real_lt zero eps ->
     real_le (rate n) (plus (mult (req_r_pow kappa n) A)
                       (mult (reqd_nat_to_R n) eps))) ->
  sigT (fun k : nat => real_le (rate (Datatypes.S k)) budget).
Proof.
  intros rate kappa A budget Hk1 Hk2 HA Hbudget Hsl.
  destruct (slm_slack_select rate kappa A budget Hk1 Hk2 HA Hbudget Hsl)
    as [k Hk].
  exact (existT (fun k : nat => real_le (rate (Datatypes.S k)) budget) k
           (lt_le_iff (rate (Datatypes.S k)) budget (inl Hk))).
Defined.

Lemma slm_omd_lt_one : real_lt cf2_omd one.
Proof.
  exact (lt_id_r cf2_omd (plus cf2_omd cf2_delta_star) one           (req_trans (plus cf2_omd cf2_delta_star)                      (plus cf2_delta_star cf2_omd) one                      (plus_comm cf2_omd cf2_delta_star)                      cf2_aux_ds_omd)           (igr_lt_plus_r cf2_omd cf2_delta_star cf2_ds_pos)).
Defined.

Theorem slm_cf2_mixing_full : forall budget : Real,
  real_lt zero budget ->
  sigT (fun k : nat =>
        real_lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget Hbudget.
  destruct (slm_slack_select
              (fun n : nat => cf2_tv (cf2_titer n cf2_mu0)
                                     (cf2_titer n cf2_nu0))
              cf2_omd (cf2_tv cf2_mu0 cf2_nu0) budget
              cf2_omd_pos slm_omd_lt_one cf2_tv_nonneg Hbudget
              cf2_tv_iter_mu0) as [k Hk].
  exact (existT (fun k : nat =>
            real_lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0))
                    budget)
           (Datatypes.S k) Hk).
Defined.

Corollary slm_cf2_le_of_full : forall (budget : Real) (k0 : nat),
  real_lt zero budget ->
  real_le (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
     (mult cf2_inv_two budget) ->
  sigT (fun k : nat =>
        real_lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget k0 Hbudget Hgeo.
  exact (slm_cf2_mixing_full budget Hbudget).
Defined.

Print Assumptions slm_pow_mult_nonneg.
Print Assumptions slm_slack_select.
Print Assumptions slm_slack_select_le.
Print Assumptions slm_omd_lt_one.
Print Assumptions slm_cf2_mixing_full.
Print Assumptions slm_cf2_le_of_full.
