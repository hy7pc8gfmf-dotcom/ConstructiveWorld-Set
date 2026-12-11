(* ========================================================================= *)
(* Module      : UpAblMetaEngine_mtl                                        *)
(* Mission.    mtl segment of the mxml mixing-and-refutation family: the    *)
(*             cf2 kernel row algebra at step one (sum2 split, row_alg     *)
(*             two-sided inverse, factor faces, kernel values on both     *)
(*             bool rows, one-step point masses), the TV collapse at       *)
(*             step one, and the machine refutation of the unmixed        *)
(*             lower-bound inference (mtl_refute_lower,                   *)
(*             mtl_no_mixing_refuted). Consumes external cf2_* faces      *)
(*             of UpReqConcFin2 and req_r_pow of UpReqAlgebra.            *)
(* Source.     ConstructiveWorld_Live/UpAblMetaEngine.v lines 5631-5987;     *)
(*             statement and proof bodies carried verbatim with all fixes.   *)
(* Dependencies. Stdlib List; S01_BaseRing through S15_TailFEPUp,           *)
(*             UpReqExpPos, UpAblZposReal, UpReqAlgebra, UpReqDist,          *)
(*             UpReqSampling, UpReqConcFin2; sibling leaves: none.          *)
(* References. cf2_kernel, cf2_Zrow(_pos), cf2_z, cf2_k_step, cf2_bs_abs,  *)
(*             cf2_sumf, cf2_tv*, cf2_mu0/nu0, cf2_omd*, cf2_ds_*,          *)
(*             cf2_inv_two, cf2_tv_sum_one (UpReqConcFin2); req_r_pow       *)
(*             (UpReqAlgebra); rsq_exp_pos_fn, epp_pos (UpReqSampling);     *)
(*             reqd_minus_compat (UpReqDist).                               *)
(* Constructivity. every Print Assumptions anchor is axiom-free: the       *)
(*             first mtl PA face (mtl_sum2) read Closed under the global  *)
(*             context in the r1 build log; the refutation theorems are   *)
(*             Set-carried Not faces over informative Defined algebra;    *)
(*             statement faces stay Set-carried.                           *)
(* Build.      rocq c -native-compiler no -Q <Live-tree> "" under the       *)
(*             thermal-guard wrapper; compilation is run by the main loop,  *)
(*             not by the leaf seat.                                        *)
(* ========================================================================= *)

(* ---- kernel row algebra at step one: machine refutation of the unmixed lower-bound inference ---- *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import UpReqExpPos.
Require Import UpAblZposReal.
From Stdlib Require Import List.
(* r7 fix (leaf seat): mtl_tv_one_zero's single nested exact term
   carried four mutually dependent evar slots on the eps-setoid real_eq
   family; elaboration exploded (rocqworker delta-CPU full burn, 900s+,
   zero output — probe rounds r2/r4b localized the burn to bullet 2). The
   bullet was re-expressed as explicit asserts HX/HZ/HJ with all req_trans
   slots filled; statements untouched. The added HJ leg recovers the
   req (cf2_sumf ...) symmetry the flat nesting left un-elaborated. *)
Import RealInterfaceEnhancedMod.
(* Environment-fidelity block (r2 fix): the stone elaborated this segment
   under its cumulative import set; the reduced sibling set let some name
   resolve differently and the kernel-row proofs ground indefinitely
   (rocqworker delta-CPU full burn, 34 min, zero output). The eleven
   modules below restore the stone's cumulative last-wins order; the
   segment block that follows re-imports its own four world modules
   last, exactly as in the stone. *)
Require Import UpRealLeB.
Require Import UpTempWindow.
Require Import UpAblAbsSumLeB.
Require Import UpReqAlgebra.
Require Import UpReqDist.
Require Import UpReqSampling.
Require Import UpTVDoeblin.
Require Import UpReqIterGeomRate.
Require Import UpReqConcFin2.
Require Import UpReqMixingTime.
Require Import UpReqMixLogE.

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
Require Import UpReqConcFin2.
Import RealInterfaceEnhancedMod.

Lemma mtl_mult_zero_l : forall a : Real, real_eq (mult zero a) zero.
Proof.
  intro a.
  apply (req_trans _ (mult a zero) zero).
  - exact (mult_comm zero a).
  - exact (mult_zero a).
Defined.

Lemma mtl_sum2 : forall g : bool -> Real,
  real_eq (cf2_sumf g) (plus (g true) (g false)).
Proof.
  intro g.
  apply (req_trans _ (plus (g true) (plus (g false) zero)) _).
  - exact (req_refl (plus (g true) (plus (g false) zero))).
  - exact (req_plus_compat (g true) (g true) (plus (g false) zero) (g false)
             (req_refl (g true)) (plus_zero (g false))).
Defined.

Lemma mtl_row_alg : forall (f : Real) (Hf : real_lt zero f),
  real_eq (mult f (inv_pos (plus f f) (plus_positive f f Hf Hf))) cf2_inv_two.
Proof.
  intros f Hf.
  apply (req_trans _
           (mult f (mult (inv_pos f Hf) (inv_pos (plus one one) req_two_pos)))
           cf2_inv_two).
  - apply (req_mult_compat f f _ _ (req_refl f)).
    apply (req_trans _
             (inv_pos (mult f (plus one one))
                      (mult_positive f (plus one one) Hf req_two_pos)) _).
    + apply (inv_pos_ext (plus f f) (mult f (plus one one))
               (plus_positive f f Hf Hf)
               (mult_positive f (plus one one) Hf req_two_pos)).
      apply (req_sym _ _).
      apply (req_trans _ (mult (plus one one) f) _).
      * exact (mult_comm f (plus one one)).
      * exact (req_two_mult f).
    + exact (req_inv_pos_mult_distr f (plus one one) Hf req_two_pos).
  - apply (req_trans _
             (mult (mult f (inv_pos f Hf))
                   (inv_pos (plus one one) req_two_pos)) _).
    + exact (mult_assoc f (inv_pos f Hf) (inv_pos (plus one one) req_two_pos)).
    + apply (req_trans _
               (mult one (inv_pos (plus one one) req_two_pos)) cf2_inv_two).
      * apply (req_mult_compat _ _ _ _).
        -- exact (inv_pos_correct f Hf).
        -- exact (req_refl (inv_pos (plus one one) req_two_pos)).
      * exact (req_mult_one_l (inv_pos (plus one one) req_two_pos)).
Qed.

Definition mtl_fac_t : Real :=
  rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos) one).

Definition mtl_fac_f : Real :=
  rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos) (opp one)).

Lemma mtl_fac_t_pos : real_lt zero mtl_fac_t.
Proof. exact (epp_pos (mult (inv_pos cf2_temp cf2_temp_pos) one)). Defined.

Lemma mtl_fac_f_pos : real_lt zero mtl_fac_f.
Proof. exact (epp_pos (mult (inv_pos cf2_temp cf2_temp_pos) (opp one))). Defined.

Lemma mtl_kernel_val_t : forall s' : bool, real_eq (cf2_kernel true s') cf2_inv_two.
Proof.
  intro s'.
  apply (req_trans _
           (mult mtl_fac_t
              (inv_pos (plus mtl_fac_t mtl_fac_t)
                 (plus_positive mtl_fac_t mtl_fac_t
                    mtl_fac_t_pos mtl_fac_t_pos)))
           cf2_inv_two).
  - apply (req_mult_compat _ _ _ _ (req_refl _)).
    apply (inv_pos_ext (cf2_Zrow true) (plus mtl_fac_t mtl_fac_t)
             (cf2_Zrow_pos true)
             (plus_positive mtl_fac_t mtl_fac_t
                mtl_fac_t_pos mtl_fac_t_pos)).
    apply (req_trans _
             (plus (rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                      (cf2_z true true)))
                   (rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                      (cf2_z true false)))) _).
    + exact (mtl_sum2 (fun s0 : bool =>
                rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                   (cf2_z true s0)))).
    + exact (req_plus_compat _ _ _ _ (req_refl _) (req_refl _)).
  - exact (mtl_row_alg mtl_fac_t mtl_fac_t_pos).
Qed.

Lemma mtl_kernel_val_f : forall s' : bool, real_eq (cf2_kernel false s') cf2_inv_two.
Proof.
  intro s'.
  apply (req_trans _
           (mult mtl_fac_f
              (inv_pos (plus mtl_fac_f mtl_fac_f)
                 (plus_positive mtl_fac_f mtl_fac_f
                    mtl_fac_f_pos mtl_fac_f_pos)))
           cf2_inv_two).
  - apply (req_mult_compat _ _ _ _ (req_refl _)).
    apply (inv_pos_ext (cf2_Zrow false) (plus mtl_fac_f mtl_fac_f)
             (cf2_Zrow_pos false)
             (plus_positive mtl_fac_f mtl_fac_f
                mtl_fac_f_pos mtl_fac_f_pos)).
    apply (req_trans _
             (plus (rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                      (cf2_z false true)))
                   (rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                      (cf2_z false false)))) _).
    + exact (mtl_sum2 (fun s0 : bool =>
                rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                   (cf2_z false s0)))).
    + exact (req_plus_compat _ _ _ _ (req_refl _) (req_refl _)).
  - exact (mtl_row_alg mtl_fac_f mtl_fac_f_pos).
Qed.

Lemma mtl_pt_t : forall s' : bool, real_eq (cf2_k_step cf2_mu0 s') cf2_inv_two.
Proof.
  intro s'.
  apply (req_trans _
           (plus (mult (cf2_mu0 true) (cf2_kernel true s'))
                 (plus (mult (cf2_mu0 false) (cf2_kernel false s')) zero))
           cf2_inv_two).
  - exact (req_refl _).
  - apply (req_trans _
             (plus (cf2_kernel true s') (plus zero zero)) _).
    + exact (req_plus_compat _ _ _ _
               (req_mult_one_l (cf2_kernel true s'))
               (req_plus_compat _ _ _ _
                  (mtl_mult_zero_l (cf2_kernel false s')) (req_refl zero))).
    + apply (req_trans _ (plus (cf2_kernel true s') zero) _).
      * exact (req_plus_compat _ _ _ _ (req_refl _) (plus_zero zero)).
      * apply (req_trans _ (cf2_kernel true s') cf2_inv_two).
        -- exact (plus_zero (cf2_kernel true s')).
        -- exact (mtl_kernel_val_t s').
Defined.

Lemma mtl_pt_n : forall s' : bool, real_eq (cf2_k_step cf2_nu0 s') cf2_inv_two.
Proof.
  intro s'.
  apply (req_trans _
           (plus (mult (cf2_nu0 true) (cf2_kernel true s'))
                 (plus (mult (cf2_nu0 false) (cf2_kernel false s')) zero))
           cf2_inv_two).
  - exact (req_refl _).
  - apply (req_trans _
             (plus zero (plus (cf2_kernel false s') zero)) _).
    + exact (req_plus_compat _ _ _ _
               (mtl_mult_zero_l (cf2_kernel true s'))
               (req_plus_compat _ _ _ _
                  (req_mult_one_l (cf2_kernel false s'))
                  (req_refl zero))).
    + apply (req_trans _ (plus (cf2_kernel false s') zero) _).
      * exact (req_plus_zero_l (plus (cf2_kernel false s') zero)).
      * apply (req_trans _ (cf2_kernel false s') cf2_inv_two).
        -- exact (plus_zero (cf2_kernel false s')).
        -- exact (mtl_kernel_val_f s').
Defined.

Lemma mtl_t1_t : forall s' : bool, real_eq (cf2_titer 1%nat cf2_mu0 s') cf2_inv_two.
Proof. intro s'. exact (mtl_pt_t s'). Defined.

Lemma mtl_t1_n : forall s' : bool, real_eq (cf2_titer 1%nat cf2_nu0 s') cf2_inv_two.
Proof. intro s'. exact (mtl_pt_n s'). Defined.

Lemma mtl_pt_abs : forall s : bool,
  real_eq (abs (req_minus (cf2_titer 1%nat cf2_mu0 s) (cf2_titer 1%nat cf2_nu0 s)))
      zero.
Proof.
  intro s.
  assert (Hd : real_eq (req_minus (cf2_titer 1%nat cf2_mu0 s)
                              (cf2_titer 1%nat cf2_nu0 s)) zero).
  { apply (req_trans _ (req_minus cf2_inv_two cf2_inv_two) zero).
    - exact (reqd_minus_compat _ _ _ _ (mtl_t1_t s) (mtl_t1_n s)).
    - exact (plus_opp cf2_inv_two). }
  apply (req_trans _
             (req_minus (cf2_titer 1%nat cf2_mu0 s)
                        (cf2_titer 1%nat cf2_nu0 s)) zero).
  - exact (cf2_bs_abs _ (lt_le_iff _ _ (inr (req_sym _ _ Hd)))).
  - exact Hd.
Qed.

Lemma mtl_tv_one_zero :
  real_eq (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0)) zero.
Proof.
  apply (req_trans _
           (mult cf2_inv_two
              (cf2_sumf (fun s : bool =>
                   abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                  (cf2_titer 1%nat cf2_nu0 s)))))
           zero).
  - exact (req_refl (mult cf2_inv_two
                (cf2_sumf (fun s : bool =>
                     abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                    (cf2_titer 1%nat cf2_nu0 s)))))).
  - assert (HX : real_eq
                   (cf2_sumf (fun s : bool =>
                        abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                       (cf2_titer 1%nat cf2_nu0 s))))
                   zero).
    { exact (req_trans
               (cf2_sumf (fun s : bool =>
                    abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                   (cf2_titer 1%nat cf2_nu0 s))))
               (plus (abs (req_minus (cf2_titer 1%nat cf2_mu0 true)
                                  (cf2_titer 1%nat cf2_nu0 true)))
                  (abs (req_minus (cf2_titer 1%nat cf2_mu0 false)
                                  (cf2_titer 1%nat cf2_nu0 false))))
               zero
               (mtl_sum2 (fun s : bool =>
                    abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                   (cf2_titer 1%nat cf2_nu0 s))))
               (req_trans
                  (plus (abs (req_minus (cf2_titer 1%nat cf2_mu0 true)
                                     (cf2_titer 1%nat cf2_nu0 true)))
                     (abs (req_minus (cf2_titer 1%nat cf2_mu0 false)
                                     (cf2_titer 1%nat cf2_nu0 false))))
                  (plus zero zero)
                  zero
                  (req_plus_compat
                     (abs (req_minus (cf2_titer 1%nat cf2_mu0 true)
                                 (cf2_titer 1%nat cf2_nu0 true)))
                     zero
                     (abs (req_minus (cf2_titer 1%nat cf2_mu0 false)
                                 (cf2_titer 1%nat cf2_nu0 false)))
                     zero
                     (mtl_pt_abs true) (mtl_pt_abs false))
                  (req_plus_zero_l zero))). }
    assert (HZ : real_eq (cf2_sumf (fun _ : bool => zero)) zero).
    { exact (req_trans (cf2_sumf (fun _ : bool => zero))
               (plus zero zero) zero
               (mtl_sum2 (fun _ : bool => zero))
               (req_plus_zero_l zero)). }
    assert (HJ : real_eq
                   (cf2_sumf (fun s : bool =>
                        abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                       (cf2_titer 1%nat cf2_nu0 s))))
                   (cf2_sumf (fun _ : bool => zero))).
    { exact (req_trans
               (cf2_sumf (fun s : bool =>
                    abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                   (cf2_titer 1%nat cf2_nu0 s))))
               zero
               (cf2_sumf (fun _ : bool => zero))
               HX
               (req_sym (cf2_sumf (fun _ : bool => zero)) zero HZ)). }
    exact (req_trans
             (mult cf2_inv_two
                (cf2_sumf (fun s : bool =>
                     abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                    (cf2_titer 1%nat cf2_nu0 s)))))
             (mult cf2_inv_two (cf2_sumf (fun _ : bool => zero)))
             zero
             (req_mult_compat cf2_inv_two cf2_inv_two
                (cf2_sumf (fun s : bool =>
                     abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                    (cf2_titer 1%nat cf2_nu0 s))))
                (cf2_sumf (fun _ : bool => zero))
                (req_refl cf2_inv_two) HJ)
             (req_trans
                (mult cf2_inv_two (cf2_sumf (fun _ : bool => zero)))
                (mult cf2_inv_two zero)
                zero
                (req_mult_compat cf2_inv_two cf2_inv_two
                   (cf2_sumf (fun _ : bool => zero)) zero
                   (req_refl cf2_inv_two) HZ)
                (mult_zero cf2_inv_two))).
Defined.

Lemma mtl_tv0_one : real_eq (cf2_tv cf2_mu0 cf2_nu0) one.
Proof.
  apply (req_trans _ (mult cf2_inv_two (plus one one)) one).
  - exact (req_mult_compat cf2_inv_two cf2_inv_two
             (cf2_sumf (fun s : bool =>
                  abs (req_minus (cf2_mu0 s) (cf2_nu0 s))))
             (plus one one) (req_refl cf2_inv_two) cf2_tv_sum_one).
  - apply (req_trans _ (mult (plus one one) cf2_inv_two) one).
    + exact (mult_comm cf2_inv_two (plus one one)).
    + exact (inv_pos_correct (plus one one) req_two_pos).
Defined.

Lemma mtl_rpow1_omd : real_eq (req_r_pow cf2_omd 1%nat) cf2_omd.
Proof.
  apply (req_trans _ (mult cf2_omd (req_r_pow cf2_omd 0%nat)) cf2_omd).
  - exact (req_refl _).
  - exact (req_mult_one_r cf2_omd).
Defined.

Definition mtl_W : Real :=
  mult (req_r_pow cf2_omd 1%nat) (cf2_tv cf2_mu0 cf2_nu0).

Lemma mtl_W_omd : real_eq mtl_W cf2_omd.
Proof.
  apply (req_trans _ (mult cf2_omd one) cf2_omd).
  - exact (req_mult_compat _ _ _ _ mtl_rpow1_omd mtl_tv0_one).
  - exact (req_mult_one_r cf2_omd).
Defined.

Lemma mtl_W_pos : real_lt zero mtl_W.
Proof.
  exact (mult_positive _ _
           (lt_id_r zero cf2_omd (req_r_pow cf2_omd 1%nat)
              (req_sym _ _ mtl_rpow1_omd) cf2_omd_pos)
           cf2_tv_pos).
Defined.

Lemma mtl_B_lt_W : real_lt (mult cf2_delta_star mtl_W) mtl_W.
Proof.
  exact (lt_id_r (mult cf2_delta_star mtl_W) (mult one mtl_W) mtl_W
           (req_mult_one_l mtl_W)
           (lt_mult_compat cf2_delta_star one mtl_W mtl_W_pos cf2_ds_lt_one)).
Defined.

Lemma mtl_B_pos : real_lt zero (mult cf2_delta_star mtl_W).
Proof.
  exact (mult_positive cf2_delta_star mtl_W cf2_ds_pos mtl_W_pos).
Defined.

Theorem mtl_refute_lower :
  Not (real_le (mult (req_r_pow cf2_omd 1%nat) (cf2_tv cf2_mu0 cf2_nu0))
          (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))).
Proof.
  intro H.
  assert (Hle0 : le mtl_W zero).
  { apply (le_trans mtl_W
              (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0)) zero).
    - exact (le_id_l mtl_W
               (mult (req_r_pow cf2_omd 1%nat) (cf2_tv cf2_mu0 cf2_nu0))
               (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))
               (req_refl (mult (req_r_pow cf2_omd 1%nat)
                               (cf2_tv cf2_mu0 cf2_nu0))) H).
    - exact (le_id_r
               (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))
               zero zero (req_refl zero)
               (le_id_r
                  (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))
                  (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))
                  zero mtl_tv_one_zero
                  (le_refl
                     (cf2_tv (cf2_titer 1%nat cf2_mu0)
                             (cf2_titer 1%nat cf2_nu0))))).
  }
  apply (lt_irrefl zero).
  exact (lt_id_r zero cf2_omd zero
           (le_antisym cf2_omd zero
              (le_trans cf2_omd mtl_W zero
                 (le_id_l cf2_omd mtl_W mtl_W
                    (req_sym _ _ mtl_W_omd) (le_refl mtl_W))
                 Hle0)
              (lt_le_iff zero cf2_omd (inl cf2_omd_pos)))
           cf2_omd_pos).
Defined.

Theorem mtl_no_mixing_refuted :
  Not (forall (n : nat) (B : Real),
    real_lt B (mult (req_r_pow cf2_omd n) (cf2_tv cf2_mu0 cf2_nu0)) ->
    real_lt B (cf2_tv (cf2_titer n cf2_mu0) (cf2_titer n cf2_nu0))).
Proof.
  intro H.
  assert (Hc : lt (mult cf2_delta_star mtl_W)
                  (cf2_tv (cf2_titer 1%nat cf2_mu0)
                          (cf2_titer 1%nat cf2_nu0))).
  { exact (H 1%nat (mult cf2_delta_star mtl_W) mtl_B_lt_W). }
  apply (lt_irrefl zero).
  exact (lt_trans zero (mult cf2_delta_star mtl_W) zero
           mtl_B_pos (lt_id_r _ _ zero mtl_tv_one_zero Hc)).
Defined.

Print Assumptions mtl_sum2.
Print Assumptions mtl_row_alg.
Print Assumptions mtl_kernel_val_t.
Print Assumptions mtl_kernel_val_f.
Print Assumptions mtl_pt_t.
Print Assumptions mtl_pt_n.
Print Assumptions mtl_tv_one_zero.
Print Assumptions mtl_tv0_one.
Print Assumptions mtl_W_omd.
Print Assumptions mtl_B_lt_W.
Print Assumptions mtl_refute_lower.
Print Assumptions mtl_no_mixing_refuted.
