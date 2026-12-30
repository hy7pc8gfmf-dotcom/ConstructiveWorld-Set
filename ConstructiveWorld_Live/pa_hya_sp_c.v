(* ========================================================================= *)
(* pa_hya_sp_c.v - audit driver of batch SETCI-RSI-W4CLEAN-001.              *)
(*                                                                           *)
(* Mission. Kernel closure audit over the exported faces of module hya_sp_c: *)
(*   59 Print Assumptions commands cover 59 faces, and the battery confirms  *)
(*   every report reads Closed under the global context.                     *)
(* Dependencies. Module hya_sp_c from the W4 sandbox pool, loaded by the     *)
(*   single Require line below; the driver adds no other import surface.     *)
(* Constructivity. The driver states no face and proves no face of its own;  *)
(*   it introduces no assumption premise and no classical import. Any closure *)
(*   debt it reports belongs to the audited module.                          *)
(* Build. Compile with the W4 battery cell (born-compile gate, 900 s cap,    *)
(*   thermal wrapper) or directly with Rocq 9.3 coqc over the sandbox pool   *)
(*   mapping.                                                                *)
(* References. W4 shared brief md5 09efead3f173ac4000368e4d75700ac1; redline *)
(*   and register canon md5 74c467e105bae2afa3717b8bc082c736; constructive   *)
(*   casting card md5 a6f339d9561f5d2352f3462ece645577.                      *)
(* ========================================================================= *)
Require Import hya_sp_c.
Print Assumptions D1.
Print Assumptions D4.
Print Assumptions D5.
Print Assumptions D6.
Print Assumptions D_odd.
Print Assumptions p_bbp.
Print Assumptions M.
Print Assumptions dodd_0.
Print Assumptions dodd_1.
Print Assumptions pbbp_0.
Print Assumptions pbbp_1.
Print Assumptions pbbp_2.
Print Assumptions M_expand.
Print Assumptions W.
Print Assumptions M_split.
Print Assumptions root_divides.
Print Assumptions abs_ge1.
Print Assumptions sq_le_cube.
Print Assumptions one_le_cube.
Print Assumptions x_le_cube.
Print Assumptions cnum.
Print Assumptions cden.
Print Assumptions cnum_nonneg.
Print Assumptions cden_pos.
Print Assumptions cauchy_core.
Print Assumptions cauchy_mul.
Print Assumptions cauchy_bound.
Print Assumptions zseq_In.
Print Assumptions sweepb_gen.
Print Assumptions sweepb_gen_sound.
Print Assumptions lfsf.
Print Assumptions linformR.
Print Assumptions linformR_eq.
Print Assumptions UA1.
Print Assumptions UB1.
Print Assumptions u1_rs_val_19_24.
Print Assumptions u1_rs_val_160_204.
Print Assumptions u1_m_val_1.
Print Assumptions u1_naive_identity_fails_a.
Print Assumptions u1_naive_identity_fails_b.
Print Assumptions UA7.
Print Assumptions UB7.
Print Assumptions ftA.
Print Assumptions ftB.
Print Assumptions cross_tA_7.
Print Assumptions cross_tB_7.
Print Assumptions ua7_nz.
Print Assumptions c0_7.
Print Assumptions m0_7_lit.
Print Assumptions M_7_0.
Print Assumptions cb_7.
Print Assumptions sweep_len_7.
Print Assumptions sweepb_7_true.
Print Assumptions M_7_nz.
Print Assumptions root_div_7.
Print Assumptions linformR_nz_nat_gen.
Print Assumptions linformR_nz_z_gen.
Print Assumptions linform_7_nz_nat.
Print Assumptions linform_7_nz_z.
