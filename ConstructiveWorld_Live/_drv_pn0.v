(* ========================================================================= *)
(* Mission:        Verification driver for the carrier conversion toolbox:   *)
(*                 loads C0_SetOrderQ and pn0_carrier_toolbox, checks the    *)
(*                 type of every delivered definition and lemma, closes one  *)
(*                 small-value vm_compute certificate per delivered family   *)
(*                 member group (two per family), and prints the axiom       *)
(*                 audit of every toolbox lemma.                             *)
(* Dependencies:   Rocq Stdlib, C0_SetOrderQ, pn0_carrier_toolbox.           *)
(* References:     Boolean-reflection methodology; stdlib QArith carrier     *)
(*                 definitions.                                              *)
(* Constructivity: Zero assumption imports expected on every audit (literal output       *)
(*                 Closed under the global context); the vm_compute         *)
(*                 certificates run on closed Q and N terms only, all       *)
(*                 intermediate values below the 10^4 unit-nat fuel line.   *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" _drv_pn0.v                                        *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Lia.
Require Import C0_SetOrderQ pn0_carrier_toolbox.

(* ------------------------------------------------------------------------- *)
(* 1. Signature Checks: Carriers and Definitions                            *)
(* ------------------------------------------------------------------------- *)

Check BoolEq.
Check booleq_refl.
Check QleS.
Check QltS.
Check QeqS.
Check NleS.
Check NltS.
Check NeqS.
Check QneS.
Check injN.
Check bpw.
Check Qpow_N.

(* ------------------------------------------------------------------------- *)
(* 2. Signature Checks: Boolean-Criteria Primitives and QleS/QeqS/QltS      *)
(* ------------------------------------------------------------------------- *)

Check ctb_Qle_eqb.
Check ctb_eqb_Qle.
Check ctb_Qeq_eqb.
Check ctb_eqb_Qeq.
Check ctb_qles_intro.
Check ctb_qles_elim.
Check ctb_qeqs_intro.
Check ctb_qeqs_elim.
Check ctb_qlts_intro.
Check ctb_qlts_elim.
Check ctb_qlts_leb_false.
Check ctb_leb_false_qlts.
Check ctb_qles_leb_true.
Check ctb_leb_true_qles.
Check ctb_qeqs_eqb_true.
Check ctb_eqb_true_qeqs.
Check ctb_qeqs_num_den.
Check ctb_num_den_qeqs.

(* ------------------------------------------------------------------------- *)
(* 3. Signature Checks: NleS / NltS / NeqS Family                           *)
(* ------------------------------------------------------------------------- *)

Check ctb_nles_intro.
Check ctb_nles_elim.
Check ctb_nlt_intro.
Check ctb_nlt_elim.
Check ctb_neq_intro.
Check ctb_neq_elim.
Check ctb_nles_leb.
Check ctb_leb_nles.
Check ctb_nlt_ltb.
Check ctb_ltb_nlt.
Check ctb_leb_false_nlt.
Check ctb_ltb_false_nles.
Check ctb_nles_refl.
Check ctb_neq_refl.

(* ------------------------------------------------------------------------- *)
(* 4. Signature Checks: BoolEq Reflection and QneS / Q Inverse Family       *)
(* ------------------------------------------------------------------------- *)

Check ctb_booleq_to_eq.
Check ctb_eq_to_booleq.
Check ctb_qnes_intro.
Check ctb_qnes_elim.
Check ctb_ne_qnes.
Check ctb_qnes_ne.
Check ctb_qdiv_is_qinv.
Check ctb_qinv_linv.
Check ctb_qinv_rinv.
Check ctb_qinv_split_prod.
Check ctb_qinv_split_prod_sym.
Check ctb_qmul_eq0_l.
Check ctb_qmul_eq0_r.
Check ctb_qmul_nz.
Check ctb_qinv_rinv_prod.

(* ------------------------------------------------------------------------- *)
(* 5. Signature Checks: injN Family                                         *)
(* ------------------------------------------------------------------------- *)

Check ctb_injN_num.
Check ctb_injN_den.
Check ctb_injN_inj.
Check ctb_injN_eq_z.
Check ctb_injN_eq_inj.
Check ctb_injN_le_intro.
Check ctb_injN_le_elim.
Check ctb_injN_nonneg.
Check ctb_injN_0.
Check ctb_injN_1.
Check ctb_injN_pos_intro.
Check ctb_injN_ge1_intro.
Check ctb_injN_add.
Check ctb_injN_sub_eq.

(* ------------------------------------------------------------------------- *)
(* 6. Signature Checks: Qpow_N and bpw Families                             *)
(* ------------------------------------------------------------------------- *)

Check ctb_Qpow_N_add.
Check ctb_Qpow_N_mono.
Check ctb_bpw_eq_injN_pow.
Check ctb_bpw_Qpow_N.
Check ctb_Qpow_N_injN_pow.
Check ctb_bpw_ge1.
Check ctb_bpw_pos.
Check ctb_bpw_nz.
Check ctb_bpw_mono.
Check ctb_bpw_0.
Check ctb_bpw_add.
Check ctb_bpw_succ.

(* ------------------------------------------------------------------------- *)
(* 7. Numeric Certificates: Two Small Values per Family                     *)
(*                                                                           *)
(* Each certificate closes by vm_compute on a closed term; reflexivity      *)
(* certifies the computed boolean.                                          *)
(* ------------------------------------------------------------------------- *)

(* Family 1: NleS / NltS order reflection on small numerals. *)
Lemma drv_n1 : NleS (3%N + 4%N) 8%N.
Proof. vm_compute. reflexivity. Defined.

Lemma drv_n2 : NltS (2%N * 5%N) 11%N.
Proof. vm_compute. reflexivity. Defined.

(* Family 2: injN addition and predecessor pins. *)
Lemma drv_i1 : QeqS (injN (3%N + 4%N)) (injN 3%N + injN 4%N).
Proof. vm_compute. reflexivity. Defined.

Lemma drv_i2 : QeqS (injN (6%N - 1)%N) (injN 6%N - 1).
Proof. vm_compute. reflexivity. Defined.

(* Family 3: QleS and QeqS carrier certificates on small rationals. *)
Lemma drv_q1 : QleS (3#7) (1#2).
Proof. vm_compute. reflexivity. Defined.

Lemma drv_q2 : QeqS ((1#2) * (1#3)) (1#6).
Proof. vm_compute. reflexivity. Defined.

(* Family 4: inverse cancellation and product-denominator splitting. *)
Lemma drv_v1 : QeqS ((1 / (2#3)) * (2#3)) 1.
Proof. vm_compute. reflexivity. Defined.

Lemma drv_v2 : QeqS (1 / ((2#3) * (3#5))) ((1 / (2#3)) * (1 / (3#5))).
Proof. vm_compute. reflexivity. Defined.

(* Family 5: Qpow_N exponent addition and base monotonicity. *)
Lemma drv_p1 : QeqS (Qpow_N (3#2) (2%N + 3%N))
                    (Qpow_N (3#2) 2%N * Qpow_N (3#2) 3%N).
Proof. vm_compute. reflexivity. Defined.

Lemma drv_p2 : QleS (Qpow_N (2#3) 4%N) (Qpow_N (3#2) 4%N).
Proof. vm_compute. reflexivity. Defined.

(* Family 6: bpw exponent arithmetic and the BoolEq reflection. *)
Lemma drv_b1 : QeqS (bpw 10%N 3%N) (bpw 10%N 1%N * bpw 10%N 2%N).
Proof. vm_compute. reflexivity. Defined.

Lemma drv_e1 : BoolEq (negb (Qle_bool (7#2) (3#1))) true.
Proof. vm_compute. reflexivity. Defined.

(* Printed faces of two certificates: the comparison booleans themselves. *)
Eval vm_compute in (Qeq_bool ((1 / (2#3)) * (2#3)) 1).
Eval vm_compute in (Qeq_bool (bpw 10%N 3%N) (bpw 10%N 1%N * bpw 10%N 2%N)).

(* ------------------------------------------------------------------------- *)
(* 8. Assumption Audit: Every Toolbox Lemma                                 *)
(* ------------------------------------------------------------------------- *)

Print Assumptions ctb_Qle_eqb.
Print Assumptions ctb_eqb_Qle.
Print Assumptions ctb_Qeq_eqb.
Print Assumptions ctb_eqb_Qeq.
Print Assumptions ctb_qles_intro.
Print Assumptions ctb_qles_elim.
Print Assumptions ctb_qeqs_intro.
Print Assumptions ctb_qeqs_elim.
Print Assumptions ctb_qlts_intro.
Print Assumptions ctb_qlts_elim.
Print Assumptions ctb_qlts_leb_false.
Print Assumptions ctb_leb_false_qlts.
Print Assumptions ctb_qles_leb_true.
Print Assumptions ctb_leb_true_qles.
Print Assumptions ctb_qeqs_eqb_true.
Print Assumptions ctb_eqb_true_qeqs.
Print Assumptions ctb_qeqs_num_den.
Print Assumptions ctb_num_den_qeqs.
Print Assumptions ctb_nles_intro.
Print Assumptions ctb_nles_elim.
Print Assumptions ctb_nlt_intro.
Print Assumptions ctb_nlt_elim.
Print Assumptions ctb_neq_intro.
Print Assumptions ctb_neq_elim.
Print Assumptions ctb_nles_leb.
Print Assumptions ctb_leb_nles.
Print Assumptions ctb_nlt_ltb.
Print Assumptions ctb_ltb_nlt.
Print Assumptions ctb_leb_false_nlt.
Print Assumptions ctb_ltb_false_nles.
Print Assumptions ctb_nles_refl.
Print Assumptions ctb_neq_refl.
Print Assumptions ctb_booleq_to_eq.
Print Assumptions ctb_eq_to_booleq.
Print Assumptions ctb_qnes_intro.
Print Assumptions ctb_qnes_elim.
Print Assumptions ctb_ne_qnes.
Print Assumptions ctb_qnes_ne.
Print Assumptions ctb_qdiv_is_qinv.
Print Assumptions ctb_qinv_linv.
Print Assumptions ctb_qinv_rinv.
Print Assumptions ctb_qinv_split_prod.
Print Assumptions ctb_qinv_split_prod_sym.
Print Assumptions ctb_qmul_eq0_l.
Print Assumptions ctb_qmul_eq0_r.
Print Assumptions ctb_qmul_nz.
Print Assumptions ctb_qinv_rinv_prod.
Print Assumptions ctb_injN_num.
Print Assumptions ctb_injN_den.
Print Assumptions ctb_injN_inj.
Print Assumptions ctb_injN_eq_z.
Print Assumptions ctb_injN_eq_inj.
Print Assumptions ctb_injN_le_intro.
Print Assumptions ctb_injN_le_elim.
Print Assumptions ctb_injN_nonneg.
Print Assumptions ctb_injN_0.
Print Assumptions ctb_injN_1.
Print Assumptions ctb_injN_pos_intro.
Print Assumptions ctb_injN_ge1_intro.
Print Assumptions ctb_injN_add.
Print Assumptions ctb_injN_sub_eq.
Print Assumptions ctb_Qpow_N_add.
Print Assumptions ctb_Qpow_N_mono.
Print Assumptions ctb_bpw_eq_injN_pow.
Print Assumptions ctb_bpw_Qpow_N.
Print Assumptions ctb_Qpow_N_injN_pow.
Print Assumptions ctb_bpw_ge1.
Print Assumptions ctb_bpw_pos.
Print Assumptions ctb_bpw_nz.
Print Assumptions ctb_bpw_mono.
Print Assumptions ctb_bpw_0.
Print Assumptions ctb_bpw_add.
Print Assumptions ctb_bpw_succ.
Print Assumptions drv_n1.
Print Assumptions drv_n2.
Print Assumptions drv_i1.
Print Assumptions drv_i2.
Print Assumptions drv_q1.
Print Assumptions drv_q2.
Print Assumptions drv_v1.
Print Assumptions drv_v2.
Print Assumptions drv_p1.
Print Assumptions drv_p2.
Print Assumptions drv_b1.
Print Assumptions drv_e1.
