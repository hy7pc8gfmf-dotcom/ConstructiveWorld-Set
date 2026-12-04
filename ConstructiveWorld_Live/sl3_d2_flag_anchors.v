(* ========================================================================= *)
(* Module   : sl3_d2_flag_anchors                                            *)
(* Mission. exact value pins for the finite binary flag carrier              *)
(*            sl3_bin_flag_body (sl3_d2_flag :119) at the composite slot     *)
(*            s = 17 and the two head sizes n = 3, 4: the boolean equation   *)
(*            pins sl3_bin_flag_body 17 3 = true and                         *)
(*            sl3_bin_flag_body 17 4 = true. Combined with the pointwise     *)
(*            agreement weld sl3_aj_flag_spec_at_17 (sl3_d2_flag :362) each  *)
(*            true pin yields the sharp flag face for all degrees up to      *)
(*            3n, extending the certified pair n = 1, 2 of sl3_d2_flag.      *)
(* Dependencies. sl3_d2_flag (binary carrier sl3_bin_flag_body, agreement    *)
(*            weld sl3_aj_flag_spec_at_17); its transitive closure           *)
(*            S02_CauchyComplete, piu_zz_gauss_pair, piu_zz_kernel_sum,      *)
(*            piu_zz_n2c_sigma_assembly; Stdlib QArith/ZArith/Arith/Lia/List.*)
(* References. NsepBudgetVerify.v (pin-block form: computed value pins with  *)
(*            transparent closure and a tail assumption audit); the sigma-17 *)
(*            pin shape of piu_zz_n2c_sigma_assembly.                        *)
(* Constructivity. both conclusion faces are boolean equation pins on        *)
(*            concrete numerals, discharged by vm_compute + reflexivity      *)
(*            (computation confined to the pins); zero axioms, zero          *)
(*            classical logic, zero admits, zero hypotheses; both proofs     *)
(*            close transparently with Defined; no generic lemma is consumed *)
(*            on the statement face, so the unit extracts cleanly.           *)
(* Build. coqc -native-compiler no -q -Q <tree root> ""                      *)
(*            sl3_d2_flag_anchors.v (Rocq 9.3.0).                            *)
(* ========================================================================= *)

From Stdlib Require Import QArith ZArith Arith Lia List.
Import ListNotations.
Require Import S02_CauchyComplete.
Require Import piu_zz_gauss_pair.
Require Import piu_zz_kernel_sum.
Require Import piu_zz_n2c_sigma_assembly.
Require Import sl3_d2_flag.

(* ============================================================ *)
(* Section A: slot-17 flag pins at n = 3 and n = 4.  Each pin is   *)
(* a closed boolean equation over concrete numerals; the Pascal-  *)
(* recursion carrier is evaluated by the reflective bytecode      *)
(* machine, so no transcription by hand and no side conditions.   *)
(* ============================================================ *)

Lemma sl3_bin_flag_n3 : sl3_bin_flag_body 17 3 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma sl3_bin_flag_n4 : sl3_bin_flag_body 17 4 = true.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section B: assumption audit (the two pins of this piece)       *)
(* ============================================================ *)

Print Assumptions sl3_bin_flag_n3.
Print Assumptions sl3_bin_flag_n4.
