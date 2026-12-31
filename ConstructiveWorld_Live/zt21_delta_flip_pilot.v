(* zt21_delta_flip_pilot.v - BITES-landing-batch-01 bite A: the delta sign-flip pilot. *)
(* Mission. On the zt21_hesc_narrowed carrier, vm_compute-bite the sign flip of   *)
(*   zt21_sl4_delta across rows 9/10: zt21_sl4_delta 9 > 0 and zt21_sl4_delta 10  *)
(*   < 0 (Z.compare form), plus digit-exact frozen-value equality bites D(9) and  *)
(*   D(10) against the values frozen in the r1wire2 sandbox logs/                 *)
(*   libre_signflip.out:228-229.  This is the table-domain front half of truth-5  *)
(*   "the flip seat is the nlo div2 core": the delta sign flips exactly between   *)
(*   row 9 (Gt) and row 10 (Lt).  Table-domain bites only; no forall-n claim is   *)
(*   made or implied (the forall-n supply stays the registered UNDELIVERED debt). *)
(* Dependencies. zt21_hesc_narrowed: zt21_sl4_delta (:136-137) over the frozen    *)
(*   channels zt21_g1_A_tab (:112) / zt21_g1_B_tab (:122), and the Set-carried    *)
(*   Id face zt21_Id (:77-78); Stdlib ZArith.  Form B single root -Q src ''; the  *)
(*   closure .vo set is pre-laid in this sandbox (zt21_hesc_narrowed.vo present,  *)
(*   head-8 magic 436f7121000160bc re-verified first-hand on this machine).       *)
(* References. Batch BITES-landing-batch-01 (bite A of three; per-seat scratch).  *)
(*   Frozen log in the r1wire2 sandbox logs/libre_signflip.out:228-229 (lines     *)
(*   verified digit-exact by scratch/flipbiteA_verify.py, rc=0, and scratch/      *)
(*   scan_verify.py, rc=0).  RECIPE.md of the R1WIRE recipe batch (Form B         *)
(*   single root, rc-after-redirect law, magic pin).                              *)
(* Constructivity. Zero axioms, zero admitted, zero premise fabrication.  The     *)
(*   statement face is Set-carried: every bite is zt21_Id over a bool face        *)
(*   (Z.ltb for the sign bites, Z.eqb for the frozen-equality bites); no          *)
(*   Prop-sorted statement is registered.  Each vm_compute bite binds its delta   *)
(*   once via a single shared let and is segmented one Example per bite.          *)
(*   Certificates Qed-sealed; Print Assumptions per bite at the tail.             *)
(* Build. coqc -q -Q <sandbox>/src "" zt21_delta_flip_pilot.v (Rocq 9.3.0,        *)
(*   Form B single root, cpu_guard_v3 -CoreN 3 wrapped, single-shot cap 1500s).   *)

From Stdlib Require Import ZArith.ZArith.
Require Import zt21_hesc_narrowed.

(* Frozen sign-flip values, digit-exact: D(9) and D(10) as frozen in the          *)
(*   r1wire2 sandbox logs/libre_signflip.out:228 and :229.                        *)
Definition zt21_dflip_frozen_9 : Z :=
  59158238528770508218944062602661068800%Z.
Definition zt21_dflip_frozen_10 : Z :=
  (-4865278764098235502766022307157957935104000)%Z.

(* Bite 1: zt21_sl4_delta 9 > 0, Z.ltb form, single shared let binding.  (The    *)
(*   Z.compare face was tried first: Rocq 9.3 has no "comparison" scope          *)
(*   delimiting key, so the Z.ltb bool form is used, per the ask's                *)
(*   "Z.compare/Z.ltb" alternative and the zt21_Id bool bite precedent.)         *)
Example zt21_dflip_n9_gt0 :
  zt21_Id bool
    (let d9 := zt21_sl4_delta 9%nat in (0 <? d9)%Z)
    true.
Proof. vm_compute. constructor. Qed.

(* Bite 2: zt21_sl4_delta 10 < 0, Z.ltb form.                                    *)
Example zt21_dflip_n10_lt0 :
  zt21_Id bool
    (let d10 := zt21_sl4_delta 10%nat in (d10 <? 0)%Z)
    true.
Proof. vm_compute. constructor. Qed.

(* Bite 3: D(9) digit-exact against the frozen value.                             *)
Example zt21_dflip_n9_frozen_eq :
  zt21_Id bool
    (let d9 := zt21_sl4_delta 9%nat in (d9 =? zt21_dflip_frozen_9)%Z)
    true.
Proof. vm_compute. constructor. Qed.

(* Bite 4: D(10) digit-exact against the frozen value.                            *)
Example zt21_dflip_n10_frozen_eq :
  zt21_Id bool
    (let d10 := zt21_sl4_delta 10%nat in (d10 =? zt21_dflip_frozen_10)%Z)
    true.
Proof. vm_compute. constructor. Qed.

(* PA probes: one Closed line per bite, in the compile log.                       *)
Print Assumptions zt21_dflip_n9_gt0.
Print Assumptions zt21_dflip_n10_lt0.
Print Assumptions zt21_dflip_n9_frozen_eq.
Print Assumptions zt21_dflip_n10_frozen_eq.
