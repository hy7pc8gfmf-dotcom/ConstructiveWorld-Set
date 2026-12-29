(* Mission. danchor_leaf_L4 module (Zeng-side pi-normality return batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: S01_BaseRing
     S02_CauchyComplete danchor_leaf_L0 danchor_leaf_L1 danchor_twin_tailcheck
     planb1_hcage_zerotouch_prescription planb3_g1_calib planb4_g1_ab_def
     planb4_g1_calibwin_b1 planb4_g1_calibwin_b2 planb4_g1_calibwin_b3
     planb4_g1_calibwin_b4 planb4_g1_calibwin_b5 planb4_g1_calibwin_b6
     zzm1_gauss.
   References. pi-normality return packs, batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: pi-danchor return directory of the same batch.
   Constructivity. scan-clean: admission-free and postulate-free; this module
     carries no statements of its own: the body prints the assumption sets
     of the 44 audited faces from the three twin modules, and those modules
     disclose their conditional, Prop-stated content in their own bodies.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* danchor_leaf_L4.v  (clean-by-construction twin leaf, route-2 aux casting, *)
(* SETCI-RSI-RED32-004 danchor batch).                                       *)
(* Face: the source PA audit tail recast as a cross-leaf assumption audit.   *)
(* Requires the three twin leaf modules already cast in this domain and      *)
(* audits 44 faces by module-qualified names: 8 head faces via              *)
(* danchor_leaf_L0, nz_1..5 via danchor_leaf_L1, nz_13..39 plus the window  *)
(* slot twins, planb4_sl4_nlo_ge_40 and planb4_sl4_frozen_delta_vacuity via *)
(* danchor_twin_tailcheck (the verified L3 twin module).                    *)
(* Absent by design: planb4_sl4_delta_nz_6..nz_12, the seven L2-band faces; *)
(* their recast twin module is not part of this batch and this audit does   *)
(* not recompile the source tail verbatim. 44 = 51 source PA faces minus 7. *)
(* Origin md5 70f6f6808c3ee89774b58d883ad2f1b0 (recorded at casting).       *)
(* Zero axioms, zero admits; audit only, no new proof content.               *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
Require Import planb1_hcage_zerotouch_prescription.
Require Import planb3_g1_calib.
Require Import planb4_g1_ab_def.
Require Import planb4_g1_calibwin_b1.
Require Import planb4_g1_calibwin_b2.
Require Import planb4_g1_calibwin_b3.
Require Import planb4_g1_calibwin_b4.
Require Import planb4_g1_calibwin_b5.
Require Import planb4_g1_calibwin_b6.
Require Import zzm1_gauss.
Require S01_BaseRing.
Require Import S02_CauchyComplete.

Local Open Scope nat_scope.

Require Import danchor_leaf_L0.
Require Import danchor_leaf_L1.
Require Import danchor_twin_tailcheck.

(* ============================================================ *)
(* Leaf body. Cross-leaf assumption audit, one line per face.   *)
(* Module-qualified names; the short names are shared across    *)
(* the three twin modules by construction.                      *)
(* ============================================================ *)
Print Assumptions danchor_leaf_L0.planb4_sl4_delta.
Print Assumptions danchor_leaf_L0.planb4_sl4_delta_fz.
Print Assumptions danchor_leaf_L0.planb4_sl4_eq_id.
Print Assumptions danchor_leaf_L0.planb4_sl4_zzid_eq.
Print Assumptions danchor_leaf_L0.planb4_sl4_bite_id.
Print Assumptions danchor_leaf_L0.planb4_sl4_injZ_eq.
Print Assumptions danchor_leaf_L0.planb4_sl4_qeqt_id.
Print Assumptions danchor_leaf_L0.planb4_sl4_delta_cong.
Print Assumptions danchor_leaf_L1.planb4_sl4_delta_nz_1.
Print Assumptions danchor_leaf_L1.planb4_sl4_delta_nz_2.
Print Assumptions danchor_leaf_L1.planb4_sl4_delta_nz_3.
Print Assumptions danchor_leaf_L1.planb4_sl4_delta_nz_4.
Print Assumptions danchor_leaf_L1.planb4_sl4_delta_nz_5.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_13.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_14.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_15.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_16.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_17.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_18.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_19.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_20.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_21.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_22.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_23.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_24.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_25.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_26.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_27.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_28.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_29.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_30.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_31.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_32.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_33.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_34.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_35.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_36.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_37.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_38.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_delta_nz_39.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_window_slot_frozen.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_window_slot_abdef.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_nlo_ge_40.
Print Assumptions danchor_twin_tailcheck.planb4_sl4_frozen_delta_vacuity.
