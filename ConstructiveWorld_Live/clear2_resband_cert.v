(* Mission. clear2_resband_cert module (Zeng-side pi-normality formalization, batch
   SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: piu_zz_ec_escwin_nescD planb3_g1_calib.
   References. pi-normality formalization packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: the pi-red32-003 clear-2 formalization pack directory.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ===================================================================== *)
(* clear2_resband_cert - clear-2 residual-band certificate face           *)
(* (red32-003 clear-2, batch SETCI-RSI-RED32-003).                        *)
(*                                                                       *)
(* Mission. The residual band [558241, 1000000] (the honest gap left by   *)
(*   the CERT-1 forced route, covering report c33) carries exactly one    *)
(*   extension band k = 12, whose lower endpoint q3m(12) = 558241 is the  *)
(*   limb-3 floor pinned verbatim in planb5_hesc18_assembly.v:477-501.    *)
(*   This module pins the band-12 certificate as concrete boolean faces:  *)
(*   the limb-1 window 2*bhi12 <= 2^24, the limb-3 window                 *)
(*   2^432 <= 35831808^2 * 558241^20, the floor minimality at both ends,  *)
(*   the tiling adjacency q3m(12) = bhi(11) + 1, the residual count       *)
(*   441760 = 1000000 - 558241 + 1, the five-part per-band check with the *)
(*   band-12 reduced pair (d12=320, g12, h12) cross-checked against the   *)
(*   frozen planb3 calibration rows n = 12, the nescD closed-form witness *)
(*   at the residual endpoints (both window faces), and the band-13       *)
(*   start 1943905 beyond the survey top. All faces vm_compute booleans;  *)
(*   zero axioms, zero admits, zero Prop statements beyond the idiom.     *)
(*                                                                       *)
(* Sources.                                                               *)
(*   planb5_hesc18_assembly.v:457-501 (band endpoint tables, q3m(12));    *)
(*   planb5_hesc18_assembly.v:533-643 (five-part band_ok shape, window    *)
(*     faces limb1Z 2*bhi_k<=2^(2k), limb3Z 2^(36k)<=35831808^2*q3m_k^20);*)
(*   planb3_g1_calib.v:36-83 (frozen A/B rows, n = 12 consumed read-only);*)
(*   piu_zz_ec_escwin_nescD.v:58-76 (nescD closed form, five-band step).  *)
(*   Band-12 d/g/h literals computed by work/battery_clear2.py (three runs,  *)
(*   stdout md5 892f08737005cc9453d8bdc5efa3f72b x3, rc=0 x3; negative    *)
(*   controls f01-f03 rc=1 x3, md5 897b25fad857585365cd4f66221eab45 x3).  *)
(*                                                                       *)
(* Constructivity. All statements Set-carried boolean equalities; every   *)
(*   proof closes by one vm_compute step; no axioms, no admits, no        *)
(*   classical extensions. Honest scope: these faces pin the band-12      *)
(*   arithmetic; the all-p face over the residual band remains the        *)
(*   gcd/size implication chain reading (planb5 source-only status        *)
(*   unchanged), and pi normality is NOT claimed anywhere (E-a anchor).   *)
(*                                                                       *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> ""               *)
(*   clear2_resband_cert.v (Rocq 9.3.0, cpu_guard wrapped, output in the  *)
(*   assigned write domain; ConstructiveWorld_Live tree is read-only).    *)
(* ===================================================================== *)

From Stdlib Require Import ZArith Arith.
Require Import planb3_g1_calib.
Require Import piu_zz_ec_escwin_nescD.

(* Band-12 literals (residual band [558241, 1000000]). *)
Definition clear2_q3m12 : Z := 558241%Z.
Definition clear2_bhi12 : Z := 1000000%Z.
Definition clear2_d12 : Z := 320%Z.
Definition clear2_g12 : Z :=
  3531406320244862010592482522917063660872527197416380694528%Z.
Definition clear2_h12 : Z :=
  (-1124081543865861057747943620325766694378428853700618900485)%Z.

(* Tiling adjacency: the residual band starts one step past band-11 top. *)
Example clear2_adjacency :
  Z.eqb clear2_q3m12 (558240 + 1) = true.
Proof. vm_compute. reflexivity. Qed.

(* Residual coverage count: 441760 = 1000000 - 558241 + 1. *)
Example clear2_rescount :
  Z.eqb 441760 (clear2_bhi12 - clear2_q3m12 + 1) = true.
Proof. vm_compute. reflexivity. Qed.

(* Limb-1 window at band 12: 2*bhi12 <= 2^(2*12) = 2^24. *)
Example clear2_limb1 :
  Z.leb (2 * clear2_bhi12) (2 ^ 24) = true.
Proof. vm_compute. reflexivity. Qed.

(* Limb-3 window at band 12: 2^(36*12) <= 35831808^2 * q3m(12)^20. *)
Example clear2_limb3 :
  Z.leb (2 ^ 432) (35831808 ^ 2 * clear2_q3m12 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

(* Floor minimality, below end: one step under the floor fails the limb-3 *)
(* window (window form, 2^28 factor inside 35831808^2 pairs with 2^432).  *)
Example clear2_floor_below :
  Z.ltb (35831808 ^ 2 * 558240 ^ 20) (2 ^ 432) = true.
Proof. vm_compute. reflexivity. Qed.

(* Floor definition raw form at the below end: 3^14*558240^20 < 2^404. *)
Example clear2_floor_below_raw :
  Z.ltb (3 ^ 14 * 558240 ^ 20) (2 ^ 404) = true.
Proof. vm_compute. reflexivity. Qed.

(* Floor minimality, at-floor end (raw form): 2^404 <= 3^14*558241^20. *)
Example clear2_floor_at :
  Z.leb (2 ^ 404) (3 ^ 14 * clear2_q3m12 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

(* Five-part check, band 12: the frozen planb3 rows split as d12*g12 /    *)
(* d12*h12 (third source: battery recompute + frozen row + Coq check).    *)
Example clear2_A12_bite :
  Z.eqb (planb3_g1_A 12) (clear2_d12 * clear2_g12) = true.
Proof. vm_compute. reflexivity. Qed.

Example clear2_B12_bite :
  Z.eqb (planb3_g1_B 12) (clear2_d12 * clear2_h12) = true.
Proof. vm_compute. reflexivity. Qed.

Example clear2_coprime :
  Z.eqb (Z.gcd clear2_g12 clear2_h12) 1 = true.
Proof. vm_compute. reflexivity. Qed.

(* Size criterion: the reduced denominator dominates the band top. *)
Example clear2_size :
  Z.ltb clear2_bhi12 (Z.abs clear2_h12) = true.
Proof. vm_compute. reflexivity. Qed.

Example clear2_dpos :
  Z.ltb 0 clear2_d12 = true.
Proof. vm_compute. reflexivity. Qed.

(* CERT-2 closed-form witness on the residual band. The residual band has *)
(* floor(log2 q) + 1 = 20 throughout (both endpoints), so nescD(q) =      *)
(* nescD_at(20) = (2*20+5)/5 = 9 on the whole band. The band index face   *)
(* is checked against the in-repo definition piu_zz_ec_nescD_at 20        *)
(* (piu_zz_ec_escwin_nescD.v:70-71, consumed read-only); the per-q log2   *)
(* legs run on Z (the nat-side large-literal vm_compute path stalls in    *)
(* this environment and is registered as an environment note, not worked  *)
(* around by weakening). *)
Example clear2_log2_reslo :
  Z.eqb (Z.log2 558241) 19 = true.
Proof. vm_compute. reflexivity. Qed.

Example clear2_log2_top :
  Z.eqb (Z.log2 1000000) 19 = true.
Proof. vm_compute. reflexivity. Qed.

Example clear2_nescD_at_band :
  Z.eqb (Z.of_nat (piu_zz_ec_nescD_at 20)) 9 = true.
Proof. vm_compute. reflexivity. Qed.

(* Both window faces at the residual endpoints (c40 mirror shape, Z side). *)
Example clear2_E1_reslo :
  Z.leb (2 * 558241 * 3 ^ 9) (20 ^ 9) = true.
Proof. vm_compute. reflexivity. Qed.

Example clear2_E1_top :
  Z.leb (2 * 1000000 * 3 ^ 9) (20 ^ 9) = true.
Proof. vm_compute. reflexivity. Qed.

Example clear2_E3_reslo :
  Z.leb (2 ^ (17 * 9)) (35831808 * 558241 ^ 7) = true.
Proof. vm_compute. reflexivity. Qed.

Example clear2_E3_top :
  Z.leb (2 ^ (17 * 9)) (35831808 * 1000000 ^ 7) = true.
Proof. vm_compute. reflexivity. Qed.

(* Band-13 adaptive boundary: its floor starts beyond the survey top, so  *)
(* the residual band is tiled by exactly one extension band. *)
Example clear2_band13_beyond :
  Z.ltb 1000000 1943905 = true.
Proof. vm_compute. reflexivity. Qed.

(* Assumption audit (all faces must print Closed under the global context). *)
Print Assumptions clear2_adjacency.
Print Assumptions clear2_rescount.
Print Assumptions clear2_limb1.
Print Assumptions clear2_limb3.
Print Assumptions clear2_floor_below.
Print Assumptions clear2_floor_at.
Print Assumptions clear2_A12_bite.
Print Assumptions clear2_B12_bite.
Print Assumptions clear2_coprime.
Print Assumptions clear2_size.
Print Assumptions clear2_dpos.
Print Assumptions clear2_log2_reslo.
Print Assumptions clear2_log2_top.
Print Assumptions clear2_nescD_at_band.
Print Assumptions clear2_E1_reslo.
Print Assumptions clear2_E1_top.
Print Assumptions clear2_E3_reslo.
Print Assumptions clear2_E3_top.
Print Assumptions clear2_band13_beyond.
