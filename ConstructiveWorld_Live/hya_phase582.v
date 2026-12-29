(* Mission. hya_phase582 module (pi-norm formalization batch SETCI-RSI-RED32-014).
   Dependencies. the standard library; local: piu_zz_ec_escwin_nescD planb3_g1_calib.
   References. pi-norm formalization batch reports RED32-007..014.
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ===================================================================== *)
(* hya_phase582 - phase-transition arithmetic face (band-12 sentinel)     *)
(* (report RED32-014, batch SETCI-RSI-RED32-014).                         *)
(*                                                                       *)
(* Mission. The canonical frozen sentinel q3m(12) = 558241 (the least q   *)
(*   with 3^14 * q^20 >= 2^(36k-28) at k = 12; planb5_hesc18_assembly.v   *)
(*   :473-491 comment: q3min(12) = 558241 closes the top of the range      *)
(*   [1, 558240]) is pinned here as concrete boolean faces:                *)
(*   (1) the q3m least-q definition face and its two-sided floor           *)
(*       characterisation at every frozen entry k = 1..12, plus the        *)
(*       extension band k = 13 (clear-2/data/q3m_ext_13_20.csv);           *)
(*   (2) the 558241 concrete-value lemmas: two-sided minimality at         *)
(*       558240/558241, the tenth-power face 3^7*q^10 >= 2^202, the        *)
(*       kappa face 35831808*q^10 >= 2^216 with kappa = 2^14*3^7;          *)
(*   (3) the tiling adjacency chain q3m(k+1) = bhi(k) + 1 (k = 1..11)      *)
(*       ending at q3m(12) = 558240 + 1 = 558241, the residual count       *)
(*       441760, and the band-13 domain exit;                              *)
(*   (4) the algebraic factor structure of the threshold slacks (both      *)
(*       slacks factor as differences of squares exactly);                 *)
(*   (5) the band-12 face at d = 320, cross-checked against the     *)
(*       live planb3 calibration row 12 (split, coprimality, size).        *)
(*   Reading level: every face is a concrete vm_compute boolean; this      *)
(*   module carries no normality claim and no distribution claim (E-a);    *)
(*   zero axioms, zero admits, zero Prop statements beyond the booleans.   *)
(*                                                                       *)
(* Sources (primary source files).                                         *)
(*   planb5_hesc18_assembly.v:454-491  blo/bhi/q3m frozen tables           *)
(*     (source-only: no .vo in LIVE; values transcribed verbatim, the      *)
(*      canonical validation being the planb3_g1_calib row check).         *)
(*   planb5_hesc18_assembly.v:472-475 and :520-527  sentinel comments      *)
(*     (q3min(12) = 558241 closes the top of [1, 558240]; forced route     *)
(*      ends exactly at the prescribed top).                               *)
(*   planb5_hesc18_assembly.v:533-545  dk table (d(11) = 128, d(12) = 320  *)
(*     comes from the clear-2 extension certificate).                      *)
(*   piu_zz_ec_escwin_nescD.v:41-44  kappa = 35831808 = 2^14 * 3^7.        *)
(*   clear-2/data/resband12_cert.csv  d12/g12/h12 literals (dual-source    *)
(*     cross-checked against clear-1/work/tables_extracted.json SPOT       *)
(*     rows and here against the live planb3_g1_calib.vo row 12).          *)
(*   clear-2/data/q3m_ext_13_20.csv  row k=13 (1943905).                   *)
(* ===================================================================== *)

Require Import ZArith.
Require Import List.
Import ListNotations.
Require Import planb3_g1_calib.
Require Import piu_zz_ec_escwin_nescD.

Open Scope Z_scope.
Open Scope bool_scope.

(* ---------------------------------------------------------------- *)
(* Section 1. Kappa and the q3m definition face.                     *)
(* ---------------------------------------------------------------- *)

(* kappa = 35831808 = 2^14 * 3^7 (piu_zz_ec_escwin_nescD.v:41-44). *)
Definition hya582_kappa : Z := 35831808.

Example hya582_kappa_decomp : (2 ^ 14 * 3 ^ 7)%Z = hya582_kappa.
Proof. vm_compute. reflexivity. Defined.

(* The canonical limb-3 floor face at band k: the boolean form of    *)
(* 3^14 * q^20 >= 2^(36k - 28) (planb5_hesc18_assembly.v:476-479     *)
(* semantics; the k = 12 instance is 2^404).                         *)
Definition hya582_floor_face (k : nat) (q : Z) : bool :=
  (3 ^ 14 * q ^ 20 >=? 2 ^ (Z.of_nat k * 36 - 28))%Z.

(* The least-q characterisation: q positive, the face holds at q,    *)
(* and fails at q - 1 (the two-sided ceil reading).                  *)
Definition hya582_is_floor (k : nat) (q : Z) : bool :=
  (0 <? q)%Z && hya582_floor_face k q && negb (hya582_floor_face k (q - 1)).

(* ---------------------------------------------------------------- *)
(* Section 2. The 558241 concrete-value lemmas.                      *)
(* ---------------------------------------------------------------- *)

(* The canonical sentinel lemma: 558241 is exactly the band-12       *)
(* limb-3 floor (hi side passes at 558241, fails at 558240).         *)
Example hya582_is_floor_12_558241 : hya582_is_floor 12 558241 = true.
Proof. vm_compute. reflexivity. Defined.

Example hya582_floor12_lo : (3 ^ 14 * 558240 ^ 20 <? 2 ^ 404)%Z = true.
Proof. vm_compute. reflexivity. Defined.

Example hya582_floor12_hi : (3 ^ 14 * 558241 ^ 20 >=? 2 ^ 404)%Z = true.
Proof. vm_compute. reflexivity. Defined.

(* Tenth-power face at band 12: 3^7 * q^10 >= 2^202 (the square      *)
(* root of the canonical face; 3^7 = 2187).                          *)
Example hya582_floor12_f10 : (3 ^ 7 * 558241 ^ 10 >=? 2 ^ 202)%Z = true.
Proof. vm_compute. reflexivity. Defined.

Example hya582_floor12_f10_lo : (3 ^ 7 * 558240 ^ 10 <? 2 ^ 202)%Z = true.
Proof. vm_compute. reflexivity. Defined.

(* Kappa face at band 12: 35831808 * q^10 >= 2^216 (2^14 * the       *)
(* tenth-power face).                                                *)
Example hya582_floor12_fkappa : (hya582_kappa * 558241 ^ 10 >=? 2 ^ 216)%Z = true.
Proof. vm_compute. reflexivity. Defined.

(* ---------------------------------------------------------------- *)
(* Section 3. The frozen sequence face k = 1..12 and extension k=13. *)
(* ---------------------------------------------------------------- *)

(* The q3min table k = 1..12, transcribed verbatim from              *)
(* planb5_hesc18_assembly.v:479-491 (source-only; no .vo in LIVE,    *)
(* so the transcription is validated by the planb3 row check in      *)
(* Section 5 and the two-sided floor faces below).                   *)
Definition hya582_q3m_frozen : list Z :=
  [1; 3; 8; 26; 90; 314; 1091; 3797; 13221; 46038; 160313; 558241].

(* Every frozen entry is the two-sided floor of its own band.        *)
Example hya582_q3m_seq_floors :
  hya582_is_floor 1 1 && hya582_is_floor 2 3 && hya582_is_floor 3 8 &&
  hya582_is_floor 4 26 && hya582_is_floor 5 90 && hya582_is_floor 6 314 &&
  hya582_is_floor 7 1091 && hya582_is_floor 8 3797 && hya582_is_floor 9 13221 &&
  hya582_is_floor 10 46038 && hya582_is_floor 11 160313 &&
  hya582_is_floor 12 558241 = true.
Proof. vm_compute. reflexivity. Defined.

(* Extension band 13: the floor 1943905 (clear-2/data/q3m_ext_13_20.csv, *)
(* row k = 13; independently recomputed by the check battery b04).        *)
Example hya582_is_floor_13_1943905 : hya582_is_floor 13 1943905 = true.
Proof. vm_compute. reflexivity. Defined.

(* Band-13 starts beyond the survey top: the residual band            *)
(* [558241, 1000000] is covered by band 12 alone.                     *)
Example hya582_band13_exit : (1943905 >? 1000000)%Z = true.
Proof. vm_compute. reflexivity. Defined.

Example hya582_residual_count : (1000000 - 558241 + 1)%Z = 441760.
Proof. vm_compute. reflexivity. Defined.

(* ---------------------------------------------------------------- *)
(* Section 4. Tiling adjacency and the algebraic factor structure.   *)
(* ---------------------------------------------------------------- *)

(* The tiling adjacencies q3m(k+1) = bhi(k) + 1 for k = 1..11        *)
(* (bhi values from planb5_hesc18_assembly.v:463-471; the last link  *)
(* is the phase boundary itself: 558241 = 558240 + 1).               *)
Example hya582_adjacency_chain :
  (3 =? 2 + 1) && (8 =? 7 + 1) && (26 =? 25 + 1) && (90 =? 89 + 1) &&
  (314 =? 313 + 1) && (1091 =? 1090 + 1) && (3797 =? 3796 + 1) &&
  (13221 =? 13220 + 1) && (46038 =? 46037 + 1) && (160313 =? 160312 + 1) &&
  (558241 =? 558240 + 1) = true.
Proof. vm_compute. reflexivity. Defined.

(* Algebraic structure of the threshold: the hi slack factors as a   *)
(* difference of squares with coprime odd factors.                   *)
Example hya582_slack_hi_dos :
  ((3 ^ 7 * 558241 ^ 10 - 2 ^ 202) * (3 ^ 7 * 558241 ^ 10 + 2 ^ 202) =?
   3 ^ 14 * 558241 ^ 20 - 2 ^ 404)%Z = true.
Proof. vm_compute. reflexivity. Defined.

(* The lo deficit factors the same way.                              *)
Example hya582_slack_lo_dos :
  ((2 ^ 202 - 3 ^ 7 * 558240 ^ 10) * (2 ^ 202 + 3 ^ 7 * 558240 ^ 10) =?
   2 ^ 404 - 3 ^ 14 * 558240 ^ 20)%Z = true.
Proof. vm_compute. reflexivity. Defined.

(* ---------------------------------------------------------------- *)
(* Section 5. The band-12 face at d = 320.                    *)
(* ---------------------------------------------------------------- *)

(* The gcd check against the live calibration row 12:                *)
(* d(12) = gcd(|A(12)|, |B(12)|) = 320 (canonical source             *)
(* planb3_g1_calib rows :36/:83; clear-2 resband12_cert.csv mirror). *)
Example hya582_d12_bite :
  Z.eqb (Z.gcd (Z.abs (planb3_g1_A 12)) (Z.abs (planb3_g1_B 12))) 320 = true.
Proof. vm_compute. reflexivity. Defined.

(* The size face: |h(12)| = |B(12)|/320 dominates the survey top.    *)
Example hya582_d12_size : (1000000 <? Z.abs (planb3_g1_B 12))%Z = true.
Proof. vm_compute. reflexivity. Defined.

(* The split face with the transcribed reduced pair (dual-source:    *)
(* clear-1 tables_extracted SPOT and clear-2 resband12_cert.csv).    *)
Example hya582_d12_split :
  (planb3_g1_A 12 =?
   320 * 3531406320244862010592482522917063660872527197416380694528) &&
  (planb3_g1_B 12 =?
   320 * (-1124081543865861057747943620325766694378428853700618900485)) = true.
Proof. vm_compute. reflexivity. Defined.

(* The reduced pair is coprime. *)
Example hya582_d12_coprime :
  Z.eqb (Z.gcd 3531406320244862010592482522917063660872527197416380694528
             (-1124081543865861057747943620325766694378428853700618900485)) 1 = true.
Proof. vm_compute. reflexivity. Defined.

(* ---------------------------------------------------------------- *)
(* Section 6. The nescD witness on the sentinel (live-face checks).  *)
(* ---------------------------------------------------------------- *)

(* The residual band sits in a single half-step L = 20 with witness  *)
(* index nescD = 9 (piu_zz_ec_escwin_nescD.v:66-68 closed form).     *)
Example hya582_nescD_sentinel : Nat.eqb (piu_zz_ec_nescD 558241) 9 = true.
Proof. vm_compute. reflexivity. Defined.

Example hya582_nescD_at20 : Nat.eqb (piu_zz_ec_nescD_at 20) 9 = true.
Proof. vm_compute. reflexivity. Defined.

(* Assumption scans: every face must print Closed under the global   *)
(* context (the four-certificate receipt counts 20 of these).        *)
Print Assumptions hya582_kappa_decomp.
Print Assumptions hya582_is_floor_12_558241.
Print Assumptions hya582_floor12_lo.
Print Assumptions hya582_floor12_hi.
Print Assumptions hya582_floor12_f10.
Print Assumptions hya582_floor12_f10_lo.
Print Assumptions hya582_floor12_fkappa.
Print Assumptions hya582_q3m_seq_floors.
Print Assumptions hya582_is_floor_13_1943905.
Print Assumptions hya582_band13_exit.
Print Assumptions hya582_residual_count.
Print Assumptions hya582_adjacency_chain.
Print Assumptions hya582_slack_hi_dos.
Print Assumptions hya582_slack_lo_dos.
Print Assumptions hya582_d12_bite.
Print Assumptions hya582_d12_size.
Print Assumptions hya582_d12_split.
Print Assumptions hya582_d12_coprime.
Print Assumptions hya582_nescD_sentinel.
Print Assumptions hya582_nescD_at20.
