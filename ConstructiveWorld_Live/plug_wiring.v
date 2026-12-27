(* ========================================================================= *)
(* Mission.        Wiring-verdict seat (wave-red32-012): the mechanical      *)
(*                 plug check that the Nair supply theorem bites the         *)
(*                 leg-B gap.  Three wiring routes, each a Definition        *)
(*                 whose type IS the target face, so a compile is the        *)
(*                 bite receipt.  Full route detail and negative pins        *)
(*                 in the wiring-notes block below.                          *)
(* Dependencies.   C0_SetOrderQ + hya_ln2_sigma (LIVE tree, read-only)       *)
(*                 + nair_lcm_bound (wave-red32-012/nair read-only           *)
(*                 copy) + hya_ln2_lattice (wave-red32-008 axis-1            *)
(*                 read-only copy).                                          *)
(* Constructivity. Zero axioms, zero admits, zero classical imports;         *)
(*                 every plug is [unconditional]; negative pins are          *)
(*                 [unconditional·witness] machine readings.  E-a            *)
(*                 anchor: pure size propositions and wiring only;           *)
(*                 nothing here proves normality of ln2 or pi; R4/R5         *)
(*                 walls untouched (ln2 clear-scaled != ln2 normal).         *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes        *)
(*                 -Q ConstructiveWorld_Live "" -Q . "" plug_wiring.v        *)
(* References.     SHARED-BRIEF-LN2V2-20261227.md (landing batch             *)
(*                 SETCI-RSI-LN2V2-001 canon, sole content source);          *)
(*                 brief section 0 fourth carrier (land6 adjud-plug,         *)
(*                 v62 batch), cleaned from staged                           *)
(*                 work/pi-land6/adjud-plug/plug_wiring.v; consumed-face     *)
(*                 cites ride the wiring notes below.                        *)
(* ========================================================================= *)

(* -- *)
(* 0. Wiring notes: route detail and negative pins.                          *)
(* -- *)

(* Route 1: nair_lattice2_supply is verbatim the LIVE hya_ln2_lattice2_face *)
(* (hya_ln2_sigma.v:270-271).                                               *)
(* Route 2: the LIVE Section carrier hya_ln2_sigma3_cond (hya_ln2_sigma.v:  *)
(* 306, exported as hya_ln2_lattice2_face -> hya_ln2_sigma3_face)           *)
(* discharges with the supply: the leg A + leg B composite.                 *)
(* Route 3: the axis-1 supply implication hya_ln2_sigma3_supply             *)
(* (hya_ln2_lattice.v:365-367) instantiates at D := ln2_L n with its three  *)
(* antecedents filled by LIVE ln2_L_ge1 (:141), axis-1                      *)
(* hya_ln2_kickdiv_Prop (:246-249), and the Nair supply; the conclusion     *)
(* MD(L_n,n) < 2^(3n) converts to the sigma = 3 face via axis-1             *)
(* hya_ln2_MD_L_eq (:315).                                                  *)
(* Negative pins: the sigma_2 = 1 weakened supply band dies at n = 5        *)
(* (L_5 = 60 > 2^5), and the sigma = 2 composite band dies at n = 5         *)
(* (M_5 >= 2^10): the p2 (2*n) and p2 (3*n) bite points are sharp.          *)

From Stdlib Require Import NArith Lia.
Require Import C0_SetOrderQ.
Require Import hya_ln2_sigma.
Require Import nair_lcm_bound.
Require Import hya_ln2_lattice.

(* -- *)
(* 1. Route 1: verbatim face bite                                            *)
(* -- *)

(* [unconditional] the Nair supply IS the lattice2 face, no translation *)
Definition plug_lattice2_verbatim : hya_ln2_lattice2_face :=
  nair_lattice2_supply.

(* -- *)
(* 2. Route 2: LIVE Section discharge (leg A + leg B composite)              *)
(* -- *)

(* [unconditional] the exported Section carrier fed with the supply:       *)
(* the exact discharge the wave-red32-008 verdict named as the promotion    *)
(* single point, now materialized in Coq                                    *)
Definition plug_sigma3_section_discharge : hya_ln2_sigma3_face :=
  hya_ln2_sigma3_cond nair_lattice2_supply.

(* -- *)
(* 3. Route 3: axis-1 supply-implication antecedent bite                     *)
(* -- *)

(* [unconditional] hya_ln2_sigma3_supply instantiated at D := ln2_L n:      *)
(* antecedent 1 (1 <= D)      <- LIVE ln2_L_ge1 n                           *)
(* antecedent 2 (j | D)       <- axis-1 hya_ln2_kickdiv_Prop n              *)
(* antecedent 3 (D <= 2^(2n)) <- Nair nair_lattice2_supply n                *)
(* conclusion: NltS (ln2_MD (ln2_L n) n) (p2 (3 * n))                       *)
Definition plug_supply_antecedent_bite :
  forall n : nat, NltS (ln2_MD (ln2_L n) n) (p2 (3 * n)) :=
  fun n => hya_ln2_sigma3_supply n (ln2_L n)
    (ln2_L_ge1 n)
    (hya_ln2_kickdiv_Prop n)
    (nair_lattice2_supply n).

(* [unconditional] Route 3 closes onto the sigma = 3 face through the       *)
(* axis-1 MD bridge hya_ln2_MD_L_eq : ln2_MD (ln2_L n) n = ln2_M n          *)
Lemma plug_sigma3_via_supply : hya_ln2_sigma3_face.
Proof.
  intro n. rewrite <- (hya_ln2_MD_L_eq n).
  exact (plug_supply_antecedent_bite n).
Defined.

(* -- *)
(* 4. Negative pins: the bite points are sharp                               *)
(* -- *)

(* [unconditional·witness·negative pin] the sigma_2 = 1 weakened supply     *)
(* band (D <= 2^n) is machine-dead at n = 5: L_5 = 60 > 2^5 = 32            *)
Lemma plug_neg_lattice1_band : NltS (p2 5) (ln2_L 5).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional·witness·negative pin] the sigma = 2 composite band       *)
(* (M_n < 2^(2n)) is machine-dead at n = 5: M_5 = 1322 >= 2^10 = 1024,      *)
(* the LIVE refutation witness (hya_ln2_sigma.v:282-283)                    *)
Lemma plug_neg_sigma2_band : NltS (p2 10) (ln2_M 5).
Proof. exact hya_ln2_witness_sigma2. Defined.

(* -- *)
(* 5. Assumption census (house abl9 pattern)                                 *)
(* -- *)

Print Assumptions plug_lattice2_verbatim.
Print Assumptions plug_sigma3_section_discharge.
Print Assumptions plug_supply_antecedent_bite.
Print Assumptions plug_sigma3_via_supply.
Print Assumptions plug_neg_lattice1_band.
Print Assumptions plug_neg_sigma2_band.
