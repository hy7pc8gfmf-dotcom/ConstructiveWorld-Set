(* ========================================================================= *)
(* Mission:        Joint verification driver for the layer-2 constructive    *)
(*                 normality leaves: loads pn2_normal_modulus (explicit      *)
(*                 convergence-modulus specification face),                  *)
(*                 pn2_champernowne (unconditional C_b normality with an     *)
(*                 explicit modulus and an explicit modulus-convergence      *)
(*                 theorem; the simple-normal face was withdrawn in repair), *)
(*                 and pn2_stoneham (double-exponential gap Cauchy engine,   *)
(*                 base-2 orbit mechanics, equidistribution-to-normality     *)
(*                 bridge, and the registered open Bailey-Crandall goal).    *)
(*                 Checks every exported main theorem signature and runs     *)
(*                 Print Assumptions axiom audits (gate: at least 8 literal  *)
(*                 Closed under the global context; 28 audited here).        *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream + C0_EquidistNormal + the three pn2 leaves.*)
(* References:     Champernowne on C_b; Stoneham, Acta Arith.; Bailey,       *)
(*                 Borwein, Crandall on normal numbers; Kuipers-Niederreiter.*)
(* Constructivity: Every audited theorem is expected to report the literal   *)
(*                 Closed under the global context.  Three distinct          *)
(*                 IsNormalWithModulus faces coexist across the leaves       *)
(*                 (digit-stream modulus face, CbINM digit-count record,     *)
(*                 stoneham orbit-cylinder record); colliding names are      *)
(*                 addressed through qualified identifiers below.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" _drv_pn2.v                           *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal.
Require Import pn2_normal_modulus.
Require Import pn2_champernowne.
Require Import pn2_stoneham.

(* ------------------------------------------------------------------------- *)
(* 1. Signature Checks: pn2_normal_modulus (specification leaf)              *)
(* ------------------------------------------------------------------------- *)

(* The digit-stream modulus face is referenced qualified: the stoneham leaf *)
(* exports a top-level orbit-based record of the same name, and the last    *)
(* import would otherwise mask this one.                                    *)
Check pn2_normal_modulus.IsNormalWithModulus.
(* The specification leaf mirrors the C0 record faces locally (EqSpec and   *)
(* NMSpec modules); the sandbox C0 vo has since been rebuilt carrying the   *)
(* originals, so the mirrors stand as registered aliases pending a one-shot *)
(* re-pointing sweep.  Both mirror records are checked here.                *)
Check pn2_normal_modulus.EqSpec.EquidistModulus.
Check pn2_normal_modulus.NMSpec.NormalModulus.
Check IsNormalThreshold.
Check MuConvergesAt.
Check digit_freq.
Check digit_dev.
Check mono_modulus.
Check max_dev.
Check digit_count_mass.
Check digit_dev_le1.
Check mono_modulus_ge.
Check mono_modulus_mono.
Check max_dev_ge.
Check isnormal_modulus_mono.
Check isnormal_modulus_weaken.
Check threshold_to_inm.
Check inm_to_threshold.
Check inm_to_threshold_with_witness.
Check nm_freq_at_1.
Check nm_to_threshold.
Check nm_to_inm.
Check inm_to_simply.

(* ------------------------------------------------------------------------- *)
(* 2. Signature Checks: pn2_champernowne (unconditional C_b normality)      *)
(* ------------------------------------------------------------------------- *)

Check CbINM.IsNormalWithModulus.
Check cn_stream.
Check cn_modulus.
Check cn_modulus_pos.
Check cn_freq_bound.
Check cn_sandwich_upper.
Check cn_sandwich_Z.
Check champernowne_normal_with_modulus.
(* Simple-normal note: the champernowne repair withdrew the simple-normal   *)
(* face entirely (both its statement and its audit line); there is no       *)
(* simple-normal constant on disk, so this driver checks none.  The         *)
(* quantitative exit of the leaf is the modulus-convergence theorem below.  *)
Check cn_modulus_converges.
Check champernowne_b2.
Check champernowne_b10.

(* ------------------------------------------------------------------------- *)
(* 3. Signature Checks: pn2_stoneham (proven face)                          *)
(* ------------------------------------------------------------------------- *)

Check stoneham_term.
Check stoneham_sumN.
Check StonehamS.
Check stoneham_tailfrom_bound.
Check stoneham_sum_cauchyN.
Check stoneham_cauchy_modulusN.
Check stoneham_sum_cauchy.
Check stoneham_cauchy_modulus.
Check stoneham_alpha_cauchy.
Check stoneham_alpha.
Check stoneham_trunc_orbit_ok.
Check stoneham_trunc_orbit_shift.
Check cyl_count.
Check pn2_stoneham.IsNormalWithModulus.
Check isnormal_of_equidist.
Check stoneham_23_normal_via_equidist.
Check stoneham_23_goal_normal.

(* ------------------------------------------------------------------------- *)
(* 4. Stoneham statement face: the registered open goal                      *)
(* ------------------------------------------------------------------------- *)

(* stoneham_23_normal_base2 is an uninhabited Set type: the deep Bailey-    *)
(* Borwein-Crandall analytic core (base-2 normality of alpha_{2,3} via an   *)
(* orbit that is equidistributed with explicit modulus and satisfies the    *)
(* Stoneham shift estimate).  Its signature is checked here and its open    *)
(* status is registered; no closure is claimed anywhere in this driver.     *)
(* The proven companions are isnormal_of_equidist (the key bridge, defined) *)
(* and stoneham_23_goal_normal (bridge composed with the goal, defined):    *)
(* any future inhabitant of the goal yields the full normality record.      *)
Check stoneham_23_normal_base2.
Check stoneham_shift_ok.
Check stoneham23_carrier.

(* ------------------------------------------------------------------------- *)
(* 5. Axiom-Freedom Audits: all three leaves (29 audits, >= 8 required)     *)
(* ------------------------------------------------------------------------- *)

Print Assumptions digit_count_mass.
Print Assumptions digit_dev_le1.
Print Assumptions mono_modulus_ge.
Print Assumptions mono_modulus_mono.
Print Assumptions max_dev_ge.
Print Assumptions isnormal_modulus_mono.
Print Assumptions isnormal_modulus_weaken.
Print Assumptions threshold_to_inm.
Print Assumptions inm_to_threshold.
Print Assumptions inm_to_threshold_with_witness.
Print Assumptions nm_freq_at_1.
Print Assumptions nm_to_threshold.
Print Assumptions nm_to_inm.
Print Assumptions inm_to_simply.
Print Assumptions champernowne_normal_with_modulus.
Print Assumptions cn_modulus_pos.
Print Assumptions cn_modulus_converges.
Print Assumptions cn_freq_bound.
Print Assumptions cn_sandwich_upper.
Print Assumptions cn_sandwich_Z.
Print Assumptions stoneham_tailfrom_bound.
Print Assumptions stoneham_sum_cauchyN.
Print Assumptions stoneham_sum_cauchy.
Print Assumptions stoneham_alpha_cauchy.
Print Assumptions stoneham_trunc_orbit_shift.
Print Assumptions isnormal_of_equidist.
Print Assumptions stoneham_23_normal_via_equidist.
Print Assumptions stoneham_23_goal_normal.
