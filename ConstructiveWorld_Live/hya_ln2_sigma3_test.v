(* Mission. hya_ln2_sigma3_test module (Zeng-side pi-normality batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: C0_SetOrderQ hya_ln2_sigma.
   References. pi-normality return packs, batch SETCI-RSI-MINT2-PI-ZENG;
     provenance pack pi-red32-008.
   Constructivity. admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        Synthesis test-discharge rehearsal for the sigma=3       *)
(*                 composite face of the ln2 degenerate family: the two      *)
(*                 legs of the discharge are (A) the kick-magnitude leg      *)
(*                 ln2_kick_cap_Prop (unconditional, imported) and (B) the   *)
(*                 lattice leg hya_ln2_lattice2_face (the divisibility      *)
(*                 target, its proof not on disk at writing time).  This    *)
(*                 file documents the discharge experiment: leg A dis-       *)
(*                 charges from the import alone; the composite discharge    *)
(*                 keeps exactly one remaining input, the leg-B statement    *)
(*                 face, which rides a Section assumption verbatim (the      *)
(*                 registered Section-carrier exception).  The synthesis     *)
(*                 therefore stays CONDITIONAL while the divisibility leg    *)
(*                 is missing.  This is a documented experiment, not a       *)
(*                 normality claim.                                          *)
(* Dependencies.   hya_ln2_sigma (LIVE tree, consumed read-only via -Q       *)
(*                 mapping; the source file is never modified) + Rocq        *)
(*                 Stdlib (NArith, Lia) transitively via the import.         *)
(* References.     hya_ln2_sigma.v:231-253 (leg A: ln2_kick_cap_Prop);       *)
(*                 hya_ln2_sigma.v:270-271 (leg B statement face);           *)
(*                 hya_ln2_sigma.v:297-317 (Section conditional composite    *)
(*                 this file mirrors through consumption); decomp.md 2.3     *)
(*                 (additive split 3 = 1 + 2 + 0); route.md section 4.1      *)
(*                 (R-C1a route; the divisibility leg is its open target).   *)
(* Constructivity. Zero axioms, zero admits, zero classical imports.  Every  *)
(*                 theorem carries an explicit tag: [unconditional] or       *)
(*                 [CONDITIONAL-Section carrier].  The Section assumption    *)
(*                 appears in the final type, never as an axiom.  E-a        *)
(*                 anchor: nothing here proves normality of ln2 or pi; the   *)
(*                 lattice tier L_n <= 2^(2n) is an analytic face left       *)
(*                 unproven on disk by design (missing-leg status account).  *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes        *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live "" hya_ln2_sigma3_test.v           *)
(* ========================================================================= *)

From Stdlib Require Import NArith Lia.
Require Import C0_SetOrderQ.
Require Import hya_ln2_sigma.

(* -- *)
(* T4. Leg-B statement face present on disk (Check only: the statement    *)
(*     face is a Set carrier; no unconditional proof of it is available   *)
(*     from the import - the divisibility proof is absent, so the         *)
(*     discharge stays one input short).                                  *)
(* -- *)

Check hya_ln2_lattice2_face.
Check hya_ln2_sigma3_face.

(* -- *)
(* T1. Leg A (kick magnitude, sigma_3 contribution = 0) discharges from   *)
(*     the import alone.  [unconditional]                                 *)
(* -- *)

Theorem hya_ln2_test_legA_kickcap_discharge :
  forall n : nat, (ln2_M n < ln2_L n * p2 n)%N.
Proof. exact ln2_kick_cap_Prop. Defined.

(* -- *)
(* T2. Composite discharge rehearsal (Section form, mirroring the source  *)
(*     conditional composite through consumption): with leg A supplied    *)
(*     by the import, the discharge of hya_ln2_sigma3_face keeps exactly  *)
(*     one remaining input, the leg-B statement face hya_ln2_lattice2_    *)
(*     face, which rides this Section assumption verbatim.                *)
(*     [CONDITIONAL-Section carrier]                                     *)
(* -- *)

Section HyaLn2Sigma3TestFace.

(* CONDITIONAL carrier (registered Section-premise exception): the        *)
(* lattice tier sigma_2 = 2 is the target of the divisibility leg.  It is *)
(* NOT proven here or in the import; it rides this assumption verbatim and *)
(* surfaces in the final type of the mirror theorem.                      *)
Hypothesis hlat2_test : hya_ln2_lattice2_face.

Theorem hya_ln2_test_sigma3_cond_mirror : hya_ln2_sigma3_face.
Proof.
  unfold hya_ln2_sigma3_face. intro n. apply nltS_of_lt.
  apply N.lt_le_trans with (ln2_L n * p2 n)%N.
  - exact (ln2_kick_cap_Prop n).
  - replace (3 * n)%nat with (2 * n + n)%nat by lia.
    rewrite ln2_p2_add.
    apply N.mul_le_mono_r.
    apply nleS_elim. exact (hlat2_test n).
Defined.

End HyaLn2Sigma3TestFace.

(* -- *)
(* T3. Witness re-pin mirrors through consumption: the three refutation   *)
(*     pins of the import replay verbatim (the Require chain is live).    *)
(*     [unconditional]                                                   *)
(* -- *)

(* sigma=2 band fails at n=5: M_5 = 1322 > 2^10 = 1024 *)
Theorem hya_ln2_test_witness_sigma2_mirror : NltS (p2 10) (ln2_M 5).
Proof. exact hya_ln2_witness_sigma2. Defined.

(* any band k*3 <= 2 fails at n=3: M_3 = 32 = 2^5 *)
Theorem hya_ln2_test_witness_5of3_mirror : NleS (p2 5) (ln2_M 3).
Proof. exact hya_ln2_witness_5of3. Defined.

(* the 62/25 frontier witness: M_200 >= 2^496 *)
Theorem hya_ln2_test_witness_62of25_mirror : NleS (p2 496) (ln2_M 200).
Proof. exact hya_ln2_witness_62of25. Defined.

(* -- *)
(* T5. Negative pin (Coq mirror of battery negctl1): the lattice face     *)
(*     cannot drop one notch: L_5 = 60 > 2^5 = 32, so no discharge route  *)
(*     through a sigma_2 = 1 lattice face can exist.  [unconditional]     *)
(* -- *)

Theorem hya_ln2_test_negpin_lattice1 : NltS (p2 5) (ln2_L 5).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* T6. Assumption census (house abl9 pattern): every newly cast theorem   *)
(*     carries the Closed census; the conditional mirror is Closed because *)
(*     the Section assumption enters the final type, not the axiom list.  *)
(* -- *)

Print Assumptions hya_ln2_test_legA_kickcap_discharge.
Print Assumptions hya_ln2_test_sigma3_cond_mirror.
Print Assumptions hya_ln2_test_witness_sigma2_mirror.
Print Assumptions hya_ln2_test_witness_5of3_mirror.
Print Assumptions hya_ln2_test_witness_62of25_mirror.
Print Assumptions hya_ln2_test_negpin_lattice1.
