(* ========================================================================= *)
(* pn16_assembly_header.v                                                    *)
(* Mission.        The total-assembly conditional-theorem header: the        *)
(*                 Hyp16_pending premise-slot face restated with the two     *)
(*                 slots named H1 and H2, the conditional main theorem       *)
(*                 normal16_conditional_assembly (Hyp16_pending x W  =>      *)
(*                 IsNormal_base16 x W), and the witness carrier             *)
(*                 definitions.  Zero new mathematical content: the theorem consumes the certified pn3 engine verbatim. *)
(* Statement faces: Hyp16_pending (the explicit H1/H2 premise slot, the      *)
(*                  restatement of bbp16_pending_face);                      *)
(*                  normal16_conditional_assembly :                          *)
(*                    forall x W (PEND : Hyp16_pending x W), IsNormal_base16 x W. *)
(* Dependencies.   C0_SetOrderQ, C0_DigitStream, C0_EquidistNormal,          *)
(*   pn3_bailey_crandall, pn_w3_beta, pn10_dual_layer_face; Stdlib Bool,     *)
(*   NArith, ZArith, QArith, List.                                           *)
(* Convention locks (verbatim header duty, from the o1 recipe D1 draft):     *)
(*   L1  transfer bound quoted in the adopted C-RL1-prime form               *)
(*       eps_n <= 1/(64*(n+1)^2) for all n >= 1 (pn10 section-1 scale, first factor 16^(-1)); the W3 form 121/(7680*n^2) stays the         *)
(*       certified reference face T3_4 (pn_w3_delta.v:152), flip safety      *)
(*       by rl1p_le_w3 / pn10_dual_layer_face D2_dominance_w3; never mix in one derivation chain (c1-transfer-refine.md section 2.4).           *)
(*   L2  window scale W := Nat.log2 n / 2 (pn10_COMMON_DATA.md:19).          *)
(*   L3  exponent quoting lock (T5): any premise importing a run-length or irrationality-measure exponent must declare which convention it quotes: nu_pn1 = mu_std + 1. *)
(*   L4  pn10 section-1 pinned notation verbatim for a_k, I_n, eps_n, x_n (pn10_COMMON_DATA.md:12-20). *)
(* Source routing: certified consumption = pn3_bailey_crandall (UnifFace, hypA_unif, track_face, unif_word_freq, hypA_normal_modulus, bbp16_pending_face, bbp16_pending__normal16, IsNormal_base16); witness carriers I_rec and eps_bd_crl1p from pn10_dual_layer_face. *)
(*   Slot H1 is resident-priced by the three-door line (open mathematical debt); slot H2 by the BBP formula and hex extractor leaves (pn3_bailey_crandall.v:609-611 states the debt verbatim); bbp_pi4_conditional_agreement is consumed stated-not-discharged (pn3_bbp_formula.v:943-950). *)
(* References.  Bailey-Borwein-Plouffe, Math. Comp. 66, 903-913; Bailey-Crandall, Experimental Math. 10, 191-206 (Hypothesis A, Theorem 1); o1-assembly-recipe D1/D2 statement-face drafts; the assembly stays conditional pending the literature audit and makes no beyond-bounds claim. *)
(* Constructivity. Zero assumption imports, Set-carried faces only, proofs end Defined. *)
(* Build.          python gate_recipe.py pn16_assembly_header to1assembly   *)
(* ========================================================================= *)

Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal pn3_bailey_crandall pn_w3_beta pn10_dual_layer_face.
From Stdlib Require Import Bool NArith ZArith QArith List.

Open Scope Q_scope.

(* -- *)
(* Section A.  Witness carrier definitions (extraction face)          *)
(* -- *)

(* Twin-B seed: I_0 = a_0 = 47/15, the BBP k = 0 term (run-3 E3 lock).   *)
Definition twinB_seed : Q := c 0.

(* Twin-B carrier: the rational layer I_n, I_{n+1} = 16*I_n + a_{n+1}.   *)
Definition twinB_carrier (n : nat) : Q := I_rec n.

(* Certified upper carrier of the tail layer (adopted C-RL1-prime form). *)
Definition tail_upper (n L : nat) : Q := eps_bd_crl1p n L.

(* -- *)
(* Section B.  The explicit premise slot (H1 = uniformity, H2 = gate) *)
(* -- *)

Definition Hyp16_pending (x : QReal) (W : NonBadicWitness 16%N x) : Set :=
  { u : N -> Q & prod (UnifFace u) (track_face 16%N x W u) }.

(* -- *)
(* Section C.  The conditional assembly theorem                       *)
(* -- *)

Theorem normal16_conditional_assembly :
  forall (x : QReal) (W : NonBadicWitness 16%N x) (PEND : Hyp16_pending x W),
    IsNormal_base16 x W.
Proof.
  intros x W PEND. exact (bbp16_pending__normal16 x W PEND).
Defined.

(* -- *)
(* Section D.  Witness computation rows (o1 closer recast, additive)  *)
(* -- *)

(* The rows carry the recast witness computation face required by the   *)
(* value gate: the slot witness carriers evaluated at concrete nodes,   *)
(* through this header's own symbols (twinB_seed, twinB_carrier,        *)
(* tail_upper).  Expected-value pins follow the a0_pin form; the exact  *)
(* expected values were recomputed independently by exact integer       *)
(* arithmetic (fractions.Fraction, zero floating point) in the          *)
(* recomputation script scripts/o1closer_witness_values.py.             *)

Definition wpend_slot_row : list Q :=
  twinB_seed :: twinB_carrier 1 :: twinB_carrier 2 :: twinB_carrier 3
    :: twinB_carrier 4 :: tail_upper 1 4 :: tail_upper 2 8
    :: tail_upper 3 4 :: tail_upper 4 12 :: nil.

Definition wpend_dieoff_chain : list Q :=
  tail_upper 1 1 :: tail_upper 1 2 :: tail_upper 1 3
    :: tail_upper 1 4 :: tail_upper 1 5 :: tail_upper 1 6 :: nil.

Lemma wpend_seed_pin : QeqS twinB_seed (47 # 15).
Proof. vm_compute. reflexivity. Defined.

Lemma wpend_carrier4_pin : QeqS (twinB_carrier 4)
  (16071212445820879 # 78058255275).
Proof. vm_compute. reflexivity. Defined.

Lemma wpend_dieoff_pin :
  BoolEq (Qle_bool (tail_upper 1 4) (tail_upper 1 3)) true.
Proof. vm_compute. reflexivity. Defined.

Print Assumptions normal16_conditional_assembly.
Print Assumptions bbp16_pending__normal16.
Print Assumptions hypA_normal_modulus.
Print Assumptions unif_word_freq.
Print Assumptions hypA_unif.
Print Assumptions hypothesisA_bbp_pi__normal16.
Print Assumptions wpend_seed_pin.
Print Assumptions wpend_carrier4_pin.
Print Assumptions wpend_dieoff_pin.
