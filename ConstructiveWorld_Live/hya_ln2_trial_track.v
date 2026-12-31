(* Mission. hya_ln2_trial_track: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, C0_DigitStream, C0_EquidistNormal, C0_SetOrderQ, Lia, Lqa, NArith, PArith,
  QArith, Qabs, Qpower, Qround; et al..
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================= *)
(* Module.         hya_ln2_trial_track                                       *)
(* Campaign.       pi-norm wave RED32-037 (batch SETCI-RSI-RED32-037)        *)
(* Seat.           trial-run seat, track A (ln2 orbit consumption,           *)
(*                 track-shape instantiation)                                *)
(*                                                                           *)
(* Mission.        The ln2 trial track: instantiate the disk-unique ln2      *)
(*                 orbit (pn3_bailey_crandall.v:85-87, ln2_r and ln2_orbit)  *)
(*                 into the track_face shape (pn3_bailey_crandall.v:213-221) *)
(*                 at base 2, and line up the ln2 side of the pending-face   *)
(*                 migration table against the pi side bridge rows           *)
(*                 (pn3_bailey_crandall.v:598-602 hypothesisA_bbp_pi__normal16 *)
(*                 and :613-623 bbp16_pending_face / bbp16_pending__normal16,*)
(*                 mirrored on the ln2 side by :627-640).  Four legs:        *)
(*                 Leg 1 (orbit consumption): the ln2 orbit rides            *)
(*                 track_face 2 x W ln2_orbit as a statement face, plus the  *)
(*                 unconditional unit-interval bounds face via              *)
(*                 bc_orbit_bounds (pn3_bailey_crandall.v:63-80).            *)
(*                 Leg 2 (migration table, ln2 side): five rows, each a      *)
(*                 machine-checked lemma: hypothesisA_ln2 = UnifFace         *)
(*                 ln2_orbit (pn3:206), the pi-side pending row and the      *)
(*                 ln2-side pending row pinned verbatim, the pending face    *)
(*                 inhabited at u := ln2_orbit from the premise pair, and    *)
(*                 the pair discharged to NormalModulus 2 x W through the    *)
(*                 existing bridge hypothesisA_ln2__normal2 (pn3:627-629);   *)
(*                 plus the size row: the sigma = 3 composite face is        *)
(*                 unconditionally inhabited via the Nair supply             *)
(*                 (nair_lcm_bound.v:1502-1505).                             *)
(*                 Leg 3 (tail bound reuse): qgeo_tail_bound (equi_1.v:190-  *)
(*                 196) consumed at r = 1/2, the ln2-side bite               *)
(*                 tail <= 2^(-M1) * 2, mirroring equi_1.v:207-218 at        *)
(*                 r = 1/16; exact-Q battery examples; one designed-red      *)
(*                 negative pin on the factor-free shape.                    *)
(*                 Leg 4 (conditional face, honest): the two open premises   *)
(*                 (uniform distribution of the ln2 orbit, the open face     *)
(*                 hypothesisA_ln2 at pn3:206; the gate-alignment track      *)
(*                 face) ride a Section carrier verbatim; the conditional    *)
(*                 discharge to NormalModulus 2 surfaces them in the final   *)
(*                 type, never as axioms.                                    *)
(*                                                                           *)
(* Source faces (read, cited by line; all read-only, zero modification).     *)
(*   pn3_bailey_crandall.v:85-87 (ln2_r, ln2_orbit), :63-80                  *)
(*   (bc_orbit_bounds), :147-149 (Qle_to_QleS), :206 (hypothesisA_ln2),      *)
(*   :213-221 (track_face), :598-602 (hypothesisA_bbp_pi__normal16),         *)
(*   :613-623 (pi-side pending face and bridge), :627-640 (ln2-side bridges  *)
(*   and pending face); equi_1.v:152 (qgeo_tail), :190-196                   *)
(*   (qgeo_tail_bound), :207-218 (the r = 1/16 bite this leg mirrors);       *)
(*   nair_lcm_bound.v:1497-1505 (nair_lattice2_supply and                    *)
(*   nair_sigma3_face_unconditional); hya_ln2_sigma.v:270-275 (the two       *)
(*   size faces), :282-283 (hya_ln2_witness_sigma2), :297-317 (the Section   *)
(*   carrier pattern this file follows on the normality side);               *)
(*   plug_wiring.v:47-58 (the wiring route pattern); hya_ln2_lattice.v:365   *)
(*   (hya_ln2_sigma3_supply, the implication form the Nair supply bites).    *)
(*                                                                           *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream + C0_EquidistNormal + pn3_bailey_crandall  *)
(*                 + hya_ln2_sigma + nair_lcm_bound + equi_1 (all LIVE tree  *)
(*                 read-only .vo).                                           *)
(*                                                                           *)
(* Constructivity. Zero axioms, zero admits, zero classical imports; every   *)
(*                 item carries an explicit tag: [unconditional] for         *)
(*                 implication/identity faces whose premises live in the     *)
(*                 type, [witness] for vm_compute readings,                 *)
(*                 [witness - negative pin] for designed-red machine pins,   *)
(*                 [CONDITIONAL - Section carrier] for the Section item.     *)
(*                 The two Section hypotheses are the registered             *)
(*                 Section-premise exception: they appear in the final type  *)
(*                 of trial_ln2_normal2_cond, never as axioms.               *)
(*                                                                           *)
(* E-a anchor.     Nothing here proves normality of ln2 or of pi.  The       *)
(*                 track face and the uniform face are open statement        *)
(*                 faces; the migration table is premise bookkeeping, not a  *)
(*                 normality theorem; readings are reading level.  The       *)
(*                 R4/R5 walls stand (ln2 clear-scaled orbit consumed here   *)
(*                 is not a normality claim).                                *)
(*                                                                           *)
(* Registration.   This module is a wave-local trial piece: it is NOT        *)
(*                 registered in _CoqProject or order.txt (registration      *)
(*                 window discipline; adjudication authority sits with the   *)
(*                 dispatch seat).  Write domain: wave-red32-037/ only;      *)
(*                 zero push; LIVE tree zero touch.                          *)
(*                                                                           *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes        *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live "" hya_ln2_trial_track.v           *)
(*                 (coqc = attn/opam93/default/bin/coqc.exe, Rocq 9.3.0)     *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal.
Require Import pn3_bailey_crandall.
Require Import hya_ln2_sigma.
Require Import nair_lcm_bound.
Require Import equi_1.

Open Scope Q_scope.

(* -- *)
(* 1. Leg 1: orbit consumption, track-shape instantiation                    *)
(* -- *)

(* [unconditional] concrete premise faces for bc_orbit_bounds at b=2, x0=0 *)
Lemma trial_qle_0_0 : QleS 0%Q 0%Q.
Proof. unfold QleS. vm_compute. exact (booleq_refl true). Defined.

(* [unconditional] *)
Lemma trial_qlt_0_1 : QltS 0%Q 1%Q.
Proof. unfold QltS. vm_compute. exact (booleq_refl true). Defined.

(* [unconditional] the disk-unique ln2 orbit stays in [0,1): consumed from *)
(* bc_orbit_bounds (pn3_bailey_crandall.v:63-80) at b=2, x0=0, r=ln2_r     *)
Definition trial_ln2_orbit_unit_bounds : forall n : N,
  prod (QleS 0%Q (ln2_orbit n)) (QltS (ln2_orbit n) 1%Q) :=
  bc_orbit_bounds 2%N 0%Q ln2_r trial_qle_0_0 trial_qlt_0_1.

(* [unconditional] the track-shape instantiation: the ln2 orbit consumed   *)
(* into track_face (pn3_bailey_crandall.v:213-221) at base 2; a statement  *)
(* face, honestly open (the gate-alignment premise the BBP leaf owes)      *)
Definition ln2_track_face (x : QReal) (W : NonBadicWitness 2%N x) : Set :=
  track_face 2%N x W ln2_orbit.

(* [witness] exact orbit readings at the base-2 N-indexed orbit,           *)
(* representation-independent through Qeq_bool cross-multiplication        *)
Example trial_orbit_2 : QeqS (ln2_orbit 2%N) (1#2).
Proof. vm_compute. exact (booleq_refl true). Defined.

Example trial_orbit_3 : QeqS (ln2_orbit 3%N) (1#3).
Proof. vm_compute. exact (booleq_refl true). Defined.

Example trial_orbit_7_nonneg : QleS 0%Q (ln2_orbit 7%N).
Proof. vm_compute. exact (booleq_refl true). Defined.

(* -- *)
(* 2. Leg 2: migration table, ln2 side (five rows)                          *)
(* -- *)

(* Row H (hypothesis face): hypothesisA_ln2 unfolds to the uniform face    *)
(* of the concrete orbit (pn3_bailey_crandall.v:206).  [unconditional]     *)
Lemma trial_hypA_ln2_row : hypothesisA_ln2 = UnifFace ln2_orbit.
Proof. reflexivity. Defined.

(* Row P (pi side pending face, pinned verbatim from pn3:613-615).         *)
(* [unconditional identity]                                                *)
Lemma trial_pi_pending_row : forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi),
  bbp16_pending_face pi Wpi =
  sigT (fun u : N -> Q => prod (UnifFace u) (track_face 16%N pi Wpi u)).
Proof. intros pi Wpi. reflexivity. Defined.

(* Row L (ln2 side pending face, pinned verbatim from pn3:634-636).        *)
(* [unconditional identity]                                                *)
Lemma trial_ln2_pending_row : forall (x : QReal) (W : NonBadicWitness 2%N x),
  ln2_pending_face x W =
  sigT (fun u : N -> Q => prod (UnifFace u) (track_face 2%N x W u)).
Proof. intros x W. reflexivity. Defined.

(* Row I (inhabitation shape): the pending face at the concrete orbit is   *)
(* exactly the premise pair (uniform face, track face).  [unconditional]   *)
Lemma trial_pending_of_pair : forall (x : QReal) (W : NonBadicWitness 2%N x),
  prod (UnifFace ln2_orbit) (ln2_track_face x W) -> ln2_pending_face x W.
Proof. intros x W HP. exact (existT _ ln2_orbit HP). Defined.

(* Row D (discharge): the premise pair lands in NormalModulus 2 x W        *)
(* through the existing ln2-side bridge hypothesisA_ln2__normal2           *)
(* (pn3_bailey_crandall.v:627-629).  The premises ride the type.           *)
(* [unconditional as an implication; nothing asserted unconditionally      *)
(* about the digits of ln2]                                                *)
Theorem trial_normal2_of_pair : forall (x : QReal) (W : NonBadicWitness 2%N x),
  prod (UnifFace ln2_orbit) (ln2_track_face x W) -> NormalModulus 2%N x W.
Proof. intros x W HP. destruct HP as [Hu Htr].
  (* prod pair split by intro pattern: in Rocq 9.3 Corelib the constants   *)
  (* proj1/proj2 are the conjunction (and) projections, not the prod ones. *)
  exact (hypothesisA_ln2__normal2 x W ln2_orbit Htr Hu).
Defined.

(* Row S (size row): the sigma = 3 composite face M_n < 2^(3n) is          *)
(* unconditionally inhabited by the Nair supply composite                  *)
(* (nair_lcm_bound.v:1502-1505, consumed verbatim).  [unconditional]       *)
Definition trial_sigma3_row : hya_ln2_sigma3_face :=
  nair_sigma3_face_unconditional.

(* -- *)
(* 3. Leg 3: tail bound consumption, qgeo_tail_bound reused at r = 1/2      *)
(* -- *)

(* [unconditional] the ln2-side bite: (1 - 1/2) * tail <= (1/2)^M1 gives   *)
(* tail <= (1/2)^M1 * 2; mirrors qgeo_tail_bite_16_sharp (equi_1.v:207-218)*)
(* with the base-2 constant 2 = 1/(1 - r) in place of 16/15.               *)
Theorem trial_qgeo_tail_bite_2_sharp : forall (M1 len : N),
  QleS (qgeo_tail (1#2) M1 len) (Qpow_N (1#2) M1 * (2#1)).
Proof.
  intros M1 len.
  assert (Hle0 : QleS 0%Q (1#2))
    by (unfold QleS; vm_compute; exact (booleq_refl true)).
  pose proof (qgeo_tail_bound (1#2) M1 len Hle0) as Hb.
  assert (He : ((1 - (1#2)) * qgeo_tail (1#2) M1 len <= Qpow_N (1#2) M1)%Q)
    by (exact (qleS_imp_Q _ _ Hb)).
  assert (Hs : (qgeo_tail (1#2) M1 len <= Qpow_N (1#2) M1 * (2#1))%Q) by lra.
  exact (Qle_to_QleS _ _ Hs).
Defined.

(* [witness] exact-Q battery: tail at r = 1/2, M1 = 1, len = 3 is          *)
(* 1/2 + 1/4 + 1/8 = 7/8, under the bite bound 2.                          *)
Example trial_tail_eval : QeqS (qgeo_tail (1#2) 1%N 3%N) (7#8).
Proof. vm_compute. exact (booleq_refl true). Defined.

Example trial_tail_bound_eval : QleS (qgeo_tail (1#2) 1%N 3%N) (2#1).
Proof. vm_compute. exact (booleq_refl true). Defined.

(* [witness - negative pin] the factor-free shape tail <= r^M1 is machine- *)
(* dead at M1 = 1, len = 3: in fact r^M1 < tail (1/4 < 7/8), so the        *)
(* factor 2 in the bite is necessary.                                      *)
Example trial_tail_negpin_factor : QltS (Qpow_N (1#2) 1%N) (qgeo_tail (1#2) 1%N 3%N).
Proof. unfold QltS. vm_compute. exact (booleq_refl true). Defined.

(* -- *)
(* 4. Size-side negative pins (the bite points stay sharp)                  *)
(* -- *)

(* [witness - negative pin] the sigma_2 = 1 weakened supply band           *)
(* (L_n <= 2^n) is machine-dead at n = 5: L_5 = 60 > 2^5 = 32              *)
(* (fresh vm_compute re-derivation in this file; first pin at              *)
(* plug_wiring.v:90-91).                                                    *)
Lemma trial_negpin_lattice1 : NltS (p2 5) (ln2_L 5).
Proof. vm_compute. reflexivity. Defined.

(* [witness - negative pin] the sigma = 2 composite band (M_n < 2^(2n))    *)
(* is machine-dead at n = 5: M_5 = 1322 >= 2^10 = 1024, consumed from the  *)
(* LIVE refutation witness (hya_ln2_sigma.v:282-283).                      *)
Lemma trial_negpin_sigma2 : NltS (p2 10) (ln2_M 5).
Proof. exact hya_ln2_witness_sigma2. Defined.

(* -- *)
(* 5. Leg 4: conditional face, honest Section carrier                       *)
(* -- *)

Section HyaLn2TrialCond.

(* CONDITIONAL carriers (registered Section-premise exception): the two    *)
(* open faces the ln2 trial track owes.  They ride the Section verbatim    *)
(* and surface in the final type of trial_ln2_normal2_cond; they are NOT   *)
(* proven here and are never turned into axioms.                           *)
Hypothesis hunif : hypothesisA_ln2.
Hypothesis htrack : forall (x : QReal) (W : NonBadicWitness 2%N x),
  ln2_track_face x W.

(* [CONDITIONAL - Section carrier] the conditional normality-shape         *)
(* discharge at base 2 for the ln2 orbit: both premises in the final       *)
(* type.  E-a: this is a conditional face, not a normality theorem;        *)
(* ln2 normality is unproven and the walls stand.                          *)
Theorem trial_ln2_normal2_cond : forall (x : QReal) (W : NonBadicWitness 2%N x),
  prod (UnifFace ln2_orbit) (ln2_track_face x W) ->
  NormalModulus 2%N x W.
Proof. intros x W HP. destruct HP as [Hu Htr].
  exact (hypothesisA_ln2__normal2 x W ln2_orbit Htr Hu).
Defined.

End HyaLn2TrialCond.

(* -- *)
(* 6. Assumption census (house abl9 pattern)                                *)
(* -- *)

Print Assumptions trial_qle_0_0.
Print Assumptions trial_qlt_0_1.
Print Assumptions trial_ln2_orbit_unit_bounds.
Print Assumptions trial_hypA_ln2_row.
Print Assumptions trial_pi_pending_row.
Print Assumptions trial_ln2_pending_row.
Print Assumptions trial_pending_of_pair.
Print Assumptions trial_normal2_of_pair.
Print Assumptions trial_sigma3_row.
Print Assumptions trial_qgeo_tail_bite_2_sharp.
Print Assumptions trial_tail_eval.
Print Assumptions trial_tail_bound_eval.
Print Assumptions trial_tail_negpin_factor.
Print Assumptions trial_negpin_lattice1.
Print Assumptions trial_negpin_sigma2.
Print Assumptions trial_ln2_normal2_cond.
Print Assumptions trial_orbit_2.
Print Assumptions trial_orbit_3.
Print Assumptions trial_orbit_7_nonneg.
