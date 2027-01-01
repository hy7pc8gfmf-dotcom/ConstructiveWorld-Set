(* ========================================================================= *)
(* Mission.        The synthesis-face consumption bridge for the RED32-042  *)
(*                 seat C (synthesis bridge seat): it consumes the certified *)
(*                 LIVE face module hya_sigma17_face verbatim (Require      *)
(*                 only; the source file is NOT modified) and re-exports    *)
(*                 the four Section-conditional theorems as premise-        *)
(*                 explicit consumption faces hooked at the Hypothesis      *)
(*                 hlat2 (face.v:590 Section HyaSigma17Face, face.v:596     *)
(*                 Hypothesis hlat2, face.v:649 End).  On top of the        *)
(*                 consumption it casts the notch ledger frames: for a      *)
(*                 lattice tier c (L_n <= 2^(c*n)) the ln2-side composite   *)
(*                 lands at band c+1 unconditionally and the BBP window     *)
(*                 lands under 2^((8c+4)K + (6c+4)) unconditionally.  The   *)
(*                 certified tier c = 2 (hlat2) reproduces band 3 and the   *)
(*                 window exponent 20K + 16 of face.v:599/:611/:617/:626;   *)
(*                 the registered one-notch seat is tier c = 3              *)
(*                 (synface_lat3_face, stated not proven), which lands      *)
(*                 band 4 and the window exponent 28K + 22.                 *)
(* Named next actions (the one-notch distance account, readings level):     *)
(*   S3-A  grind synface_lat3_face (tier 3, the one-notch relaxation of     *)
(*         the GAP-1 analytic face); every instance of synface_lat_face     *)
(*         lands its composite mechanically through the two frames below.   *)
(*   S3-B  widen the instance readings of synface_lat3_face (the scan        *)
(*         domain of verdict.md 4.1), readings level, no universal claim.   *)
(*   S3-C  land the module per the registration window discipline; the      *)
(*         GAP-1 full tier-2 face (hlat2) stays the unique notch that       *)
(*         upgrades band3/band17/band_ge3/bbpwin to unconditional.          *)
(* Dependencies.   Rocq Stdlib (NArith, PeanoNat, Lia) + C0_SetOrderQ       *)
(*                 (Set-level boolean-reflection carriers) + the LIVE       *)
(*                 hya_sigma17_face (certified .vo md5 ae4de851bea7e41c...  *)
(*                 on shore, _CoqProject row 1531).                         *)
(* References.     SHARED-BRIEF-PI-NORM.md sections 3 and 4 (E-a   *)
(*                 anchor; the ladder program axis); wave-red32-026/        *)
(*                 verdict.md sections 4.2 and 4.3 (composite distance =    *)
(*                 lattice notch 16K + 12 dominant on the BBP side,         *)
(*                 sigma_2 = 2 on the ln2 side; the isolated margin);       *)
(*                 hya_sigma17_face.v:518/:522/:528 (the consumed face      *)
(*                 definitions s17_lattice2_face, s17_band,                 *)
(*                 s17_bbpwin_face).                                        *)
(* Constructivity. Zero axioms, zero admits, zero classical imports, zero   *)
(*                 Sections in this module: every conditional content is    *)
(*                 carried as an explicit premise in the final type (the    *)
(*                 arrow form), so the Section-carrier exception count of   *)
(*                 this module is zero.  E-a anchor: nothing here proves    *)
(*                 normality of pi or ln2; the composite faces are          *)
(*                 conditional-face engineering on the ln2 family and the  *)
(*                 BBP window (sigma = 3 composite is not a normality      *)
(*                 theorem; the lattice tier stays the named gap).  No     *)
(*                 Coq.Reals, no classical logic.                           *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes       *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/             *)
(*                 ConstructiveWorld_Live "" hya_sigma17_synface.v          *)
(* ========================================================================= *)

From Stdlib Require Import NArith PeanoNat Lia.
Require Import C0_SetOrderQ hya_sigma17_face.

(* -- *)
(* 1. Consumption aliases: the four Section-conditionals of the face module *)
(* -- *)

(* [CONDITIONAL consumption, premise explicit] after End HyaSigma17Face at  *)
(* face.v:649 the four conditional theorems export with the lattice premise *)
(* hlat2 (face.v:596) as a leading arrow.  Each alias below consumes one    *)
(* conditional theorem verbatim; the type ascription is the machine check   *)
(* that the hook shape is exactly premise-explicit and that the source      *)
(* stays unchanged (Require-only consumption).                              *)
Definition synface_band3_lat2 : s17_lattice2_face -> s17_band 3 :=
  hya_sigma17_band3_cond.
Definition synface_band17_lat2 : s17_lattice2_face -> s17_band 17 :=
  hya_sigma17_band17_cond.
Definition synface_band_ge3_lat2 :
  s17_lattice2_face -> forall k : nat, (3 <= k)%nat -> s17_band k :=
  hya_sigma17_band_ge3_cond.
Definition synface_bbpwin_lat2 : s17_lattice2_face -> s17_bbpwin_face :=
  hya_sigma17_bbpwin_cond.

(* -- *)
(* 2. The notch ledger: lattice tier c and the two unconditional frames     *)
(* -- *)

(* the lattice face at tier c: L_n <= 2^(c*n) (tier 2 is the certified      *)
(* GAP-1 analytic face s17_lattice2_face of face.v:518; tier 3 is the       *)
(* one-notch relaxation seat below)                                         *)
Definition synface_lat_face (c : nat) : Set :=
  forall n : nat, NleS (s17_L n) (p2 (c * n)).

(* the registered one-notch seat: tier 3, one notch weaker than the         *)
(* certified tier 2.  Stated, NOT proven (S3-A; the GAP notch stays open    *)
(* and is exactly the named next action).                                   *)
Definition synface_lat3_face : Set := synface_lat_face 3.

(* [unconditional frame] the ln2-side notch ledger: lattice tier c lands    *)
(* the composite at band c + 1 (multiplier 1 + lattice c + amplitude 0;     *)
(* the proof mirrors face.v:599-608 with the tier generalized).             *)
Theorem synface_band_frame : forall c : nat,
  synface_lat_face c -> s17_band (S c).
Proof.
  intros c hlat. unfold s17_band. intro n. apply s17_nltS_intro.
  apply N.lt_le_trans with (s17_L n * p2 n)%N.
  - apply s17_kick_cap_Prop.
  - replace (S c * n)%nat with (c * n + n)%nat by lia.
    rewrite s17_p2_add.
    apply N.mul_le_mono_r. apply s17_nleS_elim. apply hlat.
Defined.

(* [unconditional frame] the BBP-side notch ledger: lattice tier c lands    *)
(* the window under 2^((8c+4)K + (6c+4)): multiplier 4K (base 16) +         *)
(* lattice c*(8K+6) on the s17_D stretch + constant 4 (16 = 2^4), amplitude *)
(* zero (the proof mirrors face.v:626-647 with the tier generalized).       *)
Theorem synface_bbp_frame : forall c K : nat,
  synface_lat_face c ->
  NltS (s17_BBP_M K) (p2 ((8 * c + 4) * K + (6 * c + 4))).
Proof.
  intros c K hlat. apply s17_nltS_intro.
  pose proof (s17_nltS_elim _ _ (hya_sigma17_bbp_cap K)) as Hcap.
  assert (HD : (s17_D K <= p2 (c * (8 * K + 6)))%N)
    by (apply s17_nleS_elim; apply hlat).
  assert (Hp16 : (p16 K = p2 (4 * K)%nat)%N) by apply s17_p16_eq_p2.
  rewrite Hp16 in Hcap.
  assert (H16 : (16 * s17_D K * p2 (4 * K)
                 <= p2 4 * s17_D K * p2 (4 * K))%N).
  { rewrite <- s17_p2_4. apply N.le_refl. }
  assert (Hmul : (p2 4 * s17_D K * p2 (4 * K)
                  <= p2 4 * p2 (c * (8 * K + 6)) * p2 (4 * K))%N).
  { apply N.mul_le_mono_r. apply N.mul_le_mono_l. exact HD. }
  assert (Hjoin : (p2 4 * p2 (c * (8 * K + 6)) * p2 (4 * K)
                   = p2 (4 + (c * (8 * K + 6) + 4 * K)))%N).
  { rewrite (s17_p2_add 4 (c * (8 * K + 6) + 4 * K)).
    rewrite (s17_p2_add (c * (8 * K + 6)) (4 * K)).
    rewrite N.mul_assoc. reflexivity. }
  assert (Hfin : (p2 (4 + (c * (8 * K + 6) + 4 * K))
                  = p2 ((8 * c + 4) * K + (6 * c + 4)))%N)
    by (f_equal; lia).
  lia.
Defined.

(* -- *)
(* 3. Consumption corollaries: the certified tier 2 and the one-notch seat  *)
(* -- *)

(* [unconditional frame instance] the general frame at tier 2 reproduces    *)
(* the source BBP window exponent: (8*2+4)K + (6*2+4) = 20K + 16, the       *)
(* statement face of hya_sigma17_bbpwin_cond (face.v:626 via :528).         *)
Theorem synface_bbpwin20K16_lat2 : s17_lattice2_face ->
  forall K : nat, NltS (s17_BBP_M K) (p2 (20 * K + 16)).
Proof.
  intro h. exact (fun K : nat => synface_bbp_frame 2 K h).
Defined.

(* [unconditional frame instance] the one-notch seat lands band 4:          *)
(* multiplier 1 + lattice 3 + amplitude 0.                                  *)
Theorem synface_band4_lat3 : synface_lat3_face -> s17_band 4.
Proof.
  intro h. exact (synface_band_frame 3 h).
Defined.

(* [unconditional frame instance] the one-notch BBP window: (8*3+4)K +      *)
(* (6*3+4) = 28K + 22 (lattice notch 24K + 18 dominant).                    *)
Theorem synface_bbpwin28K22_lat3 : synface_lat3_face ->
  forall K : nat, NltS (s17_BBP_M K) (p2 (28 * K + 22)).
Proof.
  intro h. exact (fun K : nat => synface_bbp_frame 3 K h).
Defined.

(* [unconditional] the one-notch drop propagates upward through the face    *)
(* raise lemma (face.v:576): tier 3 lifts every band k >= 4.                *)
Theorem synface_band_ge4_lat3 : synface_lat3_face ->
  forall k : nat, (4 <= k)%nat -> s17_band k.
Proof.
  intros h k Hk. apply (s17_band_raise 4 k). exact Hk.
  exact (synface_band_frame 3 h).
Defined.

(* -- *)
(* 4. Readings (machine instances only; readings level, no universal claim) *)
(* -- *)

(* [unconditional readings] instance readings of the one-notch face:        *)
(* L_12 = 27720 <= 2^36 and L_24 = 5354228880 <= 2^72.                      *)
Lemma synface_lat3_read12 : NleS (s17_L 12) (p2 36).
Proof. vm_compute. reflexivity. Defined.

Lemma synface_lat3_read24 : NleS (s17_L 24) (p2 72).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the source value face mirrored through the      *)
(* consumption require: s17_BBP_M 1 = 28333712 (face.v:570).                *)
Lemma synface_bbp_M1_mirror : s17_BBP_M 1 = 28333712%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] instance reading of the source composite        *)
(* exponent at K = 1: s17_BBP_M 1 < 2^36 (the 20K+16 window at K = 1).      *)
Lemma synface_bbpwin_read1 : NltS (s17_BBP_M 1) (p2 36).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 5. Assumption census (house abl9 pattern; 16 constants, all Closed)      *)
(* -- *)

Print Assumptions synface_band3_lat2.
Print Assumptions synface_band17_lat2.
Print Assumptions synface_band_ge3_lat2.
Print Assumptions synface_bbpwin_lat2.
Print Assumptions synface_lat_face.
Print Assumptions synface_lat3_face.
Print Assumptions synface_band_frame.
Print Assumptions synface_bbp_frame.
Print Assumptions synface_bbpwin20K16_lat2.
Print Assumptions synface_band4_lat3.
Print Assumptions synface_bbpwin28K22_lat3.
Print Assumptions synface_band_ge4_lat3.
Print Assumptions synface_lat3_read12.
Print Assumptions synface_lat3_read24.
Print Assumptions synface_bbp_M1_mirror.
Print Assumptions synface_bbpwin_read1.
