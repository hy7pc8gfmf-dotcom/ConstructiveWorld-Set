(* ========================================================================= *)
(* zt_asm_bridge.v                                                           *)
(* Ticket no.:     ZT-HANDOVER seat zt-assembly-cast (SHARED        *)
(*                 section 2 row 42, phase 2 seat 3).                        *)
(* Mission.        The total-assembly bridge over the certified pn3 chain:   *)
(*                 the two-slot bridge face (H1 = UnifFace, H2 = track_face  *)
(*                 gate alignment) delivering IsNormal_base16, the orbit     *)
(*                 instance UnifFace(bc_orbit)/H1+H2 => Normal16(pi), the    *)
(*                 scale-matched pi-bind conditional carrier, witness rows.  *)
(* Dependencies.   C0_SetOrderQ, C0_DigitStream, C0_EquidistNormal,          *)
(*                 pn3_atan_series, pn3_bbp_formula, pn3_bailey_crandall,    *)
(*                 Stdlib Bool/NArith/ZArith/QArith/Qabs/Qminmax/Lqa/List.   *)
(* Statement faces: asm_unifface_H1_H2__normal16; asm_orbit_H1_H2__normal16; *)
(*                 asm_pibind_matched_conditional (premise stated, NOT       *)
(*                 discharged); pins wbbp_B25_pin, wpi_part25_pin,           *)
(*                 wgap25_pin, wgap25_le_bound_pin, wwidth_contract_pin;     *)
(*                 carriers wgap25, wbind_bound25, wrow_heads,               *)
(*                 wrow_bind_faces.                                          *)
(* Source routing: pn3_bailey_crandall.v:613-622, 177-178, 213-218,          *)
(*                 52-53, 560-583, 595-596; pn3_bbp_formula.v:648-651,       *)
(*                 786, 947-950; pn3_atan_series.v:56, 329, 371, 384,        *)
(*                 1029-1039; C0_SetOrderQ.v:312; detailed notes in the      *)
(*                 Section 0 comment block below.                            *)
(* References.     Bailey-Borwein-Plouffe, Math. Comp. 66 (1997), 903-913;   *)
(*                 Bailey-Crandall, Experimental Math. 10 (2001), 191-206    *)
(*                 (Hypothesis A, Theorem 1); Machin (1706).                 *)
(* Constructivity. Zero axioms, zero assumptions, Set-carried statements     *)
(*                 only, proofs end Defined.                                 *)
(* Build.          python3 -I scripts/zt-assembly-cast_build.py              *)
(* ========================================================================= *)

Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal
               pn3_atan_series pn3_bbp_formula pn3_bailey_crandall.
From Stdlib Require Import Bool NArith ZArith QArith Qabs Qminmax Lqa List.

Open Scope Q_scope.

(* ----------------------------------------------------------------- *)
(* Section 0.  Source routing notes (registration face).              *)
(*                                                                    *)
(* Certified consumption, verbatim theorem reuse: pn3_bailey_crandall *)
(* .v:613-614 (bbp16_pending_face, the packaged slot) and :616-622    *)
(* (bbp16_pending__normal16); :177-178 (UnifFace) and :213-218        *)
(* (track_face); :52-53 (bc_orbit); :560-583 (hypA_normal_modulus);   *)
(* :595-596 (IsNormal_base16).  pn3_bbp_formula.v:648-651 (bbp_B,     *)
(* bbp_width), :786 (bbp_B_tail), :947-950 (bbp_pi4_conditional_      *)
(* agreement, the certified leaf whose premise pairs the pi-scale     *)
(* series bbp_B with the pi/4-scale face pi4_part; this leaf carries  *)
(* the corrected pi-scale pairing as a NEW conditional statement and  *)
(* touches no certified file).  pn3_atan_series.v:1029-1039 (pi4_part,*)
(* pi4_width, pi_part, pi_width); :56/329/371/384 (qleS_intro,        *)
(* qabs_split, qabs_ge_self, qabs_ge_opp).  C0_SetOrderQ.v:312        *)
(* (Qabs_triangle_S).                                                 *)
(*                                                                    *)
(* E1 factor-4 finding = canon/3slot/sd2-h2-gate.md section 4: the    *)
(* errata wording belongs to the errata lane (NT-7) and the numeric   *)
(* discharge leaf to NT-8/E2; neither is attempted here, and the      *)
(* corrected conditional keeps its premise explicitly open.           *)
(* Obligation ledger ring 7 to 8 = the canon/fw obligation ledger     *)
(* (H2 = BBP formula leaf + hex extractor leaf + pi-bind;             *)
(* the extractor rides this build at certificate level, not compiled  *)
(* here because this bridge does not Require it).                     *)
(*                                                                    *)
(* Expected pin values were recomputed independently with exact       *)
(* integer arithmetic (fractions.Fraction, zero floating point) in    *)
(* scripts/zt-assembly-cast_witness_values.py, which cross-checks     *)
(* nine certified upstream vm_compute pins before any new value is    *)
(* emitted, then verifies the pin literals inside this file           *)
(* (--check-v mode).                                                  *)
(* ----------------------------------------------------------------- *)

(* ----------------------------------------------------------------- *)
(* Section 1.  The two-slot bridge (statement face).                  *)
(*                                                                    *)
(* The certified chain packages the two open premises in one record    *)
(* (bbp16_pending_face).  The assembly narration discipline requires   *)
(* BOTH slots carried by name (canon/3slot/sd2-h2-gate.md section 5    *)
(* item E5; b1-wallshape Corollary W3 two-slot wording): slot H1 is    *)
(* the uniformity face UnifFace (the mechanism-3 output premise, an    *)
(* open mathematical debt), slot H2 is the gate-alignment face         *)
(* track_face (the engineering chain priced by the BBP formula leaf,   *)
(* the hex extractor leaf and the pi-bind).  Zero new mathematical    *)
(* content: the proof routes through the certified reduction.          *)
(* ----------------------------------------------------------------- *)

Theorem asm_unifface_H1_H2__normal16 :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi) (u : N -> Q),
    UnifFace u ->
    track_face 16%N pi Wpi u ->
    IsNormal_base16 pi Wpi.
Proof.
  intros pi Wpi u H1 H2.
  exact (bbp16_pending__normal16 pi Wpi (existT _ u (pair H1 H2))).
Defined.

(* The orbit-instance form: UnifFace(bc_orbit) / H1+H2 => Normal16.    *)

Theorem asm_orbit_H1_H2__normal16 :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi) (x0 : Q) (r : N -> Q),
    UnifFace (bc_orbit 16%N x0 r) ->
    track_face 16%N pi Wpi (bc_orbit 16%N x0 r) ->
    IsNormal_base16 pi Wpi.
Proof.
  intros pi Wpi x0 r H1 H2.
  exact (asm_unifface_H1_H2__normal16 pi Wpi (bc_orbit 16%N x0 r) H1 H2).
Defined.

(* ----------------------------------------------------------------- *)
(* Section 2.  Scale-matched pi-bind conditional carrier.              *)
(*                                                                    *)
(* The certified agreement theorem bbp_pi4_conditional_agreement       *)
(* (pn3_bbp_formula.v:947-950) pairs bbp_B (pi-scale) against pi4_part *)
(* (pi/4-scale); the premise gap tends to 3*pi/4 (canon/3slot/         *)
(* sd2-h2-gate.md section 4, factor-4 finding).  This section casts   *)
(* the SAME conditional shape with the corrected pi-scale pairing     *)
(* (pi_part = 4*pi4_part, pn3_atan_series.v:1037) as a new standalone  *)
(* statement.  The premise stays stated-not-discharged here: the      *)
(* numeric discharge leaf (E2/NT-8) and the errata wording (E1/NT-7)  *)
(* belong to their named tickets.  The proof mirrors the certified    *)
(* one: it consumes only bbp_B_tail and the absolute-value split      *)
(* helpers, so it is Closed like its upstream counterpart.            *)
(* ----------------------------------------------------------------- *)

Theorem asm_pibind_matched_conditional : forall (K0 : nat) (eps : Q),
  QltS 0 eps ->
  QleS (bbp_width K0 + Qabs (bbp_B K0 - pi_part K0)) eps ->
  forall K1 : nat, (K0 <= K1)%nat -> QleS (Qabs (bbp_B K1 - pi_part K0)) eps.
Proof.
  intros K0 eps Heps Hp K1 HK.
  assert (HT : QleS (Qabs (bbp_B K1 - bbp_B K0)) (bbp_width K0))
    by (apply bbp_B_tail; exact HK).
  apply qleS_intro.
  apply (Qle_trans _ (Qabs (bbp_B K1 - bbp_B K0) + Qabs (bbp_B K0 - pi_part K0))).
  - destruct (qabs_split (bbp_B K1 - pi_part K0)) as [[Hd1 Hd2]|[Hd1 Hd2]].
    + rewrite (qeqS_imp _ _ Hd2).
      pose proof (qleS_imp _ _ (qabs_ge_self (bbp_B K1 - bbp_B K0))) as G1.
      pose proof (qleS_imp _ _ (qabs_ge_self (bbp_B K0 - pi_part K0))) as G2.
      pose proof (qleS_imp _ _ HT) as HT'.
      pose proof (qleS_imp _ _ Hp) as Hp'.
      lra.
    + rewrite (qeqS_imp _ _ Hd2).
      pose proof (qleS_imp _ _ (qabs_ge_opp (bbp_B K1 - bbp_B K0))) as G1.
      pose proof (qleS_imp _ _ (qabs_ge_opp (bbp_B K0 - pi_part K0))) as G2.
      pose proof (qleS_imp _ _ HT) as HT'.
      pose proof (qleS_imp _ _ Hp) as Hp'.
      lra.
  - pose proof (qleS_imp _ _
          (Qabs_triangle_S (bbp_B K1 - bbp_B K0) (bbp_B K0 - pi_part K0))) as T1.
    pose proof (qleS_imp _ _ HT) as HT'.
    pose proof (qleS_imp _ _ Hp) as Hp'.
    lra.
Defined.

(* ----------------------------------------------------------------- *)
(* Section 3.  Witness computation rows (value gate face).             *)
(*                                                                    *)
(* The rows evaluate the slot carriers at concrete nodes through this  *)
(* leaf's own symbols; expected values follow the upstream pin form    *)
(* (vm_compute + reflexivity) and were recomputed independently by     *)
(* exact integer arithmetic in                                         *)
(* scripts/zt-assembly-cast_witness_values.py (nine certified upstream *)
(* pins matched first; then the pin literals below are re-checked      *)
(* against the independent computation by the same script --check-v).  *)
(* Grade label: the pins are data-consistency faces over exported      *)
(* certified definitions; no discharge is claimed.                    *)
(* ----------------------------------------------------------------- *)

Definition wgap25 : Q := Qabs (bbp_B 25 - pi_part 25).

Definition wbind_bound25 : Q := bbp_width 25 + pi_width 25.

Definition wrow_heads : list Q :=
  bbp_B 0 :: bbp_B 1 :: bbp_B 2 :: pi_part 0 :: pi_part 1 :: pi_part 2 :: nil.

Definition wrow_bind_faces : list Q :=
  wgap25 :: wbind_bound25 :: bbp_width 25 :: pi_width 25
    :: bbp_width 26 :: nil.

Lemma wbbp_B25_pin : QeqS (bbp_B 25)
  (108324184466275675838875188035624732680115238531457254711397142579851512168018083265571968103207
   # 34480658828412155827683127572354961054703297411977411444316343826968856996382682716722692096000).
Proof. vm_compute. reflexivity. Defined.

Lemma wpi_part25_pin : QeqS (pi_part 25)
  (3254894589036536942992514554068238016602326207190975982071401198092902270322298061808410886702738362699556023929719973143562425996583066362237840282013585401100283933010485976
   # 1036065126176456186462406787789639835253062614464146747977178909353205214512062322309318672983981138231571383084701295408324898906591872278060151302270242013037204742431640625).
Proof. vm_compute. reflexivity. Defined.

Lemma wgap25_pin : QeqS (Qabs (bbp_B 25 - pi_part 25))
  (17659665712530682255263472172427417498329198705784809928417234854306094020122380763499421537563642438062558248963192247455304245748772623547790719500145632714229509083512983538432965228218334900624359377823647677553
   # 1002484878643388051272841206922192115827960457090800221578238818834004772014957889674919370334878704529550166218901085790984593802061654234787517798087995829545458148822939923849803898718842995605504000000000000000000000000000000000000000000000000000).
Proof. vm_compute. reflexivity. Defined.

Lemma wgap25_le_bound_pin : BoolEq (Qle_bool wgap25 wbind_bound25) true.
Proof. vm_compute. reflexivity. Defined.

Lemma wwidth_contract_pin :
  BoolEq (Qle_bool (bbp_width 26) ((1 # 16) * bbp_width 25)) true.
Proof. vm_compute. reflexivity. Defined.

(* ----------------------------------------------------------------- *)
(* Section 4.  Assumption audit.                                      *)
(* ----------------------------------------------------------------- *)

Print Assumptions asm_unifface_H1_H2__normal16.
Print Assumptions asm_orbit_H1_H2__normal16.
Print Assumptions asm_pibind_matched_conditional.
Print Assumptions wbbp_B25_pin.
Print Assumptions wpi_part25_pin.
Print Assumptions wgap25_pin.
Print Assumptions wgap25_le_bound_pin.
Print Assumptions wwidth_contract_pin.
Print Assumptions bbp16_pending__normal16.
Print Assumptions hypA_normal_modulus.
Print Assumptions unif_word_freq.
Print Assumptions bbp_pi4_conditional_agreement.
