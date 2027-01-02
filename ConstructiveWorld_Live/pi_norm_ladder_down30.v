(* Mission. pi_norm_ladder_down30 module (pi-normality breakthrough
   campaign, seat ln2-down30, ticket math-ladder-down30-w113): the
   thirtieth consumption layer over the linform ladder. The layer-29
   module is LANDED (work-order first action: ls of
   pi_norm_ladder_down29.v returned the file present with its .vo and
   receipts on disk), so this layer consumes the LANDED layer-29 face
   directly and extrapolates it by one rung. Five face classes: (1) the
   LF twenty-eight-fold product exactness face
   LF(1,1,2^j1)*..*LF(1,1,2^j28) = 2^(sum+112)*odd; (2) the
   novemvigintuple bite iteration, twenty-nine bite values read exactly
   536870912*odd (the next link of the chain octovigintuple
   268435456*odd); (3) the weave family member n = 26, the FOURTEENTH
   redemption of the consumed general face weave_general_exact (n=13
   layer 16, n=14 layer 17, n=15 layer 18, n=16 layer 19, n=17 layers
   20/21 double-frozen, n=18 layer 22, n=19 layer 23, n=20 layer 24,
   n=21 layer 25, n=22 layer 26, n=23 layer 27, n=24 the layer-28
   ticket, n=25 layer 29 landed, n=26 here; the seat grep-verified n=26
   unclaimed across the whole lineage tree before casting, the only hits
   being layer-29 PROGRAM-level direction notes and the unrelated
   ord-band cert family); (4) the doubling walk window j = 13..124 at
   cap 128; (5) four Qed-sealed reading pins with bare Z-literal rung
   arguments (the layer-23 VM unary-explosion lesson).
   No arity-growing parity helper is cast (down16-29 precedent).
   Work-order literals verified correct this wave, machine-adjudicated:
   the bite constant 536870912 is exactly 2^29, the LF offset
   112 = 28 * 4, and the weave exponent slot is j' + 30 (preverify
   check08) - no erratum.
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
     pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
     + pi_norm_ladder_down2..down19 + pi_norm_weave_general +
     pi_norm_ladder_down21 + pi_norm_ladder_down23 + pi_norm_ladder_down25
     + pi_norm_ladder_down27 + pi_norm_ladder_down29 (27 modules; source
     axis census against the true-origin seats on the copied tree, 27/27
     md5 OK, out/closure-md5-true-origin-ln2-down30.log; the copied .vo
     generation is coherent, validated by the layer-27 and layer-29
     rocqchk receipts).
   References. Work order push-113 seat ln2-down30 (ticket
     math-ladder-down30-w113); shared canon SHARED-PI-NORM-20261228-v8.md
     (md5 684695d9); layer-29 module pi_norm_ladder_down29.v consumed by
     name; all literals pre-verified by exact integer arithmetic (python
     -I, out/preverify_down30.log, 26 checks ALL_OK).
   Constructivity. scan-clean: no Axiom, no Admitted, no sorry, no
     vm_cast_no_check, no Reals, no bare-Prop data statements; algebra
     faces end in Defined; every vm_compute reading face is Qed-sealed
     (canon v8 s14.3); no Print or Compute block in the delivered body
     (assumption audit rides a separate receipt-level probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" loading the
     copied upstream .vo closure, then rocqchk -o -bytecode-compiler yes. *)

(* ========================================================================= *)
(* Honest anchor (campaign label E-a, carried in-body per shared canon s4).  *)
(* This file carries NO claim about the normality of pi in any base; the     *)
(* Bailey-Crandall wall (level 5, campaign gap GAP-13a) stays open. Layering*)
(* labels per the campaign four-label contract, English forms (CJK=0 gate):  *)
(* THEOREM level = proved faces (Sections 1-7 with kernel-checked proofs);   *)
(* PILOT READING level = the per-coordinate value batteries (Qed-sealed);    *)
(* CONJECTURE level = none cast (no new conjecture statement face);          *)
(* PROGRAM level = direction notes (Section 8). No conjecture is discharged  *)
(* beyond the consumed layer-29 ones. Zero normality language; nothing       *)
(* conjectural is promoted anywhere.                                         *)
(* ========================================================================= *)

Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.
Require Import pi_norm_linform_ladder.
Require Import pi_norm_linform_downstream.
Require Import pi_norm_ladder_down2.
Require Import pi_norm_ladder_down3.
Require Import pi_norm_weave_general.
Require Import pi_norm_ladder_down4.
Require Import pi_norm_ladder_down5.
Require Import pi_norm_ladder_down6.
Require Import pi_norm_ladder_down7.
Require Import pi_norm_ladder_down8.
Require Import pi_norm_ladder_down9.
Require Import pi_norm_ladder_down10.
Require Import pi_norm_ladder_down11.
Require Import pi_norm_ladder_down12.
Require Import pi_norm_ladder_down13.
Require Import pi_norm_ladder_down14.
Require Import pi_norm_ladder_down15.
Require Import pi_norm_ladder_down16.
Require Import pi_norm_ladder_down17.
Require Import pi_norm_ladder_down18.
Require Import pi_norm_ladder_down19.
Require Import pi_norm_ladder_down21.
Require Import pi_norm_ladder_down23.
Require Import pi_norm_ladder_down25.
Require Import pi_norm_ladder_down27.
Require Import pi_norm_ladder_down29.

Open Scope Z_scope.

(* ===== *) (* Section 1. The rung-power collapse helper (theorem level). *)

(* Rung-power product helper: twenty-eight rung powers 2^(j+4) collapse
   into the single power of the summed exponent plus 112. Next verifiable
   action: none - consumed by the twenty-eight-fold face below; a
   twenty-nine-fold form is castable identically. *)
Lemma d30_pow_rung_mul28 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 : nat,
2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4) * 2 ^ Z.of_nat (Nat.add j3 4)
  * 2 ^ Z.of_nat (Nat.add j4 4) * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4)
  * 2 ^ Z.of_nat (Nat.add j7 4) * 2 ^ Z.of_nat (Nat.add j8 4) * 2 ^ Z.of_nat (Nat.add j9 4)
  * 2 ^ Z.of_nat (Nat.add j10 4) * 2 ^ Z.of_nat (Nat.add j11 4) * 2 ^ Z.of_nat (Nat.add j12 4)
  * 2 ^ Z.of_nat (Nat.add j13 4) * 2 ^ Z.of_nat (Nat.add j14 4) * 2 ^ Z.of_nat (Nat.add j15 4)
  * 2 ^ Z.of_nat (Nat.add j16 4) * 2 ^ Z.of_nat (Nat.add j17 4) * 2 ^ Z.of_nat (Nat.add j18 4)
  * 2 ^ Z.of_nat (Nat.add j19 4) * 2 ^ Z.of_nat (Nat.add j20 4) * 2 ^ Z.of_nat (Nat.add j21 4)
  * 2 ^ Z.of_nat (Nat.add j22 4) * 2 ^ Z.of_nat (Nat.add j23 4) * 2 ^ Z.of_nat (Nat.add j24 4)
  * 2 ^ Z.of_nat (Nat.add j25 4) * 2 ^ Z.of_nat (Nat.add j26 4) * 2 ^ Z.of_nat (Nat.add j27 4)
  * 2 ^ Z.of_nat (Nat.add j28 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) j28) 112).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5), (Hr j6), (Hr j7), (Hr j8), (Hr j9), (Hr j10), (Hr j11), (Hr j12), (Hr j13), (Hr j14), (Hr j15), (Hr j16), (Hr j17), (Hr j18), (Hr j19), (Hr j20), (Hr j21), (Hr j22), (Hr j23), (Hr j24), (Hr j25), (Hr j26), (Hr j27), (Hr j28).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) j28) 112))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4 + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8 + Z.of_nat j9 + Z.of_nat j10 + Z.of_nat j11 + Z.of_nat j12 + Z.of_nat j13 + Z.of_nat j14 + Z.of_nat j15 + Z.of_nat j16 + Z.of_nat j17 + Z.of_nat j18 + Z.of_nat j19 + Z.of_nat j20 + Z.of_nat j21 + Z.of_nat j22 + Z.of_nat j23 + Z.of_nat j24 + Z.of_nat j25 + Z.of_nat j26 + Z.of_nat j27 + Z.of_nat j28 + 112)
    by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  replace (2 ^ 112%Z) with 5192296858534827628530496329220096%Z by reflexivity.
  ring.
Defined.

(* ===== *) (* Section 2. The LF-side twenty-eight-fold product exactness face (theorem level). *)

(* LF twenty-eight-fold product exactness: twenty-eight LF(1,1,2^j) rungs
   with j >= 2 multiply to 2^(j1+..+j28+112)*odd - exact, zero slack. This
   extrapolates the landed layer-29 twenty-seven-fold face by the identical
   two-witness form (the landed layer-29 summary is lifted verbatim into
   Section 7 and its twenty-seven-fold face stays the consumed rung below
   this one). The odd core rides the CONSUMED d15_odd_mul_odd14 on the
   first fourteen witnesses plus the binary ld_mul_odd fourteen times.
   Next verifiable action: a twenty-nine-fold LF face is castable
   identically (exponent sum + 116); the novemvigintuple bite iteration
   below is the bite side. *)
Lemma d30_lf_twentyeight_mul_exact28 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat ->
  exists w : Z,
LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3)
    * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
    * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9)
    * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
    * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
    * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
    * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21)
    * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
    * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26) * LF 1 1 (2 ^ Z.of_nat j27)
    * LF 1 1 (2 ^ Z.of_nat j28)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) j28) 112)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28.
  destruct (d3_lf_exact_rung_A1B1 j1 H1) as [w1 [E1 O1]].
  destruct (d3_lf_exact_rung_A1B1 j2 H2) as [w2 [E2 O2]].
  destruct (d3_lf_exact_rung_A1B1 j3 H3) as [w3 [E3 O3]].
  destruct (d3_lf_exact_rung_A1B1 j4 H4) as [w4 [E4 O4]].
  destruct (d3_lf_exact_rung_A1B1 j5 H5) as [w5 [E5 O5]].
  destruct (d3_lf_exact_rung_A1B1 j6 H6) as [w6 [E6 O6]].
  destruct (d3_lf_exact_rung_A1B1 j7 H7) as [w7 [E7 O7]].
  destruct (d3_lf_exact_rung_A1B1 j8 H8) as [w8 [E8 O8]].
  destruct (d3_lf_exact_rung_A1B1 j9 H9) as [w9 [E9 O9]].
  destruct (d3_lf_exact_rung_A1B1 j10 H10) as [w10 [E10 O10]].
  destruct (d3_lf_exact_rung_A1B1 j11 H11) as [w11 [E11 O11]].
  destruct (d3_lf_exact_rung_A1B1 j12 H12) as [w12 [E12 O12]].
  destruct (d3_lf_exact_rung_A1B1 j13 H13) as [w13 [E13 O13]].
  destruct (d3_lf_exact_rung_A1B1 j14 H14) as [w14 [E14 O14]].
  destruct (d3_lf_exact_rung_A1B1 j15 H15) as [w15 [E15 O15]].
  destruct (d3_lf_exact_rung_A1B1 j16 H16) as [w16 [E16 O16]].
  destruct (d3_lf_exact_rung_A1B1 j17 H17) as [w17 [E17 O17]].
  destruct (d3_lf_exact_rung_A1B1 j18 H18) as [w18 [E18 O18]].
  destruct (d3_lf_exact_rung_A1B1 j19 H19) as [w19 [E19 O19]].
  destruct (d3_lf_exact_rung_A1B1 j20 H20) as [w20 [E20 O20]].
  destruct (d3_lf_exact_rung_A1B1 j21 H21) as [w21 [E21 O21]].
  destruct (d3_lf_exact_rung_A1B1 j22 H22) as [w22 [E22 O22]].
  destruct (d3_lf_exact_rung_A1B1 j23 H23) as [w23 [E23 O23]].
  destruct (d3_lf_exact_rung_A1B1 j24 H24) as [w24 [E24 O24]].
  destruct (d3_lf_exact_rung_A1B1 j25 H25) as [w25 [E25 O25]].
  destruct (d3_lf_exact_rung_A1B1 j26 H26) as [w26 [E26 O26]].
  destruct (d3_lf_exact_rung_A1B1 j27 H27) as [w27 [E27 O27]].
  destruct (d3_lf_exact_rung_A1B1 j28 H28) as [w28 [E28 O28]].
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25 * w26 * w27 * w28).
  split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27, E28.
    assert (Hgen : forall A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25
                            A26 A27 A28
 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                            x26 x27 x28 : Z,
               A1 * x1 * (A2 * x2) * (A3 * x3) * (A4 * x4) * (A5 * x5) * (A6 * x6) * (A7 * x7) * (A8 * x8) *
                (A9 * x9) * (A10 * x10) * (A11 * x11) * (A12 * x12) * (A13 * x13) * (A14 * x14) * (A15 * x15) *
                (A16 * x16) * (A17 * x17) * (A18 * x18) * (A19 * x19) * (A20 * x20) * (A21 * x21) * (A22 * x22)
                * (A23 * x23) * (A24 * x24) * (A25 * x25) * (A26 * x26) * (A27 * x27) * (A28 * x28) = A1 * A2 *
                A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 *
                A20 * A21 * A22 * A23 * A24 * A25 * A26 * A27 * A28 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9
                * x10 * x11 * x12 * x13 * x14 * x15 * x16 * x17 * x18 * x19 * x20 * x21 * x22 * x23 * x24 * x25
                * x26 * x27 * x28)
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4)) (2 ^ Z.of_nat (Nat.add j2 4)) (2 ^ Z.of_nat (Nat.add j3 4)) (2 ^ Z.of_nat (Nat.add j4 4)) (2 ^ Z.of_nat (Nat.add j5 4)) (2 ^ Z.of_nat (Nat.add j6 4)) (2 ^ Z.of_nat (Nat.add j7 4)) (2 ^ Z.of_nat (Nat.add j8 4)) (2 ^ Z.of_nat (Nat.add j9 4)) (2 ^ Z.of_nat (Nat.add j10 4)) (2 ^ Z.of_nat (Nat.add j11 4)) (2 ^ Z.of_nat (Nat.add j12 4)) (2 ^ Z.of_nat (Nat.add j13 4)) (2 ^ Z.of_nat (Nat.add j14 4)) (2 ^ Z.of_nat (Nat.add j15 4)) (2 ^ Z.of_nat (Nat.add j16 4)) (2 ^ Z.of_nat (Nat.add j17 4)) (2 ^ Z.of_nat (Nat.add j18 4)) (2 ^ Z.of_nat (Nat.add j19 4)) (2 ^ Z.of_nat (Nat.add j20 4)) (2 ^ Z.of_nat (Nat.add j21 4)) (2 ^ Z.of_nat (Nat.add j22 4)) (2 ^ Z.of_nat (Nat.add j23 4)) (2 ^ Z.of_nat (Nat.add j24 4)) (2 ^ Z.of_nat (Nat.add j25 4)) (2 ^ Z.of_nat (Nat.add j26 4)) (2 ^ Z.of_nat (Nat.add j27 4)) (2 ^ Z.of_nat (Nat.add j28 4)) w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28).
    rewrite d30_pow_rung_mul28. ring.
  - assert (Hodd14 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14) = true)
      by exact (d15_odd_mul_odd14 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12 O13 O14).
    assert (Hodd15 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14) w15
                  Hodd14 O15).
    assert (Hodd16 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15) w16
                  Hodd15 O16).
    assert (Hodd17 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16) w17
                  Hodd16 O17).
    assert (Hodd18 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17) w18
                  Hodd17 O18).
    assert (Hodd19 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18) w19
                  Hodd18 O19).
    assert (Hodd20 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19) w20
                  Hodd19 O20).
    assert (Hodd21 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20) w21
                  Hodd20 O21).
    assert (Hodd22 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21) w22
                  Hodd21 O22).
    assert (Hodd23 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22) w23
                  Hodd22 O23).
    assert (Hodd24 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23) w24
                  Hodd23 O24).
    assert (Hodd25 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24) w25
                  Hodd24 O25).
    assert (Hodd26 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25 * w26) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25) w26
                  Hodd25 O26).
    assert (Hodd27 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25 * w26 * w27) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25 * w26) w27
                  Hodd26 O27).
    assert (Hodd28 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25 * w26 * w27 * w28) = true)
      by exact (ld_mul_odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25 * w26 * w27) w28
                  Hodd27 O28).
    exact (Hodd28).
Defined.

(* ===== *) (* Section 3. The novemvigintuple bite iteration (theorem level). *)

(* Bite novemvigintuple product: twenty-nine j>=2 bite values multiply to
   536870912*odd - the next link of the corollary chain quadruple 16*odd
   (layer 5) through octovigintuple 268435456*odd (layer 29, landed).
   Work-order literals verified correct this wave (preverify check08:
   536870912 = 2^29 exactly, v2 = 29; the certified chain 134217728*odd
   (layer-28 ticket) -> 268435456*odd (layer-29 landed form) ->
   536870912*odd continues). Parity closure rides the CONSUMED
   d15_odd_mul_odd14 on the first fourteen witnesses plus the binary
   ld_mul_odd fifteen times - the arity-growing odd_mul_oddN helper is
   NOT cast (down16-29 precedent). Next verifiable action: none at this
   tier; a thirty-fold 1073741824*odd link is castable by the identical
   consumed-faces form. *)
Lemma d30_bite_novemvigint_mul_exact29 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat ->
  exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
     * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
     * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
     * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
     * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
     * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
     * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
     * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
     * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
     * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28)) * (Dodd (2 ^ Z.of_nat j29) + q (2 ^ Z.of_nat j29))
    = 536870912 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29.
  destruct (d3_inner_sum_pow2_two_odd j1 H1) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j2 H2) as [h2 [E2 O2]].
  destruct (d3_inner_sum_pow2_two_odd j3 H3) as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd j4 H4) as [h4 [E4 O4]].
  destruct (d3_inner_sum_pow2_two_odd j5 H5) as [h5 [E5 O5]].
  destruct (d3_inner_sum_pow2_two_odd j6 H6) as [h6 [E6 O6]].
  destruct (d3_inner_sum_pow2_two_odd j7 H7) as [h7 [E7 O7]].
  destruct (d3_inner_sum_pow2_two_odd j8 H8) as [h8 [E8 O8]].
  destruct (d3_inner_sum_pow2_two_odd j9 H9) as [h9 [E9 O9]].
  destruct (d3_inner_sum_pow2_two_odd j10 H10) as [h10 [E10 O10]].
  destruct (d3_inner_sum_pow2_two_odd j11 H11) as [h11 [E11 O11]].
  destruct (d3_inner_sum_pow2_two_odd j12 H12) as [h12 [E12 O12]].
  destruct (d3_inner_sum_pow2_two_odd j13 H13) as [h13 [E13 O13]].
  destruct (d3_inner_sum_pow2_two_odd j14 H14) as [h14 [E14 O14]].
  destruct (d3_inner_sum_pow2_two_odd j15 H15) as [h15 [E15 O15]].
  destruct (d3_inner_sum_pow2_two_odd j16 H16) as [h16 [E16 O16]].
  destruct (d3_inner_sum_pow2_two_odd j17 H17) as [h17 [E17 O17]].
  destruct (d3_inner_sum_pow2_two_odd j18 H18) as [h18 [E18 O18]].
  destruct (d3_inner_sum_pow2_two_odd j19 H19) as [h19 [E19 O19]].
  destruct (d3_inner_sum_pow2_two_odd j20 H20) as [h20 [E20 O20]].
  destruct (d3_inner_sum_pow2_two_odd j21 H21) as [h21 [E21 O21]].
  destruct (d3_inner_sum_pow2_two_odd j22 H22) as [h22 [E22 O22]].
  destruct (d3_inner_sum_pow2_two_odd j23 H23) as [h23 [E23 O23]].
  destruct (d3_inner_sum_pow2_two_odd j24 H24) as [h24 [E24 O24]].
  destruct (d3_inner_sum_pow2_two_odd j25 H25) as [h25 [E25 O25]].
  destruct (d3_inner_sum_pow2_two_odd j26 H26) as [h26 [E26 O26]].
  destruct (d3_inner_sum_pow2_two_odd j27 H27) as [h27 [E27 O27]].
  destruct (d3_inner_sum_pow2_two_odd j28 H28) as [h28 [E28 O28]].
  destruct (d3_inner_sum_pow2_two_odd j29 H29) as [h29 [E29 O29]].
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26 * h27 * h28 * h29). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27, E28, E29. ring.
  - assert (Hodd14 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14) = true)
      by (apply d15_odd_mul_odd14; assumption).
    assert (Hodd15 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14) h15
                  Hodd14 O15).
    assert (Hodd16 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15) h16
                  Hodd15 O16).
    assert (Hodd17 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16) h17
                  Hodd16 O17).
    assert (Hodd18 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17) h18
                  Hodd17 O18).
    assert (Hodd19 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18) h19
                  Hodd18 O19).
    assert (Hodd20 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19) h20
                  Hodd19 O20).
    assert (Hodd21 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20) h21
                  Hodd20 O21).
    assert (Hodd22 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21) h22
                  Hodd21 O22).
    assert (Hodd23 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22) h23
                  Hodd22 O23).
    assert (Hodd24 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23) h24
                  Hodd23 O24).
    assert (Hodd25 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24) h25
                  Hodd24 O25).
    assert (Hodd26 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25) h26
                  Hodd25 O26).
    assert (Hodd27 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26 * h27) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26) h27
                  Hodd26 O27).
    assert (Hodd28 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26 * h27 * h28) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26 * h27) h28
                  Hodd27 O28).
    assert (Hodd29 : Z.odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26 * h27 * h28 * h29) = true)
      by exact (ld_mul_odd (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26 * h27 * h28) h29
                  Hodd28 O29).
    exact (Hodd29).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family via the CONSUMED GENERAL FORM (theorem level). *)

(* Family face, twenty-sixth member, RIDING THE CONSUMED GENERAL FORM: the
   general-n weave theorem weave_general_exact (pi_norm_weave_general,
   seat weave-general-mint 094) is instantiated at a twenty-six-element
   bite list - TWENTY-SIX j>=2 bite values times ONE j'>=2 LF rung reads
   exactly 2^(j'+30)*odd (n = 26 of the family 2^(j'+4+n)*odd; n = 13
   layer 16, n = 14 layer 17, n = 15 layer 18, n = 16 layer 19, n = 17
   layers 20/21 double-frozen, n = 18 layer 22, n = 19 layer 23, n = 20
   layer 24, n = 21 layer 25, n = 22 layer 26, n = 23 layer 27, n = 24 the
   layer-28 ticket, n = 25 layer 29 landed, n = 26 here). Redemption
   ledger: this is the FOURTEENTH redemption of the consumed general face
   along the layer line (the THIRTEENTH slot n = 25 is the landed layer-29
   face); per the work-order arbitration lineage the layer-29 seat claims
   n = 25, so n = 26 is this seat's member and the two supplies cannot
   collide (the seat grep-verified n=26 unclaimed across the whole lineage
   tree before casting). No new parity helper is cast and no per-layer
   arity growth happens - the only new carrier is the Forall premise
   builder below, the certified bites17_forall shape at twenty-six
   coordinates. Next verifiable action: further named members (n = 27,
   ...) are one-line instantiations of the same consumed general face plus
   the same-shape premise builder. *)
Lemma d30_bites26_forall : forall (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 : nat),
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat ->

  Forall (fun jj => (2 <= jj)%nat)
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26.
  apply Forall_cons. exact H1.
  apply Forall_cons. exact H2.
  apply Forall_cons. exact H3.
  apply Forall_cons. exact H4.
  apply Forall_cons. exact H5.
  apply Forall_cons. exact H6.
  apply Forall_cons. exact H7.
  apply Forall_cons. exact H8.
  apply Forall_cons. exact H9.
  apply Forall_cons. exact H10.
  apply Forall_cons. exact H11.
  apply Forall_cons. exact H12.
  apply Forall_cons. exact H13.
  apply Forall_cons. exact H14.
  apply Forall_cons. exact H15.
  apply Forall_cons. exact H16.
  apply Forall_cons. exact H17.
  apply Forall_cons. exact H18.
  apply Forall_cons. exact H19.
  apply Forall_cons. exact H20.
  apply Forall_cons. exact H21.
  apply Forall_cons. exact H22.
  apply Forall_cons. exact H23.
  apply Forall_cons. exact H24.
  apply Forall_cons. exact H25.
  apply Forall_cons. exact H26.
  constructor.
Defined.

(* The expanded-carrier twenty-sixth member: one-line consumption of the
   consumed general face. *)
Lemma d30_weave26_lf_cross_exact : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j' : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat ->
  (2 <= j')%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
     * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
     * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
     * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
     * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
     * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
     * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
     * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
     * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 30) * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 Hj'.
  destruct (weave_general_exact
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 :: nil)%nat j' Hj'
    (d30_bites26_forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26))
    as [w [E O]].
  exists w. split; [ | exact O].
  transitivity (prod_bites (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 :: nil)%nat
    * LF 1 1 (2 ^ Z.of_nat j')).
  - cbn [prod_bites]. ring.
  - cbn [length Nat.add] in E.
    exact E.
Defined.

(* The repeat-form twenty-sixth member, all bites at j = 2: the weave
   reads 2^(j'+30) * odd. One-line consumption of the consumed general
   face plus the consumed repeat2_forall premise (pi_norm_weave_general
   shape at twenty-six repeats). *)
Lemma d30_weave26_allbite2_exact : forall j' : nat, (2 <= j')%nat ->
  exists w : Z,
    prod_bites (repeat 2 26)%nat * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 30) * w /\ Z.odd w = true.
Proof.
  intros j' Hj'.
  destruct (weave_general_exact (repeat 2 26)%nat j' Hj' (repeat2_forall 26))
    as [w [E O]].
  exists w. split; [ | exact O].
  cbn [repeat length Nat.add] in E.
  exact E.
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..124 window at cap 128 (theorem level, one Qed battery). *)

(* The layer-29 named window extended: j = 13..124 at cap 128. Every rung
   in the window reads exactly j+4 (cap-stability consumption of the
   layer-5 uniform-cap theorem, which already covers all j >= 2; the
   window corollary pins the named range the work order names, tail
   j = 124 sits exactly AT the cap 128). Next verifiable action: the
   cap-128 battery below pins the one hundred twelve window values. *)
Lemma d30_doubling_exact_j13_j124 : forall j : nat,
  (13 <= j)%nat -> (j <= 124)%nat ->
  v2d 128%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj124.
  apply (d5_doubling_exact_uniform_cap j 128%nat); [lia | lia].
Defined.

(* Cap-128 battery over the j = 13..124 window: the one hundred twelve
   rungs read [17,18,...,128] (the head j=13 lands exactly on the window
   floor 17, the tail j=124 sits exactly AT the cap 128). Qed-sealed
   (pilot reading level). Next verifiable action: none - the uniform
   theorem already covers the whole family; the battery pins the window
   values. *)
Lemma d30_doubling_profile_cap128_j13_j124 :
  map (fun j => v2d 128%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 112)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::
  38::39::40::41::42::43::44::45::46::47::48::49::50::51::52::53::54::55::56::57::58::
  59::60::61::62::63::64::65::66::67::68::69::70::71::72::73::74::75::76::77::78::79::
  80::81::82::83::84::85::86::87::88::89::90::91::92::93::94::95::96::97::98::99::100::
  101::102::103::104::105::106::107::108::109::110::111::112::113::114::115::116::117::
  118::119::120::121::122::123::124::125::126::127::128::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The novemvigintuple iteration pinned at j = 2 twenty-nine times:
   bite(2^2) = 2*odd with odd half 105681, and the twenty-ninth power
   reads exactly 536870912*odd with odd core 105681^29. Qed-sealed. Next
   verifiable action: none - the exact theorem
   d30_bite_novemvigint_mul_exact29 already covers the family; the pin
   fixes the (2,2,...,2) twenty-nine coordinate. *)
Lemma d30_bite_novemvigint_value_2 :
  (Dodd 4 + q 4) ^ 29
  = 536870912 * 49649000410642307660319467825197932012145583330934751492606785053443843360959736307419869269162502537150952622069132387477857168198704587193887121
  /\ Z.odd 49649000410642307660319467825197932012145583330934751492606785053443843360959736307419869269162502537150952622069132387477857168198704587193887121 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF twenty-eight-fold product pinned at (j1..j28) = (2,3,4,5,6,7,8,
   9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29): the
   product reads exactly 2^546 * odd with odd core W30 (= W29 * core(2^29);
   the layer-29 pin value W29 is byte-cross-checked in the preverify log).
   Bare Z-literal rung arguments per the layer-23 VM unary-explosion
   lesson (2 ^ Z.of_nat <large nat literal> explodes unary inside the VM).
   Qed-sealed. Next verifiable action: none - the exact theorem
   d30_lf_twentyeight_mul_exact28 already covers the family; the pin
   fixes the (2,3,...,29) coordinate. *)
Lemma d30_lf_twentyeight_value_2_to_29 :
LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64
  * LF 1 1 128 * LF 1 1 256 * LF 1 1 512 * LF 1 1 1024 * LF 1 1 2048
  * LF 1 1 4096 * LF 1 1 8192 * LF 1 1 16384 * LF 1 1 32768 * LF 1 1 65536
  * LF 1 1 131072 * LF 1 1 262144 * LF 1 1 524288 * LF 1 1 1048576 * LF 1 1 2097152
  * LF 1 1 4194304 * LF 1 1 8388608 * LF 1 1 16777216 * LF 1 1 33554432 * LF 1 1 67108864
  * LF 1 1 134217728 * LF 1 1 268435456 * LF 1 1 536870912
  = 2 ^ 546
    * 275515296326675033803365192435795160737339024256469076870593569932411804599219293151931330960808407532717743881227818666449141016755973201237093046344555160661181603959093292549165198047010331777220917269492502706344738301210295856407255753347009762648691118930252632649331690890144233401933422466924670966291233979840956525302673725535948673518884369496168962309770057334256654160253081375888395004919023343277476546820512035211032241704923478462686482273829370833086930445788874527458037188977559030246848798224990411042324017038490934647871865874569166249509372953797469696495819091796875
  /\ Z.odd 275515296326675033803365192435795160737339024256469076870593569932411804599219293151931330960808407532717743881227818666449141016755973201237093046344555160661181603959093292549165198047010331777220917269492502706344738301210295856407255753347009762648691118930252632649331690890144233401933422466924670966291233979840956525302673725535948673518884369496168962309770057334256654160253081375888395004919023343277476546820512035211032241704923478462686482273829370833086930445788874527458037188977559030246848798224990411042324017038490934647871865874569166249509372953797469696495819091796875 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=26 member pinned at the recipe coordinates (twenty-six
   bites all j = 2, rung j' = 3) on the GENERAL-FACE carrier prod_bites:
   the weave product reads 2^33 * odd with odd core C26 = 105681^26 *
   1338755 (the layer-29 pin value C25 is byte-cross-checked in the
   preverify log). Qed-sealed. Next verifiable action: none - the exact
   theorems d30_weave26_lf_cross_exact and d30_weave26_allbite2_exact
   already cover the family; the pin fixes the repeat-2-twenty-six
   coordinate. *)
Lemma d30_weave26_value_repeat2_j3 :
  prod_bites (repeat 2 26)%nat * LF 1 1 (2 ^ Z.of_nat 3)
  = 2 ^ Z.of_nat (Nat.add 3 30)
    * 56314583019604692018983762938997106168478035725176971367428289277464271603909125645921885482059353223682005512676983711451151882794077155
  /\ Z.odd 56314583019604692018983762938997106168478035725176971367428289277464271603909125645921885482059353223682005512676983711451151882794077155 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the thirtieth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 14/15/16/17/18/19/21/23/25/27/29 by name. *)
Theorem d30_summary :
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat ->
      exists w : Z,
LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3)
        * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9)
        * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
        * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
        * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21)
        * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
        * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26) * LF 1 1 (2 ^ Z.of_nat j27)
        * LF 1 1 (2 ^ Z.of_nat j28)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) j28) 112)
      * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
        * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28)) * (Dodd (2 ^ Z.of_nat j29) + q (2 ^ Z.of_nat j29))
        = 536870912 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j' : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat ->  (2 <= j')%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 30) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 124)%nat ->
      v2d 128%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat ->
      exists w : Z,
LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3)
        * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9)
        * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
        * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
        * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21)
        * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
        * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26) * LF 1 1 (2 ^ Z.of_nat j27)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) 108)
      * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
        * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28))
        = 268435456 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j' : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->  (2 <= j')%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 29) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 120)%nat ->
      v2d 124%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
        * LF 1 1 (2 ^ Z.of_nat j21) * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
        * LF 1 1 (2 ^ Z.of_nat j25)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4)
          j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22)
          j23) j24) j25) 100)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat -> (2 <= j26)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26))
        = 67108864 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 27) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 112)%nat ->
      v2d 116%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
        * LF 1 1 (2 ^ Z.of_nat j21) * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8)
          j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) 92)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        = 16777216 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 25) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 104)%nat ->
      v2d 108%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
        * LF 1 1 (2 ^ Z.of_nat j21)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12)
          j13) j14) j15) j16) j17) j18) j19) j20) j21) 84)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22))
        = 4194304 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 23) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 96)%nat ->
      v2d 100%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15)
          j16) j17) j18) j19) 76)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20))
        = 1048576 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 21) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 88)%nat ->
      v2d 92%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1
          j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) 68)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        = 262144 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 20) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 80)%nat ->
      v2d 84%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4)
          j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) 64)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        = 131072 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 19) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 76)%nat ->
      v2d 80%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6)
          j7) j8) j9) j10) j11) j12) j13) j14) j15) 60)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        = 65536 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 18) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 72)%nat ->
      v2d 76%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8)
          j9) j10) j11) j12) j13) j14) 56)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        = 32768 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 17) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 68)%nat ->
      v2d 72%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10)
          j11) j12) j13) 52)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        = 16384 * w /\ Z.odd w = true) /\
  (forall j j' j'' jx jy jz jw jv ju jk jm jn jp : nat,
(2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat -> (2 <= jy)%nat -> (2 <=
  jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat -> (2 <= ju)%nat -> (2 <= jk)%nat -> (2 <= jm)%nat
  -> (2 <= jn)%nat -> (2 <= jp)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j'')) * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
        * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy)) * (Dodd (2 ^ Z.of_nat jz) + q (2 ^ Z.of_nat jz)) * (Dodd (2 ^ Z.of_nat jw) + q (2 ^ Z.of_nat jw))
        * (Dodd (2 ^ Z.of_nat jv) + q (2 ^ Z.of_nat jv)) * (Dodd (2 ^ Z.of_nat ju) + q (2 ^ Z.of_nat ju)) * (Dodd (2 ^ Z.of_nat jk) + q (2 ^ Z.of_nat jk))
        * (Dodd (2 ^ Z.of_nat jm) + q (2 ^ Z.of_nat jm)) * (Dodd (2 ^ Z.of_nat jn) + q (2 ^ Z.of_nat jn)) * (Dodd (2 ^ Z.of_nat jp) + q (2 ^ Z.of_nat jp))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 16) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 64)%nat ->
      v2d 68%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12)
          48)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        = 8192 * w /\ Z.odd w = true).
Proof.
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28;
          apply (d30_lf_twentyeight_mul_exact28 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29;
          apply (d30_bite_novemvigint_mul_exact29 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 Hj';
          apply (d30_weave26_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 Hj')|].
  split; [intros j H1 H2;
          apply (d30_doubling_exact_j13_j124 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27;
          apply (d29_lf_twentyseven_mul_exact27 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28;
          apply (d29_bite_octovigint_mul_exact28 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 Hj';
          apply (d29_weave25_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 Hj')|].
  split; [intros j H1 H2;
          apply (d29_doubling_exact_j13_j120 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25;
          apply (d27_lf_twentyfive_mul_exact25 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26;
          apply (d27_bite_hexavigint_mul_exact26 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23;
          apply (d27_weave23_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23)|].
  split; [intros j H1 H2;
          apply (d27_doubling_exact_j13_j112 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23;
          apply (d25_lf_twentythree_mul_exact23 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24;
          apply (d25_bite_tetravigint_mul_exact24 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21;
          apply (d25_weave21_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21)|].
  split; [intros j H1 H2;
          apply (d25_doubling_exact_j13_j104 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21;
          apply (d23_lf_twentyone_mul_exact21 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22;
          apply (d23_bite_duovigint_mul_exact22 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19;
          apply (d23_weave19_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19)|].
  split; [intros j H1 H2;
          apply (d23_doubling_exact_j13_j96 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19;
          apply (d21_lf_nineteen_mul_exact19 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20;
          apply (d21_bite_vigint_mul_exact20 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17;
          apply (d21_weave17_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17)|].
  split; [intros j H1 H2;
          apply (d21_doubling_exact_j13_j88 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17;
          apply (d19_lf_seventeen_mul_exact17 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18;
          apply (d19_bite_octodec_mul_exact18 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16;
          apply (d19_weave16_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16)|].
  split; [intros j H1 H2;
          apply (d19_doubling_exact_j13_j80 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16;
          apply (d18_lf_sixteen_mul_exact16 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17;
          apply (d18_bite_septendec_mul_exact17 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15;
          apply (d18_weave15_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15)|].
  split; [intros j H1 H2;
          apply (d18_doubling_exact_j13_j76 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15;
          apply (d17_lf_fifteen_mul_exact15 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16;
          apply (d17_bite_sexdec_mul_exact16 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14;
          apply (d17_weave14_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14)|].
  split; [intros j H1 H2;
          apply (d17_doubling_exact_j13_j72 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14;
          apply (d16_lf_fourteen_mul_exact14 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15;
          apply (d16_bite_quindec_mul_exact15 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13;
          apply (d16_weave13_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13)|].
  split; [intros j H1 H2;
          apply (d16_doubling_exact_j13_j68 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13;
          apply (d15_lf_thirteen_mul_exact13 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14;
          apply (d15_bite_quattuordec_mul_exact14 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14)|].
  split; [intros j j' j'' jx jy jz jw jv ju jk jm jn jp H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13;
          apply (d15_bite12_lf_cross_exact j j' j'' jx jy jz jw jv ju jk jm jn jp H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13)|].
  split; [intros j H1 H2;
          apply (d15_doubling_exact_j13_j64 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12;
          apply (d14_lf_twelve_mul_exact12 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12)|].
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13.
  apply (d14_bite_tredec_mul_exact13 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13).
Defined.

(* ===== *) (* Section 8. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (campaign gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d30_pow_rung_mul28,
     d30_lf_twentyeight_mul_exact28, d30_bite_novemvigint_mul_exact29,
     d30_bites26_forall, d30_weave26_lf_cross_exact,
     d30_weave26_allbite2_exact, d30_doubling_exact_j13_j124, d30_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d30_doubling_profile_cap128_j13_j124,
     d30_bite_novemvigint_value_2, d30_lf_twentyeight_value_2_to_29,
     d30_weave26_value_repeat2_j3.
   - CONJECTURE level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open
     (layer-7/9 archived probe readings remain the evidence; no uniform
     depth formula is claimed). Next verifiable action: extend the
     g(a) = 30720a^2+34471a+9670 probe window (python -I) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): the general-n
     bites-times-LF family face was minted upstream (pi_norm_weave_general,
     094) and is CONSUMED by name in this layer (Section 4, the fourteenth
     redemption n = 26; the landed layer-29 face claims n = 25 per the
     work-order arbitration lineage). Remaining directions: the
     twenty-nine-fold LF face (exponent sum + 116, identical two-witness
     form), the thirty-fold bite link 1073741824*odd (consumed
     d15_odd_mul_odd14 + ld_mul_odd form), the weave member n = 27
     (one-line instantiation), and the doubling window j = 13..128 at
     cap 132. Next verifiable action: cast the twenty-nine-fold LF face
     by the d30_lf_twentyeight_mul_exact28 form (zero new dependencies).
   Zero normality language anywhere; no conjecture is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
