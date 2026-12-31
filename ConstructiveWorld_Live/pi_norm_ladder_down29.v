(* Mission. pi_norm_ladder_down29 module, PI-NORM series: the twenty-ninth
   consumption layer over the linform ladder.  The layer-28 module is
   absent from the working tree, so this layer extrapolates the delivered
   layer-27 consumption face.  Five face classes: (1) the LF
   twenty-seven-fold product exactness LF(1,1,2^j1)*..*LF(1,1,2^j27) =
   2^(sum+108)*odd; (2) the octovigintuple bite iteration: twenty-eight
   bite values read exactly 268435456*odd = 2^28 * odd; (3) the weave
   family member n = 25, the THIRTEENTH reuse of the consumed general
   face weave_general_exact (a tree-wide name scan confirmed n=25
   unclaimed before this module was written); (4) the doubling walk
   window j = 13..120 at cap 124; (5) four Qed-sealed reading pins with
   bare Z-literal rung arguments (layer-23 VM unary-explosion lesson).
   No arity-growing parity helper is introduced (down16-27 precedent).
   Constants re-verified by exact integer arithmetic: 268435456 = 2^28, 108 = 27 * 4.
   Dependencies. Stdlib (ZArith, Lia, List) plus the single-root closure
   pi_norm_v2_pn_ge3, pi_norm_linform_ladder, pi_norm_linform_downstream,
   pi_norm_ladder_down2..down19, pi_norm_weave_general,
   pi_norm_ladder_down21/23/25/27 (26 modules; source-axis md5 census on
   the copied tree, out/closure-md5-true-origin-ln2-down29.log; binaries
   ride the coherent ln2-down27/src generation, layer-27 rocqchk audit).
   References. Shared canon SHARED-PI-NORM v8 (md5 684695d9); layer-27
   module pi_norm_ladder_down27.v consumed by name; literal pre-verify
   log out/preverify_down29.log (24 checks ALL_OK).
   Constructivity. scan-clean: no Axiom, no Admitted, no sorry, no
   vm_cast_no_check, no Reals, no bare-Prop data statements; algebra
   faces end in Defined; every vm_compute reading face is Qed-sealed
   (canon v8 s14.3); no Print or Compute block in the delivered body
   (the assumption audit rides a separate probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" loading the
   copied upstream .vo closure, then rocqchk -o -bytecode-compiler yes. *)

(* ========================================================================= *)
(* Honest anchor E-a, carried in-body per the shared canon s4.               *)
(* This file carries NO claim about the normality of pi in any base; the     *)
(* Bailey-Crandall wall (level 5, gap GAP-13a) stays open.  Layering         *)
(* labels per the four-label layering contract, English forms (CJK=0         *)
(* gate):                                                                    *)
(* THEOREM level = proved faces (Sections 1-7 with kernel-checked proofs);   *)
(* PILOT READING level = the per-coordinate value batteries (Qed-sealed);    *)
(* CONJECTURE level = none written (no new conjecture statement face);       *)
(* PROGRAM level = direction notes (Section 8). No conjecture is discharged  *)
(* beyond the consumed layer-27 ones. Zero normality language; nothing       *)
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

Open Scope Z_scope.

(* ===== *) (* Section 1. The rung-power collapse helper (theorem level). *)

(* Rung-power product helper: twenty-seven rung powers 2^(j+4) collapse
   into the single power of the summed exponent plus 108, consumed by the
   twenty-seven-fold face below; a twenty-eight-fold form can be written
   identically. *)
Lemma d29_pow_rung_mul27 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 : nat,
2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4) * 2 ^ Z.of_nat (Nat.add j3 4)
  * 2 ^ Z.of_nat (Nat.add j4 4) * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4)
  * 2 ^ Z.of_nat (Nat.add j7 4) * 2 ^ Z.of_nat (Nat.add j8 4) * 2 ^ Z.of_nat (Nat.add j9 4)
  * 2 ^ Z.of_nat (Nat.add j10 4) * 2 ^ Z.of_nat (Nat.add j11 4) * 2 ^ Z.of_nat (Nat.add j12 4)
  * 2 ^ Z.of_nat (Nat.add j13 4) * 2 ^ Z.of_nat (Nat.add j14 4) * 2 ^ Z.of_nat (Nat.add j15 4)
  * 2 ^ Z.of_nat (Nat.add j16 4) * 2 ^ Z.of_nat (Nat.add j17 4) * 2 ^ Z.of_nat (Nat.add j18 4)
  * 2 ^ Z.of_nat (Nat.add j19 4) * 2 ^ Z.of_nat (Nat.add j20 4) * 2 ^ Z.of_nat (Nat.add j21 4)
  * 2 ^ Z.of_nat (Nat.add j22 4) * 2 ^ Z.of_nat (Nat.add j23 4) * 2 ^ Z.of_nat (Nat.add j24 4)
  * 2 ^ Z.of_nat (Nat.add j25 4) * 2 ^ Z.of_nat (Nat.add j26 4) * 2 ^ Z.of_nat (Nat.add j27 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) 108).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5), (Hr j6), (Hr j7), (Hr j8), (Hr j9), (Hr j10), (Hr j11), (Hr j12), (Hr j13), (Hr j14), (Hr j15), (Hr j16), (Hr j17), (Hr j18), (Hr j19), (Hr j20), (Hr j21), (Hr j22), (Hr j23), (Hr j24), (Hr j25), (Hr j26), (Hr j27).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) 108))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4 + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8 + Z.of_nat j9 + Z.of_nat j10 + Z.of_nat j11 + Z.of_nat j12 + Z.of_nat j13 + Z.of_nat j14 + Z.of_nat j15 + Z.of_nat j16 + Z.of_nat j17 + Z.of_nat j18 + Z.of_nat j19 + Z.of_nat j20 + Z.of_nat j21 + Z.of_nat j22 + Z.of_nat j23 + Z.of_nat j24 + Z.of_nat j25 + Z.of_nat j26 + Z.of_nat j27 + 108)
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
  replace (2 ^ 108%Z) with 324518553658426726783156020576256%Z by reflexivity.
  ring.
Defined.

(* ===== *) (* Section 2. The LF-side twenty-seven-fold product exactness face (theorem level). *)

(* LF twenty-seven-fold product exactness: twenty-seven LF(1,1,2^j) rungs
   with j >= 2 multiply to 2^(j1+..+j27+108)*odd - exact, zero slack. This
   extrapolates the delivered layer-27 twenty-five-fold face by the
   identical two-witness form (the layer-28 twenty-six-fold face is absent
   and is not consumed). The odd core rides the CONSUMED d15_odd_mul_odd14
   on the first fourteen witnesses plus the binary ld_mul_odd thirteen
   times. A twenty-eight-fold LF face can be written identically
   (exponent sum + 112); the octovigintuple bite iteration below is the
   bite side. *)
Lemma d29_lf_twentyseven_mul_exact27 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 : nat,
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
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27.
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
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25 * w26 * w27).
  split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27.
    assert (Hgen : forall A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20
                            A21 A22 A23 A24 A25 A26 A27
                            x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                            x22 x23 x24 x25 x26 x27 : Z,
               A1 * x1 * (A2 * x2) * (A3 * x3) * (A4 * x4) * (A5 * x5) * (A6 * x6) * (A7 * x7) * (A8 *
                x8) * (A9 * x9) * (A10 * x10) * (A11 * x11) * (A12 * x12) * (A13 * x13) * (A14 * x14)
                * (A15 * x15) * (A16 * x16) * (A17 * x17) * (A18 * x18) * (A19 * x19) * (A20 * x20) *
                (A21 * x21) * (A22 * x22) * (A23 * x23) * (A24 * x24) * (A25 * x25) * (A26 * x26) *
                (A27 * x27)
               = A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16
                * A17 * A18 * A19 * A20 * A21 * A22 * A23 * A24 * A25 * A26 * A27 * x1 * x2 * x3 * x4
                * x5 * x6 * x7 * x8 * x9 * x10 * x11 * x12 * x13 * x14 * x15 * x16 * x17 * x18 * x19
                * x20 * x21 * x22 * x23 * x24 * x25 * x26 * x27)
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4)) (2 ^ Z.of_nat (Nat.add j2 4)) (2 ^ Z.of_nat (Nat.add j3 4)) (2 ^ Z.of_nat (Nat.add j4 4)) (2 ^ Z.of_nat (Nat.add j5 4)) (2 ^ Z.of_nat (Nat.add j6 4)) (2 ^ Z.of_nat (Nat.add j7 4)) (2 ^ Z.of_nat (Nat.add j8 4)) (2 ^ Z.of_nat (Nat.add j9 4)) (2 ^ Z.of_nat (Nat.add j10 4)) (2 ^ Z.of_nat (Nat.add j11 4)) (2 ^ Z.of_nat (Nat.add j12 4)) (2 ^ Z.of_nat (Nat.add j13 4)) (2 ^ Z.of_nat (Nat.add j14 4)) (2 ^ Z.of_nat (Nat.add j15 4)) (2 ^ Z.of_nat (Nat.add j16 4)) (2 ^ Z.of_nat (Nat.add j17 4)) (2 ^ Z.of_nat (Nat.add j18 4)) (2 ^ Z.of_nat (Nat.add j19 4)) (2 ^ Z.of_nat (Nat.add j20 4)) (2 ^ Z.of_nat (Nat.add j21 4)) (2 ^ Z.of_nat (Nat.add j22 4)) (2 ^ Z.of_nat (Nat.add j23 4)) (2 ^ Z.of_nat (Nat.add j24 4)) (2 ^ Z.of_nat (Nat.add j25 4)) (2 ^ Z.of_nat (Nat.add j26 4)) (2 ^ Z.of_nat (Nat.add j27 4)) w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27).
    rewrite d29_pow_rung_mul27. ring.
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
    exact (Hodd27).
Defined.

(* ===== *) (* Section 3. The octovigintuple bite iteration (theorem level). *)

(* Bite octovigintuple product: twenty-eight j>=2 bite values multiply to
   268435456*odd - the next link of the corollary chain quadruple 16*odd
   (layer 5) through hexavigintuple 67108864*odd (layer 27).  The literals
   are re-verified by exact integer arithmetic: 268435456 = 2^28 exactly,
   v2 = 28; the certified chain 33554432*odd (layer-26 form) ->
   67108864*odd (layer-27 form) -> 134217728*odd (the absent layer-28
   form) -> 268435456*odd continues.  Parity closure rides the CONSUMED
   d15_odd_mul_odd14 on the first fourteen witnesses plus the binary
   ld_mul_odd fourteen times - the arity-growing odd_mul_oddN helper is
   NOT introduced (down16-27 precedent).  A twenty-nine-fold
   536870912*odd link can be written by the identical consumed-faces
   form. *)
Lemma d29_bite_octovigint_mul_exact28 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 : nat,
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
    = 268435456 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28.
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
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26 * h27 * h28). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27, E28. ring.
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
    exact (Hodd28).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family via the CONSUMED GENERAL
   FORM (theorem level). *)

(* Family face, twenty-fifth member, RIDING THE CONSUMED GENERAL FORM: the
   general-n weave theorem weave_general_exact (pi_norm_weave_general) is
   instantiated at a twenty-five-element bite list - TWENTY-FIVE j>=2 bite
   values times ONE j'>=2 LF rung reads exactly 2^(j'+29)*odd (n = 25 of
   the family 2^(j'+4+n)*odd; n = 13 layer 16, n = 14 layer 17, n = 15
   layer 18, n = 16 layer 19, n = 17 delivered twice in layers 20/21,
   n = 18 layer 22, n = 19 layer 23, n = 20 layer 24, n = 21 layer 25,
   n = 22 layer 26, n = 23 layer 27, n = 24 the absent layer-28 slot,
   n = 25 here).  Reuse record: this is the THIRTEENTH reuse of the
   consumed general face along the layer line (the TWELFTH slot n = 24 is
   the absent layer-28 slot); the layer-28 slot claims n = 24, so n = 25
   is this module's member and the two supplies cannot collide (a
   tree-wide name scan confirmed n=25 unclaimed across the whole lineage
   tree before this module was written).  No new parity helper is
   introduced and no per-layer arity growth happens - the only new
   carrier is the Forall premise builder below, the certified
   bites17_forall shape at twenty-five coordinates.  Further named
   members (n = 26, 27, ...) are one-line instantiations of the same
   consumed general face plus the same-shape premise builder. *)
Lemma d29_bites25_forall : forall (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 : nat),
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->

  Forall (fun jj => (2 <= jj)%nat)
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25.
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
  constructor.
Defined.

(* The expanded-carrier twenty-fifth member: one-line consumption of the
   consumed general face. *)
Lemma d29_weave25_lf_cross_exact : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j' : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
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
     * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 29) * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 Hj'.
  destruct (weave_general_exact
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: nil)%nat j' Hj'
    (d29_bites25_forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25))
    as [w [E O]].
  exists w. split; [ | exact O].
  transitivity (prod_bites (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: nil)%nat
    * LF 1 1 (2 ^ Z.of_nat j')).
  - cbn [prod_bites]. ring.
  - cbn [length Nat.add] in E.
    exact E.
Defined.

(* The repeat-form twenty-fifth member, all bites at j = 2: the weave
   reads 2^(j'+29) * odd. One-line consumption of the consumed general
   face plus the consumed repeat2_forall premise (pi_norm_weave_general
   shape at twenty-five repeats). *)
Lemma d29_weave25_allbite2_exact : forall j' : nat, (2 <= j')%nat ->
  exists w : Z,
    prod_bites (repeat 2 25)%nat * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 29) * w /\ Z.odd w = true.
Proof.
  intros j' Hj'.
  destruct (weave_general_exact (repeat 2 25)%nat j' Hj' (repeat2_forall 25))
    as [w [E O]].
  exists w. split; [ | exact O].
  cbn [repeat length Nat.add] in E.
  exact E.
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..120 window at cap 124
   (theorem level, one Qed battery). *)

(* The layer-27 named window extended: j = 13..120 at cap 124. Every rung
   in the window reads exactly j+4 (cap-stability consumption of the
   layer-5 uniform-cap theorem, which already covers all j >= 2; the
   window corollary pins the named range, tail j = 120 sits exactly AT
   the cap 124).  The cap-124 battery below pins the one hundred eight
   window values. *)
Lemma d29_doubling_exact_j13_j120 : forall j : nat,
  (13 <= j)%nat -> (j <= 120)%nat ->
  v2d 124%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj120.
  apply (d5_doubling_exact_uniform_cap j 124%nat); [lia | lia].
Defined.

(* Cap-124 battery over the j = 13..120 window: the one hundred eight
   rungs read [17,18,...,124] (the head j=13 lands exactly on the window
   floor 17, the tail j=120 sits exactly AT the cap 124). Qed-sealed
   (pilot reading level) - the uniform theorem already covers the whole
   family; the battery pins the window values. *)
Lemma d29_doubling_profile_cap124_j13_j120 :
  map (fun j => v2d 124%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 108)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::
  38::39::40::41::42::43::44::45::46::47::48::49::50::51::52::53::54::55::56::57::58::
  59::60::61::62::63::64::65::66::67::68::69::70::71::72::73::74::75::76::77::78::79::
  80::81::82::83::84::85::86::87::88::89::90::91::92::93::94::95::96::97::98::99::100::
  101::102::103::104::105::106::107::108::109::110::111::112::113::114::115::116::117::
  118::119::120::121::122::123::124::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The octovigintuple iteration pinned at j = 2 twenty-eight times:
   bite(2^2) = 2*odd with odd half 105681, and the twenty-eighth power
   reads exactly 268435456*odd with odd core 105681^28. Qed-sealed. The
   exact theorem d29_bite_octovigint_mul_exact28 already covers the
   family; the pin
   fixes the (2,2,...,2) twenty-eight coordinate. *)
Lemma d29_bite_octovigint_value_2 :
  (Dodd 4 + q 4) ^ 28
  = 268435456 * 469800630299129528111197545681796463055285087489092187740528430403230886923474761853312035930417979931595581249885337832513480835710341378241
  /\ Z.odd 469800630299129528111197545681796463055285087489092187740528430403230886923474761853312035930417979931595581249885337832513480835710341378241 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF twenty-seven-fold product pinned at (j1..j27) = (2,3,4,5,6,7,8,
   9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28): the
   product reads exactly 2^513 * odd with odd core W29 (= W25 * core(2^27)
   * core(2^28); the layer-27 pin value W25 is byte-cross-checked in the
   preverify log).  Bare Z-literal rung arguments per the layer-23 VM
   unary-explosion lesson (2 ^ Z.of_nat <large nat literal> explodes
   unary inside the VM).  Qed-sealed. The exact theorem
   d29_lf_twentyseven_mul_exact27 already covers the
   family; the pin fixes the (2,3,...,28) coordinate. *)
Lemma d29_lf_twentyseven_value_2_to_28 :
LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64
  * LF 1 1 128 * LF 1 1 256 * LF 1 1 512 * LF 1 1 1024 * LF 1 1 2048
  * LF 1 1 4096 * LF 1 1 8192 * LF 1 1 16384 * LF 1 1 32768 * LF 1 1 65536
  * LF 1 1 131072 * LF 1 1 262144 * LF 1 1 524288 * LF 1 1 1048576 * LF 1 1 2097152
  * LF 1 1 4194304 * LF 1 1 8388608 * LF 1 1 16777216 * LF 1 1 33554432 * LF 1 1 67108864
  * LF 1 1 134217728 * LF 1 1 268435456
  = 2 ^ 513
    * 12954666927625506619500579386835139900494591145113950728641260181546012153189757887108868286830197837067995805207489824461319491019545222043749098225608520171303444046811139801143381244845780831437854818637643616710062414689228614143591475266179752885399818486140043489082074538785133500244442172580424783783470445121096265458056739938940506534573667966775473470377268894457991624183519511089056382395177350732749231230511717159712751898665894403100127981081206916019584257346531724040018982203626067798717702748015047195127077825171926428919219970703125
  /\ Z.odd 12954666927625506619500579386835139900494591145113950728641260181546012153189757887108868286830197837067995805207489824461319491019545222043749098225608520171303444046811139801143381244845780831437854818637643616710062414689228614143591475266179752885399818486140043489082074538785133500244442172580424783783470445121096265458056739938940506534573667966775473470377268894457991624183519511089056382395177350732749231230511717159712751898665894403100127981081206916019584257346531724040018982203626067798717702748015047195127077825171926428919219970703125 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=25 member pinned at the recipe coordinates (twenty-five
   bites all j = 2, rung j' = 3) on the GENERAL-FACE carrier prod_bites:
   the weave product reads 2^32 * odd with odd core C25 = 105681^25 *
   1338755 (the layer-27 pin value C23 is byte-cross-checked in the
   preverify log).  Qed-sealed. The exact theorems
   d29_weave25_lf_cross_exact and d29_weave25_allbite2_exact already
   cover the family; the pin fixes the repeat-2-twenty-five
   coordinate. *)
Lemma d29_weave25_value_repeat2_j3 :
  prod_bites (repeat 2 25)%nat * LF 1 1 (2 ^ Z.of_nat 3)
  = 2 ^ Z.of_nat (Nat.add 3 29)
    * 532873298129320237497599028576537941242778131595811653631478593857592865358097724717989851364572186331336810899565519927433993648755
  /\ Z.odd 532873298129320237497599028576537941242778131595811653631478593857592865358097724717989851364572186331336810899565519927433993648755 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the twenty-ninth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 14/15/16/17/18/19/21/23/25/27 by name. *)
Theorem d29_summary :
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
   bridge through bbp16_pending_face (gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d29_pow_rung_mul27,
     d29_lf_twentyseven_mul_exact27, d29_bite_octovigint_mul_exact28,
     d29_bites25_forall, d29_weave25_lf_cross_exact,
     d29_weave25_allbite2_exact, d29_doubling_exact_j13_j120, d29_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d29_doubling_profile_cap124_j13_j120,
     d29_bite_octovigint_value_2, d29_lf_twentyseven_value_2_to_28,
     d29_weave25_value_repeat2_j3.
   - CONJECTURE level (comment only, never a statement face): none written.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open
     (layer-7/9 archived probe readings remain the evidence; no uniform
     depth formula is claimed).  Follow-up probe: extend the
     g(a) = 30720a^2+34471a+9670 probe window (python -I) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): the general-n
     bites-times-LF family face was delivered upstream
     (pi_norm_weave_general) and is CONSUMED by name in this layer
     (Section 4, the thirteenth reuse n = 25; the absent layer-28 slot
     claims n = 24). Remaining directions: the
     twenty-eight-fold LF face (exponent sum + 112, identical two-witness
     form), the twenty-nine-fold bite link 536870912*odd (consumed
     d15_odd_mul_odd14 + ld_mul_odd form), the weave member n = 26
     (one-line instantiation), and the doubling window j = 13..124 at
     cap 128.  Follow-up: write the twenty-eight-fold LF face
     by the d29_lf_twentyseven_mul_exact27 form (zero new dependencies).
   Zero normality language anywhere; no conjecture is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
