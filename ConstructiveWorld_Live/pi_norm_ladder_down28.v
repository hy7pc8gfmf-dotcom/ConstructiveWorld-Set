(* Mission. pi_norm_ladder_down28 module (batch PI-NORM-BREAKTHROUGH, ref
   math-ladder-down28-w111): the twenty-eighth consumption layer over the linform ladder. The
   layer-27 module is landed (pi_norm_ladder_down27.v on disk), so this layer extends the landed
   layer-27 consumption face by one rung. Five face classes: (1) the LF twenty-six-fold exactness
   face LF(1,1,2^j1)*..*LF(1,1,2^j26) = 2^(sum+104)*odd; (2) the heptavigintuple bite iteration,
   twenty-seven bite values read exactly 134217728*odd; (3) the weave family member n = 24, the
   twelfth redemption of weave_general_exact (lineage down27=n23, down26=n22 landed on disk - no
   collision); (4) the doubling walk window j = 13..116 at cap 120; (5) four Qed-sealed reading
   pins with bare Z-literal rung arguments. Ref literals verified correct in this batch: 134217728
   = 2^27, offset 104 = 26*4.
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure pi_norm_v2_pn_ge3 +
   pi_norm_linform_ladder + pi_norm_linform_downstream + pi_norm_ladder_down2..down19 +
   pi_norm_weave_general + pi_norm_ladder_down21 + pi_norm_ladder_down23 + pi_norm_ladder_down25 +
   pi_norm_ladder_down26 + pi_norm_ladder_down27 (27 modules; source- axis and binary-axis census
   on the copied tree; 26-module set rides the down27 coherent generation, down26 its own tree,
   sampled cross- generation md5 comparison byte-identical).
   References. ref push-111; the shared pi-norm canon v8 document (md5 684695d9, batch
   PI-NORM-BREAKTHROUGH); upstream faces of pi_norm_ladder_down27.v and pi_norm_ladder_down26.v
   consumed by name; all literals pre-verified by exact integer arithmetic (24 checks, all
   passing).
   Constructivity. no Axiom, no Admitted, no sorry, no vm_cast_no_check, no Reals, no bare-Prop
   data statements; algebra faces end in Defined; vm_compute reading faces are Qed-sealed (canon
   v8 section 14.3); no Print or Compute block (assumption audit rides a record-level probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" loading the copied upstream .vo
   closure, then rocqchk -o -bytecode-compiler yes. *)

(* ========================================================================= *)
(* Honest anchor E-a (carried in-body per the shared canon, section 4).      *)
(* This file carries NO claim about the normality of pi in any base; the     *)
(* Bailey-Crandall wall (level 5, gap GAP-13a) stays open. Layering          *)
(* labels per the four-label contract, English forms (zero CJK):             *)
(* THEOREM level = proved faces (Sections 1-7 with kernel-checked proofs);   *)
(* PILOT READING level = the per-coordinate value batteries (Qed-sealed);    *)
(* CONJECTURE level = none cast (no new conjecture statement face);          *)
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
Require Import pi_norm_ladder_down26.
Require Import pi_norm_ladder_down27.

Open Scope Z_scope.

(* ===== *) (* Section 1. The rung-power collapse helper (theorem level). *)

(* Rung-power product helper: twenty-six rung powers 2^(j+4) collapse
   into the single power of the summed exponent plus 104. Next verifiable
   action: none - consumed by the twenty-six-fold face below; a
   twenty-seven-fold form is castable identically. *)
Lemma d28_pow_rung_mul26 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 : nat,
2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4) * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^
  Z.of_nat (Nat.add j4 4) * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4) * 2 ^
  Z.of_nat (Nat.add j7 4) * 2 ^ Z.of_nat (Nat.add j8 4) * 2 ^ Z.of_nat (Nat.add j9 4) * 2 ^
  Z.of_nat (Nat.add j10 4) * 2 ^ Z.of_nat (Nat.add j11 4) * 2 ^ Z.of_nat (Nat.add j12 4) * 2 ^
  Z.of_nat (Nat.add j13 4) * 2 ^ Z.of_nat (Nat.add j14 4) * 2 ^ Z.of_nat (Nat.add j15 4) * 2 ^
  Z.of_nat (Nat.add j16 4) * 2 ^ Z.of_nat (Nat.add j17 4) * 2 ^ Z.of_nat (Nat.add j18 4) * 2 ^
  Z.of_nat (Nat.add j19 4) * 2 ^ Z.of_nat (Nat.add j20 4) * 2 ^ Z.of_nat (Nat.add j21 4) * 2 ^
  Z.of_nat (Nat.add j22 4) * 2 ^ Z.of_nat (Nat.add j23 4) * 2 ^ Z.of_nat (Nat.add j24 4) * 2 ^
  Z.of_nat (Nat.add j25 4) * 2 ^ Z.of_nat (Nat.add j26 4) = 2 ^ Z.of_nat (Nat.add (Nat.add
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
  (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13)
  j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) 104).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5), (Hr j6), (Hr j7), (Hr j8), (Hr j9), (Hr j10), (Hr j11), (Hr j12), (Hr j13), (Hr j14), (Hr j15), (Hr j16), (Hr j17), (Hr j18), (Hr j19), (Hr j20), (Hr j21), (Hr j22), (Hr j23), (Hr j24), (Hr j25), (Hr j26).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) 104))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4 + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8 + Z.of_nat j9 + Z.of_nat j10 + Z.of_nat j11 + Z.of_nat j12 + Z.of_nat j13 + Z.of_nat j14 + Z.of_nat j15 + Z.of_nat j16 + Z.of_nat j17 + Z.of_nat j18 + Z.of_nat j19 + Z.of_nat j20 + Z.of_nat j21 + Z.of_nat j22 + Z.of_nat j23 + Z.of_nat j24 + Z.of_nat j25 + Z.of_nat j26 + 104)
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
  replace (2 ^ 104%Z) with 20282409603651670423947251286016%Z by reflexivity.
  ring.
Defined.

(* ===== *) (* Section 2. The LF-side twenty-six-fold product exactness face (theorem level). *)

(* LF twenty-six-fold product exactness: twenty-six LF(1,1,2^j) rungs
   with j >= 2 multiply to 2^(j1+..+j26+104)*odd - exact, zero slack. This
   extends the landed layer-27 twenty-five-fold face by the identical
   two-witness form (the landed layer-26 twenty-four-fold face is consumed
   in the summary below). The odd core rides the CONSUMED d15_odd_mul_odd14
   on the first fourteen witnesses plus the binary ld_mul_odd twelve times.
   Next verifiable action: a twenty-seven-fold LF face is castable
   identically (exponent sum + 108); the heptavigintuple bite iteration
   below is the bite side. *)
Lemma d28_lf_twentysix_mul_exact26 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat -> (2 <= j26)%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
    * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
    * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
    * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
    * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
    * LF 1 1 (2 ^ Z.of_nat j21) * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
    * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5)
      j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24)
      j25) j26) 104)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26.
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
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22 * w23 * w24 * w25 * w26).
  split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26.
    assert (Hgen : forall A B C D E F G H I J K L M N O P Q R S T U V W X Y Z
                            x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5) * (F * x6) * (G * x7) * (H *
                x8) * (I * x9) * (J * x10) * (K * x11) * (L * x12) * (M * x13) * (N * x14) * (O
                * x15) * (P * x16) * (Q * x17) * (R * x18) * (S * x19) * (T * x20) * (U * x21) *
                (V * x22) * (W * x23) * (X * x24) * (Y * x25) * (Z * x26)
               = A * B * C * D * E * F * G * H * I * J * K * L * M * N * O * P * Q * R * S * T *
                U * V * W * X * Y * Z * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 * x10 * x11 *
                x12 * x13 * x14 * x15 * x16 * x17 * x18 * x19 * x20 * x21 * x22 * x23 * x24 *
                x25 * x26)
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4)) (2 ^ Z.of_nat (Nat.add j2 4)) (2 ^ Z.of_nat
      (Nat.add j3 4)) (2 ^ Z.of_nat (Nat.add j4 4)) (2 ^ Z.of_nat (Nat.add j5 4)) (2 ^ Z.of_nat
      (Nat.add j6 4)) (2 ^ Z.of_nat (Nat.add j7 4)) (2 ^ Z.of_nat (Nat.add j8 4)) (2 ^ Z.of_nat
      (Nat.add j9 4)) (2 ^ Z.of_nat (Nat.add j10 4)) (2 ^ Z.of_nat (Nat.add j11 4)) (2 ^
      Z.of_nat (Nat.add j12 4)) (2 ^ Z.of_nat (Nat.add j13 4)) (2 ^ Z.of_nat (Nat.add j14 4)) (2
      ^ Z.of_nat (Nat.add j15 4)) (2 ^ Z.of_nat (Nat.add j16 4)) (2 ^ Z.of_nat (Nat.add j17 4))
      (2 ^ Z.of_nat (Nat.add j18 4)) (2 ^ Z.of_nat (Nat.add j19 4)) (2 ^ Z.of_nat (Nat.add j20
      4)) (2 ^ Z.of_nat (Nat.add j21 4)) (2 ^ Z.of_nat (Nat.add j22 4)) (2 ^ Z.of_nat (Nat.add
      j23 4)) (2 ^ Z.of_nat (Nat.add j24 4)) (2 ^ Z.of_nat (Nat.add j25 4)) (2 ^ Z.of_nat
      (Nat.add j26 4)) w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20
      w21 w22 w23 w24 w25 w26).
    rewrite d28_pow_rung_mul26. ring.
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
    exact (Hodd26).
Defined.

(* ===== *) (* Section 3. The heptavigintuple bite iteration (theorem level). *)

(* Bite heptavigintuple product: twenty-seven j>=2 bite values multiply to
   134217728*odd - the next link of the corollary chain quadruple 16*odd
   (layer 5) through hexavigintuple 67108864*odd (layer 27). Ref
   literals verified correct this batch (preverify check08: 134217728 =
   2^27 exactly, v2 = 27; the certified chain 33554432*odd (layer 26) ->
   67108864*odd (layer 27) -> 134217728*odd continues). Parity closure
   rides the CONSUMED d15_odd_mul_odd14 on the first fourteen witnesses
   plus the binary ld_mul_odd thirteen times - the arity-growing
   odd_mul_oddN helper is NOT cast (down16-27 precedent). Next
   verifiable action: none at this tier; a twenty-eight-fold 268435456*odd
   link is castable by the identical consumed-faces form. *)
Lemma d28_bite_heptavigint_mul_exact27 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat -> (2 <= j26)%nat -> (2 <=
  j27)%nat ->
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
    = 134217728 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27.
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
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23 * h24 * h25 * h26 * h27). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27. ring.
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
    exact (Hodd27).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family via the CONSUMED GENERAL FORM (theorem
   level). *)

(* Family face, twenty-fourth member, RIDING THE CONSUMED GENERAL FORM: the
   general-n weave theorem weave_general_exact (pi_norm_weave_general,
   ref weave-general-mint 094) is instantiated at a twenty-four-element
   bite list - TWENTY-FOUR j>=2 bite values times ONE j'>=2 LF rung reads
   exactly 2^(j'+28)*odd (n = 24 of the family 2^(j'+4+n)*odd; n = 13
   layer 16, n = 14 layer 17, n = 15 layer 18, n = 16 layer 19, n = 17
   layer 21, n = 19 layer 23, n = 21 layer 25, n = 22 layer 26, n = 23
   layer 27, n = 24 here). Redemption ledger: this is the TWELFTH
   redemption of the consumed general face along the layer line; the
   arbitration lineage is landed on disk (down26 claims n = 22, down27
   claims n = 23), so n = 24 is this module's member and the three supplies
   cannot collide (grep-verified n=24 unclaimed across the whole
   lineage tree before casting). No new parity helper is cast and no
   per-layer arity growth happens - the only new carrier is the Forall
   premise builder below, the certified bites17_forall shape at
   twenty-four coordinates. Next verifiable action: further named members
   (n = 25, 26, ...) are one-line instantiations of the same consumed
   general face plus the same-shape premise builder. *)
Lemma d28_bites24_forall : forall (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
                              j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 : nat),
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat ->
  Forall (fun jj => (2 <= jj)%nat)
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 :: j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24.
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
  constructor.
Defined.

(* The expanded-carrier twenty-fourth member: one-line consumption of the
   consumed general face. *)
Lemma d28_weave24_lf_cross_exact : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j')%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
    * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
    * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
    * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
    * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
    * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
    * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
    * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 28) * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 Hj'.
  destruct (weave_general_exact
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 :: j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: nil)%nat j' Hj'
    (d28_bites24_forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24))
    as [w [E O]].
  exists w. split; [ | exact O].
  transitivity (prod_bites (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 :: j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: nil)%nat
    * LF 1 1 (2 ^ Z.of_nat j')).
  - cbn [prod_bites]. ring.
  - cbn [length Nat.add] in E.
    exact E.
Defined.

(* The repeat-form twenty-fourth member, all bites at j = 2: the weave
   reads 2^(j'+28) * odd. One-line consumption of the consumed general
   face plus the consumed repeat2_forall premise (pi_norm_weave_general
   shape at twenty-four repeats). *)
Lemma d28_weave24_allbite2_exact : forall j' : nat, (2 <= j')%nat ->
  exists w : Z,
    prod_bites (repeat 2 24)%nat * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 28) * w /\ Z.odd w = true.
Proof.
  intros j' Hj'.
  destruct (weave_general_exact (repeat 2 24)%nat j' Hj' (repeat2_forall 24))
    as [w [E O]].
  exists w. split; [ | exact O].
  cbn [repeat length Nat.add] in E.
  exact E.
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..116 window at cap 120 (theorem level,
   one Qed battery). *)

(* The layer-27 named window extended: j = 13..116 at cap 120. Every rung
   in the window reads exactly j+4 (cap-stability consumption of the
   layer-5 uniform-cap theorem, which already covers all j >= 2; the
   window corollary pins the named range the ref names, tail
   j = 116 sits exactly AT the cap 120). Next verifiable action: the
   cap-120 battery below pins the one hundred four window values. *)
Lemma d28_doubling_exact_j13_j116 : forall j : nat,
  (13 <= j)%nat -> (j <= 116)%nat ->
  v2d 120%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj116.
  apply (d5_doubling_exact_uniform_cap j 120%nat); [lia | lia].
Defined.

(* Cap-120 battery over the j = 13..116 window: the one hundred four rungs
   read [17,18,...,120] (the head j=13 lands exactly on the window floor
   17, the tail j=116 sits exactly AT the cap 120). Qed-sealed (pilot
   reading level). Next verifiable action: none - the uniform theorem
   already covers the whole family; the battery pins the window values. *)
Lemma d28_doubling_profile_cap120_j13_j116 :
  map (fun j => v2d 120%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 104)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::38::39::40::41::42::43::44::45::46::47::48::49::50::51::52::53::54::55::56::57::58::59::60::61::62::63::64::65::66::67::68::69::70::71::72::73::74::75::76::77::78::79::80::81::82::83::84::85::86::87::88::89::90::91::92::93::94::95::96::97::98::99::100::101::102::103::104::105::106::107::108::109::110::111::112::113::114::115::116::117::118::119::120::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The heptavigintuple iteration pinned at j = 2 twenty-seven times:
   bite(2^2) = 2*odd with odd half 105681, and the twenty-seventh power
   reads exactly 134217728*odd with odd core 105681^27. Qed-sealed. Next
   verifiable action: none - the exact theorem
   d28_bite_heptavigint_mul_exact27 already covers the family; the pin
   fixes the (2,2,...,2) twenty-seven coordinate. *)
Lemma d28_bite_heptavigint_value_2 :
  (Dodd 4 + q 4) ^ 27
  = 134217728 * 4445459735421972995251724961741433777644847110541082954746155225662426424082614300142050471990404897111075607250928150116988681368555761
  /\ Z.odd 4445459735421972995251724961741433777644847110541082954746155225662426424082614300142050471990404897111075607250928150116988681368555761 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF twenty-six-fold product pinned at (j1..j26) = (2,3,4,5,6,7,8,
   9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27): the product
   reads exactly 2^481 * odd with odd core W26 (= W25 * core(2^27); the
   layer-27 pin value W25 is byte-cross-checked against the down27 module
   literals in the preverify log). Bare Z-literal rung arguments per the
   layer-23 VM unary-explosion lesson (2 ^ Z.of_nat <large nat literal>
   explodes unary inside the VM). Qed-sealed. Next verifiable action:
   none - the exact theorem d28_lf_twentysix_mul_exact26 already covers
   the family; the pin fixes the (2,3,...,27) coordinate. *)
Lemma d28_lf_twentysix_value_2_to_27 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64
  * LF 1 1 128 * LF 1 1 256 * LF 1 1 512 * LF 1 1 1024 * LF 1 1 2048
  * LF 1 1 4096 * LF 1 1 8192 * LF 1 1 16384 * LF 1 1 32768 * LF 1 1 65536
  * LF 1 1 131072 * LF 1 1 262144 * LF 1 1 524288 * LF 1 1 1048576 * LF 1 1 2097152
  * LF 1 1 4194304 * LF 1 1 8388608 * LF 1 1 16777216 * LF 1 1 33554432 * LF 1 1 67108864
  * LF 1 1 134217728
  = 2 ^ 481
    * 9746008113119766583360818504501440181559752987285999452569794119125319108784129032891081097005236770895235198398993616683480840675345325203220437928606670508572534930616455907415167071499975362096197834227115974806223153713190043905539879254559587024060697820658715570051306152438152652196448153843374029387797901901839736977758446255773945586425693716775711112939427428009314046825016435843920866442984601093272603482179875111479343990215197344271827352568015299161427759029960272980713119506076781647384490966796875
  /\ Z.odd 9746008113119766583360818504501440181559752987285999452569794119125319108784129032891081097005236770895235198398993616683480840675345325203220437928606670508572534930616455907415167071499975362096197834227115974806223153713190043905539879254559587024060697820658715570051306152438152652196448153843374029387797901901839736977758446255773945586425693716775711112939427428009314046825016435843920866442984601093272603482179875111479343990215197344271827352568015299161427759029960272980713119506076781647384490966796875 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=24 member pinned at the recipe coordinates (twenty-four
   bites all j = 2, rung j' = 3) on the GENERAL-FACE carrier prod_bites:
   the weave product reads 2^31 * odd with odd core C24 = 105681^24 *
   1338755 (the layer-27 pin value C23 is byte-cross-checked in the
   preverify log). Qed-sealed. Next verifiable action: none - the exact
   theorems d28_weave24_lf_cross_exact and d28_weave24_allbite2_exact
   already cover the family; the pin fixes the repeat-2-twenty-four
   coordinate. *)
Lemma d28_weave24_value_repeat2_j3 :
  prod_bites (repeat 2 24)%nat * LF 1 1 (2 ^ Z.of_nat 3)
  = 2 ^ Z.of_nat (Nat.add 3 28)
    * 5042280997807744414772750339006424439991844622929492090645230399576015228452585845307953665886698520371086674989501612659172355
  /\ Z.odd 5042280997807744414772750339006424439991844622929492090645230399576015228452585845307953665886698520371086674989501612659172355 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the twenty-eighth consumption layer (theorem
   level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 14/15/16/17/18/19/21/23/25/26/27 by name. *)
Theorem d28_summary :
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat -> (2 <= j26)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
        * LF 1 1 (2 ^ Z.of_nat j21) * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
        * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1
          j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20)
          j21) j22) j23) j24) j25) j26) 104)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat -> (2 <= j26)%nat -> (2 <=
  j27)%nat ->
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
        = 134217728 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 28) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 116)%nat ->
      v2d 120%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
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
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
        * LF 1 1 (2 ^ Z.of_nat j21) * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6)
          j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24)
          96)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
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
        = 33554432 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 26) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 108)%nat ->
      v2d 112%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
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
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26;
          apply (d28_lf_twentysix_mul_exact26 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27;
          apply (d28_bite_heptavigint_mul_exact27 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24;
          apply (d28_weave24_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24)|].
  split; [intros j H1 H2;
          apply (d28_doubling_exact_j13_j116 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25;
          apply (d27_lf_twentyfive_mul_exact25 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26;
          apply (d27_bite_hexavigint_mul_exact26 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23;
          apply (d27_weave23_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23)|].
  split; [intros j H1 H2;
          apply (d27_doubling_exact_j13_j112 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24;
          apply (d26_lf_twentyfour_mul_exact24 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25;
          apply (d26_bite_pentavigint_mul_exact25 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22;
          apply (d26_weave22_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22)|].
  split; [intros j H1 H2;
          apply (d26_doubling_exact_j13_j108 j H1 H2)|].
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
   - THEOREM level (proven faces): d28_pow_rung_mul26,
     d28_lf_twentysix_mul_exact26, d28_bite_heptavigint_mul_exact27,
     d28_bites24_forall, d28_weave24_lf_cross_exact,
     d28_weave24_allbite2_exact, d28_doubling_exact_j13_j116, d28_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d28_doubling_profile_cap120_j13_j116,
     d28_bite_heptavigint_value_2, d28_lf_twentysix_value_2_to_27,
     d28_weave24_value_repeat2_j3.
   - CONJECTURE level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open
     (layer-7/9 archived probe readings remain the evidence; no uniform
     depth formula is claimed). Next verifiable action: extend the
     g(a) = 30720a^2+34471a+9670 probe window (by exact integer arithmetic) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): the general-n
     bites-times-LF family face was minted upstream (pi_norm_weave_general,
     094) and is CONSUMED by name in this layer (Section 4, the twelfth
     redemption n = 24; the landed lineage claims n = 22 at layer 26 and
     n = 23 at layer 27). Remaining directions: the twenty-seven-fold LF
     face (exponent sum + 108, identical two-witness form), the
     twenty-eight-fold bite link 268435456*odd (consumed d15_odd_mul_odd14
     + ld_mul_odd form), the weave member n = 25 (one-line
     instantiation), and the doubling window j = 13..120 at cap 124.
     Next verifiable action: cast the twenty-seven-fold LF face by the
     d28_lf_twentysix_mul_exact26 form (zero new dependencies).
   Zero normality language anywhere; no conjecture is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
