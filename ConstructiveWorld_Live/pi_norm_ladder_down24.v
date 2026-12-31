(* Mission. pi_norm_ladder_down24 module (batch PI-NORM-BREAKTHROUGH, ref
   math-ladder-down24-w107): the twenty-fourth consumption layer over the linform ladder,
   consuming the landed layer-23 module (pi_norm_ladder_down23.v, md5
   60d13b4195437b69d3fab9123315ba59) by name. Five face classes: (1) the LF twenty-two-fold
   product exactness face LF(1,1,2^j1)*..*LF(1,1,2^j22) = 2^(sum+88)*odd; (2) the trevigintuple
   bite iteration, twenty-three bite values read exactly 8388608*odd; (3) the weave family member
   n = 20, the eighth redemption of weave_general_exact (the whole-tree face-name census found
   zero existing weave20 owner - no collision); (4) the doubling walk window j = 13..100 at cap
   104; (5) three Qed-sealed reading pins.
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure pi_norm_v2_pn_ge3 +
   pi_norm_linform_ladder + pi_norm_linform_downstream + pi_norm_ladder_down2..down19 +
   pi_norm_weave_general + pi_norm_ladder_down21 + pi_norm_ladder_down23 (24 modules; byte-copied
   from the landed coherent generation, md5 census recorded).
   References. ref push-107; the shared pi-norm canon v8 document (md5 684695d9, batch
   PI-NORM-BREAKTHROUGH); upstream faces of pi_norm_ladder_down23.v consumed by name; all literals
   pre-verified by exact integer arithmetic (26 checks, all passing).
   Constructivity. no Axiom, no Admitted, no sorry, no vm_cast_no_check, no Reals, no bare-Prop
   data statements; algebra faces end in Defined; vm_compute reading faces are Qed-sealed (canon
   v8 section 14.3); no Print or Compute block (assumption audit rides a record-level probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" loading the copied upstream .vo
   closure, then rocqchk -o -bytecode-compiler yes. *)

(* ========================================================================= *)
(* Honest anchor E-a (carried in-body per the shared canon, section 4).      *)
(* This file carries NO claim about the normality of pi in any base; the     *)
(* Bailey-Crandall wall (level 5, gap GAP-13a) stays open. Layering:         *)
(* every face in Sections 1-7 with a kernel-checked proof is THEOREM level;  *)
(* the per-coordinate value batteries are PILOT READING level (Qed-sealed);  *)
(* no conjecture is discharged beyond the consumed layer-23 ones and no new  *)
(* conjecture statement face is cast. Zero normality language; nothing       *)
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

Open Scope Z_scope.

(* ===== *) (* Section 1. The rung-power collapse helper (theorem level). *)

(* Rung-power product helper: twenty-two rung powers 2^(j+4) collapse into
   the single power of the summed exponent plus 88. Next verifiable
   action: none - consumed by the twenty-two-fold face below; a
   twenty-three-fold form is castable identically. *)
Lemma d24_pow_rung_mul22 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 : nat,
2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4) * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4) * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4) * 2 ^ Z.of_nat (Nat.add j7 4) * 2 ^ Z.of_nat (Nat.add j8 4) * 2 ^ Z.of_nat (Nat.add j9 4) * 2 ^ Z.of_nat (Nat.add j10 4) * 2 ^ Z.of_nat (Nat.add j11 4) * 2 ^ Z.of_nat (Nat.add j12 4) * 2 ^ Z.of_nat (Nat.add j13 4) * 2 ^ Z.of_nat (Nat.add j14 4) * 2 ^ Z.of_nat (Nat.add j15 4) * 2 ^ Z.of_nat (Nat.add j16 4) * 2 ^ Z.of_nat (Nat.add j17 4) * 2 ^ Z.of_nat (Nat.add j18 4) * 2 ^ Z.of_nat (Nat.add j19 4) * 2 ^ Z.of_nat (Nat.add j20 4) * 2 ^ Z.of_nat (Nat.add j21 4) * 2 ^ Z.of_nat (Nat.add j22 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) 88).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5),
    (Hr j6), (Hr j7), (Hr j8), (Hr j9), (Hr j10),
    (Hr j11), (Hr j12), (Hr j13), (Hr j14), (Hr j15),
    (Hr j16), (Hr j17), (Hr j18), (Hr j19), (Hr j20),
    (Hr j21), (Hr j22).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) 88))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4 + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8 + Z.of_nat j9 + Z.of_nat j10 + Z.of_nat j11 + Z.of_nat j12 + Z.of_nat j13 + Z.of_nat j14 + Z.of_nat j15 + Z.of_nat j16 + Z.of_nat j17 + Z.of_nat j18 + Z.of_nat j19 + Z.of_nat j20 + Z.of_nat j21 + Z.of_nat j22 + 88)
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
  replace (2 ^ 88%Z) with 309485009821345068724781056%Z by reflexivity.
  ring.
Defined.

(* ===== *) (* Section 2. The LF-side twenty-two-fold product exactness face (theorem level). *)

(* LF twenty-two-fold product exactness: twenty-two LF(1,1,2^j) rungs
   with j >= 2 multiply to 2^(j1+..+j22+88)*odd - exact, zero slack. This
   discharges the layer-23 registered next action (the twenty-two-fold
   LF face) by the identical two-witness form. The odd core rides the
   CONSUMED d15_odd_mul_odd14 on the first fourteen witnesses plus the
   binary ld_mul_odd eight times. Next verifiable action: a
   twenty-three-fold LF face is castable identically (exponent sum +
   92); the trevigintuple bite iteration below is the bite side. *)

Lemma d24_lf_twentytwo_mul_exact22 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat ->
  (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <= j6)%nat ->
  (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat ->
  (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
  (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat ->
  (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat ->
  (2 <= j22)%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12) * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21) * LF 1 1 (2 ^ Z.of_nat j22)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) 88)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22.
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
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12
          * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21 * w22).
  split.
  - rewrite E1, E2, E3, E4, E5, E6, E7,
      E8, E9, E10, E11, E12, E13, E14,
      E15, E16, E17, E18, E19, E20, E21, E22.
    assert (Hgen : forall A B C D E F G H I J K L M N O P Q R S T U V
                            x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5) * (F * x6) * (G * x7) * (H * x8) * (I * x9) * (J * x10) * (K * x11) * (L * x12) * (M * x13) * (N * x14) * (O * x15) * (P * x16) * (Q * x17) * (R * x18) * (S * x19) * (T * x20) * (U * x21) * (V * x22)
               = A * B * C * D * E * F * G * H * I * J * K * L * M * N * O * P * Q * R * S * T * U * V
               * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 * x10 * x11 * x12 * x13 * x14 * x15 * x16 * x17 * x18 * x19 * x20 * x21 * x22))
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4)) (2 ^ Z.of_nat (Nat.add j2
      4)) (2 ^ Z.of_nat (Nat.add j3 4)) (2 ^ Z.of_nat (Nat.add j4 4)) (2 ^
      Z.of_nat (Nat.add j5 4)) (2 ^ Z.of_nat (Nat.add j6 4)) (2 ^ Z.of_nat
      (Nat.add j7 4)) (2 ^ Z.of_nat (Nat.add j8 4)) (2 ^ Z.of_nat (Nat.add
      j9 4)) (2 ^ Z.of_nat (Nat.add j10 4)) (2 ^ Z.of_nat (Nat.add j11 4))
      (2 ^ Z.of_nat (Nat.add j12 4)) (2 ^ Z.of_nat (Nat.add j13 4)) (2 ^
      Z.of_nat (Nat.add j14 4)) (2 ^ Z.of_nat (Nat.add j15 4)) (2 ^
      Z.of_nat (Nat.add j16 4)) (2 ^ Z.of_nat (Nat.add j17 4)) (2 ^
      Z.of_nat (Nat.add j18 4)) (2 ^ Z.of_nat (Nat.add j19 4)) (2 ^
      Z.of_nat (Nat.add j20 4)) (2 ^ Z.of_nat (Nat.add j21 4)) (2 ^
      Z.of_nat (Nat.add j22 4)) w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
      w13 w14 w15 w16 w17 w18 w19 w20 w21 w22).
    rewrite d24_pow_rung_mul22. ring.
  - assert (Hodd14 : Z.odd (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12 * w13 * w14) = true)
      by exact (d15_odd_mul_odd14 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
                  w13 w14 O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12 O13 O14).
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
    exact (Hodd22).
Defined.

(* ===== *) (* Section 3. The trevigintuple bite iteration (theorem level). *)

(* Bite trevigintuple product: twenty-three j>=2 bite values multiply to
   8388608*odd - the next link of the corollary chain duovigintuple
   4194304*odd (layer 23). Parity closure rides the CONSUMED
   d15_odd_mul_odd14 on the first fourteen witnesses plus the binary
   ld_mul_odd nine times - the arity-growing odd_mul_oddN helper is NOT
   cast (down16-23 precedent). Next verifiable action: none at this
   tier; a twenty-four-fold 16777216*odd link is castable by the
   identical consumed-faces form. *)
Lemma d24_bite_trevigint_mul_exact23 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat ->
  (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <= j6)%nat ->
  (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat ->
  (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
  (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat ->
  (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat ->
  (2 <= j22)%nat -> (2 <= j23)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3)) * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6)) * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9)) * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12)) * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15)) * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18)) * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21)) * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23))
    = 8388608 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23.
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
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12 * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22 * h23). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7,
      E8, E9, E10, E11, E12, E13, E14,
      E15, E16, E17, E18, E19, E20, E21, E22, E23. ring.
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
    exact (Hodd23).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family via the CONSUMED GENERAL FORM (theorem
   level). *)

(* Family face, twentieth member, RIDING THE CONSUMED GENERAL FORM: the
   general-n weave theorem weave_general_exact (pi_norm_weave_general,
   ref weave-general-mint 094, MATCH/G2/MED spot-check recorded per
   blind-verdict-94) is instantiated at a twenty-element bite list -
   TWENTY j>=2 bite values times ONE j'>=2 LF rung reads exactly
   2^(j'+24)*odd (n = 20 of the family 2^(j'+4+n)*odd; n = 13 layer 16,
   n = 14 layer 17, n = 15 layer 18, n = 16 layer 19, n = 17 layers
   20/21 double-frozen, n = 18 layer 22 adopted, n = 19 layer 23, n = 20
   here). Redemption ledger: this is the EIGHTH redemption of the
   consumed general face along the layer line; the pre-cast whole-tree
   face-name census (grep weave20_lf/bites20_forall/repeat 2 20 over all
   module trees) returned zero hits, so n = 20 is this module's member and
   the supplies cannot collide. No new parity helper is cast and no
   per-layer arity growth happens - the only new carrier is the Forall
   premise builder below, the certified bites17_forall shape at twenty
   coordinates. Next verifiable action: further named members (n = 21,
   22, ...) are one-line instantiations of the same consumed general
   face plus the same-shape premise builder. *)

Lemma d24_bites20_forall : forall (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 : nat),
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat ->
  (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <= j6)%nat ->
  (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat ->
  (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
  (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat ->
  (2 <= j19)%nat -> (2 <= j20)%nat ->
  Forall (fun jj => (2 <= jj)%nat)
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 :: j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20.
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
  constructor.
Defined.

(* The expanded-carrier twentieth member: one-line consumption of the
   consumed general face. *)
Lemma d24_weave20_lf_cross_exact : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat ->
  (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <= j6)%nat ->
  (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat ->
  (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
  (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat ->
  (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j')%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3)) * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6)) * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9)) * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12)) * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15)) * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18)) * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 24) * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j'
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 Hj'.
  destruct (weave_general_exact
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 :: j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: nil)%nat j' Hj'
    (d24_bites20_forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20))
    as [w [E O]].
  exists w. split; [ | exact O].
  transitivity (prod_bites (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 :: j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: nil)%nat
    * LF 1 1 (2 ^ Z.of_nat j')).
  - cbn [prod_bites]. ring.
  - cbn [length Nat.add] in E.
    exact E.
Defined.

(* The repeat-form twentieth member, all bites at j = 2: the weave
   reads 2^(j'+24) * odd. One-line consumption of the consumed general
   face plus the consumed repeat2_forall premise (pi_norm_weave_general
   shape at twenty repeats). *)
Lemma d24_weave20_allbite2_exact : forall j' : nat, (2 <= j')%nat ->
  exists w : Z,
    prod_bites (repeat 2 20)%nat * LF 1 1 (2 ^ Z.of_nat j')
  = 2 ^ Z.of_nat (Nat.add j' 24) * w /\ Z.odd w = true.
Proof.
  intros j' Hj'.
  destruct (weave_general_exact (repeat 2 20)%nat j' Hj' (repeat2_forall 20))
    as [w [E O]].
  exists w. split; [ | exact O].
  cbn [repeat length Nat.add] in E.
  exact E.
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..100 window at cap 104 (theorem level,
   one Qed battery). *)

(* The layer-23 named window extended: j = 13..100 at cap 104. Every rung
   in the window reads exactly j+4 (cap-stability consumption of the
   layer-5 uniform-cap theorem, which already covers all j >= 2; the
   window corollary pins the named range the ref names, tail
   j = 100 sits exactly AT the cap 104). Next verifiable action: the
   cap-104 battery below pins the eighty-eight window values. *)
Lemma d24_doubling_exact_j13_j100 : forall j : nat,
  (13 <= j)%nat -> (j <= 100)%nat ->
  v2d 104%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj100.
  apply (d5_doubling_exact_uniform_cap j 104%nat); [lia | lia].
Defined.

(* Cap-104 battery over the j = 13..100 window: the eighty-eight rungs
   read [17,18,...,104] (the head j=13 lands exactly on the window floor
   17, the tail j=100 sits exactly AT the cap 104). Qed-sealed (pilot
   reading level). Next verifiable action: none - the uniform theorem
   already covers the whole family; the battery pins the window values. *)
Lemma d24_doubling_profile_cap104_j13_j100 :
  map (fun j => v2d 104%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 88)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::38::39::40::41::42::43::44::45::46::47::48::49::50::51::52::53::54::55::56::57::58::59::60::61::62::63::64::65::66::67::68::69::70::71::72::73::74::75::76::77::78::79::80::81::82::83::84::85::86::87::88::89::90::91::92::93::94::95::96::97::98::99::100::101::102::103::104::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The trevigintuple iteration pinned at j = 2 twenty-three times:
   bite(2^2) = 2*odd with odd half 105681, and the twenty-third power
   reads exactly 8388608*odd with odd core 105681^23. Qed-sealed. Next
   verifiable action: none - the exact theorem
   d24_bite_trevigint_mul_exact23 already covers the family; the pin
   fixes the (2,2,...,2) twenty-three coordinate. *)
Lemma d24_bite_trevigint_value_2 :
  (Dodd 4 + q 4) ^ 23
  = 8388608 * 35639288444244622005692355270119897986866745369114889909060506093880718131514287253374788861978913720347663783889841
  /\ Z.odd 35639288444244622005692355270119897986866745369114889909060506093880718131514287253374788861978913720347663783889841 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF twenty-two-fold product pinned at (j1..j22) = (2,3,4,5,6,7,8,9,
   10,11,12,13,14,15,16,17,18,19,20,21,22,23): the product reads exactly
   2^363 * odd with odd core W22 (= W21 * core(2^23); the layer-23 pin
   value W21 is byte-cross-checked in the preverify log). Qed-sealed.
   Next verifiable action: none - the exact theorem
   d24_lf_twentytwo_mul_exact22 already covers the family; the pin fixes
   the (2,3,...,23) coordinate. *)
Lemma d24_lf_twentytwo_value_2_to_23 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64 * LF 1 1 128 * LF 1 1 256 * LF 1 1 512 * LF 1 1 1024 * LF 1 1 2048 * LF 1 1 4096 * LF 1 1 8192 * LF 1 1 16384 * LF 1 1 32768 * LF 1 1 65536 * LF 1 1 131072 * LF 1 1 262144 * LF 1 1 524288 * LF 1 1 1048576 * LF 1 1 2097152 * LF 1 1 4194304 * LF 1 1 8388608
  = 2 ^ 363
    * 3432642532503478310870481384410686775764371047143941721086572732505127419307432524370577580888276036933600961922482593286423839202088188137582678806372683282306570898470827461838794550708730861773227120367499724927015972031038482918702904246549270332035802626739863250423226381758897560789103627974467170146203162445152609219093489889791099956490006431818841190273167079386834716796875
  /\ Z.odd 3432642532503478310870481384410686775764371047143941721086572732505127419307432524370577580888276036933600961922482593286423839202088188137582678806372683282306570898470827461838794550708730861773227120367499724927015972031038482918702904246549270332035802626739863250423226381758897560789103627974467170146203162445152609219093489889791099956490006431818841190273167079386834716796875 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=20 member pinned at the recipe coordinates (twenty bites
   all j = 2, rung j' = 3) on the GENERAL-FACE carrier prod_bites: the
   weave product reads 2^27 * odd with odd core C20 = 105681^20 *
   1338755 (the layer-23 pin value C19 is byte-cross-checked in the
   preverify log). Qed-sealed. Next verifiable action: none - the exact
   theorems d24_weave20_lf_cross_exact and d24_weave20_allbite2_exact
   already cover the family; the pin fixes the repeat-2-twenty
   coordinate. *)
Lemma d24_weave20_value_repeat2_j3 :
  prod_bites (repeat 2 20)%nat * LF 1 1 (2 ^ Z.of_nat 3)
  = 2 ^ Z.of_nat (Nat.add 3 24)
    * 40424009572262146998565120408507713118555508404556138841281848841558475768543678460931263657814445897586755
  /\ Z.odd 40424009572262146998565120408507713118555508404556138841281848841558475768543678460931263657814445897586755 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the twenty-fourth consumption layer (theorem
   level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 14/15/16/17/18/19/21/23 by name. *)
Theorem d24_summary :
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat ->
  (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat ->
  (2 <= j7)%nat -> (2 <= j8)%nat ->
  (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat ->
  (2 <= j13)%nat -> (2 <= j14)%nat ->
  (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat ->
  (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12) * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21) * LF 1 1 (2 ^ Z.of_nat j22)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) 88)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat ->
  (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat ->
  (2 <= j7)%nat -> (2 <= j8)%nat ->
  (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat ->
  (2 <= j13)%nat -> (2 <= j14)%nat ->
  (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat ->
  (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat ->
  (2 <= j23)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3)) * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6)) * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9)) * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12)) * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15)) * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18)) * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21)) * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23))
        = 8388608 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat ->
  (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat ->
  (2 <= j7)%nat -> (2 <= j8)%nat ->
  (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat ->
  (2 <= j13)%nat -> (2 <= j14)%nat ->
  (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat ->
  (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3)) * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6)) * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9)) * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12)) * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15)) * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18)) * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 24) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 100)%nat ->
      v2d 104%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
(forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <=
      j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14)
        * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
        * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
        * LF 1 1 (2 ^ Z.of_nat j21)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) 84)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <=
      j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2 <= j22)%nat
      ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19))
        * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20))
        * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22))
        = 4194304 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <=
      j19)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 23) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 96)%nat ->
      v2d 100%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <=
      j19)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14)
        * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
        * LF 1 1 (2 ^ Z.of_nat j19)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) 76)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <=
      j19)%nat -> (2 <= j20)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19))
        * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20))
        = 1048576 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 21) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 88)%nat ->
      v2d 92%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j17)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14)
        * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) 68)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        = 262144 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 20) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 80)%nat ->
      v2d 84%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14)
        * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) 64)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat -> (2 <= j17)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        = 131072 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 19) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 76)%nat ->
      v2d 80%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14)
        * LF 1 1 (2 ^ Z.of_nat j15)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) 60)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      -> (2 <= j16)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        = 65536 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 18) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 72)%nat ->
      v2d 76%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) 56)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat
      ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        = 32768 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 17) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 68)%nat ->
      v2d 72%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) 52)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        = 16384 * w /\ Z.odd w = true) /\
  (forall j j' j'' jx jy jz jw jv ju jk jm jn jp : nat,
(2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat -> (2
      <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat ->
      (2 <= ju)%nat -> (2 <= jk)%nat -> (2 <= jm)%nat -> (2 <= jn)%nat
      -> (2 <= jp)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
        * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
        * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy))
        * (Dodd (2 ^ Z.of_nat jz) + q (2 ^ Z.of_nat jz))
        * (Dodd (2 ^ Z.of_nat jw) + q (2 ^ Z.of_nat jw))
        * (Dodd (2 ^ Z.of_nat jv) + q (2 ^ Z.of_nat jv))
        * (Dodd (2 ^ Z.of_nat ju) + q (2 ^ Z.of_nat ju))
        * (Dodd (2 ^ Z.of_nat jk) + q (2 ^ Z.of_nat jk))
        * (Dodd (2 ^ Z.of_nat jm) + q (2 ^ Z.of_nat jm))
        * (Dodd (2 ^ Z.of_nat jn) + q (2 ^ Z.of_nat jn))
        * (Dodd (2 ^ Z.of_nat jp) + q (2 ^ Z.of_nat jp))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 16) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 64)%nat ->
      v2d 68%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) 48)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2
      <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <=
      j12)%nat -> (2 <= j13)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10))
        * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11))
        * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        = 8192 * w /\ Z.odd w = true).
Proof.
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22;
          apply (d24_lf_twentytwo_mul_exact22 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23;
          apply (d24_bite_trevigint_mul_exact23 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20;
          apply (d24_weave20_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20)|].
  split; [intros j H1 H2;
          apply (d24_doubling_exact_j13_j100 j H1 H2)|].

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
   - THEOREM level (proven faces): d24_pow_rung_mul22,
     d24_lf_twentytwo_mul_exact22, d24_bite_trevigint_mul_exact23,
     d24_bites20_forall, d24_weave20_lf_cross_exact,
     d24_weave20_allbite2_exact, d24_doubling_exact_j13_j100, d24_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d24_doubling_profile_cap104_j13_j100,
     d24_bite_trevigint_value_2, d24_lf_twentytwo_value_2_to_23,
     d24_weave20_value_repeat2_j3.
   - CONJECTURE level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open
     (layer-7/9 archived probe readings remain the evidence; no uniform
     depth formula is claimed). Next verifiable action: extend the
     g(a) = 30720a^2+34471a+9670 probe window (by exact integer arithmetic) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): the general-n
     bites-times-LF family face was minted upstream (pi_norm_weave_general,
     094) and is CONSUMED by name in this layer (Section 4, the eighth
     redemption n = 20). Remaining directions: the twenty-three-fold LF
     face (exponent sum + 92, identical two-witness form), the
     twenty-four-fold bite link 16777216*odd (consumed
     d15_odd_mul_odd14 + ld_mul_odd form), the weave member n = 21
     (one-line instantiation), and the doubling window j = 13..104 at
     cap 108. Next verifiable action: cast the twenty-three-fold LF face
     by the d24_lf_twentytwo_mul_exact22 form (zero new dependencies).
   Zero normality language anywhere; no conjecture is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
