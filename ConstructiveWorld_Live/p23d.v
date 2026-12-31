(* Mission. pi_norm_ladder_down23 module (module line ln2-down23, task
   label math-ladder-down23-w106): the twenty-third consumption layer
   over the linform ladder, cast on the layer-21 consumption face. Five
   face classes: (1) the LF twenty-one-fold product exactness face
   LF(1,1,2^j1)*..*LF(1,1,2^j21) = 2^(sum+84)*odd; (2) the duovigintuple
   bite iteration, twenty-two bite values read exactly 4194304*odd
   (next link of the chain vigintuple 1048576*odd); (3) the weave
   family member n = 19, the seventh redemption of weave_general_exact;
   (4) the doubling walk window j = 13..96 at cap 100; (5) four
   Qed-sealed reading pins. No arity-growing parity helper is cast
   (down16-21 precedent).
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
     pi_norm_v2_pn_ge3 + pi_norm_linform_ladder +
     pi_norm_linform_downstream + pi_norm_ladder_down2..down19 +
     pi_norm_weave_general + pi_norm_ladder_down21 (23 modules;
     binary-axis census 23/23 MATCH, out/closure-md5-true-origin-down23.log).
   Constructivity. scan-clean: no Axiom, no Admitted, no sorry, no
     vm_cast_no_check, no Reals, no bare-Prop data statements; algebra
     faces end in Defined; every vm_compute reading face is Qed-sealed
     (canon v8 s14.3); no Print or Compute block in the delivered body
     (assumption audit rides a separate audit probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" loading
     the copied upstream .vo closure, then rocqchk -o
     -bytecode-compiler yes.
   References. task label math-ladder-down23-w106 (push line 106);
     shared canon SHARED-PI-NORM-20261228-v8.md (md5 684695d9);
     layer-21 module pi_norm_ladder_down21.v consumed by name; all
     literals pre-verified by exact integer arithmetic (python -I,
     out/preverify_down23.log, 23 checks ALL_OK). *)

(* ========================================================================= *)
(* Scope anchor (anchor label E-a, carried in-body per shared canon s4).     *)
(* This file carries NO claim about the normality of pi in any base; the     *)
(* Bailey-Crandall wall (level 5, open gap GAP-13a) stays open. Layering:    *)
(* every face in Sections 1-7 with a kernel-checked proof is THEOREM level;  *)
(* the per-coordinate value rows are pilot reading level (Qed-sealed);       *)
(* no conjecture is discharged beyond the consumed layer-21 ones and no new  *)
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

Open Scope Z_scope.

(* ===== *) (* Section 1. The rung-power collapse helper (theorem level). *)

(* Rung-power product helper: twenty-one rung powers 2^(j+4) collapse into
   the single power of the summed exponent plus 84. Consumed by the
   twenty-one-fold face below; a twenty-two-fold form is castable
   identically. *)
Lemma d23_pow_rung_mul21 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 : nat,
2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4) * 2 ^ Z.of_nat
  (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4) * 2 ^ Z.of_nat (Nat.add j5
  4) * 2 ^ Z.of_nat (Nat.add j6 4) * 2 ^ Z.of_nat (Nat.add j7 4) * 2 ^
  Z.of_nat (Nat.add j8 4) * 2 ^ Z.of_nat (Nat.add j9 4) * 2 ^ Z.of_nat
  (Nat.add j10 4) * 2 ^ Z.of_nat (Nat.add j11 4) * 2 ^ Z.of_nat (Nat.add
  j12 4) * 2 ^ Z.of_nat (Nat.add j13 4) * 2 ^ Z.of_nat (Nat.add j14 4) * 2
  ^ Z.of_nat (Nat.add j15 4) * 2 ^ Z.of_nat (Nat.add j16 4) * 2 ^ Z.of_nat
  (Nat.add j17 4) * 2 ^ Z.of_nat (Nat.add j18 4) * 2 ^ Z.of_nat (Nat.add
  j19 4) * 2 ^ Z.of_nat (Nat.add j20 4) * 2 ^ Z.of_nat (Nat.add j21 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) 84).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5),
    (Hr j6), (Hr j7), (Hr j8), (Hr j9), (Hr j10),
    (Hr j11), (Hr j12), (Hr j13), (Hr j14), (Hr j15),
    (Hr j16), (Hr j17), (Hr j18), (Hr j19), (Hr j20),
    (Hr j21).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) 84))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4 + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8 + Z.of_nat j9 + Z.of_nat j10 + Z.of_nat j11 + Z.of_nat j12 + Z.of_nat j13 + Z.of_nat j14 + Z.of_nat j15 + Z.of_nat j16 + Z.of_nat j17 + Z.of_nat j18 + Z.of_nat j19 + Z.of_nat j20 + Z.of_nat j21 + 84)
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
  replace (2 ^ 84%Z) with 19342813113834066795298816%Z by reflexivity.
  ring.
Defined.

(* ===== *) (* Section 2. The LF-side twenty-one-fold product exactness face (theorem level). *)

(* LF twenty-one-fold product exactness: twenty-one LF(1,1,2^j) rungs
   with j >= 2 multiply to 2^(j1+..+j21+84)*odd - exact, zero slack. This
   extends the layer-21 nineteen-fold face by the identical two-witness
   form (the layer-22 twenty-fold face is absent from the tree and is
   not consumed). The odd core rides the consumed d15_odd_mul_odd14 on
   the first fourteen witnesses plus the binary ld_mul_odd seven times.
   A twenty-two-fold LF face is castable identically (exponent sum
   + 88); the duovigintuple bite iteration below is the bite side. *)
Lemma d23_lf_twentyone_mul_exact21 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <=
  j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <=
  j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <=
  j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat -> (2 <=
  j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <=
  j21)%nat ->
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
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21.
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
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12
          * w13 * w14 * w15 * w16 * w17 * w18 * w19 * w20 * w21).
  split.
  - rewrite E1, E2, E3, E4, E5, E6, E7,
      E8, E9, E10, E11, E12, E13, E14,
      E15, E16, E17, E18, E19, E20, E21.
    assert (Hgen : forall A B C D E F G H I J K L M N O P Q R S T U
                            x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5) * (F * x6) * (G * x7) * (H * x8) * (I * x9) * (J * x10) * (K * x11) * (L * x12) * (M * x13) * (N * x14) * (O * x15) * (P * x16) * (Q * x17) * (R * x18) * (S * x19) * (T * x20) * (U * x21)
               = A * B * C * D * E * F * G * H * I * J * K * L * M * N * O * P * Q * R * S * T * U
               * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 * x10 * x11 * x12 * x13 * x14 * x15 * x16 * x17 * x18 * x19 * x20 * x21))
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
      Z.of_nat (Nat.add j20 4)) (2 ^ Z.of_nat (Nat.add j21 4)) w1 w2 w3 w4
      w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21).
    rewrite d23_pow_rung_mul21. ring.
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
    exact (Hodd21).
Defined.

(* ===== *) (* Section 3. The duovigintuple bite iteration (theorem level). *)

(* Bite duovigintuple product: twenty-two j>=2 bite values multiply to
   4194304*odd - the next link of the corollary chain quadruple 16*odd
   (layer 5) through vigintuple 1048576*odd (layer 21). Parity closure
   rides the consumed d15_odd_mul_odd14 on the first fourteen witnesses
   plus the binary ld_mul_odd eight times - the arity-growing odd_mul_oddN
   helper is not cast (down16-21 precedent). A twenty-three-fold
   8388608*odd link is castable by the identical consumed-faces form. *)
Lemma d23_bite_duovigint_mul_exact22 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <=
  j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <=
  j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <=
  j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat -> (2 <=
  j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <=
  j21)%nat -> (2 <= j22)%nat ->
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
    = 4194304 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22.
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
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12
          * h13 * h14 * h15 * h16 * h17 * h18 * h19 * h20 * h21 * h22). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7,
      E8, E9, E10, E11, E12, E13, E14,
      E15, E16, E17, E18, E19, E20, E21, E22. ring.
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
    exact (Hodd22).
Defined.

(* ===== *) (* Section 4. Cross-tier weave family via the consumed general form (theorem level). *)

(* Family face, nineteenth member, riding the consumed general form: the
   general-n weave theorem weave_general_exact (pi_norm_weave_general,
   weave-general-mint 094, pack routed MATCH/G2/MED spot-check per
   blind-verdict-94) is instantiated at a nineteen-element bite list -
   nineteen j>=2 bite values times ONE j'>=2 LF rung reads exactly
   2^(j'+23)*odd (n = 19 of the family 2^(j'+4+n)*odd; n = 13 layer 16,
   n = 14 layer 17, n = 15 layer 18, n = 16 layer 19, n = 17 layer 21,
   n = 19 here). Redemption ledger: this is the seventh redemption of
   the consumed general face along the layer line; the layer-22 line
   claims n = 18, so n = 19 is this member and the two supplies cannot
   collide. No new parity helper is cast and no per-layer arity growth
   happens - the only new carrier is the Forall premise builder below,
   the certified bites17_forall shape at nineteen coordinates. Further
   named members (n = 20, 21, ...) are one-line instantiations of the
   same consumed general face plus the same-shape premise builder. *)
Lemma d23_bites19_forall : forall (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
                                         j13 j14 j15 j16 j17 j18 j19 : nat),
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <=
  j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <=
  j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <=
  j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat -> (2 <=
  j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat ->
  Forall (fun jj => (2 <= jj)%nat)
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 :: j15 :: j16 :: j17 :: j18 :: j19 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19.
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
  constructor.
Defined.

(* The expanded-carrier nineteenth member: one-line consumption of the
   consumed general face. *)
Lemma d23_weave19_lf_cross_exact : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <=
  j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <=
  j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <=
  j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat -> (2 <=
  j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j')%nat ->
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
    = 2 ^ Z.of_nat (Nat.add j' 23) * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j'
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Hj'.
  destruct (weave_general_exact
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 :: j15 :: j16 :: j17 :: j18 :: j19 :: nil)%nat j' Hj'
    (d23_bites19_forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19))
    as [w [E O]].
  exists w. split; [ | exact O].
  transitivity (prod_bites (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 :: j15 :: j16 :: j17 :: j18 :: j19 :: nil)%nat
    * LF 1 1 (2 ^ Z.of_nat j')).
  - cbn [prod_bites]. ring.
  - cbn [length Nat.add] in E.
    exact E.
Defined.

(* The repeat-form nineteenth member, all bites at j = 2: the weave
   reads 2^(j'+23) * odd. One-line consumption of the consumed general
   face plus the consumed repeat2_forall premise (pi_norm_weave_general
   shape at nineteen repeats). *)
Lemma d23_weave19_allbite2_exact : forall j' : nat, (2 <= j')%nat ->
  exists w : Z,
    prod_bites (repeat 2 19)%nat * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 23) * w /\ Z.odd w = true.
Proof.
  intros j' Hj'.
  destruct (weave_general_exact (repeat 2 19)%nat j' Hj' (repeat2_forall 19))
    as [w [E O]].
  exists w. split; [ | exact O].
  cbn [repeat length Nat.add] in E.
  exact E.
Defined.

(* ===== *) (* Section 5. The doubling walk: j = 13..96 at cap 100 (theorem level). *)

(* The layer-21 named window extended: j = 13..96 at cap 100. Every rung
   in the window reads exactly j+4 (cap-stability consumption of the
   layer-5 uniform-cap theorem, which already covers all j >= 2; the
   window corollary pins the named range, tail j = 96 sits exactly at
   the cap 100). The cap-100 reading row below pins the eighty-four
   window values. *)
Lemma d23_doubling_exact_j13_j96 : forall j : nat,
  (13 <= j)%nat -> (j <= 96)%nat ->
  v2d 100%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj96.
  apply (d5_doubling_exact_uniform_cap j 100%nat); [lia | lia].
Defined.

(* Cap-100 reading row over the j = 13..96 window: the eighty-four rungs
   read [17,18,...,100] (the head j=13 lands exactly on the window floor
   17, the tail j=96 sits exactly at the cap 100). Qed-sealed (pilot
   reading level); the uniform theorem already covers the whole family,
   the row pins the window values. *)
Lemma d23_doubling_profile_cap100_j13_j96 :
  map (fun j => v2d 100%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 84)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::38::39::40::41::42::43::44::45::46::47::48::49::50::51::52::53::54::55::56::57::58::59::60::61::62::63::64::65::66::67::68::69::70::71::72::73::74::75::76::77::78::79::80::81::82::83::84::85::86::87::88::89::90::91::92::93::94::95::96::97::98::99::100::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

