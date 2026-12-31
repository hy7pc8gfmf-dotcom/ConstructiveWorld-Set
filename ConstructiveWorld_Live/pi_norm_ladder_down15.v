(* Mission. pi_norm_ladder_down15 module (batch PI-NORM-BREAKTHROUGH, ref
   math-ladder-down15-w096): the fifteenth consumption layer over the linform ladder; consumes the
   layer-14 faces by name and discharges the layer-14 program-level next actions named by the
   layer-14 module and ref push-096. Five face classes: (1) the quattuordecuple odd-product
   helper; (2) the LF thirteen-fold product exactness face LF(1,1,2^j1)*..*LF(1,1,2^j13) =
   2^(sum+52)*odd; (3) the quattuordecuple bite iteration (fourteen bite values read exactly
   16384*odd); (4) the cross-tier weave family twelfth member: twelve bites times one LF rung
   reads 2^(j'+16)*odd; (5) the doubling walk: the j = 13..64 window at cap 68 plus the cap-68
   battery [17..68].
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure pi_norm_v2_pn_ge3 +
   pi_norm_linform_ladder + pi_norm_linform_downstream + pi_norm_ladder_down2 through
   pi_norm_ladder_down14 (sixteen upstream .v md5s byte-verified, 16/16).
   References. ref push-096; the NC leg and rocqchk invocation line anchor inherited; the shared
   pi-norm canon v8 document (md5 684695d9, batch PI-NORM-BREAKTHROUGH); upstream faces of
   pi_norm_ladder_down14.v (layer 14) consumed by name; all literals pre-verified by exact integer
   arithmetic (45 checks, all passing).
   Constructivity. no Axiom, no Admitted, no sorry, no vm_cast_no_check, no Reals, no bare-Prop
   data statements; statements ride Z/nat/bool Set faces; algebra faces end in Defined; vm_compute
   reading faces are Qed-sealed (canon v8 section 14.3); no Print or Compute block (audit rides a
   separate record-level probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over the topo order
   pi_norm_v2_pn_ge3, pi_norm_linform_ladder, pi_norm_linform_downstream, pi_norm_ladder_down2
   through pi_norm_ladder_down15 ; then rocqchk -o -bytecode-compiler yes. *)

(* ========================================================================= *)
(* Honest anchor E-a (carried in-body per the shared canon, section 4).      *)
(* This file carries NO claim about the normality of pi in any base; the     *)
(* Bailey-Crandall wall (level 5, gap GAP-13a) stays open. Layering:         *)
(* every face in Sections 1-8 with a kernel-checked proof is THEOREM level;  *)
(* the per-coordinate value batteries are PILOT READING level (Qed-sealed);  *)
(* no conjecture is discharged beyond the consumed layer-14 ones and no new  *)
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

Open Scope Z_scope.

(* ===== *) (* Section 1. The quattuordecuple odd-product helper (theorem level). *)

(* Quattuordecuple odd-product chain: the fourteen-witness core of the
   quattuordecuple bite product below. Next verifiable action: none -
   consumed by the quattuordecuple iteration; a fifteen-fold chain is
   castable identically. *)
Lemma d15_odd_mul_odd14 : forall a b c d e f g h i k l m n o : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true ->
  Z.odd d = true -> Z.odd e = true -> Z.odd f = true ->
  Z.odd g = true -> Z.odd h = true -> Z.odd i = true ->
  Z.odd k = true -> Z.odd l = true -> Z.odd m = true ->
  Z.odd n = true -> Z.odd o = true ->
  Z.odd (a * b * c * d * e * f * g * h * i * k * l * m * n * o) = true.
Proof.
  intros a b c d e f g h i k l m n o
    Ha Hb Hc Hd He Hf Hg Hh Hi Hk Hl Hm Hn Ho.
  assert (H13 : Z.odd (a * b * c * d * e * f * g * h * i * k * l * m * n) = true)
    by (apply d14_odd_mul_odd13; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* ===== *) (* Section 2. The LF-side thirteen-fold product exactness face (theorem level). *)

(* Rung-power product helper: thirteen rung powers 2^(j+4) collapse into the
   single power of the summed exponent plus 52. Next verifiable action:
   none - consumed by the thirteen-fold face below; a fourteen-fold form is
   castable identically. *)
Lemma d15_pow_rung_mul13 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
  2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4)
  * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4)
  * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4)
  * 2 ^ Z.of_nat (Nat.add j7 4) * 2 ^ Z.of_nat (Nat.add j8 4)
  * 2 ^ Z.of_nat (Nat.add j9 4) * 2 ^ Z.of_nat (Nat.add j10 4)
  * 2 ^ Z.of_nat (Nat.add j11 4) * 2 ^ Z.of_nat (Nat.add j12 4)
  * 2 ^ Z.of_nat (Nat.add j13 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2)
        j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) 52).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5),
    (Hr j6), (Hr j7), (Hr j8), (Hr j9), (Hr j10), (Hr j11), (Hr j12),
    (Hr j13).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2)
        j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) 52))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4
          + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8
          + Z.of_nat j9 + Z.of_nat j10 + Z.of_nat j11 + Z.of_nat j12
          + Z.of_nat j13 + 52)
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
  replace (2 ^ 52%Z) with 4503599627370496%Z by reflexivity.
  ring.
Defined.

(* LF thirteen-fold product exactness: thirteen LF(1,1,2^j) rungs with
   j >= 2 multiply to 2^(j1+j2+j3+j4+j5+j6+j7+j8+j9+j10+j11+j12+j13+52)*odd
   - exact, zero slack. This discharges the layer-14 program direction (the
   LF-side thirteen-fold face, exponent sum + 52), the thirteen-witness twin
   of the layer-14 twelve-fold face, by the identical two-witness form (zero
   new dependencies). Next verifiable action: a fourteen-fold LF face is
   castable identically (exponent sum + 56); the quattuordecuple bite
   iteration below is the bite side. *)
Lemma d15_lf_thirteen_mul_exact13 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
  (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
  (2 <= j13)%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
    * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
    * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
    * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
    * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
    * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
    * LF 1 1 (2 ^ Z.of_nat j13)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2)
          j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) 52)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13.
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
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12
          * w13).
  split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13.
    assert (Hgen : forall A B C D E F G H I J K L M x1 x2 x3 x4 x5 x6 x7 x8
                          x9 x10 x11 x12 x13 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5)
               * (F * x6) * (G * x7) * (H * x8) * (I * x9) * (J * x10)
               * (K * x11) * (L * x12) * (M * x13)
               = A * B * C * D * E * F * G * H * I * J * K * L * M
               * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 * x10 * x11
                  * x12 * x13))
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4))
                  (2 ^ Z.of_nat (Nat.add j2 4))
                  (2 ^ Z.of_nat (Nat.add j3 4))
                  (2 ^ Z.of_nat (Nat.add j4 4))
                  (2 ^ Z.of_nat (Nat.add j5 4))
                  (2 ^ Z.of_nat (Nat.add j6 4))
                  (2 ^ Z.of_nat (Nat.add j7 4))
                  (2 ^ Z.of_nat (Nat.add j8 4))
                  (2 ^ Z.of_nat (Nat.add j9 4))
                  (2 ^ Z.of_nat (Nat.add j10 4))
                  (2 ^ Z.of_nat (Nat.add j11 4))
                  (2 ^ Z.of_nat (Nat.add j12 4))
                  (2 ^ Z.of_nat (Nat.add j13 4))
                  w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13).
    rewrite d15_pow_rung_mul13. ring.
  - exact (d14_odd_mul_odd13 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
             O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12 O13).
Defined.

(* ===== *) (* Section 3. The quattuordecuple bite iteration (theorem level). *)

(* Bite quattuordecuple product: fourteen j>=2 bite values multiply to
   16384*odd - the next link of the corollary chain quadruple 16*odd
   (layer 5), quintuple 32*odd (layer 6), sextuple 64*odd (layer 7),
   septuple 128*odd (layer 8), octuple 256*odd (layer 9), nonuple 512*odd
   (layer 10), decuple 1024*odd (layer 11), undecuple 2048*odd
   (layer 12), duodecuple 4096*odd (layer 13), tredecuple 8192*odd
   (layer 14). This discharges the ref candidate (the quattuordecuple
   bite iteration 16384*odd family link). Next verifiable action: none at
   this tier; a quindecimple 32768*odd link is castable by the identical
   form. *)
Lemma d15_bite_quattuordec_mul_exact14 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
  (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
  (2 <= j13)%nat -> (2 <= j14)%nat ->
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
    = 16384 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14.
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
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12
          * h13 * h14). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14. ring.
  - exact (d15_odd_mul_odd14 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
             O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12 O13 O14).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family, twelfth member (theorem level). *)

(* Family face, twelfth member: TWELVE j>=2 bite values times ONE j'>=2 LF
   rung read exactly 2^(j'+16)*odd - each bite contributes its single 2,
   so the family statement n bites times one rung reads 2^(j'+4+n)*odd
   gains its n = 12 member (n = 1 layer 5, n = 2 and n = 3 layer 6,
   n = 4 layer 7, n = 5 layer 8, n = 6 layer 9, n = 7 layer 10,
   n = 8 layer 11, n = 9 layer 12, n = 10 layer 13, n = 11 layer 14;
   this face is the next link the ref names). Next verifiable
   action: a general-n form needs a recursive statement over a bite list -
   still program direction, not cast here (no recipe, no mint). *)
Lemma d15_bite12_lf_cross_exact : forall
  j j' j'' jx jy jz jw jv ju jk jm jn jp : nat,
  (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
  (2 <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat ->
  (2 <= ju)%nat -> (2 <= jk)%nat -> (2 <= jm)%nat -> (2 <= jn)%nat ->
  (2 <= jp)%nat ->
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
    = 2 ^ Z.of_nat (Nat.add j' 16) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' jx jy jz jw jv ju jk jm jn jp
    Hj Hj' Hj'' Hjx Hjy Hjz Hjw Hjv Hju Hjk Hjm Hjn Hjp.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j'' Hj'') as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd jx Hjx) as [hx [Ex Ox]].
  destruct (d3_inner_sum_pow2_two_odd jy Hjy) as [hy [Ey Oy]].
  destruct (d3_inner_sum_pow2_two_odd jz Hjz) as [hz [Ez Oz]].
  destruct (d3_inner_sum_pow2_two_odd jw Hjw) as [hw [Ew Ow]].
  destruct (d3_inner_sum_pow2_two_odd jv Hjv) as [hv [Ev Ov]].
  destruct (d3_inner_sum_pow2_two_odd ju Hju) as [hu [Eu Ou]].
  destruct (d3_inner_sum_pow2_two_odd jk Hjk) as [hk [Ek Ok]].
  destruct (d3_inner_sum_pow2_two_odd jm Hjm) as [hm [Em Om]].
  destruct (d3_inner_sum_pow2_two_odd jn Hjn) as [hn [En On]].
  destruct (d3_inner_sum_pow2_two_odd jp Hjp) as [ho [Eo Oo]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * h3 * hx * hy * hz * hw * hv * hu * hk * hm * hn * ho * w2).
  split.
  - rewrite E1, E3, Ex, Ey, Ez, Ew, Ev, Eu, Ek, Em, En, Eo, E2.
    assert (Hp16 : 2 ^ Z.of_nat (Nat.add j' 16)
                 = 4096 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 16) with ((Nat.add j' 4) + 12)%nat by lia.
      rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
      replace (2 ^ Z.of_nat 12) with 4096%Z by reflexivity. ring. }
    rewrite Hp16. ring.
  - exact (d14_odd_mul_odd13 h1 h3 hx hy hz hw hv hu hk hm hn ho w2
             O1 O3 Ox Oy Oz Ow Ov Ou Ok Om On Oo O2).
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..64 window at cap 68 (theorem level, one
   Qed battery). *)

(* The layer-14 named window extended: j = 13..64 at cap 68. Every rung in
   the window reads exactly j+4 (cap-stability consumption of the layer-5
   uniform-cap theorem, which already covers all j >= 2; the window
   corollary pins the named range the ref names, tail j = 64 sits
   exactly AT the cap 68). Next verifiable action: the cap-68 battery
   below pins the fifty-two window values. *)
Lemma d15_doubling_exact_j13_j64 : forall j : nat,
  (13 <= j)%nat -> (j <= 64)%nat ->
  v2d 68%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj64.
  apply (d5_doubling_exact_uniform_cap j 68%nat); [lia | lia].
Defined.

(* Cap-68 battery over the j = 13..64 window: the fifty-two rungs read
   [17,18,...,68] (the head j=13 lands exactly on the window floor 17,
   the tail j=64 sits exactly AT the cap 68). Qed-sealed (pilot reading
   level). Next verifiable action: none - the uniform theorem already
   covers the whole family; the battery pins the window values. *)
Lemma d15_doubling_profile_cap68_j13_j64 :
  map (fun j => v2d 68%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 52)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::38::39::40::41::42::43::44::45::46::47::48::49::50::51::52::53::54::55::56::57::58::59::60::61::62::63::64::65::66::67::68::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The quattuordecuple iteration pinned at j = 2 fourteen times: bite(2^2) =
   2*odd with odd half 105681, and the fourteenth power reads exactly
   16384*odd with odd core 105681^14. Qed-sealed. Next verifiable action:
   none - the exact theorem d15_bite_quattuordec_mul_exact14 already covers
   the family; the pin fixes the (2,2,2,2,2,2,2,2,2,2,2,2,2,2) coordinate. *)
Lemma d15_bite_quattuordec_value_4 :
  (Dodd 4 + q 4) ^ 14
  = 16384 * 21674884781680605928193845499092802238219430739788393080791737789965921
  /\ Z.odd 21674884781680605928193845499092802238219430739788393080791737789965921 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF thirteen-fold product pinned at (j1..j13) = (2,3,4,5,6,7,8,9,10,
   11,12,13,14): the product reads exactly 2^156 * odd with odd core W =
   905521876019739255494419811415819932240531214510334010349967889992343171
   4583041470211081147410199595211368755902922664384921033201717286271963016
   812045703125 (2^156 = 91343852333181432387730302044767688728495783936
   times the core). Qed-sealed. Next verifiable action: none - the exact
   theorem d15_lf_thirteen_mul_exact13 already covers the family; the pin
   fixes the (2,3,4,5,6,7,8,9,10,11,12,13,14) coordinate. *)
Lemma d15_lf_thirteen_value_2_to_14 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64 * LF 1 1 128
  * LF 1 1 256 * LF 1 1 512 * LF 1 1 1024 * LF 1 1 2048 * LF 1 1 4096
  * LF 1 1 8192 * LF 1 1 16384
  = 91343852333181432387730302044767688728495783936
    * 9055218760197392554944198114158199322405312145103340103499678899923431714583041470211081147410199595211368755902922664384921033201717286271963016812045703125
  /\ Z.odd 9055218760197392554944198114158199322405312145103340103499678899923431714583041470211081147410199595211368755902922664384921033201717286271963016812045703125 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=12 member pinned at (j,j',j'',jx,jy,jz,jw,jv,ju,jk,jm,jn,jp)
   = (2,3,2,2,2,2,2,2,2,2,2,2,2): twelve bites at j=2 times one rung at
   j'=3 reads exactly 2^19 * odd with odd core C =
   2598149129134066252241889618666758173209935161886925095572630671555
   (2^19 = 524288 times the core). Qed-sealed. Next verifiable action:
   none - the exact theorem d15_bite12_lf_cross_exact already covers the
   family; the pin fixes the (2,3,2,2,2,2,2,2,2,2,2,2,2) coordinate. *)
Lemma d15_weave12_value_2_3_2_2_2_2_2_2_2_2_2_2_2 :
  (Dodd 4 + q 4) ^ 12 * LF 1 1 8
  = 524288 * 2598149129134066252241889618666758173209935161886925095572630671555
  /\ Z.odd 2598149129134066252241889618666758173209935161886925095572630671555 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the fifteenth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 13/14 by name. *)
Theorem d15_summary :
  ((forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
      (2 <= j13)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
            (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
              (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10)
              j11) j12) j13) 52)
          * w /\ Z.odd w = true) /\
   (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
      (2 <= j13)%nat -> (2 <= j14)%nat ->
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
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
      (2 <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat ->
      (2 <= ju)%nat -> (2 <= jk)%nat -> (2 <= jm)%nat -> (2 <= jn)%nat ->
      (2 <= jp)%nat ->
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
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
            (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
              j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) 48)
          * w /\ Z.odd w = true) /\
   (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
      (2 <= j13)%nat ->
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
        = 8192 * w /\ Z.odd w = true) /\
   (forall j j' j'' jx jy jz jw jv ju jk jm jn : nat,
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
      (2 <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat ->
      (2 <= ju)%nat -> (2 <= jk)%nat -> (2 <= jm)%nat -> (2 <= jn)%nat ->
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
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 15) * w /\ Z.odd w = true) /\
   (forall j : nat, (13 <= j)%nat -> (j <= 60)%nat ->
      v2d 64%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
   (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        * LF 1 1 (2 ^ Z.of_nat j11)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
            (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2)
              j3) j4) j5) j6) j7) j8) j9) j10) j11) 44)
          * w /\ Z.odd w = true) /\
   (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat -> (2 <= j12)%nat ->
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
        = 4096 * w /\ Z.odd w = true)).
Proof.
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13;
          apply (d15_lf_thirteen_mul_exact13 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
                   j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
                   H13)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14;
          apply (d15_bite_quattuordec_mul_exact14 j1 j2 j3 j4 j5 j6 j7 j8 j9
                   j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
                   H12 H13 H14)|].
  split; [intros j j' j'' jx jy jz jw jv ju jk jm jn jp
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13;
          apply (d15_bite12_lf_cross_exact j j' j'' jx jy jz jw jv ju jk jm
                   jn jp H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13)|].
  split; [intros j H1 H2; apply (d15_doubling_exact_j13_j64 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12;
          apply (d14_lf_twelve_mul_exact12 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
                   j11 j12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13;
          apply (d14_bite_tredec_mul_exact13 j1 j2 j3 j4 j5 j6 j7 j8 j9
                   j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
                   H13)|].
  split; [intros j j' j'' jx jy jz jw jv ju jk jm jn
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12;
          apply (d14_bite11_lf_cross_exact j j' j'' jx jy jz jw jv ju jk jm jn
                   H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12)|].
  split; [intros j H1 H2; apply (d14_doubling_exact_j13_j60 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11;
          apply (d13_lf_eleven_mul_exact11 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
                   j11 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11)|].
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12.
  apply (d13_bite_duodec_mul_exact12 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
           H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12).
Defined.

(* ===== *) (* Section 8. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d15_odd_mul_odd14, d15_pow_rung_mul13,
     d15_lf_thirteen_mul_exact13, d15_bite_quattuordec_mul_exact14,
     d15_bite12_lf_cross_exact, d15_doubling_exact_j13_j64, d15_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d15_doubling_profile_cap68_j13_j64,
     d15_bite_quattuordec_value_4, d15_lf_thirteen_value_2_to_14,
     d15_weave12_value_2_3_2_2_2_2_2_2_2_2_2_2_2.
   - CONJECTURE level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open
     (layer-7/9 archived probe readings remain the evidence; no uniform
     depth formula is claimed). Next verifiable action: extend the
     g(a) = 30720a^2+34471a+9670 probe window (by exact integer arithmetic) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): remaining directions are
     the fourteen-fold LF face (exponent sum + 56, identical two-witness
     form), the quindecimple bite link 32768*odd, the general-n
     bites-times-LF family face (recursive statement over a bite list -
     needs a recipe before any gate round per the no-recipe-no-mint
     rule), and the doubling window j = 13..68 at cap 72. Next
     verifiable action: cast the fourteen-fold LF face by the
     d15_lf_thirteen_mul_exact13 form (zero new dependencies).
   Zero normality language anywhere; no conjecture is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
