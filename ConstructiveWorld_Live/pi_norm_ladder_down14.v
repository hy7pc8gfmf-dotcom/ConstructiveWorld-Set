(* Mission. pi_norm_ladder_down14 module (batch PI-NORM-BREAKTHROUGH, ref
   math-ladder-down14-w093): the fourteenth consumption layer over the linform ladder; consumes
   the layer-13 faces by name and discharges the layer-13 program-level next actions named by the
   layer-13 module and ref push-093. Five face classes: (1) the tridecuple odd-product helper; (2)
   the LF twelve-fold product exactness face LF(1,1,2^j1)*..*LF(1,1,2^j12) = 2^(sum+48)*odd; (3)
   the tredecuple bite iteration (thirteen bite values read exactly 8192*odd); (4) the cross-tier
   weave family eleventh member: eleven bites times one LF rung reads 2^(j'+15)*odd; (5) the
   doubling walk: the j = 13..60 window at cap 64 plus the cap-64 battery [17..64].
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure pi_norm_v2_pn_ge3 +
   pi_norm_linform_ladder + pi_norm_linform_downstream + pi_norm_ladder_down2 through
   pi_norm_ladder_down13 (fifteen upstream .v md5s byte-verified, 30/30).
   References. ref push-093; verdict-90 action items 2 and 7; the shared pi-norm canon v8 document
   (md5 684695d9, batch PI-NORM-BREAKTHROUGH); upstream faces of pi_norm_ladder_down13.v (layer
   13) consumed by name; all literals pre-verified by exact integer arithmetic (44 checks, all
   passing).
   Constructivity. no Axiom, no Admitted, no sorry, no vm_cast_no_check, no Reals, no bare-Prop
   data statements; statements ride Z/nat/bool Set faces; algebra faces end in Defined; vm_compute
   reading faces are Qed-sealed (canon v8 section 14.3); no Print or Compute block (audit rides a
   separate record-level probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over the topo order
   pi_norm_v2_pn_ge3, pi_norm_linform_ladder, pi_norm_linform_downstream, pi_norm_ladder_down2
   through pi_norm_ladder_down14 ; then rocqchk -o -bytecode-compiler yes. *)

(* ========================================================================= *)
(* Honest anchor E-a (carried in-body per the shared canon, section 4).      *)
(* This file carries NO claim about the normality of pi in any base; the     *)
(* Bailey-Crandall wall (level 5, gap GAP-13a) stays open. Layering:         *)
(* every face in Sections 1-8 with a kernel-checked proof is THEOREM level;  *)
(* the per-coordinate value batteries are PILOT READING level (Qed-sealed);  *)
(* no conjecture is discharged beyond the consumed layer-13 ones and no new  *)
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

Open Scope Z_scope.

(* ===== *) (* Section 1. The tridecuple odd-product helper (theorem level). *)

(* Tridecuple odd-product chain: the thirteen-witness core of the tredecuple
   bite product below. Next verifiable action: none - consumed by the
   tredecuple iteration; a fourteen-fold chain is castable identically. *)
Lemma d14_odd_mul_odd13 : forall a b c d e f g h i k l m n : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true ->
  Z.odd d = true -> Z.odd e = true -> Z.odd f = true ->
  Z.odd g = true -> Z.odd h = true -> Z.odd i = true ->
  Z.odd k = true -> Z.odd l = true -> Z.odd m = true -> Z.odd n = true ->
  Z.odd (a * b * c * d * e * f * g * h * i * k * l * m * n) = true.
Proof.
  intros a b c d e f g h i k l m n Ha Hb Hc Hd He Hf Hg Hh Hi Hk Hl Hm Hn.
  assert (H12 : Z.odd (a * b * c * d * e * f * g * h * i * k * l * m) = true)
    by (apply d13_odd_mul_odd12; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* ===== *) (* Section 2. The LF-side twelve-fold product exactness face (theorem level). *)

(* Rung-power product helper: twelve rung powers 2^(j+4) collapse into the
   single power of the summed exponent plus 48. Next verifiable action:
   none - consumed by the twelve-fold face below; a thirteen-fold form is
   castable identically. *)
Lemma d14_pow_rung_mul12 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 : nat,
  2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4)
  * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4)
  * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4)
  * 2 ^ Z.of_nat (Nat.add j7 4) * 2 ^ Z.of_nat (Nat.add j8 4)
  * 2 ^ Z.of_nat (Nat.add j9 4) * 2 ^ Z.of_nat (Nat.add j10 4)
  * 2 ^ Z.of_nat (Nat.add j11 4) * 2 ^ Z.of_nat (Nat.add j12 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4)
        j5) j6) j7) j8) j9) j10) j11) j12) 48).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5),
    (Hr j6), (Hr j7), (Hr j8), (Hr j9), (Hr j10), (Hr j11), (Hr j12).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4)
        j5) j6) j7) j8) j9) j10) j11) j12) 48))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4
          + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8
          + Z.of_nat j9 + Z.of_nat j10 + Z.of_nat j11 + Z.of_nat j12 + 48)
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
  replace (2 ^ 48%Z) with 281474976710656%Z by reflexivity.
  ring.
Defined.

(* LF twelve-fold product exactness: twelve LF(1,1,2^j) rungs with j >= 2
   multiply to 2^(j1+j2+j3+j4+j5+j6+j7+j8+j9+j10+j11+j12+48)*odd - exact,
   zero slack. This discharges the layer-13 program direction (the LF-side
   twelve-fold face, exponent sum + 48), the twelve-witness twin of the
   layer-13 eleven-fold face, by the identical two-witness form (zero new
   dependencies). Next verifiable action: a thirteen-fold LF face is
   castable identically (exponent sum + 52); the tredecuple bite iteration
   below is the bite side. *)
Lemma d14_lf_twelve_mul_exact12 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 : nat,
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
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3)
          j4) j5) j6) j7) j8) j9) j10) j11) j12) 48)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12.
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
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11 * w12).
  split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12.
    assert (Hgen : forall A B C D E F G H I J K L x1 x2 x3 x4 x5 x6 x7 x8
                          x9 x10 x11 x12 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5)
               * (F * x6) * (G * x7) * (H * x8) * (I * x9) * (J * x10)
               * (K * x11) * (L * x12)
               = A * B * C * D * E * F * G * H * I * J * K * L
               * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 * x10 * x11
                  * x12))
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
                  w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12).
    rewrite d14_pow_rung_mul12. ring.
  - exact (d13_odd_mul_odd12 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
             O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12).
Defined.

(* ===== *) (* Section 3. The tredecuple bite iteration (theorem level). *)

(* Bite tredecuple product: thirteen j>=2 bite values multiply to 8192*odd -
   the next link of the corollary chain quadruple 16*odd (layer 5),
   quintuple 32*odd (layer 6), sextuple 64*odd (layer 7), septuple
   128*odd (layer 8), octuple 256*odd (layer 9), nonuple 512*odd
   (layer 10), decuple 1024*odd (layer 11), undecuple 2048*odd
   (layer 12), duodecuple 4096*odd (layer 13). This discharges the
   ref candidate (the tredecuple bite iteration 8192*odd family
   link). Next verifiable action: none at this tier; a quattuordecuple
   16384*odd link is castable by the identical form. *)
Lemma d14_bite_tredec_mul_exact13 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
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
    = 8192 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13.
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
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12
          * h13). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13. ring.
  - exact (d14_odd_mul_odd13 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
             O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12 O13).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family, eleventh member (theorem level). *)

(* Family face, eleventh member: ELEVEN j>=2 bite values times ONE j'>=2 LF
   rung read exactly 2^(j'+15)*odd - each bite contributes its single 2,
   so the family statement n bites times one rung reads 2^(j'+4+n)*odd
   gains its n = 11 member (n = 1 layer 5, n = 2 and n = 3 layer 6,
   n = 4 layer 7, n = 5 layer 8, n = 6 layer 9, n = 7 layer 10,
   n = 8 layer 11, n = 9 layer 12, n = 10 layer 13; this face is the next
   link the ref names). Next verifiable action: a general-n form
   needs a recursive statement over a bite list - still program direction,
   not cast here (no recipe, no mint). *)
Lemma d14_bite11_lf_cross_exact : forall
  j j' j'' jx jy jz jw jv ju jk jm jn : nat,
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
    = 2 ^ Z.of_nat (Nat.add j' 15) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' jx jy jz jw jv ju jk jm jn
    Hj Hj' Hj'' Hjx Hjy Hjz Hjw Hjv Hju Hjk Hjm Hjn.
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
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * h3 * hx * hy * hz * hw * hv * hu * hk * hm * hn * w2). split.
  - rewrite E1, E3, Ex, Ey, Ez, Ew, Ev, Eu, Ek, Em, En, E2.
    assert (Hp15 : 2 ^ Z.of_nat (Nat.add j' 15)
                 = 2048 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 15) with ((Nat.add j' 4) + 11)%nat by lia.
      rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
      replace (2 ^ Z.of_nat 11) with 2048%Z by reflexivity. ring. }
    rewrite Hp15. ring.
  - exact (d13_odd_mul_odd12 h1 h3 hx hy hz hw hv hu hk hm hn w2
             O1 O3 Ox Oy Oz Ow Ov Ou Ok Om On O2).
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..60 window at cap 64 (theorem level, one
   Qed battery). *)

(* The layer-13 named window extended: j = 13..60 at cap 64. Every rung in
   the window reads exactly j+4 (cap-stability consumption of the layer-5
   uniform-cap theorem, which already covers all j >= 2; the window
   corollary pins the named range the ref names, tail j = 60 sits
   exactly AT the cap 64). Next verifiable action: the cap-64 battery
   below pins the forty-eight window values. *)
Lemma d14_doubling_exact_j13_j60 : forall j : nat,
  (13 <= j)%nat -> (j <= 60)%nat ->
  v2d 64%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj60.
  apply (d5_doubling_exact_uniform_cap j 64%nat); [lia | lia].
Defined.

(* Cap-64 battery over the j = 13..60 window: the forty-eight rungs read
   [17,18,...,64] (the head j=13 lands exactly on the window floor 17,
   the tail j=60 sits exactly AT the cap 64). Qed-sealed (pilot reading
   level). Next verifiable action: none - the uniform theorem already
   covers the whole family; the battery pins the window values. *)
Lemma d14_doubling_profile_cap64_j13_j60 :
  map (fun j => v2d 64%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 48)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::38::39::40::41::42::43::44::45::46::47::48::49::50::51::52::53::54::55::56::57::58::59::60::61::62::63::64::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The tredecuple iteration pinned at j = 2 thirteen times: bite(2^2) = 2*odd
   with odd half 105681, and the thirteenth power reads exactly 8192*odd
   with odd core 105681^13. Qed-sealed. Next verifiable action: none -
   the exact theorem d14_bite_tredec_mul_exact13 already covers the
   family; the pin fixes the (2,2,2,2,2,2,2,2,2,2,2,2,2) coordinate. *)
Lemma d14_bite_tredec_value_4 :
  (Dodd 4 + q 4) ^ 13
  = 8192 * 205097271805533690334060479169319009455052760096785544050413393041
  /\ Z.odd 205097271805533690334060479169319009455052760096785544050413393041 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF twelve-fold product pinned at (j1..j12) = (2,3,4,5,6,7,8,9,10,
   11,12,13): the product reads exactly 2^138 * odd with odd core W =
   49082447453855724386431638848491454860758788198503506612238477892602830383333
   6345399700481708871174521257629083403635036955745453291796875 (2^138 =
   348449143727040986586495598010130648530944 times the core). Qed-sealed.
   Next verifiable action: none - the exact theorem d14_lf_twelve_mul_exact12
   already covers the family; the pin fixes the
   (2,3,4,5,6,7,8,9,10,11,12,13) coordinate. *)
Lemma d14_lf_twelve_value_2_to_13 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64 * LF 1 1 128
  * LF 1 1 256 * LF 1 1 512 * LF 1 1 1024 * LF 1 1 2048 * LF 1 1 4096
  * LF 1 1 8192
  = 348449143727040986586495598010130648530944
    * 490824474538557243864316388484914548607587881985035066122384778926028303833336345399700481708871174521257629083403635036955745453291796875
  /\ Z.odd 490824474538557243864316388484914548607587881985035066122384778926028303833336345399700481708871174521257629083403635036955745453291796875 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=11 member pinned at (j,j',j'',jx,jy,jz,jw,jv,ju,jk,jm,jn)
   = (2,3,2,2,2,2,2,2,2,2,2,2): eleven bites at j=2 times one rung at j'=3
   reads exactly 2^18 * odd with odd core C =
   24584827254984966571492412246920053493153311966076447947811155 (2^18 =
   262144 times the core). Qed-sealed. Next verifiable action: none - the
   exact theorem d14_bite11_lf_cross_exact already covers the family; the
   pin fixes the (2,3,2,2,2,2,2,2,2,2,2,2) coordinate. *)
Lemma d14_weave11_value_2_3_2_2_2_2_2_2_2_2_2_2 :
  (Dodd 4 + q 4) ^ 11 * LF 1 1 8
  = 262144 * 24584827254984966571492412246920053493153311966076447947811155
  /\ Z.odd 24584827254984966571492412246920053493153311966076447947811155 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the fourteenth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 12/13 by name. *)
Theorem d14_summary :
  ((forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 : nat,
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
        = 4096 * w /\ Z.odd w = true) /\
   (forall j j' j'' jx jy jz jw jv ju jk jm : nat,
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
      (2 <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat ->
      (2 <= ju)%nat -> (2 <= jk)%nat -> (2 <= jm)%nat ->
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
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 14) * w /\ Z.odd w = true) /\
   (forall j : nat, (13 <= j)%nat -> (j <= 56)%nat ->
      v2d 60%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
   (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
            (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4)
              j5) j6) j7) j8) j9) j10) 40)
          * w /\ Z.odd w = true) /\
   (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat ->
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
        = 2048 * w /\ Z.odd w = true)).
Proof.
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
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12;
          apply (d13_bite_duodec_mul_exact12 j1 j2 j3 j4 j5 j6 j7 j8 j9
                   j10 j11 j12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12)|].
  split; [intros j j' j'' jx jy jz jw jv ju jk jm
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11;
          apply (d13_bite10_lf_cross_exact j j' j'' jx jy jz jw jv ju jk jm
                   H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11)|].
  split; [intros j H1 H2; apply (d13_doubling_exact_j13_j56 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10;
          apply (d12_lf_ten_mul_exact10 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
                   H1 H2 H3 H4 H5 H6 H7 H8 H9 H10)|].
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  apply (d12_bite_undec_mul_exact11 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
           H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11).
Defined.

(* ===== *) (* Section 8. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d14_odd_mul_odd13, d14_pow_rung_mul12,
     d14_lf_twelve_mul_exact12, d14_bite_tredec_mul_exact13,
     d14_bite11_lf_cross_exact, d14_doubling_exact_j13_j60, d14_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d14_doubling_profile_cap64_j13_j60,
     d14_bite_tredec_value_4, d14_lf_twelve_value_2_to_13,
     d14_weave11_value_2_3_2_2_2_2_2_2_2_2_2_2.
   - CONJECTURE level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open
     (layer-7/9 archived probe readings remain the evidence; no uniform
     depth formula is claimed). Next verifiable action: extend the
     g(a) = 30720a^2+34471a+9670 probe window (by exact integer arithmetic) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): remaining directions are
     the thirteen-fold LF face (exponent sum + 52, identical two-witness
     form), the quattuordecuple bite link 16384*odd, the general-n
     bites-times-LF family face (recursive statement over a bite list -
     needs a recipe before any gate round per the no-recipe-no-mint
     rule), and the doubling window j = 13..64 at cap 68. Next
     verifiable action: cast the thirteen-fold LF face by the
     d14_lf_twelve_mul_exact12 form (zero new dependencies).
   Zero normality language anywhere; no conjecture is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
