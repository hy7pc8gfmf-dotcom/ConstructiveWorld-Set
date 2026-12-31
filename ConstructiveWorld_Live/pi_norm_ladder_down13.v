(* Mission. pi_norm_ladder_down13 (pi-normality ladder chain, module
   ln2-down13, assignment push-090): the thirteenth consumption layer over the
   linform ladder; consumes the layer-12 faces by name and discharges
   the layer-12 named next actions. Five face classes: the duodecuple
   odd-product helper; the LF-side eleven-fold exactness face
   LF(1,1,2^j1)*..*LF(1,1,2^j11) = 2^(sum+44)*odd; the duodecuple bite
   iteration (4096*odd); the weave family tenth member (2^(j'+14)*odd); and the
   doubling walk extension (j = 13..56 window at cap 60, on the layer-5 uniform-cap theorem).
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
     pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
     + pi_norm_ladder_down2..down12 (fourteen .v md5s byte-verified against
     the layer-12-declared values: ten-module set 9c3044de/c0eb4daa/
     a832edaf/5eeebe1e/7c187a83/9110e607/7f375be0/f1e06b21/479a8be6/
     7ea6eb14; down9 c0e53223; down10 3be7e5af; down11 cc21456c; down12
     99befe14; account in out/src-closure-md5-raw.txt (27/27
     V_CLOSURE_IDENTICAL)).
   References. Return chain PI-NORM, assignment push-090 (module ln2-down13,
     identifier math-ladder-down13-w090); shared canon SHARED-PI-NORM (v8,
     md5 684695d9); literals pre-verified by exact integer arithmetic
     (python -I, out/preverify_down13.log, 43 checks ALL_OK,
     designed-red tamper truths included).
   Constructivity. Premise-free and skip-free, scan-clean: no
     vm_cast_no_check, no Reals; statements ride Z/nat/bool Set faces with
     boolean decision predicates and existential Z witnesses; algebra faces
     end in Defined; vm_compute reading faces are Qed-sealed; the delivered
     body carries no print or compute block (canon v8 section 14.3 item 2).
   Build. Bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over the topo
     order pi_norm_v2_pn_ge3 .. pi_norm_ladder_down13 (dependency order
     above); then rocqchk -o -bytecode-compiler yes. *)

(* ========================================================================== *)
(* Honest anchor (label E-a, carried in-body per shared canon section 4).     *)
(* This file carries NO claim about the normality of pi in any base; the      *)
(* Bailey-Crandall wall (level 5, gap GAP-13a) stays open. Layering: every    *)
(* face in Sections 1-8 with a kernel-checked proof is THEOREM level; the     *)
(* per-coordinate value batteries are PILOT READING level (Qed-sealed); no    *)
(* conjecture is discharged beyond the consumed layer-12 ones and no new      *)
(* conjecture statement face is cast. Zero normality language; nothing        *)
(* conjectural is promoted anywhere.                                          *)
(* ========================================================================== *)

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

Open Scope Z_scope.

(* ===== *) (* Section 1. The duodecuple odd-product helper (theorem level). *)

(* Duodecuple odd-product chain: the twelve-witness core of the duodecuple
   bite product below. Next verifiable action: none - consumed by the
   duodecuple iteration; a thirteen-fold chain is castable identically. *)
Lemma d13_odd_mul_odd12 : forall a b c d e f g h i k l m : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true ->
  Z.odd d = true -> Z.odd e = true -> Z.odd f = true ->
  Z.odd g = true -> Z.odd h = true -> Z.odd i = true ->
  Z.odd k = true -> Z.odd l = true -> Z.odd m = true ->
  Z.odd (a * b * c * d * e * f * g * h * i * k * l * m) = true.
Proof.
  intros a b c d e f g h i k l m Ha Hb Hc Hd He Hf Hg Hh Hi Hk Hl Hm.
  assert (H11 : Z.odd (a * b * c * d * e * f * g * h * i * k * l) = true)
    by (apply d12_odd_mul_odd11; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* ===== *) (* Section 2. The LF-side eleven-fold product exactness face (theorem level). *)

(* Rung-power product helper: eleven rung powers 2^(j+4) collapse into the
   single power of the summed exponent plus 44. Next verifiable action:
   none - consumed by the eleven-fold face below; a twelve-fold form is
   castable identically. *)
Lemma d13_pow_rung_mul11 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 : nat,
  2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4)
  * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4)
  * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4)
  * 2 ^ Z.of_nat (Nat.add j7 4) * 2 ^ Z.of_nat (Nat.add j8 4)
  * 2 ^ Z.of_nat (Nat.add j9 4) * 2 ^ Z.of_nat (Nat.add j10 4)
  * 2 ^ Z.of_nat (Nat.add j11 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5)
        j6) j7) j8) j9) j10) j11) 44).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5),
    (Hr j6), (Hr j7), (Hr j8), (Hr j9), (Hr j10), (Hr j11).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5)
        j6) j7) j8) j9) j10) j11) 44))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4
          + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8
          + Z.of_nat j9 + Z.of_nat j10 + Z.of_nat j11 + 44) by lia.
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
  replace (2 ^ 44%Z) with 17592186044416%Z by reflexivity.
  ring.
Defined.

(* LF eleven-fold product exactness: eleven LF(1,1,2^j) rungs with j >= 2
   multiply to 2^(j1+j2+j3+j4+j5+j6+j7+j8+j9+j10+j11+44)*odd - exact, zero
   slack. This discharges the layer-12 program direction (the LF-side
   eleven-fold face, exponent sum + 44), the eleven-witness twin of the
   layer-12 ten-fold face, by the identical two-witness form (zero new
   dependencies). Next verifiable action: a twelve-fold LF face is
   castable identically (exponent sum + 48); the duodecuple bite
   iteration below is the bite side. *)
Lemma d13_lf_eleven_mul_exact11 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 : nat,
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
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5)
          j6) j7) j8) j9) j10) j11) 44)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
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
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8 * w9 * w10 * w11). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11.
    assert (Hgen : forall A B C D E F G H I J K x1 x2 x3 x4 x5 x6 x7 x8 x9
                          x10 x11 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5)
               * (F * x6) * (G * x7) * (H * x8) * (I * x9) * (J * x10)
               * (K * x11)
               = A * B * C * D * E * F * G * H * I * J * K
               * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 * x10 * x11))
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
                  w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11).
    rewrite d13_pow_rung_mul11. ring.
  - exact (d12_odd_mul_odd11 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
             O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11).
Defined.

(* ===== *) (* Section 3. The duodecuple bite iteration (theorem level). *)

(* Bite duodecuple product: twelve j>=2 bite values multiply to 4096*odd -
   the next link of the corollary chain quadruple 16*odd (layer 5),
   quintuple 32*odd (layer 6), sextuple 64*odd (layer 7), septuple
   128*odd (layer 8), octuple 256*odd (layer 9), nonuple 512*odd
   (layer 10), decuple 1024*odd (layer 11), undecuple 2048*odd
   (layer 12). This discharges the named candidate (the duodecuple
   bite iteration 4096*odd family link). Next verifiable action: none at
   this tier; a tredecuple 8192*odd link is castable by the identical
   form. *)
Lemma d13_bite_duodec_mul_exact12 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 : nat,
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
    = 4096 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12.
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
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9 * h10 * h11 * h12). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12. ring.
  - exact (d13_odd_mul_odd12 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
             O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family, tenth member (theorem level). *)

(* Family face, tenth member: TEN j>=2 bite values times ONE j'>=2 LF
   rung read exactly 2^(j'+14)*odd - each bite contributes its single 2,
   so the family statement n bites times one rung reads 2^(j'+4+n)*odd
   gains its n = 10 member (n = 1 layer 5, n = 2 and n = 3 layer 6,
   n = 4 layer 7, n = 5 layer 8, n = 6 layer 9, n = 7 layer 10,
   n = 8 layer 11, n = 9 layer 12; this face is the next link the
   assignment names). Next verifiable action: a general-n form needs a
   recursive statement over a bite list - still program direction, not
   cast here (no recipe, no mint). *)
Lemma d13_bite10_lf_cross_exact : forall
  j j' j'' jx jy jz jw jv ju jk jm : nat,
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
    = 2 ^ Z.of_nat (Nat.add j' 14) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' jx jy jz jw jv ju jk jm
    Hj Hj' Hj'' Hjx Hjy Hjz Hjw Hjv Hju Hjk Hjm.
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
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * h3 * hx * hy * hz * hw * hv * hu * hk * hm * w2). split.
  - rewrite E1, E3, Ex, Ey, Ez, Ew, Ev, Eu, Ek, Em, E2.
    assert (Hp14 : 2 ^ Z.of_nat (Nat.add j' 14)
                 = 1024 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 14) with ((Nat.add j' 4) + 10)%nat by lia.
      rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
      replace (2 ^ Z.of_nat 10) with 1024%Z by reflexivity. ring. }
    rewrite Hp14. ring.
  - exact (d12_odd_mul_odd11 h1 h3 hx hy hz hw hv hu hk hm w2
             O1 O3 Ox Oy Oz Ow Ov Ou Ok Om O2).
Defined.

(* ===== *) (* Section 5. The doubling walk: j = 13..56 window at cap 60 (theorem level). *)

(* The layer-12 named window extended: j = 13..56 at cap 60. Every rung in
   the window reads exactly j+4 (cap-stability consumption of the layer-5
   uniform-cap theorem, which already covers all j >= 2; the window
   corollary pins the assigned range, tail j = 56 sits
   exactly AT the cap 60). Next verifiable action: the cap-60 battery
   below pins the forty-four window values. *)
Lemma d13_doubling_exact_j13_j56 : forall j : nat,
  (13 <= j)%nat -> (j <= 56)%nat ->
  v2d 60%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj56.
  apply (d5_doubling_exact_uniform_cap j 60%nat); [lia | lia].
Defined.

(* Cap-60 battery over the j = 13..56 window: the forty-four rungs read
   [17,18,...,60] (the head j=13 lands exactly on the window floor 17,
   the tail j=56 sits exactly AT the cap 60). Qed-sealed (pilot reading
   level). Next verifiable action: none - the uniform theorem already
   covers the whole family; the battery pins the window values. *)
Lemma d13_doubling_profile_cap60_j13_j56 :
  map (fun j => v2d 60%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 44)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::38::39::40::41::42::43::44::45::46::47::48::49::50::51::52::53::54::55::56::57::58::59::60::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The duodecuple iteration pinned at j = 2 twelve times: bite(2^2) = 2*odd
   with odd half 105681, and the twelfth power reads exactly 4096*odd
   with odd core 105681^12. Qed-sealed. Next verifiable action: none -
   the exact theorem d13_bite_duodec_mul_exact12 already covers the
   family; the pin fixes the (2,2,2,2,2,2,2,2,2,2,2,2) coordinate. *)
Lemma d13_bite_duodec_value_4 :
  (Dodd 4 + q 4) ^ 12
  = 4096 * 1940720392554325662456453659307907849613958612208301814426561
  /\ Z.odd 1940720392554325662456453659307907849613958612208301814426561 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF eleven-fold product pinned at (j1..j11) = (2,3,4,5,6,7,8,9,10,
   11,12): the product reads exactly 2^121 * odd with odd core W =
   4256184482224359003895602883931982295297789040761960661924024547221623
   13874528787514780066751780289274920479750570703125 (2^121 =
   2658455991569831745807614120560689152 times the core). Qed-sealed. Next
   verifiable action: none - the exact theorem d13_lf_eleven_mul_exact11
   already covers the family; the pin fixes the (2,3,4,5,6,7,8,9,10,11,12)
   coordinate. *)
Lemma d13_lf_eleven_value_2_to_12 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64 * LF 1 1 128
  * LF 1 1 256 * LF 1 1 512 * LF 1 1 1024 * LF 1 1 2048 * LF 1 1 4096
  = 2658455991569831745807614120560689152
    * 425618448222435900389560288393198229529778904076196066192402454722162313874528787514780066751780289274920479750570703125
  /\ Z.odd 425618448222435900389560288393198229529778904076196066192402454722162313874528787514780066751780289274920479750570703125 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=10 member pinned at (j,j',j'',jx,jy,jz,jw,jv,ju,jk,jm)
   = (2,3,2,2,2,2,2,2,2,2,2): ten bites at j=2 times one rung at j'=3 reads
   exactly 2^17 * odd with odd core C = 232632424513251829292800146165536
   411399904542595891862755 (2^17 = 131072 times the core). Qed-sealed.
   Next verifiable action: none - the exact theorem d13_bite10_lf_cross_exact
   already covers the family; the pin fixes the
   (2,3,2,2,2,2,2,2,2,2,2) coordinate. *)
Lemma d13_weave10_value_2_3_2_2_2_2_2_2_2_2_2 :
  (Dodd 4 + q 4) ^ 10 * LF 1 1 8
  = 131072 * 232632424513251829292800146165536411399904542595891862755
  /\ Z.odd 232632424513251829292800146165536411399904542595891862755 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the thirteenth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 7/8/12 by name. *)
Theorem d13_summary :
  ((forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 : nat,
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
        = 2048 * w /\ Z.odd w = true) /\
   (forall j j' j'' jx jy jz jw jv ju jk : nat,
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
      (2 <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat ->
      (2 <= ju)%nat -> (2 <= jk)%nat ->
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
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 13) * w /\ Z.odd w = true) /\
   (forall j : nat, (13 <= j)%nat -> (j <= 52)%nat ->
      v2d 56%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
   (forall (t : nat) (m : Z), (8 <= t)%nat ->
      q (2 ^ Z.of_nat t * m + 15)
      = 128 * (2 * 2 ^ Z.of_nat (t - 8)%nat
                 * (120 * 256 * 2 ^ Z.of_nat (t - 8)%nat * m * m + 3751 * m)
                 + 229)) /\
   (forall (t : nat) (m : Z) (K : nat), (8 <= t)%nat -> (7 <= K)%nat ->
      v2d K (q (2 ^ Z.of_nat t * m + 15)) = 7%nat)).
Proof.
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
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11;
          apply (d12_bite_undec_mul_exact11 j1 j2 j3 j4 j5 j6 j7 j8 j9
                   j10 j11 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11)|].
  split; [intros j j' j'' jx jy jz jw jv ju jk
          H1 H2 H3 H4 H5 H6 H7 H8 H9 H10;
          apply (d12_bite9_lf_cross_exact j j' j'' jx jy jz jw jv ju jk
                   H1 H2 H3 H4 H5 H6 H7 H8 H9 H10)|].
  split; [intros j H1 H2; apply (d12_doubling_exact_j13_j52 j H1 H2)|].
  split; [intros t m H1; apply (d8_bare15_2t_witness_cform t m H1)|].
  intros t m K HKt HK. apply (d7_bare15_2t_exact_uniform7 t m HKt K HK).
Defined.

(* ===== *) (* Section 8. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d13_odd_mul_odd12, d13_pow_rung_mul11,
     d13_lf_eleven_mul_exact11, d13_bite_duodec_mul_exact12,
     d13_bite10_lf_cross_exact, d13_doubling_exact_j13_j56, d13_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d13_doubling_profile_cap60_j13_j56,
     d13_bite_duodec_value_4, d13_lf_eleven_value_2_to_12,
     d13_weave10_value_2_3_2_2_2_2_2_2_2_2_2.
   - CONJECTURE level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open
     (layer-7/9 archived probe readings remain the evidence; no uniform
     depth formula is claimed). Next verifiable action: extend the
     g(a) = 30720a^2+34471a+9670 probe window (python -I) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): remaining directions are
     the twelve-fold LF face (exponent sum + 48, identical two-witness
     form), the tredecuple bite link 8192*odd, the general-n
     bites-times-LF family face (recursive statement over a bite list -
     needs a recipe before any gate round per the no-recipe-no-mint
     rule), and the doubling window j = 13..60 at cap 64. Next
     verifiable action: cast the twelve-fold LF face by the
     d13_lf_eleven_mul_exact11 form (zero new dependencies).
   Zero normality language anywhere; no conjecture is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
