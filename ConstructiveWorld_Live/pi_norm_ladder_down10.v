(* Mission. pi_norm_ladder_down10 module (pi-normality breakthrough
   campaign, seat ln2-down10, ticket math-ladder-down10-w084): the tenth
   consumption layer; consumes the layer-9 faces by name and discharges
   every remaining layer-9 program-level next action. Five face classes:
   (1) the nonuple odd-product helper; (2) the LF-side eight-fold product
   exactness face LF(1,1,2^j1)*..*LF(1,1,2^j8) = 2^(sum+32)*odd, the
   eight-witness twin of the layer-9 seven-fold face; (3) the nonuple bite
   iteration (nine bite values read exactly 512*odd); (4) the cross-tier
   weave seventh member: seven bites times one rung reads 2^(j'+11)*odd;
   (5) the j = 13..44 doubling window at cap 48 plus the cap-48 battery
   [17..48], riding the layer-5 uniform-cap theorem.
   Honest anchor (E-a): NO normality claim in any base; no open question
   beyond the consumed layer-9 ones is discharged, no new unproven face cast.
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
   pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2..down9 (eleven modules, md5s byte-verified into
   out/src-closure-md5.txt; down9.v pin c0e53223b9569e82784cabcb27e51f06).
   References. Work order push-084, seat ln2-down10 (ticket
   math-ladder-down10-w084); shared canon SHARED-PI-NORM-v8.md (md5 684695d9,
   batch PI-NORM-BREAKTHROUGH); upstream pi_norm_ladder_down9.v (layer 9)
   consumed by name; literals pre-verified (python -I,
   out/preverify_down10.log, 77 checks ALL_OK; designed-red NC included).
   Constructivity. scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop data statements; statements
   ride Z/nat/bool Set faces with boolean decision predicates and
   existential Z witnesses; algebra faces end in Defined; vm_compute
   reading faces Qed-sealed (canon v8 s14.3); no Print or Compute block.
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over the topo
   order pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2..10 ; then rocqchk -o -bytecode-compiler yes. *)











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

Open Scope Z_scope.

(* ===== *) (* Section 1. The nonuple odd-product helper (theorem level). *)

(* Nonuple odd-product chain: the nine-witness core of the nonuple bite
   product below. Next verifiable action: none - consumed by the nonuple
   iteration; a ten-fold chain is castable identically. *)
Lemma d10_odd_mul_odd9 : forall a b c d e f g h i : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true ->
  Z.odd d = true -> Z.odd e = true -> Z.odd f = true ->
  Z.odd g = true -> Z.odd h = true -> Z.odd i = true ->
  Z.odd (a * b * c * d * e * f * g * h * i) = true.
Proof.
  intros a b c d e f g h i Ha Hb Hc Hd He Hf Hg Hh Hi.
  assert (H8 : Z.odd (a * b * c * d * e * f * g * h) = true)
    by (apply d9_odd_mul_odd8; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* ===== *) (* Section 2. The LF-side eight-fold product exactness face (theorem level). *)

(* Rung-power product helper: eight rung powers 2^(j+4) collapse into the
   single power of the summed exponent plus 32. Next verifiable action:
   none - consumed by the eight-fold face below; a nine-fold form is
   castable identically. *)
Lemma d10_pow_rung_mul8 : forall j1 j2 j3 j4 j5 j6 j7 j8 : nat,
  2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4)
  * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4)
  * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4)
  * 2 ^ Z.of_nat (Nat.add j7 4) * 2 ^ Z.of_nat (Nat.add j8 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) 32).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4),
    (Hr j5), (Hr j6), (Hr j7), (Hr j8).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) 32))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4
          + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8 + 32) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  replace (2 ^ 32%Z) with 4294967296%Z by reflexivity.
  ring.
Defined.

(* LF eight-fold product exactness: eight LF(1,1,2^j) rungs with j >= 2
   multiply to 2^(j1+j2+j3+j4+j5+j6+j7+j8+32)*odd - exact, zero slack.
   This discharges the layer-9 named program direction (the LF-side
   eight-fold face, exponent sum + 32), the eight-witness twin of the
   layer-9 seven-fold face, by the identical two-witness form (zero new
   dependencies). Next verifiable action: a nine-fold LF face is castable
   identically (exponent sum + 36); the nonuple bite iteration below is
   the bite side. *)
Lemma d10_lf_eight_mul_exact8 : forall j1 j2 j3 j4 j5 j6 j7 j8 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
    * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
    * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
    * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) 32)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 H1 H2 H3 H4 H5 H6 H7 H8.
  destruct (d3_lf_exact_rung_A1B1 j1 H1) as [w1 [E1 O1]].
  destruct (d3_lf_exact_rung_A1B1 j2 H2) as [w2 [E2 O2]].
  destruct (d3_lf_exact_rung_A1B1 j3 H3) as [w3 [E3 O3]].
  destruct (d3_lf_exact_rung_A1B1 j4 H4) as [w4 [E4 O4]].
  destruct (d3_lf_exact_rung_A1B1 j5 H5) as [w5 [E5 O5]].
  destruct (d3_lf_exact_rung_A1B1 j6 H6) as [w6 [E6 O6]].
  destruct (d3_lf_exact_rung_A1B1 j7 H7) as [w7 [E7 O7]].
  destruct (d3_lf_exact_rung_A1B1 j8 H8) as [w8 [E8 O8]].
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8.
    assert (Hgen : forall A B C D E F G H x1 x2 x3 x4 x5 x6 x7 x8 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5)
               * (F * x6) * (G * x7) * (H * x8)
               = A * B * C * D * E * F * G * H
               * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8))
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4))
                  (2 ^ Z.of_nat (Nat.add j2 4))
                  (2 ^ Z.of_nat (Nat.add j3 4))
                  (2 ^ Z.of_nat (Nat.add j4 4))
                  (2 ^ Z.of_nat (Nat.add j5 4))
                  (2 ^ Z.of_nat (Nat.add j6 4))
                  (2 ^ Z.of_nat (Nat.add j7 4))
                  (2 ^ Z.of_nat (Nat.add j8 4))
                  w1 w2 w3 w4 w5 w6 w7 w8).
    rewrite d10_pow_rung_mul8. ring.
  - exact (d9_odd_mul_odd8 w1 w2 w3 w4 w5 w6 w7 w8
             O1 O2 O3 O4 O5 O6 O7 O8).
Defined.

(* ===== *) (* Section 3. The nonuple bite iteration (theorem level). *)

(* Bite nonuple product: nine j>=2 bite values multiply to 512*odd -
   the next link of the corollary chain quadruple 16*odd (layer 5),
   quintuple 32*odd (layer 6), sextuple 64*odd (layer 7), septuple
   128*odd (layer 8), octuple 256*odd (layer 9). This discharges the
   work-order candidate (the nonuple bite iteration 512*odd family
   link). Next verifiable action: none at this tier; a decuple 1024*odd
   link is castable by the identical form. *)
Lemma d10_bite_non_mul_exact9 : forall j1 j2 j3 j4 j5 j6 j7 j8 j9 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
  (2 <= j9)%nat ->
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
    = 512 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 H1 H2 H3 H4 H5 H6 H7 H8 H9.
  destruct (d3_inner_sum_pow2_two_odd j1 H1) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j2 H2) as [h2 [E2 O2]].
  destruct (d3_inner_sum_pow2_two_odd j3 H3) as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd j4 H4) as [h4 [E4 O4]].
  destruct (d3_inner_sum_pow2_two_odd j5 H5) as [h5 [E5 O5]].
  destruct (d3_inner_sum_pow2_two_odd j6 H6) as [h6 [E6 O6]].
  destruct (d3_inner_sum_pow2_two_odd j7 H7) as [h7 [E7 O7]].
  destruct (d3_inner_sum_pow2_two_odd j8 H8) as [h8 [E8 O8]].
  destruct (d3_inner_sum_pow2_two_odd j9 H9) as [h9 [E9 O9]].
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8 * h9). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9. ring.
  - exact (d10_odd_mul_odd9 h1 h2 h3 h4 h5 h6 h7 h8 h9
             O1 O2 O3 O4 O5 O6 O7 O8 O9).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family, seventh member (theorem level). *)

(* Family face, seventh member: SEVEN j>=2 bite values times ONE j'>=2 LF
   rung read exactly 2^(j'+11)*odd - each bite contributes its single 2,
   so the family statement n bites times one rung reads 2^(j'+4+n)*odd
   gains its n = 7 member (n = 1 layer 5, n = 2 and n = 3 layer 6,
   n = 4 layer 7, n = 5 layer 8, n = 6 layer 9; this face is the next
   link the work order names). Next verifiable action: a general-n form
   needs a recursive statement over a bite list - still program
   direction, not cast here (no recipe, no mint). *)
Lemma d10_bite7_lf_cross_exact : forall j j' j'' jx jy jz jw jv : nat,
  (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
  (2 <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
    * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
    * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy))
    * (Dodd (2 ^ Z.of_nat jz) + q (2 ^ Z.of_nat jz))
    * (Dodd (2 ^ Z.of_nat jw) + q (2 ^ Z.of_nat jw))
    * (Dodd (2 ^ Z.of_nat jv) + q (2 ^ Z.of_nat jv))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 11) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' jx jy jz jw jv Hj Hj' Hj'' Hjx Hjy Hjz Hjw Hjv.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j'' Hj'') as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd jx Hjx) as [hx [Ex Ox]].
  destruct (d3_inner_sum_pow2_two_odd jy Hjy) as [hy [Ey Oy]].
  destruct (d3_inner_sum_pow2_two_odd jz Hjz) as [hz [Ez Oz]].
  destruct (d3_inner_sum_pow2_two_odd jw Hjw) as [hw [Ew Ow]].
  destruct (d3_inner_sum_pow2_two_odd jv Hjv) as [hv [Ev Ov]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * h3 * hx * hy * hz * hw * hv * w2). split.
  - rewrite E1, E3, Ex, Ey, Ez, Ew, Ev, E2.
    assert (Hp11 : 2 ^ Z.of_nat (Nat.add j' 11)
                 = 128 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 11) with ((Nat.add j' 4) + 7)%nat by lia.
      rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
      replace (2 ^ Z.of_nat 7) with 128%Z by reflexivity. ring. }
    rewrite Hp11. ring.
  - exact (d9_odd_mul_odd8 h1 h3 hx hy hz hw hv w2
             O1 O3 Ox Oy Oz Ow Ov O2).
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..44 window at cap 48 (theorem level, one
   Qed battery). *)

(* The layer-9 named window extended: j = 13..44 at cap 48. Every rung in
   the window reads exactly j+4 (cap-stability consumption of the layer-5
   uniform-cap theorem, which already covers all j >= 2; the window
   corollary pins the named range the work order names, tail j = 44 sits
   exactly AT the cap 48). Next verifiable action: the cap-48 battery
   below pins the thirty-two window values. *)
Lemma d10_doubling_exact_j13_j44 : forall j : nat,
  (13 <= j)%nat -> (j <= 44)%nat ->
  v2d 48%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj44.
  apply (d5_doubling_exact_uniform_cap j 48%nat); [lia | lia].
Defined.

(* Cap-48 battery over the j = 13..44 window: the thirty-two rungs read
   [17,18,...,48] (the head j=13 lands exactly on the window floor 17,
   the tail j=44 sits exactly AT the cap 48). Qed-sealed (pilot reading
   level). Next verifiable action: none - the uniform theorem already
   covers the whole family; the battery pins the window values. *)
Lemma d10_doubling_profile_cap48_j13_j44 :
  map (fun j => v2d 48%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 32)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::38::39::40::41::42::43::44::45::46::47::48::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The nonuple iteration pinned at j = 2 nine times: bite(2^2) = 2*odd
   with odd half 105681, and the ninth power reads exactly 512*odd
   with odd core 105681^9. Qed-sealed. Next verifiable action: none -
   the exact theorem d10_bite_non_mul_exact9 already covers the family;
   the pin fixes the (2,2,2,2,2,2,2,2,2) coordinate. *)
Lemma d10_bite_non_value_4 :
  (Dodd 4 + q 4) ^ 9 = 512 * 1644266569498288140909904046135769514841245521
  /\ Z.odd 1644266569498288140909904046135769514841245521 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF eight-fold product pinned at (j1..j8) = (2,3,4,5,6,7,8,9): the
   product reads exactly 2^76 * odd with odd core W =
   4643622632565198732246989533748567001419916651604746096460443631511236875
   (2^76 = 75557863725914323419136 times the core). Qed-sealed. Next
   verifiable action: none - the exact theorem d10_lf_eight_mul_exact8
   already covers the family; the pin fixes the (2,3,4,5,6,7,8,9)
   coordinate. *)
Lemma d10_lf_eight_value_2_to_9 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64 * LF 1 1 128
  * LF 1 1 256 * LF 1 1 512
  = 75557863725914323419136
    * 4643622632565198732246989533748567001419916651604746096460443631511236875
  /\ Z.odd 4643622632565198732246989533748567001419916651604746096460443631511236875 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=7 member pinned at (j,j',j'',jx,jy,jz,jw,jv)
   = (2,3,2,2,2,2,2,2): seven bites at j=2 times one rung at j'=3 reads
   exactly 2^14 * odd with odd core C = 197096768847275688207961810448532611889555
   (2^14 = 16384 times the core). Qed-sealed. Next verifiable action:
   none - the exact theorem d10_bite7_lf_cross_exact already covers the
   family; the pin fixes the (2,3,2,2,2,2,2,2) coordinate. *)
Lemma d10_weave7_value_2_2_2_2_2_2_2_3 :
  (Dodd 4 + q 4) ^ 7 * LF 1 1 8
  = 16384 * 197096768847275688207961810448532611889555
  /\ Z.odd 197096768847275688207961810448532611889555 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the tenth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 7/8 by name. *)
Theorem d10_summary :
  ((forall j1 j2 j3 j4 j5 j6 j7 j8 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
            (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) 32)
          * w /\ Z.odd w = true) /\
   (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      (2 <= j9)%nat ->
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
        = 512 * w /\ Z.odd w = true) /\
   (forall j j' j'' jx jy jz jw jv : nat,
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
      (2 <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
        * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
        * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy))
        * (Dodd (2 ^ Z.of_nat jz) + q (2 ^ Z.of_nat jz))
        * (Dodd (2 ^ Z.of_nat jw) + q (2 ^ Z.of_nat jw))
        * (Dodd (2 ^ Z.of_nat jv) + q (2 ^ Z.of_nat jv))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 11) * w /\ Z.odd w = true) /\
   (forall j : nat, (13 <= j)%nat -> (j <= 44)%nat ->
      v2d 48%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
   (forall (t : nat) (m : Z), (8 <= t)%nat ->
      q (2 ^ Z.of_nat t * m + 15)
      = 128 * (2 * 2 ^ Z.of_nat (t - 8)%nat
                 * (120 * 256 * 2 ^ Z.of_nat (t - 8)%nat * m * m + 3751 * m)
                 + 229)) /\
   (forall (t : nat) (m : Z) (K : nat), (8 <= t)%nat -> (7 <= K)%nat ->
      v2d K (q (2 ^ Z.of_nat t * m + 15)) = 7%nat)).
Proof.
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 H1 H2 H3 H4 H5 H6 H7 H8;
          apply (d10_lf_eight_mul_exact8 j1 j2 j3 j4 j5 j6 j7 j8
                   H1 H2 H3 H4 H5 H6 H7 H8)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 H1 H2 H3 H4 H5 H6 H7 H8 H9;
          apply (d10_bite_non_mul_exact9 j1 j2 j3 j4 j5 j6 j7 j8 j9
                   H1 H2 H3 H4 H5 H6 H7 H8 H9)|].
  split; [intros j j' j'' jx jy jz jw jv H1 H2 H3 H4 H5 H6 H7 H8;
          apply (d10_bite7_lf_cross_exact j j' j'' jx jy jz jw jv
                   H1 H2 H3 H4 H5 H6 H7 H8)|].
  split; [intros j H1 H2; apply (d10_doubling_exact_j13_j44 j H1 H2)|].
  split; [intros t m H1; apply (d8_bare15_2t_witness_cform t m H1)|].
  intros t m K HKt HK. apply (d7_bare15_2t_exact_uniform7 t m HKt K HK).
Defined.

(* ===== *) (* Section 8. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (campaign gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d10_odd_mul_odd9, d10_pow_rung_mul8,
     d10_lf_eight_mul_exact8, d10_bite_non_mul_exact9,
     d10_bite7_lf_cross_exact, d10_doubling_exact_j13_j44, d10_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d10_doubling_profile_cap48_j13_j44,
     d10_bite_non_value_4, d10_lf_eight_value_2_to_9,
     d10_weave7_value_2_2_2_2_2_2_2_3.
   - OPEN-QUESTION level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open
     (layer-7/9 archived probe readings remain the evidence; no uniform
     depth formula is claimed). Next verifiable action: extend the
     g(a) = 30720a^2+34471a+9670 probe window (python -I) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): remaining directions are the
     nine-fold LF face (exponent sum + 36, identical two-witness form),
     the decuple bite link 1024*odd, the general-n bites-times-LF family
     face (recursive statement over a bite list - needs a recipe before
     any gate round per the no-recipe-no-mint rule), and the doubling
     window j = 13..52 at cap 56. Next verifiable action: cast the
     nine-fold LF face by the d10_lf_eight_mul_exact8 form (zero new
     dependencies).
   Zero normality language anywhere; no open question is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
