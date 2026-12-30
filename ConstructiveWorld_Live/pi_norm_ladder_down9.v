(* Mission. pi_norm_ladder_down9 (pi-normality program, module ln2-down9,
   ref math-ladder-down9-w081): ninth consumption layer over the linform
   ladder; consumes the layer-8 faces by name and discharges the layer-8
   program-level next actions. Six face classes: (1) octuple odd-product
   helper; (2) LF seven-fold exactness LF(1,1,2^j1)*..*LF(1,1,2^j7) =
   2^(sum+28)*odd (zero new dependencies); (3) octuple bite iteration (eight
   bites read exactly 256*odd, next link after septuple 128*odd); (4) weave
   family sixth member: six bites times one LF rung reads 2^(j'+10)*odd; (5)
   doubling walk j = 13..36 at cap 40 plus cap-40 battery [17..40]; (6)
   bare-walk 1024-tier battery, t = 10 (six coordinates all exactly 7 under
   cap 10) on the layer-7 uniform-7 corollary and layer-8 witness form.
   Honest anchor (E-a): NO normality claim in any base; no open question
   beyond the consumed layer-8 ones is discharged, no new unproven face cast.
   Dependencies. Stdlib (ZArith, Lia, List); single-root closure
   pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream +
   pi_norm_ladder_down2..down8, rebuilt topo in this sandbox (ten .v md5s
   byte-verified, out/src-closure-md5.txt; pi_norm_ladder_down8.v reads
   7ea6eb145042d06f690f359a1e82c078, layer-8 pack src pin).
   References. Upstream ref push-081; shared pi-norm canon v8 (md5 684695d9,
   batch PI-NORM-BREAKTHROUGH); upstream face pi_norm_ladder_down8.v (layer
   8) consumed by name; numeric literals pre-verified (python -I,
   out/preverify_down9.log, 77 checks ALL_OK).
   Constructivity. Scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop statements; statements sit on
   Z/nat/bool Set faces with boolean predicates and existential Z witnesses;
   algebra faces end Defined; vm_compute faces Qed-sealed (canon v8 s14.3);
   no Print/Compute block (assumption audit: probe file, canon v8 s14.3 i2).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over topo order
   pi_norm_v2_pn_ge3, pi_norm_linform_ladder, pi_norm_linform_downstream,
   pi_norm_ladder_down2..down9; rocqchk -o -bytecode-compiler yes. *)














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

Open Scope Z_scope.

(* ===== *) (* Section 1. The octuple odd-product helper (theorem level). *)

(* Octuple odd-product chain: the eight-witness core of the octuple bite
   product below. Next verifiable action: none - consumed by the octuple
   iteration; a nine-fold chain is castable identically. *)
Lemma d9_odd_mul_odd8 : forall a b c d e f g h : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true ->
  Z.odd d = true -> Z.odd e = true -> Z.odd f = true ->
  Z.odd g = true -> Z.odd h = true ->
  Z.odd (a * b * c * d * e * f * g * h) = true.
Proof.
  intros a b c d e f g h Ha Hb Hc Hd He Hf Hg Hh.
  assert (H7 : Z.odd (a * b * c * d * e * f * g) = true)
    by (apply d8_odd_mul_odd7; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* ===== *) (* Section 2. The LF-side seven-fold product exactness face (theorem level). *)

(* Rung-power product helper: seven rung powers 2^(j+4) collapse into the
   single power of the summed exponent plus 28. Next verifiable action:
   none - consumed by the seven-fold face below; an eight-fold form is
   castable identically. *)
Lemma d9_pow_rung_mul7 : forall j1 j2 j3 j4 j5 j6 j7 : nat,
  2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4)
  * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4)
  * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4)
  * 2 ^ Z.of_nat (Nat.add j7 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add j1 j2) j3) j4) j5) j6) j7) 28).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5), (Hr j6), (Hr j7).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.add j1 j2) j3) j4) j5) j6) j7) 28))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4
          + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + 28) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  replace (2 ^ 28%Z) with 268435456%Z by reflexivity.
  ring.
Defined.

(* LF seven-fold product exactness: seven LF(1,1,2^j) rungs with j >= 2
   multiply to 2^(j1+j2+j3+j4+j5+j6+j7+28)*odd - exact, zero slack. This
   discharges the layer-8 named first program item (the LF-side seven-fold
   face), the seven-witness twin of the layer-8 bite septuple 128*odd, by
   the identical two-witness form (zero new dependencies). Next
   verifiable action: an eight-fold LF face is castable identically
   (exponent sum + 32); the octuple bite iteration below is the bite side. *)
Lemma d9_lf_seven_mul_exact7 : forall j1 j2 j3 j4 j5 j6 j7 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
    * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
    * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
    * LF 1 1 (2 ^ Z.of_nat j7)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Nat.add j1 j2) j3) j4) j5) j6) j7) 28)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 H1 H2 H3 H4 H5 H6 H7.
  destruct (d3_lf_exact_rung_A1B1 j1 H1) as [w1 [E1 O1]].
  destruct (d3_lf_exact_rung_A1B1 j2 H2) as [w2 [E2 O2]].
  destruct (d3_lf_exact_rung_A1B1 j3 H3) as [w3 [E3 O3]].
  destruct (d3_lf_exact_rung_A1B1 j4 H4) as [w4 [E4 O4]].
  destruct (d3_lf_exact_rung_A1B1 j5 H5) as [w5 [E5 O5]].
  destruct (d3_lf_exact_rung_A1B1 j6 H6) as [w6 [E6 O6]].
  destruct (d3_lf_exact_rung_A1B1 j7 H7) as [w7 [E7 O7]].
  exists (w1 * w2 * w3 * w4 * w5 * w6 * w7). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7.
    assert (Hgen : forall A B C D E F G x1 x2 x3 x4 x5 x6 x7 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5)
               * (F * x6) * (G * x7)
               = A * B * C * D * E * F * G
               * (x1 * x2 * x3 * x4 * x5 * x6 * x7))
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4))
                  (2 ^ Z.of_nat (Nat.add j2 4))
                  (2 ^ Z.of_nat (Nat.add j3 4))
                  (2 ^ Z.of_nat (Nat.add j4 4))
                  (2 ^ Z.of_nat (Nat.add j5 4))
                  (2 ^ Z.of_nat (Nat.add j6 4))
                  (2 ^ Z.of_nat (Nat.add j7 4))
                  w1 w2 w3 w4 w5 w6 w7).
    rewrite d9_pow_rung_mul7. ring.
  - exact (d8_odd_mul_odd7 w1 w2 w3 w4 w5 w6 w7 O1 O2 O3 O4 O5 O6 O7).
Defined.

(* ===== *) (* Section 3. The octuple bite iteration (theorem level). *)

(* Bite octuple product: eight j>=2 bite values multiply to 256*odd -
   the next link of the corollary chain quadruple 16*odd (layer 5),
   quintuple 32*odd (layer 6), sextuple 64*odd (layer 7), septuple
   128*odd (layer 8). This discharges the work-order candidate (the
   octuple bite iteration 256*odd family link). Next verifiable action:
   none at this tier; the LF-side seven-fold face above is the LF-side
   twin, and a nonuple 512*odd link is castable by the identical form. *)
Lemma d9_bite_oct_mul_exact8 : forall j1 j2 j3 j4 j5 j6 j7 j8 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
    * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
    * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
    * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
    * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
    * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
    * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
    * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
    = 256 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 H1 H2 H3 H4 H5 H6 H7 H8.
  destruct (d3_inner_sum_pow2_two_odd j1 H1) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j2 H2) as [h2 [E2 O2]].
  destruct (d3_inner_sum_pow2_two_odd j3 H3) as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd j4 H4) as [h4 [E4 O4]].
  destruct (d3_inner_sum_pow2_two_odd j5 H5) as [h5 [E5 O5]].
  destruct (d3_inner_sum_pow2_two_odd j6 H6) as [h6 [E6 O6]].
  destruct (d3_inner_sum_pow2_two_odd j7 H7) as [h7 [E7 O7]].
  destruct (d3_inner_sum_pow2_two_odd j8 H8) as [h8 [E8 O8]].
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7 * h8). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7, E8. ring.
  - exact (d9_odd_mul_odd8 h1 h2 h3 h4 h5 h6 h7 h8
             O1 O2 O3 O4 O5 O6 O7 O8).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family, sixth member (theorem level). *)

(* Family face, sixth member: SIX j>=2 bite values times ONE j'>=2 LF
   rung read exactly 2^(j'+10)*odd - each bite contributes its single 2,
   so the family statement n bites times one rung reads 2^(j'+4+n)*odd
   gains its n = 6 member (n = 1 layer 5, n = 2 and n = 3 layer 6,
   n = 4 layer 7, n = 5 layer 8; this face is the next link the work
   order names). Next verifiable action: a general-n form needs a
   recursive statement over a bite list - still program direction, not
   cast here (no worked recipe yet). *)
Lemma d9_bite6_lf_cross_exact : forall j j' j'' jx jy jz jw : nat,
  (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
  (2 <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
    * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
    * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy))
    * (Dodd (2 ^ Z.of_nat jz) + q (2 ^ Z.of_nat jz))
    * (Dodd (2 ^ Z.of_nat jw) + q (2 ^ Z.of_nat jw))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 10) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' jx jy jz jw Hj Hj' Hj'' Hjx Hjy Hjz Hjw.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j'' Hj'') as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd jx Hjx) as [hx [Ex Ox]].
  destruct (d3_inner_sum_pow2_two_odd jy Hjy) as [hy [Ey Oy]].
  destruct (d3_inner_sum_pow2_two_odd jz Hjz) as [hz [Ez Oz]].
  destruct (d3_inner_sum_pow2_two_odd jw Hjw) as [hw [Ew Ow]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * h3 * hx * hy * hz * hw * w2). split.
  - rewrite E1, E3, Ex, Ey, Ez, Ew, E2.
    assert (Hp10 : 2 ^ Z.of_nat (Nat.add j' 10)
                 = 64 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 10) with ((Nat.add j' 4) + 6)%nat by lia.
      rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
      replace (2 ^ Z.of_nat 6) with 64%Z by reflexivity. ring. }
    rewrite Hp10. ring.
  - exact (d8_odd_mul_odd7 h1 h3 hx hy hz hw w2
             O1 O3 Ox Oy Oz Ow O2).
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..36 window at
   cap 40 (theorem level, one Qed battery). *)

(* The layer-8 named window extended: j = 13..36 at cap 40. Every rung in
   the window reads exactly j+4 (cap-stability consumption of the layer-5
   uniform-cap theorem, which already covers all j >= 2; the window
   corollary pins the named range the upstream ref names, tail j = 36 sits
   exactly AT the cap 40). Next verifiable action: the cap-40 battery
   below pins the twenty-four window values. *)
Lemma d9_doubling_exact_j13_j36 : forall j : nat,
  (13 <= j)%nat -> (j <= 36)%nat ->
  v2d 40%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj36.
  apply (d5_doubling_exact_uniform_cap j 40%nat); [lia | lia].
Defined.

(* Cap-40 battery over the j = 13..36 window: the twenty-four rungs read
   [17,18,...,40] (the head j=13 lands exactly on the window floor 17,
   the tail j=36 sits exactly AT the cap 40). Qed-sealed (pilot reading
   level). Next verifiable action: none - the uniform theorem already
   covers the whole family; the battery pins the window values. *)
Lemma d9_doubling_profile_cap40_j13_j36 :
  map (fun j => v2d 40%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 24)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::38::39::40::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. The bare-walk 1024-tier battery, t = 10
   (pilot reading level, Qed-sealed). *)

(* One tier finer than the layer-8 512 battery: the first six members of
   the t = 10 tier n = 15/1039/2063/3087/4111/5135 all read exactly 7
   under cap 10 - new coordinates behind the consumed layer-7 uniform-7
   corollary (which already covers every t >= 8 at theorem level) and
   the consumed layer-8 witness closed form. Qed-sealed (pilot reading
   level). Next verifiable action: none - the uniform corollary covers
   the family; the battery pins the t = 10 window values. *)
Lemma d9_bare15_1024_deep_battery :
  map (fun n => v2d 10%nat (q (1024 * Z.of_nat n + 15))) (seq 0 6)
  = (7::7::7::7::7::7::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The octuple iteration pinned at j = 2 eight times: bite(2^2) = 2*odd
   with odd half 105681, and the eighth power reads exactly 256*odd
   with odd core 105681^8. Qed-sealed. Next verifiable action: none -
   the exact theorem d9_bite_oct_mul_exact8 already covers the family;
   the pin fixes the (2,2,2,2,2,2,2,2) coordinate. *)
Lemma d9_bite_oct_value_4 :
  (Dodd 4 + q 4) ^ 8 = 256 * 105681 ^ 8 /\ Z.odd (105681 ^ 8) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF seven-fold product pinned at (j1..j7) = (2,3,4,5,6,7,8): the
   product reads exactly 2^63 * odd with odd core W =
   262930682160209206374532004401812804521309764636323746623125
   (2^63 = 9223372036854775808 times the core). Qed-sealed. Next
   verifiable action: none - the exact theorem d9_lf_seven_mul_exact7
   already covers the family; the pin fixes the (2,3,4,5,6,7,8)
   coordinate. *)
Lemma d9_lf_seven_value_2_3_4_5_6_7_8 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64 * LF 1 1 128
  * LF 1 1 256
  = 9223372036854775808
    * 262930682160209206374532004401812804521309764636323746623125
  /\ Z.odd 262930682160209206374532004401812804521309764636323746623125 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=6 member pinned at (j,j',j'',jx,jy,jz,jw) = (2,3,2,2,2,2,2):
   six bites at j=2 times one rung at j'=3 reads exactly 2^13 * odd with
   odd core C = 1865016122550654216064967311517989155 (2^13 = 8192 times
   the core). Qed-sealed. Next verifiable action: none - the exact
   theorem d9_bite6_lf_cross_exact already covers the family; the pin
   fixes the (2,3,2,2,2,2,2) coordinate. *)
Lemma d9_weave6_value_2_2_2_2_2_2_3 :
  (Dodd 4 + q 4) ^ 6 * LF 1 1 8
  = 8192 * 1865016122550654216064967311517989155
  /\ Z.odd 1865016122550654216064967311517989155 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 8. One-face summary of the ninth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 7/8 by name. *)
Theorem d9_summary :
  ((forall j1 j2 j3 j4 j5 j6 j7 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
            (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) 28)
          * w /\ Z.odd w = true) /\
   (forall j1 j2 j3 j4 j5 j6 j7 j8 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8))
        = 256 * w /\ Z.odd w = true) /\
   (forall j j' j'' jx jy jz jw : nat,
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
      (2 <= jy)%nat -> (2 <= jz)%nat -> (2 <= jw)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
        * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
        * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy))
        * (Dodd (2 ^ Z.of_nat jz) + q (2 ^ Z.of_nat jz))
        * (Dodd (2 ^ Z.of_nat jw) + q (2 ^ Z.of_nat jw))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 10) * w /\ Z.odd w = true) /\
   (forall j : nat, (13 <= j)%nat -> (j <= 36)%nat ->
      v2d 40%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
   (forall (t : nat) (m : Z), (8 <= t)%nat ->
      q (2 ^ Z.of_nat t * m + 15)
      = 128 * (2 * 2 ^ Z.of_nat (t - 8)%nat
                 * (120 * 256 * 2 ^ Z.of_nat (t - 8)%nat * m * m + 3751 * m)
                 + 229)) /\
   (forall (t : nat) (m : Z) (K : nat), (8 <= t)%nat -> (7 <= K)%nat ->
      v2d K (q (2 ^ Z.of_nat t * m + 15)) = 7%nat)).
Proof.
  split; [intros j1 j2 j3 j4 j5 j6 j7 H1 H2 H3 H4 H5 H6 H7;
          apply (d9_lf_seven_mul_exact7 j1 j2 j3 j4 j5 j6 j7
                   H1 H2 H3 H4 H5 H6 H7)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 H1 H2 H3 H4 H5 H6 H7 H8;
          apply (d9_bite_oct_mul_exact8 j1 j2 j3 j4 j5 j6 j7 j8
                   H1 H2 H3 H4 H5 H6 H7 H8)|].
  split; [intros j j' j'' jx jy jz jw H1 H2 H3 H4 H5 H6 H7;
          apply (d9_bite6_lf_cross_exact j j' j'' jx jy jz jw
                   H1 H2 H3 H4 H5 H6 H7)|].
  split; [intros j H1 H2; apply (d9_doubling_exact_j13_j36 j H1 H2)|].
  split; [intros t m H1; apply (d8_bare15_2t_witness_cform t m H1)|].
  intros t m K HKt HK. apply (d7_bare15_2t_exact_uniform7 t m HKt K HK).
Defined.

(* ===== *) (* Section 9. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (program gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d9_odd_mul_odd8, d9_pow_rung_mul7,
     d9_lf_seven_mul_exact7, d9_bite_oct_mul_exact8,
     d9_bite6_lf_cross_exact, d9_doubling_exact_j13_j36, d9_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d9_doubling_profile_cap40_j13_j36,
     d9_bare15_1024_deep_battery, d9_bite_oct_value_4,
     d9_lf_seven_value_2_3_4_5_6_7_8, d9_weave6_value_2_2_2_2_2_2_3.
   - OPEN-QUESTION level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open:
     no uniform depth formula is claimed (the layer-7 probe readings stay
     the archived evidence). Next verifiable action: extend the
     g(a) = 30720a^2+34471a+9670 probe window (python -I) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): remaining directions are the
     eight-fold LF face (exponent sum + 32, identical two-witness form),
     the nonuple bite link 512*odd, the general-n bites-times-LF family
     face (recursive statement over a bite list - needs a worked recipe before
     any gate round per the worked-recipe-first rule), and the doubling
     window j = 13..44 at cap 48. Next verifiable action: cast the
     eight-fold LF face by the d9_lf_seven_mul_exact7 form (zero new
     dependencies).
   Zero normality language anywhere; no open question is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
