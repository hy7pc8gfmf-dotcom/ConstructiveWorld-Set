(* Mission. pi_norm_ladder_down7 (pi-normality program, module ln2-down7,
   ref math-ladder-down7-w077): seventh consumption layer over the linform
   ladder; consumes the layer-6 faces by name and discharges the layer-6
   program-level next actions. Six face classes: (1) sextuple odd-product
   helper; (2) LF five-fold exactness LF(1,1,2^j1)*..*LF(1,1,2^j5) =
   2^(sum+20)*odd; (3) sextuple bite iteration (six bites read exactly
   64*odd, next link after quintuple 32*odd); (4) weave next member: four
   bites times one LF rung reads 2^(j'+8)*odd; (5) doubling walk j = 13..28
   at cap 32 plus cap-32 battery [17..32]; (6) bare 15[256] contact
   q(256m+15) = 128*(61440m^2+7502m+229), odd core for EVERY m (exact 7 at
   every cap K >= 7), and the general tier q(2^t*m+15) = 128*odd, t >= 8.
   Honest anchor (E-a): NO normality claim in any base; no open question
   beyond the consumed layer-6 ones is discharged, no new unproven face cast.
   Dependencies. Stdlib (ZArith, Lia, List); single-root closure
   pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream +
   pi_norm_ladder_down2..down6, rebuilt topo in this sandbox (eight .v md5s
   byte-verified, out/src-closure-md5.txt).
   References. Upstream ref push-077; shared pi-norm canon v8 (md5 684695d9,
   batch PI-NORM-BREAKTHROUGH); upstream face pi_norm_ladder_down6.v (layer
   6) consumed by name; numeric literals pre-verified (python -I,
   out/preverify_down7.log, 322 checks ALL_OK); odd-m half readings
   archived (out/probe-odd-half-g.log, m = 1..119).
   Constructivity. Scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop statements; statements sit on
   Z/nat/bool Set faces with boolean predicates and existential Z witnesses;
   algebra faces end Defined; vm_compute faces Qed-sealed (canon v8 s14.3);
   no Print/Compute block (assumption audit: probe file, canon v8 s14.3 i2).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over topo order
   pi_norm_v2_pn_ge3, pi_norm_linform_ladder, pi_norm_linform_downstream,
   pi_norm_ladder_down2..down7; rocqchk -o -bytecode-compiler yes. *)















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

Open Scope Z_scope.

(* ===== *) (* Section 1. The sextuple odd-product helper (theorem level). *)

(* Sextuple odd-product chain: the six-witness core of the sextuple bite
   product below. Next verifiable action: none - consumed by the sextuple
   iteration; a seven-fold chain is castable identically. *)
Lemma d7_odd_mul_odd6 : forall a b c d e f : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true ->
  Z.odd d = true -> Z.odd e = true -> Z.odd f = true ->
  Z.odd (a * b * c * d * e * f) = true.
Proof.
  intros a b c d e f Ha Hb Hc Hd He Hf.
  assert (H5 : Z.odd (a * b * c * d * e) = true)
    by (apply d6_odd_mul_odd5; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* ===== *) (* Section 2. The LF-side five-fold product exactness face (theorem level). *)

(* Rung-power product helper: five rung powers 2^(j+4) collapse into the
   single power of the summed exponent plus 20. Next verifiable action:
   none - consumed by the five-fold face below; a six-fold form is
   castable identically. *)
Lemma d7_pow_rung_mul5 : forall j1 j2 j3 j4 j5 : nat,
  2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4)
  * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4)
  * 2 ^ Z.of_nat (Nat.add j5 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) 20).
Proof.
  intros j1 j2 j3 j4 j5.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) 20))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4 + Z.of_nat j5 + 20) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  replace (2 ^ 20%Z) with 1048576%Z by reflexivity.
  ring.
Defined.

(* LF five-fold product exactness: five LF(1,1,2^j) rungs with j >= 2
   multiply to 2^(j1+j2+j3+j4+j5+20)*odd - exact, zero slack. This
   discharges the layer-6 program item (the LF-side five-fold face), the
   five-witness twin of the layer-6 bite quintuple 32*odd. Next
   verifiable action: a six-fold LF face is castable identically
   (exponent sum + 24); the sextuple bite iteration below is the bite
   side. *)
Lemma d7_lf_quint_mul_exact5 : forall j1 j2 j3 j4 j5 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
    * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
    * LF 1 1 (2 ^ Z.of_nat j5)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) 20)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 H1 H2 H3 H4 H5.
  destruct (d3_lf_exact_rung_A1B1 j1 H1) as [w1 [E1 O1]].
  destruct (d3_lf_exact_rung_A1B1 j2 H2) as [w2 [E2 O2]].
  destruct (d3_lf_exact_rung_A1B1 j3 H3) as [w3 [E3 O3]].
  destruct (d3_lf_exact_rung_A1B1 j4 H4) as [w4 [E4 O4]].
  destruct (d3_lf_exact_rung_A1B1 j5 H5) as [w5 [E5 O5]].
  exists (w1 * w2 * w3 * w4 * w5). split.
  - rewrite E1, E2, E3, E4, E5.
    assert (Hgen : forall A B C D E x1 x2 x3 x4 x5 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5)
               = A * B * C * D * E * (x1 * x2 * x3 * x4 * x5))
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4))
                  (2 ^ Z.of_nat (Nat.add j2 4))
                  (2 ^ Z.of_nat (Nat.add j3 4))
                  (2 ^ Z.of_nat (Nat.add j4 4))
                  (2 ^ Z.of_nat (Nat.add j5 4)) w1 w2 w3 w4 w5).
    rewrite d7_pow_rung_mul5. ring.
  - exact (d6_odd_mul_odd5 w1 w2 w3 w4 w5 O1 O2 O3 O4 O5).
Defined.

(* ===== *) (* Section 3. The sextuple bite iteration (theorem level). *)

(* Bite sextuple product: six j>=2 bite values multiply to 64*odd -
   the next link of the corollary chain quadruple 16*odd (layer 5),
   quintuple 32*odd (layer 6). This discharges the work-order candidate
   (the sextuple bite iteration 64*odd family link). Next verifiable
   action: none at this tier; the LF-side six-fold face is castable by
   the identical form using d3_lf_exact_rung_A1B1 six times. *)
Lemma d7_bite_sext_mul_exact6 : forall j1 j2 j3 j4 j5 j6 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
    * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
    * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
    * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
    * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
    * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
    = 64 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 H1 H2 H3 H4 H5 H6.
  destruct (d3_inner_sum_pow2_two_odd j1 H1) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j2 H2) as [h2 [E2 O2]].
  destruct (d3_inner_sum_pow2_two_odd j3 H3) as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd j4 H4) as [h4 [E4 O4]].
  destruct (d3_inner_sum_pow2_two_odd j5 H5) as [h5 [E5 O5]].
  destruct (d3_inner_sum_pow2_two_odd j6 H6) as [h6 [E6 O6]].
  exists (h1 * h2 * h3 * h4 * h5 * h6). split.
  - rewrite E1, E2, E3, E4, E5, E6. ring.
  - exact (d7_odd_mul_odd6 h1 h2 h3 h4 h5 h6 O1 O2 O3 O4 O5 O6).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family, next member (theorem level). *)

(* Family face, next member: FOUR j>=2 bite values times ONE j'>=2 LF
   rung read exactly 2^(j'+8)*odd - each bite contributes its single 2,
   so the family statement n bites times one rung reads 2^(j'+4+n)*odd
   gains its n = 4 member (n = 1 layer 5, n = 2 and n = 3 layer 6; this
   face is the next link the upstream ref names). Next verifiable action:
   a general-n form needs a recursive statement over a bite list - a
   layer-8 candidate (program direction, not cast here). *)
Lemma d7_bite4_lf_cross_exact : forall j j' j'' jx jy : nat,
  (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
  (2 <= jy)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
    * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
    * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 8) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' jx jy Hj Hj' Hj'' Hjx Hjy.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j'' Hj'') as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd jx Hjx) as [hx [Ex Ox]].
  destruct (d3_inner_sum_pow2_two_odd jy Hjy) as [hy [Ey Oy]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * h3 * hx * hy * w2). split.
  - rewrite E1, E3, Ex, Ey, E2.
    assert (Hp8 : 2 ^ Z.of_nat (Nat.add j' 8)
                 = 16 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 8) with ((Nat.add j' 4) + 4)%nat by lia.
      rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
      replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. ring. }
    rewrite Hp8. ring.
  - exact (d6_odd_mul_odd5 h1 h3 hx hy w2 O1 O3 Ox Oy O2).
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..28 window
   (theorem level, one Qed battery). *)

(* The layer-6 named window extended: j = 13..28 at cap 32. Every rung in
   the window reads exactly j+4 (cap-stability consumption of the
   layer-5 uniform-cap theorem, which already covers all j >= 2; the
   window corollary pins the named range the upstream ref names). Next
   verifiable action: the cap-32 battery below pins the sixteen window
   values. *)
Lemma d7_doubling_exact_j13_j28 : forall j : nat,
  (13 <= j)%nat -> (j <= 28)%nat ->
  v2d 32%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj28.
  apply (d5_doubling_exact_uniform_cap j 32%nat); [lia | lia].
Defined.

(* Cap-32 battery over the j = 13..28 window: the sixteen rungs read
   [17,18,...,32] (the head j=13 lands exactly on the window floor 17,
   the tail j=28 sits exactly AT the cap 32). Qed-sealed (pilot reading
   level). Next verifiable action: none - the uniform theorem already
   covers the whole family; the battery pins the window values. *)
Lemma d7_doubling_profile_cap32_j13_j28 :
  map (fun j => v2d 32%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 16)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. The bare 15[256] contact face (theorem level, one Qed battery). *)

(* The open bare walk made its next-layer contact: the bare 15[256] class
   (members n = 256*m + 15) carries the exact closed form
   q(256m+15) = 128*(61440m^2+7502m+229), machine-checked as a ring
   identity. Next verifiable action: the all-m core-odd face below
   (cast). *)
Lemma d7_bare15_256_split : forall m : Z,
  q (256 * m + 15) = 128 * (61440 * m * m + 7502 * m + 229).
Proof.
  intro m. unfold q. ring.
Defined.

(* The core is odd for EVERY m (no parity split at this tier, unlike the
   layer-6 15[128] dichotomy: the even-m and odd-m branches reunite one
   tier up). Next verifiable action: the uniform exact-7 face below
   consumes this (cast). *)
Lemma d7_bare15_256_core_odd : forall m : Z,
  Z.odd (61440 * m * m + 7502 * m + 229) = true.
Proof.
  intro m.
  assert (Hc : 61440 * m * m + 7502 * m + 229
             = 2 * (30720 * m * m + 3751 * m + 114) + 1) by ring.
  rewrite Hc. apply Z.odd_odd.
Defined.

(* Uniform exact-7: at the 15[256] tier the class reads EXACTLY 7 at
   every cap K >= 7, for every m - the machine face behind the layer-6
   probe reading of a uniform 7 on the t=8 window. This is a uniform theorem, not
   a dichotomy: the 15[128] non-uniformity (7 on even m, 8 and deeper on
   odd m) collapses at the finer congruence class. Next verifiable
   action: the general-tier face below lifts 256 to every 2^t, t >= 8
   (cast). *)
Lemma d7_bare15_256_exact_uniform7 : forall (m : Z) (K : nat),
  (7 <= K)%nat -> v2d K (q (256 * m + 15)) = 7%nat.
Proof.
  intros m K HK. rewrite d7_bare15_256_split.
  apply (d4_v2d_exact_stable K 7%nat 128%Z (61440 * m * m + 7502 * m + 229));
    [lia | reflexivity | apply d7_bare15_256_core_odd].
Defined.

(* Cap-10 window battery over the bare 15[256] class: the first six
   members n = 15/271/527/783/1039/1295 all read exactly 7. Qed-sealed
   (pilot reading level). Next verifiable action: none - the uniform
   theorem above covers the whole class; the battery pins the window
   values. *)
Lemma d7_bare15_256_deep_battery :
  map (fun n => v2d 10%nat (q (256 * Z.of_nat n + 15))) (seq 0 6)
  = (7::7::7::7::7::7::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. The general-tier uniform face t >= 8 (theorem level). *)

(* General-tier contact: for EVERY t >= 8 and EVERY m the class member
   q(2^t*m+15) splits as 128*odd - the uniform-7 phenomenon is a tier
   statement, not a 256-only accident. The witness uses the exact
   expansion q(2^t*m+15) = 2^t*(120*2^t*m^2+3751*m) + 128*229 with
   2^t = 256*2^(t-8), so the whole reads 128*(2*2^(t-8)*(...)+229) and
   the bracket is odd for every m. Next verifiable action: the cap
   corollary below (cast). *)
Lemma d7_bare15_2t_uniform7 : forall (t : nat) (m : Z), (8 <= t)%nat ->
  exists u : Z, q (2 ^ Z.of_nat t * m + 15) = 128 * u /\ Z.odd u = true.
Proof.
  intros t m Ht.
  assert (He : Z.of_nat t = 8 + Z.of_nat (t - 8)%nat) by lia.
  assert (H1 : 2 ^ Z.of_nat t = 256 * 2 ^ Z.of_nat (t - 8)%nat).
  { rewrite He. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 8) with 256%Z by reflexivity. reflexivity. }
  rewrite H1.
  exists (2 * 2 ^ Z.of_nat (t - 8)%nat
            * (120 * 256 * 2 ^ Z.of_nat (t - 8)%nat * m * m + 3751 * m)
            + 229). split.
  - unfold q. ring.
  - assert (Hw : 2 * 2 ^ Z.of_nat (t - 8)%nat
                   * (120 * 256 * 2 ^ Z.of_nat (t - 8)%nat * m * m + 3751 * m)
                   + 229
               = 2 * (2 ^ Z.of_nat (t - 8)%nat
                        * (120 * 256 * 2 ^ Z.of_nat (t - 8)%nat * m * m
                           + 3751 * m) + 114) + 1) by ring.
    rewrite Hw. apply Z.odd_odd.
Defined.

(* Cap corollary of the general-tier face: for every t >= 8, every m and
   every cap K >= 7 the member reads exactly 7. Next verifiable action:
   none - this closes the t >= 8 half of the bare walk at theorem level;
   the odd-m depth walk BELOW t = 8 (the 15[128] dichotomy tier) stays
   open at comment level. *)
Lemma d7_bare15_2t_exact_uniform7 : forall (t : nat) (m : Z), (8 <= t)%nat ->
  forall K : nat, (7 <= K)%nat ->
  v2d K (q (2 ^ Z.of_nat t * m + 15)) = 7%nat.
Proof.
  intros t m Ht K HK.
  destruct (d7_bare15_2t_uniform7 t m Ht) as [u [Hu Ou]].
  rewrite Hu.
  apply (d4_v2d_exact_stable K 7%nat 128%Z u); [lia | reflexivity | exact Ou].
Defined.

(* ===== *) (* Section 8. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The sextuple iteration pinned at j = 2 six times: bite(2^2) = 2*odd
   with odd half 105681, and the sixth power reads exactly 64*odd with
   odd core 105681^6. Qed-sealed. Next verifiable action: none - the
   exact theorem d7_bite_sext_mul_exact6 already covers the family; the
   pin fixes the (2,2,2,2,2,2) coordinate. *)
Lemma d7_bite_sext_value_4 :
  (Dodd 4 + q 4) ^ 6 = 64 * 105681 ^ 6 /\ Z.odd (105681 ^ 6) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF five-fold product pinned at (j1..j5) = (2,3,4,5,6): the product
   reads exactly 2^40 * odd with odd core W =
   3399344856176139756761813514553835925 (2^40 = 1099511627776 times the
   core). Qed-sealed. Next verifiable action: none - the exact theorem
   d7_lf_quint_mul_exact5 already covers the family; the pin fixes the
   (2,3,4,5,6) coordinate. *)
Lemma d7_lf_quint_value_2_3_4_5_6 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64
  = 1099511627776 * 3399344856176139756761813514553835925
  /\ Z.odd 3399344856176139756761813514553835925 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=4 member pinned at (j,j',j'',jx,jy) = (2,3,2,2,2): four
   bites at j=2 times one rung at j'=3 reads exactly 2^11 * odd with odd
   core 166989345407538018933164355 (2^11 = 2048 times the core).
   Qed-sealed. Next verifiable action: none - the exact theorem
   d7_bite4_lf_cross_exact already covers the family; the pin fixes the
   (2,3,2,2,2) coordinate. *)
Lemma d7_weave4_value_2_2_2_2_3 :
  (Dodd 4 + q 4) ^ 4 * LF 1 1 8
  = 2048 * 166989345407538018933164355
  /\ Z.odd 166989345407538018933164355 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 9. One-face summary of the seventh consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layer 6 by name. *)
Theorem d7_summary :
  ((forall j1 j2 j3 j4 j5 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) 20)
          * w /\ Z.odd w = true) /\
   (forall j1 j2 j3 j4 j5 j6 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        = 64 * w /\ Z.odd w = true) /\
   (forall j j' j'' jx jy : nat,
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
      (2 <= jy)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
        * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
        * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 8) * w /\ Z.odd w = true) /\
   (forall j : nat, (13 <= j)%nat -> (j <= 28)%nat ->
      v2d 32%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
   (forall (m : Z) (K : nat), (7 <= K)%nat ->
      v2d K (q (256 * m + 15)) = 7%nat) /\
   (forall (t : nat) (m : Z), (8 <= t)%nat ->
      exists u : Z, q (2 ^ Z.of_nat t * m + 15) = 128 * u /\ Z.odd u = true)).
Proof.
  split; [intros j1 j2 j3 j4 j5 H1 H2 H3 H4 H5;
          apply (d7_lf_quint_mul_exact5 j1 j2 j3 j4 j5 H1 H2 H3 H4 H5)|].
  split; [intros j1 j2 j3 j4 j5 j6 H1 H2 H3 H4 H5 H6;
          apply (d7_bite_sext_mul_exact6 j1 j2 j3 j4 j5 j6 H1 H2 H3 H4 H5 H6)|].
  split; [intros j j' j'' jx jy H1 H2 H3 H4 H5;
          apply (d7_bite4_lf_cross_exact j j' j'' jx jy H1 H2 H3 H4 H5)|].
  split; [intros j H1 H2; apply (d7_doubling_exact_j13_j28 j H1 H2)|].
  split; [intros m K HK; apply (d7_bare15_256_exact_uniform7 m K HK)|].
  intros t m H1. apply (d7_bare15_2t_uniform7 t m H1).
Defined.

(* ===== *) (* Section 10. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (program gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d7_odd_mul_odd6, d7_pow_rung_mul5,
     d7_lf_quint_mul_exact5, d7_bite_sext_mul_exact6,
     d7_bite4_lf_cross_exact, d7_doubling_exact_j13_j28,
     d7_bare15_256_split, d7_bare15_256_core_odd,
     d7_bare15_256_exact_uniform7, d7_bare15_2t_uniform7,
     d7_bare15_2t_exact_uniform7, d7_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d7_doubling_profile_cap32_j13_j28,
     d7_bare15_256_deep_battery, d7_bite_sext_value_4,
     d7_lf_quint_value_2_3_4_5_6, d7_weave4_value_2_2_2_2_3.
   - OPEN-QUESTION level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open:
     the probe window reads 9/8/10/8/9/8/12/8/9/8/10/8/9/8/11 at
     m = 1/3/5/7/9/11/13/15/17/19/21/23/25/27/29 and reaches 16 at
     m = 113, non-uniform, and no uniform depth formula is claimed. Next
     verifiable action: extend the g(a) = 30720a^2+34471a+9670 probe
     window (python -I) and search the a = 0 mod 3 sublattice for a
     closed depth form.
   - PROGRAM level (direction, not a claim): remaining directions are
     the six-fold LF face (exponent sum + 24, identical two-witness
     form), the general-n bites-times-LF family face (recursive
     statement over a bite list), and the same form at the LF-side
     sextuple (sum + 24). Next verifiable action: cast the six-fold LF
     face by the d7_lf_quint_mul_exact5 form.
   Zero normality language anywhere; no open question is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
