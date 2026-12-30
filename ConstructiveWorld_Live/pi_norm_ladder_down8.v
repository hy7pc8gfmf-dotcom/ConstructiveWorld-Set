(* Mission. pi_norm_ladder_down8 (pi-normality program, module ln2-down8,
   ref math-ladder-down8-w080): eighth consumption layer over the linform
   ladder; consumes the layer-7 faces by name and discharges the layer-7
   program-level next actions. Six face classes: (1) septuple odd-product
   helper; (2) LF six-fold exactness LF(1,1,2^j1)*..*LF(1,1,2^j6) =
   2^(sum+24)*odd; (3) septuple bite iteration (seven bites read exactly
   128*odd, next link after sextuple 64*odd); (4) weave next member: five
   bites times one LF rung reads 2^(j'+9)*odd; (5) doubling walk j = 13..32
   at cap 36 plus cap-36 battery [17..36]; (6) general-tier witness closed
   form q(2^t*m+15) = 128*(2*2^(t-8)*(120*256*2^(t-8)*m*m+3751*m)+229), odd
   bracket (t >= 8): the layer-7 uniform-7 half-branch gains an exact witness.
   Honest anchor (E-a): NO normality claim in any base; no open question
   beyond the consumed layer-7 ones is discharged, no new unproven face cast.
   Dependencies. Stdlib (ZArith, Lia, List); single-root closure
   pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream +
   pi_norm_ladder_down2..down7, rebuilt topo in this sandbox (nine .v md5s
   byte-verified, out/src-closure-md5.txt; pi_norm_ladder_down7.v reads
   479a8be6a90815ec58427f3f77b18d61, the layer-7 pack src pin).
   References. Upstream ref push-080; shared pi-norm canon v8 (md5 684695d9,
   batch PI-NORM-BREAKTHROUGH); upstream face pi_norm_ladder_down7.v (layer
   7) consumed by name; numeric literals pre-verified (python -I,
   out/preverify_down8.log, 218 checks ALL_OK; NC tamper truths included).
   Constructivity. Scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop statements; statements sit on
   Z/nat/bool Set faces with boolean predicates and existential Z witnesses;
   algebra faces end Defined; vm_compute faces Qed-sealed (canon v8 s14.3);
   no Print/Compute block (assumption audit: probe file, canon v8 s14.3 i2).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over topo order
   pi_norm_v2_pn_ge3, pi_norm_linform_ladder, pi_norm_linform_downstream,
   pi_norm_ladder_down2..down8; rocqchk -o -bytecode-compiler yes. *)
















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

Open Scope Z_scope.

(* ===== *) (* Section 1. The septuple odd-product helper (theorem level). *)

(* Septuple odd-product chain: the seven-witness core of the septuple bite
   product below. Next verifiable action: none - consumed by the septuple
   iteration; an eight-fold chain is castable identically. *)
Lemma d8_odd_mul_odd7 : forall a b c d e f g : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true ->
  Z.odd d = true -> Z.odd e = true -> Z.odd f = true ->
  Z.odd g = true ->
  Z.odd (a * b * c * d * e * f * g) = true.
Proof.
  intros a b c d e f g Ha Hb Hc Hd He Hf Hg.
  assert (H6 : Z.odd (a * b * c * d * e * f) = true)
    by (apply d7_odd_mul_odd6; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* ===== *) (* Section 2. The LF-side six-fold product exactness face (theorem level). *)

(* Rung-power product helper: six rung powers 2^(j+4) collapse into the
   single power of the summed exponent plus 24. Next verifiable action:
   none - consumed by the six-fold face below; a seven-fold form is
   castable identically. *)
Lemma d8_pow_rung_mul6 : forall j1 j2 j3 j4 j5 j6 : nat,
  2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4)
  * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4)
  * 2 ^ Z.of_nat (Nat.add j5 4) * 2 ^ Z.of_nat (Nat.add j6 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) 24).
Proof.
  intros j1 j2 j3 j4 j5 j6.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5), (Hr j6).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) 24))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4
          + Z.of_nat j5 + Z.of_nat j6 + 24) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  replace (2 ^ 24%Z) with 16777216%Z by reflexivity.
  ring.
Defined.

(* LF six-fold product exactness: six LF(1,1,2^j) rungs with j >= 2
   multiply to 2^(j1+j2+j3+j4+j5+j6+24)*odd - exact, zero slack. This
   discharges the layer-7 program item (the LF-side six-fold face), the
   six-witness twin of the layer-7 bite sextuple 64*odd. Next verifiable
   action: a seven-fold LF face is castable identically (exponent sum
   + 28); the septuple bite iteration below is the bite side. *)
Lemma d8_lf_six_mul_exact6 : forall j1 j2 j3 j4 j5 j6 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
    * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
    * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) 24)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 H1 H2 H3 H4 H5 H6.
  destruct (d3_lf_exact_rung_A1B1 j1 H1) as [w1 [E1 O1]].
  destruct (d3_lf_exact_rung_A1B1 j2 H2) as [w2 [E2 O2]].
  destruct (d3_lf_exact_rung_A1B1 j3 H3) as [w3 [E3 O3]].
  destruct (d3_lf_exact_rung_A1B1 j4 H4) as [w4 [E4 O4]].
  destruct (d3_lf_exact_rung_A1B1 j5 H5) as [w5 [E5 O5]].
  destruct (d3_lf_exact_rung_A1B1 j6 H6) as [w6 [E6 O6]].
  exists (w1 * w2 * w3 * w4 * w5 * w6). split.
  - rewrite E1, E2, E3, E4, E5, E6.
    assert (Hgen : forall A B C D E F x1 x2 x3 x4 x5 x6 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4) * (E * x5) * (F * x6)
               = A * B * C * D * E * F * (x1 * x2 * x3 * x4 * x5 * x6))
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4))
                  (2 ^ Z.of_nat (Nat.add j2 4))
                  (2 ^ Z.of_nat (Nat.add j3 4))
                  (2 ^ Z.of_nat (Nat.add j4 4))
                  (2 ^ Z.of_nat (Nat.add j5 4))
                  (2 ^ Z.of_nat (Nat.add j6 4)) w1 w2 w3 w4 w5 w6).
    rewrite d8_pow_rung_mul6. ring.
  - exact (d7_odd_mul_odd6 w1 w2 w3 w4 w5 w6 O1 O2 O3 O4 O5 O6).
Defined.

(* ===== *) (* Section 3. The septuple bite iteration (theorem level). *)

(* Bite septuple product: seven j>=2 bite values multiply to 128*odd -
   the next link of the corollary chain quadruple 16*odd (layer 5),
   quintuple 32*odd (layer 6), sextuple 64*odd (layer 7). This
   discharges the work-order candidate (the septuple bite iteration
   128*odd family link). Next verifiable action: none at this tier; the
   LF-side six-fold face above is the LF-side twin, and an octuple
   256*odd link is castable by the identical form. *)
Lemma d8_bite_sept_mul_exact7 : forall j1 j2 j3 j4 j5 j6 j7 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
    * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
    * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
    * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
    * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
    * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
    * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
    = 128 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 H1 H2 H3 H4 H5 H6 H7.
  destruct (d3_inner_sum_pow2_two_odd j1 H1) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j2 H2) as [h2 [E2 O2]].
  destruct (d3_inner_sum_pow2_two_odd j3 H3) as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd j4 H4) as [h4 [E4 O4]].
  destruct (d3_inner_sum_pow2_two_odd j5 H5) as [h5 [E5 O5]].
  destruct (d3_inner_sum_pow2_two_odd j6 H6) as [h6 [E6 O6]].
  destruct (d3_inner_sum_pow2_two_odd j7 H7) as [h7 [E7 O7]].
  exists (h1 * h2 * h3 * h4 * h5 * h6 * h7). split.
  - rewrite E1, E2, E3, E4, E5, E6, E7. ring.
  - exact (d8_odd_mul_odd7 h1 h2 h3 h4 h5 h6 h7 O1 O2 O3 O4 O5 O6 O7).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family, next member (theorem level). *)

(* Family face, next member: FIVE j>=2 bite values times ONE j'>=2 LF
   rung read exactly 2^(j'+9)*odd - each bite contributes its single 2,
   so the family statement n bites times one rung reads 2^(j'+4+n)*odd
   gains its n = 5 member (n = 1 layer 5, n = 2 and n = 3 layer 6,
   n = 4 layer 7; this face is the next link the upstream ref names). Next
   verifiable action: a general-n form needs a recursive statement over a
   bite list - a layer-9 candidate (program direction, not cast here). *)
Lemma d8_bite5_lf_cross_exact : forall j j' j'' jx jy jz : nat,
  (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
  (2 <= jy)%nat -> (2 <= jz)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
    * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
    * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy))
    * (Dodd (2 ^ Z.of_nat jz) + q (2 ^ Z.of_nat jz))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 9) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' jx jy jz Hj Hj' Hj'' Hjx Hjy Hjz.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j'' Hj'') as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd jx Hjx) as [hx [Ex Ox]].
  destruct (d3_inner_sum_pow2_two_odd jy Hjy) as [hy [Ey Oy]].
  destruct (d3_inner_sum_pow2_two_odd jz Hjz) as [hz [Ez Oz]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * h3 * hx * hy * hz * w2). split.
  - rewrite E1, E3, Ex, Ey, Ez, E2.
    assert (Hp9 : 2 ^ Z.of_nat (Nat.add j' 9)
                 = 32 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 9) with ((Nat.add j' 4) + 5)%nat by lia.
      rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
      replace (2 ^ Z.of_nat 5) with 32%Z by reflexivity. ring. }
    rewrite Hp9. ring.
  - exact (d7_odd_mul_odd6 h1 h3 hx hy hz w2 O1 O3 Ox Oy Oz O2).
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..32 window at
   cap 36 (theorem level, one Qed battery). *)

(* The layer-7 named window extended: j = 13..32 at cap 36. Every rung in
   the window reads exactly j+4 (cap-stability consumption of the layer-5
   uniform-cap theorem, which already covers all j >= 2; the window
   corollary pins the named range the upstream ref names, tail j = 32 now
   sits exactly AT the cap 36). Next verifiable action: the cap-36
   battery below pins the twenty window values. *)
Lemma d8_doubling_exact_j13_j32 : forall j : nat,
  (13 <= j)%nat -> (j <= 32)%nat ->
  v2d 36%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj32.
  apply (d5_doubling_exact_uniform_cap j 36%nat); [lia | lia].
Defined.

(* Cap-36 battery over the j = 13..32 window: the twenty rungs read
   [17,18,...,36] (the head j=13 lands exactly on the window floor 17,
   the tail j=32 sits exactly AT the cap 36). Qed-sealed (pilot reading
   level). Next verifiable action: none - the uniform theorem already
   covers the whole family; the battery pins the window values. *)
Lemma d8_doubling_profile_cap36_j13_j32 :
  map (fun j => v2d 36%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 20)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. The general-tier witness closed form, t >= 8
   (theorem level, one Qed battery). *)

(* Witness closed form at the general tier: for EVERY t >= 8 and EVERY m
   the class member q(2^t*m+15) splits exactly as
   128*(2*2^(t-8)*(120*256*2^(t-8)*m*m+3751*m)+229) - the exact named
   witness behind the layer-7 split face d7_bare15_2t_uniform7 (whose
   proof carried this bracket inline). The bracket is odd for every m
   (2*2^(t-8)*(...) is even, 229 odd), so the layer-7 cap corollary
   uniform-7 reading follows with the witness now named. Next
   verifiable action: the 512-tier battery below pins the t = 9 window. *)
Lemma d8_bare15_2t_witness_cform : forall (t : nat) (m : Z), (8 <= t)%nat ->
  q (2 ^ Z.of_nat t * m + 15)
  = 128 * (2 * 2 ^ Z.of_nat (t - 8)%nat
             * (120 * 256 * 2 ^ Z.of_nat (t - 8)%nat * m * m + 3751 * m)
             + 229).
Proof.
  intros t m Ht.
  assert (He : Z.of_nat t = 8 + Z.of_nat (t - 8)%nat) by lia.
  assert (H1 : 2 ^ Z.of_nat t = 256 * 2 ^ Z.of_nat (t - 8)%nat).
  { rewrite He. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 8) with 256%Z by reflexivity. reflexivity. }
  rewrite H1.
  unfold q. ring.
Defined.

(* Cap-10 window battery over the 512 tier (t = 9): the first six
   members n = 15/527/1039/1551/2063/2575 all read exactly 7 - one tier
   finer than the layer-7 15[256] battery, same uniform-7 profile.
   Qed-sealed (pilot reading level). Next verifiable action: none - the
   consumed layer-7 cap corollary d7_bare15_2t_exact_uniform7 already
   covers every t >= 8 and every cap K >= 7; the battery pins the t = 9
   window values. *)
Lemma d8_bare15_512_deep_battery :
  map (fun n => v2d 10%nat (q (512 * Z.of_nat n + 15))) (seq 0 6)
  = (7::7::7::7::7::7::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The septuple iteration pinned at j = 2 seven times: bite(2^2) = 2*odd
   with odd half 105681, and the seventh power reads exactly 128*odd
   with odd core 105681^7. Qed-sealed. Next verifiable action: none -
   the exact theorem d8_bite_sept_mul_exact7 already covers the family;
   the pin fixes the (2,2,2,2,2,2,2) coordinate. *)
Lemma d8_bite_sept_value_4 :
  (Dodd 4 + q 4) ^ 7 = 128 * 105681 ^ 7 /\ Z.odd (105681 ^ 7) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF six-fold product pinned at (j1..j6) = (2,3,4,5,6,7): the
   product reads exactly 2^51 * odd with odd core W =
   237274462735134616198898961033567171119653708875 (2^51 =
   2251799813685248 times the core). Qed-sealed. Next verifiable action:
   none - the exact theorem d8_lf_six_mul_exact6 already covers the
   family; the pin fixes the (2,3,4,5,6,7) coordinate. *)
Lemma d8_lf_six_value_2_3_4_5_6_7 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64 * LF 1 1 128
  = 2251799813685248 * 237274462735134616198898961033567171119653708875
  /\ Z.odd 237274462735134616198898961033567171119653708875 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=5 member pinned at (j,j',j'',jx,jy,jz) = (2,3,2,2,2,2):
   five bites at j=2 times one rung at j'=3 reads exactly 2^12 * odd
   with odd core C = 17647601012014025378875742200755 (2^12 = 4096 times
   the core). Qed-sealed. Next verifiable action: none - the exact
   theorem d8_bite5_lf_cross_exact already covers the family; the pin
   fixes the (2,3,2,2,2,2) coordinate. *)
Lemma d8_weave5_value_2_2_2_2_2_3 :
  (Dodd 4 + q 4) ^ 5 * LF 1 1 8
  = 4096 * 17647601012014025378875742200755
  /\ Z.odd 17647601012014025378875742200755 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 8. One-face summary of the eighth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layer 7 by name. *)
Theorem d8_summary :
  ((forall j1 j2 j3 j4 j5 j6 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) 24)
          * w /\ Z.odd w = true) /\
   (forall j1 j2 j3 j4 j5 j6 j7 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
        = 128 * w /\ Z.odd w = true) /\
   (forall j j' j'' jx jy jz : nat,
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
      (2 <= jy)%nat -> (2 <= jz)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
        * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
        * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy))
        * (Dodd (2 ^ Z.of_nat jz) + q (2 ^ Z.of_nat jz))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 9) * w /\ Z.odd w = true) /\
   (forall j : nat, (13 <= j)%nat -> (j <= 32)%nat ->
      v2d 36%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
   (forall (t : nat) (m : Z), (8 <= t)%nat ->
      q (2 ^ Z.of_nat t * m + 15)
      = 128 * (2 * 2 ^ Z.of_nat (t - 8)%nat
                 * (120 * 256 * 2 ^ Z.of_nat (t - 8)%nat * m * m + 3751 * m)
                 + 229)) /\
   (forall (t : nat) (m : Z) (K : nat), (8 <= t)%nat -> (7 <= K)%nat ->
      v2d K (q (2 ^ Z.of_nat t * m + 15)) = 7%nat)).
Proof.
  split; [intros j1 j2 j3 j4 j5 j6 H1 H2 H3 H4 H5 H6;
          apply (d8_lf_six_mul_exact6 j1 j2 j3 j4 j5 j6 H1 H2 H3 H4 H5 H6)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 H1 H2 H3 H4 H5 H6 H7;
          apply (d8_bite_sept_mul_exact7 j1 j2 j3 j4 j5 j6 j7
                   H1 H2 H3 H4 H5 H6 H7)|].
  split; [intros j j' j'' jx jy jz H1 H2 H3 H4 H5 H6;
          apply (d8_bite5_lf_cross_exact j j' j'' jx jy jz
                   H1 H2 H3 H4 H5 H6)|].
  split; [intros j H1 H2; apply (d8_doubling_exact_j13_j32 j H1 H2)|].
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
   - THEOREM level (proven faces): d8_odd_mul_odd7, d8_pow_rung_mul6,
     d8_lf_six_mul_exact6, d8_bite_sept_mul_exact7,
     d8_bite5_lf_cross_exact, d8_doubling_exact_j13_j32,
     d8_bare15_2t_witness_cform, d8_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d8_doubling_profile_cap36_j13_j32,
     d8_bare15_512_deep_battery, d8_bite_sept_value_4,
     d8_lf_six_value_2_3_4_5_6_7, d8_weave5_value_2_2_2_2_2_3.
   - OPEN-QUESTION level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open:
     the layer-7 probe window reads 9/8/10/8/9/8/12/8/9/8/10/8/9/8/11 at
     m = 1/3/5/7/9/11/13/15/17/19/21/23/25/27/29 and reaches 16 at
     m = 113, non-uniform, and no uniform depth formula is claimed. Next
     verifiable action: extend the g(a) = 30720a^2+34471a+9670 probe
     window (python -I) and search the a = 0 mod 3 sublattice for a
     closed depth form.
   - PROGRAM level (direction, not a claim): remaining directions are
     the seven-fold LF face (exponent sum + 28, identical two-witness
     form), the octuple bite link 256*odd, the general-n bites-times-LF
     family face (recursive statement over a bite list - needs a recipe
     before any gate round per the worked-recipe-first rule), and the
     doubling window j = 13..40 at cap 44. Next verifiable action: cast
     the seven-fold LF face by the d8_lf_six_mul_exact6 form (zero new
     dependencies).
   Zero normality language anywhere; no open question is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
