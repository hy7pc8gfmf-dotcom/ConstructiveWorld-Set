(* Mission. pi_norm_ladder_down3 module (pi-normality breakthrough campaign,
   seat ln2-down3, ticket math-ladder-down3-w068): the third consumption
   layer over the linform ladder. Five face classes: (1) the exact stop-face
   conversion bridge (x = 2^(S k)*h + 2^k decomposition plus the signed-rem
   corollary on the positive class); (2) the j >= 2 inner-sum exact bite:
   the mod-4 ring bite proves the inner sum carries v2 exactly 1 for every
   j >= 2, upgrading the consumed layer-2 OPEN form [d2-inner-walk] first
   form to theorem level, with the exact rung LF(1,1,2^j) = 2^(j+4)*odd and
   its stop instance; (3) multiplicative closure of the 2^(j+4)-divisibility
   faces with explicit witnesses; (4) the mod-16 five-band partition (new
   15[16] band) plus mod-8/mod-16 coverage completeness; (5) fresh witness
   batteries and the extended doubling profile through j = 8, Qed-sealed.
   Honest anchor (E-a): NO normality claim in any base; the layer-2 OPEN
   form consumed here is discharged in its first form only.
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
   pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2, byte-identical tree copies (md5
   a832edaf / c0eb4daa / 9c3044de / 5eeebe1e).
   References. Work order push-068, seat ln2-down3 (ticket
   math-ladder-down3-w068); shared canon SHARED-PI-NORM-v8.md (md5 684695d9,
   batch PI-NORM-BREAKTHROUGH); upstream pi_norm_ladder_down2.v consumed
   on-tree; literals pre-verified (python -I, out/preverify_down3.log, 71 PASS).
   Constructivity. scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop data statements; statements
   ride Z/nat/bool Set faces with boolean decision predicates and
   existential Z witnesses; algebra faces end in Defined; vm_compute
   reading faces Qed-sealed (canon v8 s14.3); no Print or Compute block.
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over the topo
   order pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2..3 ; then rocqchk -o -bytecode-compiler yes. *)














Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.
Require Import pi_norm_linform_ladder.
Require Import pi_norm_linform_downstream.
Require Import pi_norm_ladder_down2.

Open Scope Z_scope.

(* ===== *) (* Section 1. The exact stop-face conversion bridge (tier combination corollary
   class). *)

(* The stop face: a bounded tower that stops one level early (v2d (S k) x = k:
   k successful halvings, then an odd core) hands over the explicit
   non-divisibility decomposition x = 2^(S k)*h + 2^k. This is the
   conversion-face complement of layer-2 d2_v2d_reach_pow2div: there the
   cap-level reach handed divisibility, here the one-level-past stop hands
   the exact residue witness. Sign-safe by construction (works for negative
   x too). Next verifiable action: extend to the two-sided exactness band
   v2d (S k) x = k /\ 0 <= x < 2^(S (S k)) pinning h in [0,1]. *)
Lemma d3_stop_decompose : forall (k : nat) (x : Z),
  v2d (S k) x = k -> exists h : Z, x = 2 ^ Z.of_nat (S k) * h + 2 ^ Z.of_nat k.
Proof.
  induction k as [|k IH]; intros x H.
  - (* k = 0: v2d 1 x = 0 means x is odd, x = 2*h + 1. *)
    destruct (Z.Even_or_Odd x) as [[a Ha] | [h Hh]].
    + assert (Ho : Z.odd x = false) by (rewrite Ha; apply Z.odd_even).
      cbn [v2d] in H. rewrite Ho in H. cbn in H. discriminate H.
    + exists h. rewrite Hh.
      replace (2 ^ Z.of_nat 1) with 2 by reflexivity.
      rewrite Z.pow_0_r. ring.
  - (* k = S k': x even, v2d (S k') (div2 x) = k', IH on div2 x. *)
    cbn [v2d] in H.
    destruct (Z.odd x) eqn:E.
    + discriminate H.
    + injection H as Hd.
      destruct (IH (Z.div2 x) Hd) as [h Hh].
      destruct (even_exists_2a x E) as [a Ha].
      assert (Hx : x = 2 * Z.div2 x).
      { rewrite Ha. rewrite div2_double_gen. reflexivity. }
      exists h. rewrite Hx, Hh.
      repeat rewrite Nat2Z.inj_succ.
      rewrite !Z.pow_succ_r by lia.
      ring.
Defined.

(* Signed-rem corollary on the positive class: for x >= 0 the decomposition
   is unique enough to pin the truncated remainder Z.rem x (2^(S k)) = 2^k
   (stdlib Z.rem_unique, requires 0 <= a). Next verifiable action: the
   negative-x companion (Z.rem reads -2^k on the negative class). *)
Lemma d3_stop_rem_pos : forall (k : nat) (x : Z),
  0 <= x -> v2d (S k) x = k -> Z.rem x (2 ^ Z.of_nat (S k)) = 2 ^ Z.of_nat k.
Proof.
  intros k x Hpos H.
  destruct (d3_stop_decompose k x H) as [h Hh].
  symmetry. apply (Z.rem_unique x (2 ^ Z.of_nat (S k)) h (2 ^ Z.of_nat k)).
  - assert (Hc : 0 < 2 ^ Z.of_nat (S k))
      by (apply Z.pow_pos_nonneg; lia).
    lia.
  - assert (Hr : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
    rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. lia.
  - exact Hh.
Defined.

(* ===== *) (* Section 2. The j >= 2 inner-sum exact bite: the layer-2 open form first form
   discharged (tier combination corollary class, theorem level). *)

(* Ring bites on the 0 mod 4 class (every coefficient pre-verified python -I,
   out/preverify_down3.log): Dodd(4m) and q(4m) both sit at residue 3 mod 4,
   so their sum is 2*(odd) - exactly one 2-adic place. *)
Lemma d3_dodd_mul4_cform : forall m0 : Z,
  Dodd (4 * m0)
  = 4 * (32768 * m0 * m0 * m0 * m0 + 16384 * m0 * m0 * m0
         + 2848 * m0 * m0 + 194 * m0 + 3) + 3.
Proof. intro m0. unfold Dodd. ring. Defined.

Lemma d3_q_mul4_cform : forall m0 : Z,
  q (4 * m0) = 4 * (480 * m0 * m0 + 151 * m0 + 11) + 3.
Proof. intro m0. unfold q. ring. Defined.

(* The inner sum on the 0 mod 4 class carries an odd half: honest parity
   content, the exact bite below rides it. *)
Lemma d3_inner_mul4_two_odd : forall m0 : Z,
  exists h : Z, Dodd (4 * m0) + q (4 * m0) = 2 * h /\ Z.odd h = true.
Proof.
  intro m0.
  exists (2 * (32768 * m0 * m0 * m0 * m0 + 16384 * m0 * m0 * m0
               + 3328 * m0 * m0 + 345 * m0 + 15) + 1).
  split.
  - rewrite d3_dodd_mul4_cform, d3_q_mul4_cform. ring.
  - apply Z.odd_odd.
Defined.

(* The discharge face: for every j >= 2, Dodd(2^j) + q(2^j) = 2*odd. This
   upgrades the consumed layer-2 OPEN form [d2-inner-walk] first form
   ("for every j >= 2 the inner sum carries v2 exactly 1") to theorem level;
   the j = 1 anomaly (v2 = 4) stays outside the bite by design. *)
Lemma d3_inner_sum_pow2_two_odd : forall j : nat, (2 <= j)%nat ->
  exists h : Z, Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j) = 2 * h /\ Z.odd h = true.
Proof.
  intros j Hj.
  assert (Hn : 2 ^ Z.of_nat j = 4 * 2 ^ Z.of_nat (j - 2)%nat).
  { replace (Z.of_nat j) with (2 + Z.of_nat (j - 2)) by lia.
    rewrite Z.pow_add_r by lia. reflexivity. }
  rewrite Hn.
  destruct (d3_inner_mul4_two_odd (2 ^ Z.of_nat (j - 2)%nat)) as [h Hh].
  exists h. exact Hh.
Defined.

Lemma d3_inner_sum_v2d_exact1 : forall j : nat, (2 <= j)%nat ->
  v2d 2%nat (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) = 1%nat.
Proof.
  intros j Hj.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h [Hh Ho]].
  rewrite Hh.
  apply (v2d_exact_powg 1%nat 2%Z h); [reflexivity | exact Ho].
Defined.

(* The exact rung: LF(1,1,2^j) = 2^(j+4) * odd for every j >= 2 - the
   divisibility-form layer-2 rung becomes an exact stop face on the (1,1)
   walk (zero slack, universally, j >= 2). The "equivalently" extrapolation
   of the layer-2 open form is hereby covered on its stated range j >= 2
   only. *)
Lemma d3_lf_exact_rung_A1B1 : forall j : nat, (2 <= j)%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j) = 2 ^ Z.of_nat (Nat.add j 4) * w /\ Z.odd w = true.
Proof.
  intros j Hj.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h [Hh Ho]].
  rewrite lf_master.
  replace (1 * Dodd (2 ^ Z.of_nat j) + 1 * q (2 ^ Z.of_nat j))
    with (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) by ring.
  rewrite Hh.
  exists h. split.
  - replace (Z.of_nat (Nat.add j 4)) with (Z.of_nat j + Z.of_nat 4) by lia.
    rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity.
    ring.
  - exact Ho.
Defined.

Lemma d3_lf_exact_stop_A1B1 : forall j : nat, (2 <= j)%nat ->
  v2d (S (Nat.add j 4)) (LF 1 1 (2 ^ Z.of_nat j)) = (Nat.add j 4)%nat.
Proof.
  intros j Hj.
  destruct (d3_lf_exact_rung_A1B1 j Hj) as [w [Hw Ho]].
  rewrite Hw.
  apply (v2d_exact_powg (Nat.add j 4)%nat (2 ^ Z.of_nat (Nat.add j 4))%Z w).
  - reflexivity.
  - exact Ho.
Defined.

(* Stop instance on the exact rung face: LF(1,1,2^j) at j >= 2 stops one
   level past j+4 (riding the exactness face just above), so it decomposes. *)
Lemma d3_lf_stop_decompose_A1B1 : forall j : nat, (2 <= j)%nat ->
  exists h : Z,
    LF 1 1 (2 ^ Z.of_nat j)
    = 2 ^ Z.of_nat (S (Nat.add j 4)) * h + 2 ^ Z.of_nat (Nat.add j 4).
Proof.
  intros j Hj.
  apply (d3_stop_decompose (Nat.add j 4)%nat).
  apply d3_lf_exact_stop_A1B1. exact Hj.
Defined.

(* Downstream cross-check (explicit layer-2 consumption): at j = 2 the new
   exact bite agrees with the layer-2 pinned capped reading on the same
   coordinate (both read 1). *)
Lemma d3_crosscheck_d2_inner_j2 :
  v2d 2%nat (Dodd 4 + q 4) = 1%nat /\
  v2d 2%nat (Dodd 4 + q 4) = v2d 12%nat (Dodd 4 + q 4).
Proof.
  split.
  - apply (d3_inner_sum_v2d_exact1 2%nat). lia.
  - destruct d2_inner_sum_j2_through_j6_lb1 as [Hj2 _].
    rewrite Hj2. apply (d3_inner_sum_v2d_exact1 2%nat). lia.
Defined.

(* Confirmatory bites at the two fresh coordinates the layer-2 bookkeeping
   named as its next verifiable action (j = 7, j = 8): exact values and odd
   halves, pinned per-coordinate, Qed-sealed (pilot reading level; the
   family statement above them is already theorem level). *)
Lemma d3_inner_bites_j7_j8 :
  Dodd 128 + q 128 = 2 * 69800056415 /\ Dodd 256 + q 256 = 2 * 1108128869535 /\
  Dodd 128 + q 128 = 139600112830 /\ Dodd 256 + q 256 = 2216257739070 /\
  Z.odd 69800056415 = true /\ Z.odd 1108128869535 = true /\
  v2d 12%nat (Dodd 128 + q 128) = 1%nat /\
  v2d 12%nat (Dodd 256 + q 256) = 1%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 3. Multiplicative closure and cross-tier differences of the divisibility
   faces (tier combination corollary class). *)

(* Closure of the conversion face under product: divisibility witnesses
   multiply. Next verifiable action: the quotient core parity band for the
   product of two exact-tier values (odd*odd = odd gives exactness at the
   sum exponent - castable by the same two-witness form). *)
Lemma d3_pow2div_mul_witness : forall (a b : nat) (x y s t : Z),
  x = 2 ^ Z.of_nat a * s -> y = 2 ^ Z.of_nat b * t ->
  exists w : Z, x * y = 2 ^ Z.of_nat (Nat.add a b) * w.
Proof.
  intros a b x y s t Hx Hy. exists (s * t).
  rewrite Hx, Hy. rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia. ring.
Defined.

(* Closure under difference across tiers: divisibility at the smaller
   exponent survives the signed difference. *)
Lemma d3_pow2div_cross_diff_witness : forall (k1 k2 : nat) (x y s t : Z),
  x = 2 ^ Z.of_nat k1 * s -> y = 2 ^ Z.of_nat k2 * t -> (k1 <= k2)%nat ->
  exists w : Z, x - y = 2 ^ Z.of_nat k1 * w.
Proof.
  intros k1 k2 x y s t Hx Hy Hle.
  assert (Hsp : 2 ^ Z.of_nat k2 = 2 ^ Z.of_nat k1 * 2 ^ Z.of_nat (k2 - k1)).
  { replace (Z.of_nat k2) with (Z.of_nat k1 + Z.of_nat (k2 - k1)) by lia.
    rewrite Z.pow_add_r by lia. reflexivity. }
  exists (s - 2 ^ Z.of_nat (k2 - k1) * t).
  rewrite Hx, Hy, Hsp. ring.
Defined.

(* Consuming corollary: the generic layer-2 rung closes under product -
   2^(j+j'+8) divides the product of two rung values, explicit witness. *)
Lemma d3_lf_rung_pair_mul : forall (j j' : nat) (A B u A' B' u' : Z),
  (1 <= j)%nat -> (1 <= j')%nat ->
  v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
  v2d 1%nat A' = 0%nat -> v2d 1%nat B' = 0%nat ->
  exists w : Z,
    LF A B (2 ^ Z.of_nat j * u) * LF A' B' (2 ^ Z.of_nat j' * u')
    = 2 ^ Z.of_nat (Nat.add (Nat.add j j') 8) * w.
Proof.
  intros j j' A B u A' B' u' Hj Hj' HA HB HA' HB'.
  destruct (d2_lf_rung_pow2div j A B u Hj HA HB) as [s Hs].
  destruct (d2_lf_rung_pow2div j' A' B' u' Hj' HA' HB') as [t Ht].
  destruct (d3_pow2div_mul_witness
              (Nat.add j 4)%nat (Nat.add j' 4)%nat _ _ s t Hs Ht) as [w Hw].
  exists w. rewrite Hw.
  replace (Nat.add (Nat.add j j') 8) with (Nat.add (Nat.add j 4) (Nat.add j' 4))
    by lia.
  reflexivity.
Defined.

(* The named 32 x 64 closure the ticket asks for: 32 | LF(A,B,2u) and
   64 | LF(A',B',4u) give 2048 | product, explicit witness. *)
Lemma d3_lf_32div_64div_pair_mul : forall A B u A' B' u' : Z,
  v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
  v2d 1%nat A' = 0%nat -> v2d 1%nat B' = 0%nat ->
  exists w : Z, LF A B (2 * u) * LF A' B' (4 * u') = 2048 * w.
Proof.
  intros A B u A' B' u' HA HB HA' HB'.
  destruct (d2_lf_even_32div A B u HA HB) as [s Hs].
  destruct (d2_lf_n4_64div A' B' u' HA' HB') as [t Ht].
  destruct (d3_pow2div_mul_witness 5%nat 6%nat _ _ s t Hs Ht) as [w Hw].
  exists w. rewrite Hw.
  replace 2048%Z with (2 ^ Z.of_nat (Nat.add 5 6))%Z by (vm_compute; reflexivity).
  reflexivity.
Defined.

(* Consuming corollary: cross-tier difference of two rung values at the
   smaller exponent bound. *)
Lemma d3_lf_rung_cross_diff : forall (j j' : nat) (A B u A' B' u' : Z),
  (1 <= j)%nat -> (1 <= j')%nat -> (j <= j')%nat ->
  v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
  v2d 1%nat A' = 0%nat -> v2d 1%nat B' = 0%nat ->
  exists w : Z,
    LF A B (2 ^ Z.of_nat j * u) - LF A' B' (2 ^ Z.of_nat j' * u')
    = 2 ^ Z.of_nat (Nat.add j 4) * w.
Proof.
  intros j j' A B u A' B' u' Hj Hj' Hle HA HB HA' HB'.
  assert (Hk : (Nat.add j 4 <= Nat.add j' 4)%nat) by lia.
  destruct (d2_lf_rung_pow2div j A B u Hj HA HB) as [s Hs].
  destruct (d2_lf_rung_pow2div j' A' B' u' Hj' HA' HB') as [t Ht].
  destruct (d3_pow2div_cross_diff_witness
              (Nat.add j 4)%nat (Nat.add j' 4)%nat _ _ s t Hs Ht Hk) as [w Hw].
  exists w. exact Hw.
Defined.

(* Odd-minus-even helper (stdlib-name-free: rides the in-tree
   odd_exists_2a1 and the verified Z.odd_odd). *)
Lemma d3_sub_odd_core : forall o k : Z, Z.odd o = true -> Z.odd (o - 2 * k) = true.
Proof.
  intros o k Ho.
  destruct (odd_exists_2a1 o Ho) as [o1 Ho1].
  replace (o - 2 * k) with (2 * (o1 - k) + 1) by (rewrite Ho1; ring).
  apply Z.odd_odd.
Defined.

(* The exact cross-tier difference on the (1,1) walk: for j < j', both j,j'
   >= 2, the difference LF(1,1,2^j) - LF(1,1,2^j') carries an odd core at
   2^(j+4): odd minus (even) = odd. This is the exactness layer the plain
   divisibility difference face does not see. *)
Lemma d3_lf_diff_exact_A1B1 : forall j j' : nat,
  (2 <= j)%nat -> (j < j')%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j) - LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j 4) * w /\ Z.odd w = true.
Proof.
  intros j j' Hj Hlt.
  destruct (d3_lf_exact_rung_A1B1 j Hj) as [w1 [E1 O1]].
  assert (Hj' : (2 <= j')%nat) by lia.
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  remember (j' - j)%nat as m eqn:Em.
  assert (Hm1 : (1 <= m)%nat) by (rewrite Em; lia).
  assert (Hp : 2 ^ Z.of_nat m = 2 * 2 ^ Z.of_nat (Nat.pred m)).
  { destruct m as [|m'].
    - exfalso. lia.
    - cbn [Nat.pred]. rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
      reflexivity. }
  assert (Hsp2 : 2 ^ Z.of_nat (Nat.add j' 4)
                 = 2 ^ Z.of_nat (Nat.add j 4) * 2 ^ Z.of_nat m).
  { replace (Z.of_nat (Nat.add j' 4))
      with (Z.of_nat (Nat.add j 4) + Z.of_nat m) by (rewrite Em; lia).
    rewrite Z.pow_add_r by lia. reflexivity. }
  exists (w1 - 2 ^ Z.of_nat m * w2). split.
  - rewrite E1, E2, Hsp2. ring.
  - rewrite Hp. rewrite <- Z.mul_assoc. apply d3_sub_odd_core. exact O1.
Defined.

(* Theorem-level instance at the (4,5) coordinate pair of the doubling walk. *)
Lemma d3_cross_diff_exact_instance :
  exists w : Z, LF 1 1 16 - LF 1 1 32 = 256 * w /\ Z.odd w = true.
Proof. apply (d3_lf_diff_exact_A1B1 4%nat 5%nat); lia. Defined.

(* Reading pin of the same coordinate (exact value, odd core), Qed-sealed. *)
Lemma d3_cross_diff_value_16_32 :
  LF 1 1 16 - LF 1 1 32 = 256 * ((-552304759)%Z) /\
  Z.odd ((-552304759)%Z) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Reading pin of the pair product at (16,32): exact v2 = 17 (8 + 9, the
   zero-slack sum), odd core 5422571078436585, non-divisibility at 2^18
   preserved (rem = 131072). Qed-sealed. Next verifiable action: cast the
   product-exactness theorem (odd*odd = odd core at exponent j+j'+8) by the
   same two-witness form as the difference face. *)
Lemma d3_pair_mul_value_16_32 :
  LF 1 1 16 * LF 1 1 32 = 131072 * 5422571078436585 /\
  Z.odd 5422571078436585 = true /\
  Z.rem (LF 1 1 16 * LF 1 1 32) 262144 = 131072.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 4. The mod-16 five-band refinement and the coverage-completeness theorems
   (band partition class). *)

(* New band bite: 15 mod 16. q(16m+15) = 16*(1920m^2+3751m+1832) with m = 1
   reading exact 4 (q(31) = 16*7503) and m = 0 reading 7 (q(15) = 128*229),
   so the honest universal face is the lower bound 4. *)
Lemma d3_band_15mod16_lb4 : forall m0 : Z, v2d 4%nat (q (16 * m0 + 15)) = 4%nat.
Proof.
  intro m0.
  replace (q (16 * m0 + 15)) with (16 * (1920 * m0 * m0 + 3751 * m0 + 1832))
    by (unfold q; ring).
  apply (v2d_cap_pow2g 4%nat 16%Z).
  reflexivity.
Defined.

(* The mod-16 five-band partition one-face theorem: exact 0 / exact 1 /
   exact 2 / exact 3 (7[16], riding q_e3) / lower-bound 4 (15[16]), mixing
   the consumed exact tiers with the new bite. All five faces theorem level.
   Next verifiable action: attempt the 15[16] exact-depth split by a mod-32
   two-band refinement riding q_e4 (the m=0 spot q(15) sits at 7, so the
   split class structure is 31[32] vs 15[32] with non-uniform depths). *)
Theorem d3_band_mod16_partition : forall m0 : Z,
  v2d 1%nat (q (2 * m0)) = 0%nat /\
  v2d 2%nat (q (4 * m0 + 1)) = 1%nat /\
  v2d 3%nat (q (8 * m0 + 3)) = 2%nat /\
  v2d 4%nat (q (16 * m0 + 7)) = 3%nat /\
  v2d 4%nat (q (16 * m0 + 15)) = 4%nat.
Proof.
  intro m0. repeat split.
  - apply d2_band_even.
  - apply q_e1.
  - apply q_e2.
  - apply q_e3.
  - apply d3_band_15mod16_lb4.
Defined.

(* Coverage completeness, mod-8 valued form (the layer-2 partition becomes a
   total cover): every integer lands in one of the four bands with its
   valuation. Three-level parity descent on Z.Even_or_Odd. *)
Lemma d3_band_cover4_valued : forall n : Z,
  (exists m0 : Z, n = 2 * m0 /\ v2d 1%nat (q n) = 0%nat) \/
  (exists m0 : Z, n = 4 * m0 + 1 /\ v2d 2%nat (q n) = 1%nat) \/
  (exists m0 : Z, n = 8 * m0 + 3 /\ v2d 3%nat (q n) = 2%nat) \/
  (exists m0 : Z, n = 8 * m0 + 7 /\ v2d 3%nat (q n) = 3%nat).
Proof.
  intro n.
  destruct (Z.Even_or_Odd n) as [[a Ha] | [h Hh]].
  - left. exists a. split; [exact Ha | rewrite Ha; apply d2_band_even].
  - destruct (Z.Even_or_Odd h) as [[m0 Hm0] | [a Ha]].
    + right; left. exists m0. split.
      * lia.
      * replace n with (4 * m0 + 1) by lia. apply q_e1.
    + destruct (Z.Even_or_Odd a) as [[b Hb] | [b Hb]].
      * right; right; left. exists b. split.
        -- lia.
        -- replace n with (8 * b + 3) by lia. apply q_e2.
      * right; right; right. exists b. split.
        -- lia.
        -- replace n with (8 * b + 7) by lia. apply d2_band_7mod8_lb3.
Defined.

(* Coverage completeness, mod-16 valued form: four-level parity descent, the
   15[16] band riding the new bite. *)
Lemma d3_band_cover16_valued : forall n : Z,
  (exists m0 : Z, n = 2 * m0 /\ v2d 1%nat (q n) = 0%nat) \/
  (exists m0 : Z, n = 4 * m0 + 1 /\ v2d 2%nat (q n) = 1%nat) \/
  (exists m0 : Z, n = 8 * m0 + 3 /\ v2d 3%nat (q n) = 2%nat) \/
  (exists m0 : Z, n = 16 * m0 + 7 /\ v2d 4%nat (q n) = 3%nat) \/
  (exists m0 : Z, n = 16 * m0 + 15 /\ v2d 4%nat (q n) = 4%nat).
Proof.
  intro n.
  destruct (Z.Even_or_Odd n) as [[a Ha] | [h Hh]].
  - left. exists a. split; [exact Ha | rewrite Ha; apply d2_band_even].
  - destruct (Z.Even_or_Odd h) as [[m0 Hm0] | [a Ha]].
    + right; left. exists m0. split.
      * lia.
      * replace n with (4 * m0 + 1) by lia. apply q_e1.
    + destruct (Z.Even_or_Odd a) as [[b Hb] | [a2 Ha2]].
      * right; right; left. exists b. split.
        -- lia.
        -- replace n with (8 * b + 3) by lia. apply q_e2.
      * destruct (Z.Even_or_Odd a2) as [[c Hc] | [c Hc]].
        -- right; right; right; left. exists c. split.
           ++ lia.
           ++ replace n with (16 * c + 7) by lia. apply q_e3.
        -- right; right; right; right. exists c. split.
           ++ lia.
           ++ replace n with (16 * c + 15) by lia. apply d3_band_15mod16_lb4.
Defined.

(* ===== *) (* Section 5. Fresh witness batteries, the extended doubling profile, and the
   one-face summary (reading level where Qed-sealed). *)

(* Stop instance at the n = 16 coordinate of the doubling walk: theorem-level
   decomposition (riding the Section 2 exactness at j = 4), then the literal
   512/256 form. Next verifiable action: batch the decomposition instances
   over j = 2..6 as a five-slot battery. *)
Lemma d3_stop_instance_LF_n16 : exists h : Z,
  LF 1 1 16 = 2 ^ Z.of_nat (S 8) * h + 2 ^ Z.of_nat 8.
Proof.
  assert (Hj : (2 <= 4)%nat) by lia.
  assert (Hst : v2d (S (Nat.add 4 4)) (LF 1 1 (2 ^ Z.of_nat 4)) = Nat.add 4 4)
    by (apply d3_lf_exact_stop_A1B1; exact Hj).
  assert (H16 : LF 1 1 (2 ^ Z.of_nat 4) = LF 1 1 16)
    by (change (2 ^ Z.of_nat 4) with 16; reflexivity).
  rewrite H16 in Hst.
  replace (Nat.add 4 4) with 8%nat in Hst by reflexivity.
  apply (d3_stop_decompose 8%nat (LF 1 1 16)). exact Hst.
Defined.

Lemma d3_stop_instance_LF_n16_value : exists h : Z, LF 1 1 16 = 512 * h + 256.
Proof.
  destruct d3_stop_instance_LF_n16 as [h Hh].
  exists h. rewrite Hh.
  replace (2 ^ Z.of_nat (S 8)) with 512%Z by (vm_compute; reflexivity).
  replace (2 ^ Z.of_nat 8) with 256%Z by (vm_compute; reflexivity).
  reflexivity.
Defined.

(* Fresh zero-slack instant at (A,B,u) = (7,9,15): theorem-level exact rung
   (the layer-2 "instantiate the witness at a fresh coordinate and check it"
   action, discharged at a coordinate outside layers 1-2), then the literal
   value pin with the odd core. *)
Lemma d3_lf_even32_instant_A7B9 : v2d 5%nat (LF 7 9 30) = 5%nat.
Proof.
  change (LF 7 9 30) with (LF 7 9 (2 * 15)).
  apply lf_even5; vm_compute; reflexivity.
Defined.

Lemma d3_lf_even32_instant_A7B9_value :
  LF 7 9 30 = 32 * 23265867285 /\ Z.odd 23265867285 = true /\
  Z.rem (LF 7 9 30) 64 = 32.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Fresh coordinates with slack, pinned as plain value readings (no parity
   claim - the rung is a lower bound; slack is coefficient-sensitive, the
   layer-2 lesson): (3,7,22) exact 8 (slack 3), (5,3,24) exact >= 8.
   Qed-sealed. *)
Lemma d3_lf_instant_A3B7_n22 : LF 3 7 22 = 32 * 2167025784.
Proof. vm_compute; reflexivity. Qed.

Lemma d3_lf_instant_A5B3_n24 : LF 5 3 24 = 128 * 1383626592.
Proof. vm_compute; reflexivity. Qed.

(* The slack-1 reading at (9,5,18): 64 | LF with odd core, exact depth 6 =
   rung bound 5 + slack 1. Qed-sealed. *)
Lemma d3_lf_slack1_A9B5_n18 :
  LF 9 5 18 = 64 * 1214534475 /\ Z.odd 1214534475 = true /\
  v2d 6%nat (LF 9 5 18) = 6%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Flags battery: the layer-1 >= 3 gate (ds_pt_lb3, consumed by name) at
   eight fresh odd-odd coordinates, all true (the base rung is
   unconditional; the battery is the consumption form). *)
Definition d3_points : list (Z * (Z * Z)) :=
  [(3%Z,(9%Z,18%Z)); (5%Z,(7%Z,12%Z)); (9%Z,(1%Z,6%Z)); (7%Z,(5%Z,20%Z));
   (1%Z,(11%Z,24%Z)); (11%Z,(3%Z,10%Z)); (13%Z,(15%Z,14%Z)); (17%Z,(9%Z,22%Z))].

Definition d3_lb3_flags : list bool :=
  map (fun pt => match pt with (A0, (B0, n0)) => ds_pt_lb3 A0 B0 n0 end)
    d3_points.

Lemma d3_lb3_flags_shape :
  d3_lb3_flags = (true::true::true::true::true::true::true::true::nil)%bool.
Proof. vm_compute. reflexivity. Qed.

(* The doubling profile through j = 8 (n = 256): one nat list pinned by one
   vm_compute (Qed-sealed). Values 3 at the odd base, 8 at the anomalous
   j = 1, then 6/7/8/9/10/11/12 sitting exactly on the rung bound j+4 - now
   theorem-consistent by d3_lf_exact_rung_A1B1 (the j >= 2 segment), with
   j = 8 saturating the cap 12. *)
Definition d3_doubling_cap12_j8 : list nat :=
  map (fun j => v2d 12%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 0 9).

Lemma d3_doubling_profile_shape :
  d3_doubling_cap12_j8 = (3::8::6::7::8::9::10::11::12::nil)%nat.
Proof. vm_compute. reflexivity. Qed.

(* One-face summary of the third consumption layer (all conjuncts
   machine-proven above or consumed from layers 1-2). *)
Theorem d3_summary :
  ((forall j : nat, (2 <= j)%nat ->
      v2d 2%nat (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) = 1%nat) /\
   (forall j : nat, (2 <= j)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j) = 2 ^ Z.of_nat (Nat.add j 4) * w /\
        Z.odd w = true)) /\
  ((forall m0 : Z, v2d 4%nat (q (16 * m0 + 15)) = 4%nat /\
                   v2d 4%nat (q (16 * m0 + 7)) = 3%nat) /\
   (forall n : Z,
      (exists m0 : Z, n = 2 * m0 /\ v2d 1%nat (q n) = 0%nat) \/
      (exists m0 : Z, n = 4 * m0 + 1 /\ v2d 2%nat (q n) = 1%nat) \/
      (exists m0 : Z, n = 8 * m0 + 3 /\ v2d 3%nat (q n) = 2%nat) \/
      (exists m0 : Z, n = 8 * m0 + 7 /\ v2d 3%nat (q n) = 3%nat)) /\
   d3_doubling_cap12_j8 = (3::8::6::7::8::9::10::11::12::nil)%nat /\
   d3_lb3_flags = (true::true::true::true::true::true::true::true::nil)%bool).
Proof.
  split.
  - split.
    + apply d3_inner_sum_v2d_exact1.
    + apply d3_lf_exact_rung_A1B1.
  - split.
    + intros m0. split; [apply d3_band_15mod16_lb4 | apply q_e3].
    + split.
      * apply d3_band_cover4_valued.
      * split.
        -- apply d3_doubling_profile_shape.
        -- apply d3_lb3_flags_shape.
Defined.

(* ===== *) (* Section 6. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate family,
   and any claim about the normality of pi. The conditional bridge through
   bbp16_pending_face (campaign gap GAP-13a, the open level-5
   Bailey-Crandall wall) is not built, so the valuation layer delivered here
   stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d3_stop_decompose, d3_stop_rem_pos,
     d3_lf_stop_decompose_A1B1, d3_dodd_mul4_cform, d3_q_mul4_cform,
     d3_inner_mul4_two_odd, d3_inner_sum_pow2_two_odd,
     d3_inner_sum_v2d_exact1, d3_lf_exact_rung_A1B1, d3_lf_exact_stop_A1B1,
     d3_crosscheck_d2_inner_j2, d3_pow2div_mul_witness,
     d3_pow2div_cross_diff_witness, d3_lf_rung_pair_mul,
     d3_lf_32div_64div_pair_mul, d3_lf_rung_cross_diff,
     d3_lf_diff_exact_A1B1, d3_cross_diff_exact_instance,
     d3_band_15mod16_lb4, d3_band_mod16_partition, d3_band_cover4_valued,
     d3_band_cover16_valued, d3_stop_instance_LF_n16(+_value),
     d3_lf_even32_instant_A7B9, d3_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d3_inner_bites_j7_j8, d3_cross_diff_value_16_32,
     d3_pair_mul_value_16_32, d3_lf_even32_instant_A7B9_value,
     d3_lf_instant_A3B7_n22, d3_lf_instant_A5B3_n24,
     d3_lf_slack1_A9B5_n18, d3_lb3_flags_shape, d3_doubling_profile_shape.
   - OPEN-QUESTION level (comment only, never a statement face): none cast.
     The layer-2 open form [d2-inner-walk] is discharged here in its first
     form (exact v2 = 1, j >= 2) AND on its stated range by the exact rung
     theorem; no new open question is introduced. The j = 1 anomaly (inner sum
     v2 = 4) remains a consumed reading, not covered by the j >= 2 bite.
     Next verifiable action (carried from layer 2, refined): the exactness
     of the 15[16] q-band does not resolve uniformly (m=0 reads 7, m=1
     reads 4); the mod-32 split (31[32] vs 15[32]) riding q_e4/q_e7 is the
     open refinement - probe the 15[32] subclass depths first (python -I).
   - PROGRAM level (direction, not a claim): product-exactness theorem
     (odd*odd = odd core at exponent j+j'+8) by the two-witness form; the
     negative-x stop companion (Z.rem = -2^k); the two-sided exactness band
     (h pinned in [0,1]); batch stop instances j = 2..6. Next verifiable
     action: cast d3_pow2div_mul_exact riding v2d_exact_powg twice - pure
     two-witness algebra, no new upstream dependency.
   Zero normality language anywhere; no open question is discharged beyond the
   consumed one, lifted, or claimed as a face. *)
