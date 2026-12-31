(* Mission. hya_ln2_trial_supply: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. C0_DigitStream, C0_SetOrderQ, Lia, NArith, QArith, hya_ln2_lattice, hya_ln2_sigma,
  nair_lcm_bound, pn3_bailey_crandall.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================= *)
(* Mission.        Trial-run seat, axis B (wave-red32-037 s2): the ln2       *)
(*                 supply-chain full-section trial against the               *)
(*                 wave-red32-008 verdict account.  Five wired sections:     *)
(*                 (1) the 008 leg-A full-section cross-check: the LIVE      *)
(*                 kick cap, its D-generalization, the divisibility cost     *)
(*                 face, the divexact face, the MD bridge, and both          *)
(*                 refutation pins;                                          *)
(*                 (2) the grid-supply-implies-main-theorem consumption      *)
(*                 face: hya_ln2_sigma3_supply (hya_ln2_lattice.v:365-367)   *)
(*                 instantiated at D := ln2_L n with all three antecedents   *)
(*                 filled, closed onto the sigma = 3 composite;              *)
(*                 (3) the sigma = 3 double-leg wiring: leg A rides the      *)
(*                 LIVE Section carrier hya_ln2_sigma3_cond                  *)
(*                 (hya_ln2_sigma.v:306) and leg B rides the Nair single     *)
(*                 point nair_lattice2_supply (nair_lcm_bound.v:1497); the   *)
(*                 008 promotion single point materialized; both legs are    *)
(*                 machine-checked, so the discharge is unconditional;       *)
(*                 (4) the vdC refinement consumption (wave-red32-013        *)
(*                 report, volume 4 addendum, line 320, conjecture-level     *)
(*                 source): the exact two-block identity                     *)
(*                 M_(n+l) = 2^l * c * M_n + finite new-kick block with the  *)
(*                 absorbed-block bound, plus the odd multiplier face        *)
(*                 (2^l - 1) with its Hensel inverse on the dyadic lattice   *)
(*                 (odd multiplier invertible mod 2^k) and the digit-window  *)
(*                 bite (the multiplier kills no base-2 window); and         *)
(*                 (5) the named chain breaks (statement faces, honest       *)
(*                 open status, never claimed): the orbit link, the          *)
(*                 HypothesisA content, the ln2 uniform face alias, and the  *)
(*                 ln2 track face.                                           *)
(* Dependencies.   C0_SetOrderQ + C0_DigitStream (read-only LIVE) +          *)
(*                 hya_ln2_sigma (read-only LIVE) + hya_ln2_lattice          *)
(*                 (wave-red32-008 axis-1 product, read-only LIVE copy) +    *)
(*                 nair_lcm_bound (wave-red32-012, read-only LIVE copy) +    *)
(*                 pn3_bailey_crandall (read-only LIVE).  ZERO modification  *)
(*                 to any consumed file; this file lives in the wave write   *)
(*                 domain s2/.                                               *)
(* References.     SHARED-BRIEF-PI-NORM.md sections 3-4 (E-a        *)
(*                 anchor, lattice axis, six-slot ledger);                   *)
(*                 wave-red32-008/verdict.md sections 4-5 (leg-A account,    *)
(*                 two-leg state ledger, the promotion single point, the     *)
(*                 sharp-bite negative pins); wave-red32-013/bak report      *)
(*                 volume 4 addendum line 320 (the vdC refined difference    *)
(*                 reading, conjecture-level: x_{n+l} - x_n via the odd      *)
(*                 multiplier (2^l - 1) plus a uniformly vanishing kick      *)
(*                 tail); pn3_bailey_crandall.v:85-87 (the ln2 orbit face),  *)
(*                 :156-180 (the HypothesisA record), :206 (the ln2 uniform  *)
(*                 statement face), :213-217 (the track face), :598-602      *)
(*                 (the bridge interface).                                   *)
(* Constructivity. Zero axioms, zero admits, zero classical imports; every   *)
(*                 Lemma and Theorem here is [unconditional]; the section-5  *)
(*                 break faces are Definitions (statement faces, honest      *)
(*                 open status, never claimed proven).  Negative pins are    *)
(*                 [unconditional - witness] machine readings: two           *)
(*                 designed-red negative controls (the sigma_2 = 1           *)
(*                 weakened supply band dies at n = 5, the sigma = 2         *)
(*                 composite band dies at n = 5).                            *)
(*                 E-a anchor: pure size propositions and wiring only;       *)
(*                 nothing here proves normality of ln2 or pi.  The 008      *)
(*                 sigma = 3 CONDITIONAL status is upgraded ONLY through     *)
(*                 the on-disk Nair supply (both legs machine-checked);      *)
(*                 the digit-frequency walls (R4/R5, HypothesisA, the ln2    *)
(*                 uniform face) stand untouched and are named as breaks,    *)
(*                 not conquered.                                            *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes        *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live ""                                 *)
(*                 -o <wave root>/hya_ln2_trial_supply.vo hya_ln2_trial_supply.v *)
(* ========================================================================= *)

From Stdlib Require Import NArith Lia QArith.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import hya_ln2_sigma.
Require Import hya_ln2_lattice.
Require Import nair_lcm_bound.
Require Import pn3_bailey_crandall.

(* -- *)
(* 0. Sum helpers (mirroring the hya_ln2_sigma idioms)                        *)
(* -- *)

(* [unconditional] pointwise equality of summands leaves the sum *)
Lemma trial_sumf_ext : forall (f g : nat -> N) (k : nat),
  (forall j : nat, f j = g j) -> ln2_sumf f k = ln2_sumf g k.
Proof.
  intros f g k. induction k as [|k' IH]; intro H.
  - reflexivity.
  - cbn [ln2_sumf]. rewrite IH by exact H.
    rewrite (H (S k')). reflexivity.
Defined.

(* [unconditional] the sum splits at an offset a *)
Lemma trial_sumf_split : forall (f : nat -> N) (a b : nat),
  ln2_sumf f (a + b)
  = (ln2_sumf f a + ln2_sumf (fun k : nat => f ((a + k)%nat)) b)%N.
Proof.
  intros f a b. revert a. induction b as [|b' IH]; intro a.
  - replace (a + 0)%nat with a by lia. rewrite N.add_0_r. reflexivity.
  - replace (a + S b')%nat with (S (a + b'))%nat by lia.
    cbn [ln2_sumf].
    replace (a + S b')%nat with (S (a + b'))%nat by lia.
    cbn [ln2_sumf]. rewrite IH, N.add_assoc. reflexivity.
Defined.

(* [unconditional] windowed scalar factor: on the window [1,k] the           *)
(* summands carry the scalar factor out of the sum *)
Lemma trial_sumf_scalar_window : forall (c : N) (h g : nat -> N) (k : nat),
  (forall j : nat, (1 <= j <= k)%nat -> g j = (c * h j)%N) ->
  ln2_sumf g k = (c * ln2_sumf h k)%N.
Proof.
  intros c h g k. induction k as [|k' IH]; intro H.
  - cbn [ln2_sumf]. rewrite N.mul_0_r. reflexivity.
  - cbn [ln2_sumf]. rewrite IH by (intros j Hj; apply H; lia).
    rewrite (H (S k')) by lia. rewrite N.mul_add_distr_l. reflexivity.
Defined.

(* [unconditional] windowed monotone lifting *)
Lemma trial_sumf_mono : forall (f g : nat -> N) (k : nat),
  (forall j : nat, (1 <= j)%nat -> (j <= k)%nat -> (f j <= g j)%N) ->
  (ln2_sumf f k <= ln2_sumf g k)%N.
Proof.
  intros f g k. induction k as [|k' IH]; intros Hpt.
  - apply N.le_refl.
  - cbn [ln2_sumf]. apply N.add_le_mono.
    + apply IH. intros j H1 H2. apply Hpt; lia.
    + apply Hpt; lia.
Defined.

(* -- *)
(* 1. The 008 leg-A full-section cross-check                                  *)
(* -- *)

(* [unconditional] leg A core: the kick cap, LIVE hya_ln2_sigma.v:231-253  *)
Lemma trial_legA_cap_Prop : forall n : nat, (ln2_M n < ln2_L n * p2 n)%N.
Proof. intro n. exact (ln2_kick_cap_Prop n). Defined.

(* [unconditional] leg A Set-carrier discharge (the 008 axis-2 T1 shape)   *)
Lemma trial_legA_cap : forall n : nat, NltS (ln2_M n) (ln2_L n * p2 n).
Proof. intro n. apply nltS_of_lt. exact (ln2_kick_cap_Prop n). Defined.

(* [unconditional] leg A D-generalization (008 axis-1 kickcapD)            *)
Lemma trial_legA_capD : forall (n : nat) (D : N), (1 <= D)%N ->
  NltS (ln2_MD D n) (D * p2 n).
Proof. intros n D HD. apply nltS_of_lt. exact (hya_ln2_kickcapD_Prop n D HD). Defined.

(* [unconditional] the cost face: every kick index divides the point       *)
Lemma trial_legA_kickdiv : forall n j : nat, (1 <= j <= n)%nat ->
  (N.of_nat j | ln2_L n)%N.
Proof. intros n j Hj. exact (hya_ln2_kickdiv_Prop n j Hj). Defined.

(* [unconditional] the minimal-common-denominator face: L_n divides any    *)
(* common multiple of [1..n] (008 axis-1 hya_ln2_cost shape)               *)
Lemma trial_legA_cost : forall (n : nat) (M : N),
  (forall j : nat, (1 <= j <= n)%nat -> (N.of_nat j | M)%N) -> (ln2_L n | M)%N.
Proof. intros n M Hcm. exact (nair_cost n M Hcm). Defined.

(* [unconditional] the divexact face: (L_n / j) * j = L_n for j in [1,n]   *)
Lemma trial_legA_divexact : forall n j : nat, (1 <= j <= n)%nat ->
  NeqS ((ln2_L n / N.of_nat j) * N.of_nat j) (ln2_L n).
Proof. intros n j Hj. exact (hya_ln2_divexact n j Hj). Defined.

(* [unconditional] the MD bridge: MD(L_n, n) = M_n (008 axis-1 :315)       *)
Lemma trial_legA_MD_L_eq : forall n : nat, ln2_MD (ln2_L n) n = ln2_M n.
Proof. intro n. exact (hya_ln2_MD_L_eq n). Defined.

(* [unconditional - witness] the 5of3 refutation witness re-pin            *)
Lemma trial_legA_witness_5of3 : NleS (p2 5) (ln2_M 3).
Proof. exact hya_ln2_witness_5of3. Defined.

(* [unconditional - witness - negative pin 1] the sigma_2 = 1 weakened     *)
(* supply band (D <= 2^n) is machine-dead at n = 5: L_5 = 60 > 2^5 = 32    *)
Lemma trial_neg_lattice1_band : NltS (p2 5) (ln2_L 5).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional - witness - negative pin 2] the sigma = 2 composite      *)
(* band (M_n < 2^(2n)) is machine-dead at n = 5: M_5 = 1322 >= 2^10        *)
Lemma trial_neg_sigma2_band : NltS (p2 10) (ln2_M 5).
Proof. exact hya_ln2_witness_sigma2. Defined.

(* -- *)
(* 2. The grid-supply-implies-main-theorem consumption face                   *)
(* -- *)

(* [unconditional] the supply contract, verbatim full generality           *)
Lemma trial_supply_contract : forall (n : nat) (D : N), (1 <= D)%N ->
  (forall j : nat, (1 <= j <= n)%nat -> (N.of_nat j | D)%N) ->
  NleS D (p2 (2 * n)) -> NltS (ln2_MD D n) (p2 (3 * n)).
Proof. exact hya_ln2_sigma3_supply. Defined.

(* [unconditional] the antecedent bite at D := ln2_L n:                    *)
(*   antecedent 1 (1 <= D)      <- LIVE ln2_L_ge1 n                        *)
(*   antecedent 2 (j | D)       <- the 008 axis-1 kickdiv cost face        *)
(*   antecedent 3 (D <= 2^(2n)) <- the Nair single point (section 3)        *)
Lemma trial_supply_antecedent_bite :
  forall n : nat, NltS (ln2_MD (ln2_L n) n) (p2 (3 * n)).
Proof.
  intro n. exact (hya_ln2_sigma3_supply n (ln2_L n)
    (ln2_L_ge1 n) (hya_ln2_kickdiv_Prop n) (nair_lattice2_supply n)).
Defined.

(* [unconditional] the bite closes onto the sigma = 3 composite through    *)
(* the MD bridge                                                           *)
Lemma trial_supply_to_sigma3 : hya_ln2_sigma3_face.
Proof.
  intro n. rewrite <- (hya_ln2_MD_L_eq n).
  exact (trial_supply_antecedent_bite n).
Defined.

(* -- *)
(* 3. The sigma = 3 double-leg wiring (leg A carrier + Nair single point)     *)
(* -- *)

(* [unconditional] leg B: the Nair supply IS the lattice2 face, verbatim   *)
Definition trial_legB_nair_supply : hya_ln2_lattice2_face :=
  nair_lattice2_supply.

(* [unconditional] THE 008 promotion single point materialized: the LIVE   *)
(* Section carrier hya_ln2_sigma3_cond fed with the Nair supply.  Both     *)
(* legs are machine-checked; the discharge consumes the carrier argument   *)
(* completely, so the composite is unconditional (no Section premise       *)
(* remains).  E-a: this upgrades the SIZE composite only.                  *)
Definition trial_sigma3_section_discharge : hya_ln2_sigma3_face :=
  hya_ln2_sigma3_cond nair_lattice2_supply.

(* [unconditional] the Nair composite face, verbatim                       *)
Definition trial_sigma3_unconditional_verbatim : hya_ln2_sigma3_face :=
  nair_sigma3_face_unconditional.

(* -- *)
(* 4. The vdC refinement consumption                                          *)
(* -- *)

(* 4.0 arithmetic helpers *)

(* [unconditional] a divisor greater than one swallows its quotient *)
Lemma trial_div_le_self : forall (D : N) (j : nat), (1 <= j)%nat ->
  ((D / N.of_nat j) <= D)%N.
Proof.
  intros D j Hj.
  assert (Hjpos : (0 < N.of_nat j)%N).
  { destruct j as [|j']. lia. rewrite Nat2N.inj_succ. apply N.lt_0_succ. }
  assert (Hdiv : ((N.of_nat j) * (D / N.of_nat j) <= D)%N)
    by (apply N.Div0.mul_div_le; lia).
  apply N.le_trans with (1 * (D / N.of_nat j))%N.
  - rewrite N.mul_1_l. apply N.le_refl.
  - apply N.le_trans with (N.of_nat j * (D / N.of_nat j))%N.
    + apply N.mul_le_mono_r. lia.
    + exact Hdiv.
Defined.

(* [unconditional] a scalar factors out of an exact division *)
Lemma trial_div_distr : forall (c z : N) (j : nat),
  (1 <= j)%nat -> (N.of_nat j | z)%N ->
  ((c * z) / N.of_nat j)%N = (c * (z / N.of_nat j))%N.
Proof.
  intros c z j Hj Hdiv. destruct Hdiv as [q Hq].
  assert (Hj0 : (N.of_nat j <> 0)%N)
    by (destruct j as [|j']; [lia | rewrite Nat2N.inj_succ; lia]).
  assert (Hperm : (c * (N.of_nat j * q))%N = ((c * q) * N.of_nat j)%N).
  { rewrite <- (N.mul_assoc c q (N.of_nat j)). f_equal. apply N.mul_comm. }
  rewrite Hq.
  rewrite (N.mul_assoc c q (N.of_nat j)).
  rewrite (N.div_mul (c * q) (N.of_nat j) Hj0).
  rewrite (N.div_mul q (N.of_nat j) Hj0).
  reflexivity.
Defined.

(* [unconditional] four-factor product shuffle *)
Lemma trial_mul_shuffle : forall a b d e : N,
  ((a * b) * (d * e))%N = ((d * a) * (b * e))%N.
Proof.
  intros a b d e.
  rewrite (N.mul_assoc (a * b) d e), (N.mul_comm (a * b) d).
  rewrite <- (N.mul_assoc d a (b * e)).
  rewrite (N.mul_assoc a b e).
  rewrite <- (N.mul_assoc d (a * b) e).
  reflexivity.
Defined.

(* [unconditional] associativity-communication rearrangement *)
Lemma trial_mul_rearr : forall a b c : N, (a * (b * c))%N = ((b * a) * c)%N.
Proof.
  intros a b c. rewrite (N.mul_assoc a b c), (N.mul_comm a b). reflexivity.
Defined.

(* [unconditional] even-coefficient block lift *)
Lemma trial_two_block_coef_even : forall (u : N) (k : nat),
  ((2 * u) * p2 k)%N = (u * (2 * p2 k))%N.
Proof.
  intros u k.
  rewrite <- (N.mul_assoc 2%N u (p2 k)), (N.mul_assoc u 2%N (p2 k)),
          (N.mul_comm 2%N (u * p2 k)), <- (N.mul_assoc u (p2 k) 2%N),
          (N.mul_comm (p2 k) 2%N), <- (N.mul_assoc u 2%N (p2 k)).
  reflexivity.
Defined.

(* [unconditional] odd-coefficient block lift *)
Lemma trial_two_block_coef_odd : forall (u v : N) (k : nat),
  ((2 * u + 1) * p2 k + (2 * v + 1) * p2 k)%N = ((u + v + 1) * (2 * p2 k))%N.
Proof.
  intros u v k.
  rewrite <- (N.mul_add_distr_r (2 * u + 1) (2 * v + 1) (p2 k)).
  replace ((2 * u + 1) + (2 * v + 1))%N with (2 * (u + v + 1))%N by lia.
  rewrite <- (N.mul_assoc 2%N (u + v + 1) (p2 k)),
          (N.mul_comm 2%N ((u + v + 1) * p2 k)),
          <- (N.mul_assoc (u + v + 1) (p2 k) 2%N), (N.mul_comm (p2 k) 2%N).
  reflexivity.
Defined.

(* 4.1 the lattice-chain divisibility face *)

(* [unconditional] the lattice point is nondecreasing: L_n divides L_m     *)
Lemma trial_vdc_L_chain : forall (n m : nat), (n <= m)%nat ->
  (ln2_L n | ln2_L m)%N.
Proof.
  intros n m Hnm. apply (nair_cost n). intros j Hj.
  apply nair_kickdiv. lia.
Defined.

(* 4.2 the odd multiplier face (the vdC refined grid multiplier) *)

(* [unconditional] 2^l - 1 is odd for l >= 1: the vdC refined multiplier   *)
(* (2^l - 1) is odd, hence an invertible multiplier on the dyadic lattice  *)
Lemma trial_vdc_mult_odd : forall l : nat, (1 <= l)%nat -> N.Odd (p2 l - 1)%N.
Proof.
  intros l Hl. replace l with (S (l - 1))%nat by lia.
  rewrite ln2_p2_succ.
  assert (Hx : (1 <= p2 (l - 1))%N) by apply ln2_p2_ge1.
  unfold N.Odd. exists (p2 (l - 1) - 1)%N. lia.
Defined.

(* [unconditional] mod 1 collapses *)
Lemma trial_mod_one : forall a : N, (a mod 1)%N = 0%N.
Proof.
  intro a.
  assert (Hb : (1 <> 0)%N) by (intro H; discriminate H).
  pose proof (N.mod_upper_bound a 1 Hb) as Hb2.
  remember (a mod 1)%N as X eqn:HE.
  lia.
Defined.

(* [unconditional] the additive one survives the lattice modulus *)
Lemma trial_vdc_one_mod : forall k : nat, (1 <= k)%nat -> (1 mod (p2 k))%N = 1%N.
Proof.
  intros k Hk. destruct k as [|k''].
  - inversion Hk.
  - rewrite ln2_p2_succ. apply N.mod_small.
    pose proof (ln2_p2_ge1 k''). lia.
Defined.

(* [unconditional] the additive one absorbs any multiple of the modulus *)
Lemma trial_mod_mul_add : forall (t : N) (k : nat),
  ((1 + t * p2 k) mod (p2 k))%N = (1 mod (p2 k))%N.
Proof.
  intros t k.
  assert (Hb : (p2 k <> 0)%N) by (pose proof (ln2_p2_ge1 k); lia).
  rewrite (N.add_mod 1 (t * p2 k) (p2 k) Hb).
  rewrite (N.mod_mul t (p2 k) Hb).
  rewrite N.add_0_r.
  rewrite (N.mod_mod 1%N (p2 k) Hb).
  reflexivity.
Defined.

(* [unconditional] THE HENSEL INVERSE (strength invariant form): an odd    *)
(* multiplier has an exact one-mod-2^k companion at every depth k          *)
Lemma trial_vdc_odd_inv_inv : forall (m : N) (k : nat), N.Odd m ->
  exists (m' t : N), (m * m' = (1 + t * p2 k)%N)%N.
Proof.
  intros m k HOdd. induction k as [|k' IH].
  - destruct HOdd as [u Hu].
    exists 1%N, (m - 1)%N.
    rewrite Hu, ln2_p2_0, !N.mul_1_r. lia.
  - destruct IH as [m' [t Hmul]].
    destruct (N.Even_or_Odd t) as [[u Hu] | [u Hu]].
    + exists m', u. rewrite Hu in Hmul.
      rewrite ln2_p2_succ, <- (trial_two_block_coef_even u k').
      exact Hmul.
    + destruct HOdd as [v Hv].
      exists (m' + p2 k')%N, (u + v + 1)%N.
      rewrite Hu in Hmul.
      rewrite N.mul_add_distr_l, Hmul, Hv.
      rewrite <- (N.add_assoc 1%N ((2 * u + 1) * p2 k') ((2 * v + 1) * p2 k')).
      rewrite ln2_p2_succ, (trial_two_block_coef_odd u v k').
      reflexivity.
Defined.

(* [unconditional] the Hensel inverse, lattice-modulus form *)
Lemma trial_vdc_odd_inv_mod : forall (m : N) (k : nat), N.Odd m ->
  exists m' : N, ((m * m') mod (p2 k))%N = (1 mod (p2 k))%N.
Proof.
  intros m k HOdd. destruct (trial_vdc_odd_inv_inv m k HOdd) as [m' [t Hmul]].
  exists m'. rewrite Hmul. apply trial_mod_mul_add.
Defined.

(* [unconditional] THE vdC MULTIPLIER CONSUMPTION: (2^l - 1) is invertible *)
(* on the dyadic lattice mod 2^k for every depth k *)
Lemma trial_vdc_mult_invertible : forall (l k : nat), (1 <= l)%nat ->
  exists m' : N, (((p2 l - 1) * m') mod (p2 k))%N = (1 mod (p2 k))%N.
Proof.
  intros l k Hl. apply (trial_vdc_odd_inv_mod (p2 l - 1)%N k).
  apply trial_vdc_mult_odd. exact Hl.
Defined.

(* [unconditional] THE DIGIT-WINDOW BITE: the odd multiplier kills no      *)
(* base-2 window: two lattice points with equal (2^l - 1)-multiplied       *)
(* residues have equal residues at every depth                             *)
Lemma trial_vdc_window_bite : forall (l k : nat) (z1 z2 : N), (1 <= l)%nat ->
  (((p2 l - 1) * z1) mod (p2 k))%N = (((p2 l - 1) * z2) mod (p2 k))%N ->
  (z1 mod (p2 k))%N = (z2 mod (p2 k))%N.
Proof.
  intros l k z1 z2 Hl Hmod.
  destruct (trial_vdc_mult_invertible l k Hl) as [mi Hmi].
  assert (HM0 : (p2 k <> 0)%N) by (pose proof (ln2_p2_ge1 k); lia).
  assert (E1 : ((mi * ((p2 l - 1) * z1)) mod (p2 k))%N
               = ((mi * ((p2 l - 1) * z2)) mod (p2 k))%N).
  { rewrite (N.mul_mod mi ((p2 l - 1) * z1) (p2 k) HM0).
    rewrite (N.mul_mod mi ((p2 l - 1) * z2) (p2 k) HM0).
    rewrite Hmod. reflexivity. }
  assert (E7 : ((((p2 l - 1) * mi) * z1) mod (p2 k)
                = (((p2 l - 1) * mi) * z2) mod (p2 k))%N).
  { rewrite !trial_mul_rearr in E1. exact E1. }
  assert (E5 : ((((p2 l - 1) * mi) * z1) mod (p2 k)
                = ((1 mod (p2 k)) * (z1 mod (p2 k))) mod (p2 k))%N).
  { rewrite (N.mul_mod ((p2 l - 1) * mi) z1 (p2 k) HM0).
    rewrite Hmi. reflexivity. }
  assert (E6 : ((((p2 l - 1) * mi) * z2) mod (p2 k)
                = ((1 mod (p2 k)) * (z2 mod (p2 k))) mod (p2 k))%N).
  { rewrite (N.mul_mod ((p2 l - 1) * mi) z2 (p2 k) HM0).
    rewrite Hmi. reflexivity. }
  assert (E8 : (((1 mod (p2 k)) * (z1 mod (p2 k))) mod (p2 k)
                = ((1 mod (p2 k)) * (z2 mod (p2 k))) mod (p2 k))%N)
    by (rewrite <- E5, <- E6; exact E7).
  destruct k as [|k''].
  - rewrite ln2_p2_0. rewrite !trial_mod_one. reflexivity.
  - rewrite (trial_vdc_one_mod (S k'')) in E8 by lia.
    rewrite !N.mul_1_l in E8.
    rewrite !N.mod_mod in E8 by exact HM0.
    exact E8.
Defined.

(* 4.3 the exact two-block identity (the vdC refinement at the M face) *)

(* [unconditional] THE EXACT TWO-BLOCK IDENTITY: with c := L_(n+l)/L_n,    *)
(* M_(n+l) = 2^l * c * M_n + (the finite new-kick block), exactly.         *)
(* This is the machine carrier of the 013-report volume-4 reading: the     *)
(* shift contributes the multiplier times the old numerator plus a finite  *)
(* monotone-kick tail, with no hidden lattice cost.                        *)
Theorem trial_vdc_two_block : forall (n l : nat), (1 <= l)%nat ->
  ln2_M (n + l) = ((p2 l * (ln2_L (n + l) / ln2_L n) * ln2_M n)%N
                   + ln2_sumf (fun k => ((ln2_L (n + l) / N.of_nat (n + k))
                                         * p2 (l - k))%N) l)%N.
Proof.
  intros n l Hl.
  assert (HL0 : (ln2_L n <> 0)%N) by (pose proof (ln2_L_ge1 n); lia).
  assert (HD : (ln2_L n | ln2_L (n + l))%N) by (apply trial_vdc_L_chain; lia).
  destruct HD as [w Hw].
  assert (Hcw : (ln2_L (n + l) / ln2_L n)%N = w%N)
    by (rewrite Hw; apply N.div_mul; exact HL0).
  rewrite Hcw.
  assert (Hpt : forall j : nat, (1 <= j <= n)%nat ->
    ((ln2_L (n + l) / N.of_nat j) * p2 (n + l - j))%N
    = ((p2 l * w) * ((ln2_L n / N.of_nat j) * p2 (n - j)))%N).
  { intros j Hj.
    rewrite Hw.
    rewrite (trial_div_distr w (ln2_L n) j)
      by (first [lia | (apply hya_ln2_kickdiv_Prop; exact Hj)]).
    replace (n + l - j)%nat with (l + (n - j))%nat by lia.
    rewrite ln2_p2_add.
    apply trial_mul_shuffle. }
  unfold ln2_M.
  rewrite trial_sumf_split.
  rewrite (trial_sumf_ext (fun k => ((ln2_L (n + l) / N.of_nat (n + k))
                                     * p2 (n + l - (n + k)))%N)
                          (fun k => ((ln2_L (n + l) / N.of_nat (n + k))
                                     * p2 (l - k))%N) l)
    by (intro j; replace (n + l - (n + j))%nat with (l - j)%nat by lia;
        reflexivity).
  rewrite (trial_sumf_scalar_window (p2 l * w)
             (fun j => ((ln2_L n / N.of_nat j) * p2 (n - j))%N)) by exact Hpt.
  reflexivity.
Defined.

(* [unconditional] THE ABSORBED-BLOCK BOUND: the new-kick block is         *)
(* absorbed under L_(n+l) * 2^l (the monotone-kick tail carries no lattice  *)
(* cost beyond one geometric sheet)                                         *)
Theorem trial_vdc_block_absorbed : forall (n l : nat), (1 <= l)%nat ->
  (ln2_sumf (fun k => ((ln2_L (n + l) / N.of_nat (n + k)) * p2 (l - k))%N) l
   < ln2_L (n + l) * p2 l)%N.
Proof.
  intros n l Hl.
  assert (Hmono : (ln2_sumf (fun k => ((ln2_L (n + l) / N.of_nat (n + k))
                                       * p2 (l - k))%N) l
                   <= ln2_sumf (fun k => (ln2_L (n + l) * p2 (l - k))%N) l)%N).
  { apply trial_sumf_mono. intros j H1 H2. apply N.mul_le_mono_r.
    apply trial_div_le_self. lia. }
  assert (Hsc : ((ln2_sumf (fun k => (ln2_L (n + l) * p2 (l - k))%N) l)
                 = (ln2_L (n + l) * ln2_sumf (fun k => p2 (l - k)) l))%N).
  { apply ln2_sumf_scalar. }
  assert (Hps : ((ln2_sumf (fun k => p2 (l - k)) l) = ln2_psum l l)%N).
  { apply ln2_sumf_psum. }
  assert (Hgeo : (ln2_psum l l = (p2 l - 1))%N).
  { rewrite (ln2_psum_eq l l) by lia.
    replace (l - l)%nat with 0%nat by lia.
    rewrite ln2_p2_0. reflexivity. }
  rewrite Hsc, Hps, Hgeo in Hmono.
  assert (HLp : (0 < ln2_L (n + l))%N) by (pose proof (ln2_L_ge1 (n + l)); lia).
  assert (Hst : (p2 l - 1 < p2 l)%N) by (pose proof (ln2_p2_ge1 l); lia).
  apply N.le_lt_trans with (ln2_L (n + l) * (p2 l - 1))%N.
  - exact Hmono.
  - exact (proj1 (N.mul_lt_mono_pos_l (ln2_L (n + l)) (p2 l - 1) (p2 l) HLp) Hst).
Defined.

(* [unconditional] the two-block identity with the absorbed tail: the      *)
(* full vdC refinement bound at the M face                                 *)
Theorem trial_vdc_two_block_bounded : forall (n l : nat), (1 <= l)%nat ->
  ((ln2_M (n + l) < (p2 l * (ln2_L (n + l) / ln2_L n) * ln2_M n
                     + ln2_L (n + l) * p2 l))%N).
Proof.
  intros n l Hl. rewrite (trial_vdc_two_block n l Hl).
  pose proof (trial_vdc_block_absorbed n l Hl). lia.
Defined.

(* -- *)
(* 5. The named chain breaks (statement faces, honest open status)            *)
(* -- *)

(* [statement face - OPEN] BP1: the orbit link.  The kick-sum numerator    *)
(* equals the pn3 orbit value at every index (both are the partial sums    *)
(* sum_{j=1..n} 1/(j 2^j)); no on-disk theorem links them (a Q-level       *)
(* cross-representation induction over bc_orbit is needed).  Nothing of    *)
(* this shape is proven on disk; stated for break-naming only.             *)
Definition trial_break_orbit_link : Set :=
  forall n : N, QeqS
    (Qmult (ln2_orbit n) (Qmake (Z.of_N (ln2_L (N.to_nat n) * p2 (N.to_nat n))) xH))
    (Qmake (Z.of_N (ln2_M (N.to_nat n))) xH).

(* [statement face - OPEN] BP2: the HypothesisA content (the pi-side main  *)
(* wall, SHARED-BRIEF section 4).  HypothesisA at base 16 for every        *)
(* explicit (x0, r): the fifth-level main wall (Bailey-Crandall), open by  *)
(* design; E-a forbids any proved-normality reading of this face.          *)
Definition trial_break_hypA_content : Set :=
  forall (x0 : Q) (r : N -> Q), HypothesisA 16%N x0 r.

(* [statement face - OPEN] BP3: the ln2 uniform face, alias of the on-disk *)
(* pn3 statement face hypothesisA_ln2 (pn3_bailey_crandall.v:206): the     *)
(* uniform-distribution face of the ln2 orbit exists as a statement only;  *)
(* no theorem proves it on disk.                                           *)
Definition trial_break_hypA_ln2 : Set := hypothesisA_ln2.

(* [statement face - OPEN] BP4: the ln2 track face.  The pn3 bridge        *)
(* (track_face, pn3_bailey_crandall.v:213) has no ln2-side instance: no    *)
(* QReal carrier with a non-badic witness tracks the ln2 orbit on disk.    *)
(* This face names the missing ln2-side bridge of the Philipp pipeline;    *)
(* its truth status is open and unclaimed.                                 *)
Definition trial_break_ln2_track : Set :=
  forall (x : QReal) (W : NonBadicWitness 2%N x), track_face 2%N x W ln2_orbit.

(* -- *)
(* 6. Assumption census (house abl9 pattern)                                  *)
(* -- *)

Print Assumptions trial_sumf_ext.
Print Assumptions trial_sumf_split.
Print Assumptions trial_sumf_scalar_window.
Print Assumptions trial_sumf_mono.
Print Assumptions trial_legA_cap_Prop.
Print Assumptions trial_legA_cap.
Print Assumptions trial_legA_capD.
Print Assumptions trial_legA_kickdiv.
Print Assumptions trial_legA_cost.
Print Assumptions trial_legA_divexact.
Print Assumptions trial_legA_MD_L_eq.
Print Assumptions trial_legA_witness_5of3.
Print Assumptions trial_neg_lattice1_band.
Print Assumptions trial_neg_sigma2_band.
Print Assumptions trial_supply_contract.
Print Assumptions trial_supply_antecedent_bite.
Print Assumptions trial_supply_to_sigma3.
Print Assumptions trial_legB_nair_supply.
Print Assumptions trial_sigma3_section_discharge.
Print Assumptions trial_sigma3_unconditional_verbatim.
Print Assumptions trial_div_le_self.
Print Assumptions trial_div_distr.
Print Assumptions trial_mul_shuffle.
Print Assumptions trial_mul_rearr.
Print Assumptions trial_two_block_coef_even.
Print Assumptions trial_two_block_coef_odd.
Print Assumptions trial_vdc_L_chain.
Print Assumptions trial_vdc_mult_odd.
Print Assumptions trial_mod_one.
Print Assumptions trial_vdc_one_mod.
Print Assumptions trial_mod_mul_add.
Print Assumptions trial_vdc_odd_inv_inv.
Print Assumptions trial_vdc_odd_inv_mod.
Print Assumptions trial_vdc_mult_invertible.
Print Assumptions trial_vdc_window_bite.
Print Assumptions trial_vdc_two_block.
Print Assumptions trial_vdc_block_absorbed.
Print Assumptions trial_vdc_two_block_bounded.
Print Assumptions trial_break_orbit_link.
Print Assumptions trial_break_hypA_content.
Print Assumptions trial_break_hypA_ln2.
Print Assumptions trial_break_ln2_track.
