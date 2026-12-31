(* ======================================================================== *)
(* hya_sigma17_face.v - sigma-ladder face for RED32-026 (mint track C):     *)
(* additive split sigma = 1 + 2 + 0 over three legs, ln2 family + BBP       *)
(* window.  Cleaned under batch SETCI-RSI-W12RESUP-001; statements frozen.  *)
(* Mission.        Leg C (multiplier): base 2 carries sigma_1 = 1 per step, *)
(*                 the base-16 window sigma_1 = 4 (16^K = 2^(4K)).  Leg A   *)
(*                 (amplitude, sigma_3 = 0): the 1/n kick is absorbed       *)
(*                 geometrically; the four-factor combination adds zero     *)
(*                 per-K exponent (BBP_M K < 16 * D_K * 16^K).  Leg B       *)
(*                 (lattice, sigma_2 = 2): L_n <= 2^(2n) is the analytic    *)
(*                 face (Chebyshev psi route, GAP-1 family); NOT proven     *)
(*                 here, rides Section premise hlat2 verbatim.  Composite:  *)
(*                 sigma = 3 and tier-17 bands are Section conditionals;    *)
(*                 bands k >= 3 reduce to band 3 (raise lemma); pi-side     *)
(*                 family kill (k <= 12 die at A_{2,0} = 37324672 > 2^24).  *)
(* Dependencies.   Stdlib NArith, PeanoNat, Lia + C0_SetOrderQ (NleS/NltS   *)
(*                 Set-level boolean carriers).  Zero LIVE requires; A20    *)
(*                 transcribed verbatim from piu_zz_sigma_decay.v:87.       *)
(* References.     the PI-NORM shared brief section 3 (Honesty note);       *)
(*                 decomp.md sections 2.3 and 3 (split, ladder, family     *)
(*                 kill); red32-005 verdict.md section 5 (predecessor);     *)
(*                 piu_zz_sigma_decay.v lines 62-90; pn3_bbp_formula.v.     *)
(* Constructivity. Zero assumption declarations, zero unfinished proofs,    *)
(*                 no Reals, no classical logic.  Only conditional content  *)
(*                 = Section premise hlat2; tags [unconditional] and        *)
(*                 [CONDITIONAL - Section carrier] mark every theorem.      *)
(*                 Honesty note: no normality claim about pi or ln2.        *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes       *)
(*                 -Q <ConstructiveWorld_Live root> "" hya_sigma17_face.v  *)
(* ======================================================================== *)

From Stdlib Require Import NArith PeanoNat Lia.
Require Import C0_SetOrderQ.

(* -- *)
(* 1. Definitions (computable over N, indexed on a nat mirror)              *)
(* -- *)

(* p2 k = 2^k over N; p16 k = 16^k over N *)
Definition p2 (k : nat) : N := (2 ^ N.of_nat k)%N.
Definition p16 (k : nat) : N := (16 ^ N.of_nat k)%N.

(* L_n = lcm(1..n), L_0 = 1 *)
Fixpoint s17_L (n : nat) : N :=
  match n with
  | O => 1%N
  | S m => N.lcm (s17_L m) (N.of_nat (S m))
  end.

(* finite sum over j = 1..k *)
Fixpoint s17_sumf (f : nat -> N) (k : nat) : N :=
  match k with
  | O => 0%N
  | S k' => s17_sumf f k' + f (S k')
  end.

(* finite sum over k = 0..K (the BBP window runs on indices from 0) *)
Fixpoint s17_sumf0 (f : nat -> N) (k : nat) : N :=
  match k with
  | O => f 0%nat
  | S k' => s17_sumf0 f k' + f (S k')
  end.

(* pure geometric partial sum over base 2: sum_{j=1..k} 2^(n-j) *)
Fixpoint s17_p2sum (n k : nat) : N :=
  match k with
  | O => 0%N
  | S k' => s17_p2sum n k' + p2 (n - S k')
  end.

(* pure geometric partial sum over base 16: sum_{i=0..k} 16^(n-i) *)
Fixpoint s17_geo (n k : nat) : N :=
  match k with
  | O => p16 n
  | S k' => s17_geo n k' + p16 (n - S k')
  end.

(* M_n = sum_{j=1..n} (L_n / j) * 2^(n-j): the fixed-denominator kick sum *)
Definition s17_M (n : nat) : N :=
  s17_sumf (fun j => ((s17_L n / N.of_nat j) * p2 (n - j))%N) n.

(* the BBP window lattice denominator: D_K = L_(8K+6), the prefix lcm      *)
(* covering every mixed denominator 8k+j with k <= K, j in {1,4,5,6}      *)
Definition s17_D (K : nat) : N := s17_L (8 * K + 6).

(* the four factors 4,-2,-1,-1 of B = 4*S1 - 2*S4 - S5 - S6 as an unsigned *)
(* amplitude majorant: absolute weights 4,2,1,1 over 8k+{1,4,5,6}          *)
Definition s17_wfac (K k : nat) (D : N) : N :=
  (4 * (D / N.of_nat (8 * k + 1))
   + 2 * (D / N.of_nat (8 * k + 4))
   + (D / N.of_nat (8 * k + 5))
   + (D / N.of_nat (8 * k + 6)))%N.

(* the BBP window majorant: sum over k = 0..K of 16^(K-k) * wfac          *)
Definition s17_BBP_M (K : nat) : N :=
  s17_sumf0 (fun k => (p16 (K - k) * s17_wfac K k (s17_D K))%N) K.

(* the pi-side depth-2 witness value (verbatim transcription citation:    *)
(* piu_zz_sigma_decay.v:87, |A_{2,0}| = 37324672)                         *)
Definition s17_A20 : N := 37324672%N.

(* -- *)
(* 2. Bridge lemmas between the Set faces and Prop arithmetic              *)
(* -- *)

(* [unconditional] consume an NleS face into Prop *)
Lemma s17_nleS_elim : forall x y : N, NleS x y -> (x <= y)%N.
Proof.
  intros x y H. apply N.leb_le. destruct H. reflexivity.
Defined.

(* [unconditional] produce an NleS face from Prop *)
Lemma s17_nleS_intro : forall x y : N, (x <= y)%N -> NleS x y.
Proof.
  intros x y H. unfold NleS. rewrite (proj2 (N.leb_le x y) H).
  exact (booleq_refl true).
Defined.

(* [unconditional] consume an NltS face into Prop *)
Lemma s17_nltS_elim : forall x y : N, NltS x y -> (x < y)%N.
Proof.
  intros x y H. apply N.ltb_lt. destruct H. reflexivity.
Defined.

(* [unconditional] produce an NltS face from Prop strict order *)
Lemma s17_nltS_intro : forall x y : N, (x < y)%N -> NltS x y.
Proof.
  intros x y Hlt. unfold NltS. destruct (N.ltb x y) eqn:E.
  - exact (booleq_refl true).
  - apply N.ltb_ge in E. lia.
Defined.

(* [unconditional] positivity of N.of_nat at a positive nat *)
Lemma s17_Nofnat_pos : forall m : nat, (0 < N.of_nat (S m))%N.
Proof.
  intro m. rewrite Nat2N.inj_succ. apply N.lt_0_succ.
Defined.

(* -- *)
(* 3. Power lemmas for p2 and p16                                          *)
(* -- *)

(* [unconditional] *)
Lemma s17_p2_0 : p2 0 = 1%N.
Proof. reflexivity. Defined.

(* [unconditional] *)
Lemma s17_p2_succ : forall k : nat, p2 (S k) = (2 * p2 k)%N.
Proof.
  intro k. unfold p2. rewrite Nat2N.inj_succ.
  rewrite N.pow_succ_r by apply N.le_0_l. reflexivity.
Defined.

(* [unconditional] *)
Lemma s17_p2_add : forall a b : nat, p2 (a + b) = (p2 a * p2 b)%N.
Proof.
  intros a b. unfold p2. rewrite Nat2N.inj_add.
  rewrite N.pow_add_r by lia. reflexivity.
Defined.

(* [unconditional] *)
Lemma s17_p2_4 : p2 4 = 16%N.
Proof. reflexivity. Defined.

(* [unconditional] 1 <= p2 k *)
Lemma s17_p2_ge1 : forall k : nat, (1 <= p2 k)%N.
Proof.
  induction k as [|k IH].
  - rewrite s17_p2_0. apply N.le_refl.
  - rewrite s17_p2_succ. lia.
Defined.

(* [unconditional] p2 is monotone in its nat index *)
Lemma s17_p2_le : forall a b : nat, (a <= b)%nat -> (p2 a <= p2 b)%N.
Proof.
  intros a b. revert b. induction a as [|a IH]; intros b H.
  - rewrite s17_p2_0. apply N.le_trans with (p2 b)%N.
    + pose proof (s17_p2_ge1 b). lia.
    + apply N.le_refl.
  - destruct b as [|b]. lia.
    rewrite (s17_p2_succ a), (s17_p2_succ b).
    assert (Hle : (p2 a <= p2 b)%N) by (apply IH; lia).
    lia.
Defined.

(* [unconditional] *)
Lemma s17_p16_0 : p16 0 = 1%N.
Proof. reflexivity. Defined.

(* [unconditional] *)
Lemma s17_p16_succ : forall k : nat, p16 (S k) = (16 * p16 k)%N.
Proof.
  intro k. unfold p16. rewrite Nat2N.inj_succ.
  rewrite N.pow_succ_r by apply N.le_0_l. reflexivity.
Defined.

(* [unconditional] *)
Lemma s17_p16_add : forall a b : nat, p16 (a + b) = (p16 a * p16 b)%N.
Proof.
  intros a b. unfold p16. rewrite Nat2N.inj_add.
  rewrite N.pow_add_r by lia. reflexivity.
Defined.

(* [unconditional] 1 <= p16 k *)
Lemma s17_p16_ge1 : forall k : nat, (1 <= p16 k)%N.
Proof.
  induction k as [|k IH].
  - rewrite s17_p16_0. apply N.le_refl.
  - rewrite s17_p16_succ. lia.
Defined.

(* [unconditional] the base-16 multiplier is base-2 at index 4k:          *)
(* 16^K = 2^(4K), i.e. the BBP window multiplier tier sigma_1 = 4         *)
Lemma s17_p16_eq_p2 : forall k : nat, p16 k = p2 (4 * k)%nat.
Proof.
  induction k as [|k IH].
  - replace (4 * 0)%nat with 0%nat by lia.
    rewrite s17_p16_0, s17_p2_0. reflexivity.
  - rewrite s17_p16_succ, IH.
    replace (4 * S k)%nat with (4 * k + 4)%nat by lia.
    rewrite s17_p2_add, s17_p2_4. lia.
Defined.

(* -- *)
(* 4. Lattice positivity                                                    *)
(* -- *)

(* [unconditional] *)
Lemma s17_L_ge1 : forall n : nat, (1 <= s17_L n)%N.
Proof.
  induction n as [|m IH].
  - apply N.le_refl.
  - cbn [s17_L].
    assert (Hne : (N.lcm (s17_L m) (N.of_nat (S m)) <> 0)%N).
    { intro Hc. apply N.lcm_eq_0 in Hc. destruct Hc as [Hc|Hc].
      - lia.
      - rewrite Nat2N.inj_succ in Hc. lia. }
    lia.
Defined.

(* -- *)
(* 5. Sum infrastructure (window 1..k and window 0..K)                     *)
(* -- *)

(* [unconditional] monotone pointwise lifting, index window 1..k *)
Lemma s17_sumf_mono : forall (f g : nat -> N) (k : nat),
  (forall j, (1 <= j)%nat -> (j <= k)%nat -> (f j <= g j)%N) ->
  (s17_sumf f k <= s17_sumf g k)%N.
Proof.
  intros f g k. induction k as [|k' IH]; intros Hpt.
  - apply N.le_refl.
  - cbn [s17_sumf]. apply N.add_le_mono.
    + apply IH. intros j H1 H2. apply Hpt; lia.
    + apply Hpt; lia.
Defined.

(* [unconditional] scalar factor leaves the sum (window 1..k) *)
Lemma s17_sumf_scalar : forall (c : N) (f : nat -> N) (k : nat),
  s17_sumf (fun j => (c * f j)%N) k = (c * s17_sumf f k)%N.
Proof.
  intros c f k. induction k as [|k' IH].
  - cbn [s17_sumf]. rewrite N.mul_0_r. reflexivity.
  - cbn [s17_sumf]. rewrite IH, N.mul_add_distr_l. reflexivity.
Defined.

(* [unconditional] monotone pointwise lifting, index window 0..K *)
Lemma s17_sumf0_mono : forall (f g : nat -> N) (k : nat),
  (forall j, (j <= k)%nat -> (f j <= g j)%N) ->
  (s17_sumf0 f k <= s17_sumf0 g k)%N.
Proof.
  intros f g k. induction k as [|k' IH]; intros Hpt.
  - apply Hpt. lia.
  - cbn [s17_sumf0]. apply N.add_le_mono.
    + apply IH. intros j Hj. apply Hpt. lia.
    + apply Hpt. lia.
Defined.

(* [unconditional] scalar factor leaves the sum (window 0..K, right mul) *)
Lemma s17_sumf0_scalarR : forall (c : N) (f : nat -> N) (k : nat),
  s17_sumf0 (fun j => (f j * c)%N) k = (s17_sumf0 f k * c)%N.
Proof.
  intros c f k. induction k as [|k' IH].
  - cbn [s17_sumf0]. reflexivity.
  - cbn [s17_sumf0]. rewrite IH, N.mul_add_distr_r. reflexivity.
Defined.

(* [unconditional] the base-2 geometric sum lives in the generic sum *)
Lemma s17_sumf_p2sum : forall n k : nat,
  s17_sumf (fun j => p2 (n - j)) k = s17_p2sum n k.
Proof.
  intros n k. revert n. induction k as [|k' IH]; intro n.
  - reflexivity.
  - cbn [s17_sumf s17_p2sum]. rewrite IH. reflexivity.
Defined.

(* [unconditional] closed form: k <= n gives                              *)
(* sum_{j=1..k} 2^(n-j) = 2^n - 2^(n-k)                                   *)
Lemma s17_p2sum_eq : forall n k : nat, (k <= n)%nat ->
  s17_p2sum n k = (p2 n - p2 (n - k))%N.
Proof.
  intros n k. revert n. induction k as [|k' IHk]; intros n Hle.
  - cbn [s17_p2sum]. replace (n - 0)%nat with n%nat by lia.
    rewrite N.sub_diag. reflexivity.
  - cbn [s17_p2sum]. rewrite IHk by lia.
    replace (n - k')%nat with (S (n - S k'))%nat by lia.
    rewrite s17_p2_succ.
    assert (Hmono : (p2 (n - S k') <= p2 n)%N) by (apply s17_p2_le; lia).
    assert (Hnk : (n - k' <= n)%nat) by lia.
    pose proof (s17_p2_le (n - k') n Hnk) as H2B.
    replace (n - k')%nat with (S (n - S k'))%nat in H2B by lia.
    rewrite s17_p2_succ in H2B.
    lia.
Defined.

(* [unconditional] the base-16 geometric sum lives in the generic sum    *)
Lemma s17_sumf0_geo : forall n k : nat,
  s17_sumf0 (fun i => p16 (n - i)) k = s17_geo n k.
Proof.
  intros n k. revert n. induction k as [|k' IH]; intro n.
  - cbn [s17_sumf0]. replace (n - 0)%nat with n%nat by lia. reflexivity.
  - cbn [s17_sumf0 s17_geo]. rewrite IH. reflexivity.
Defined.

(* [unconditional] closed form of the base-16 geometric sum (no N         *)
(* subtraction): k <= n gives 15 * geo + 16^(n-k) = 16^(n+1)              *)
Lemma s17_geo_id : forall n k : nat, (k <= n)%nat ->
  (15 * s17_geo n k + p16 (n - k) = p16 (S n))%N.
Proof.
  intros n k. revert n. induction k as [|k' IHk]; intros n Hle.
  - cbn [s17_geo]. replace (n - 0)%nat with n%nat by lia.
    rewrite s17_p16_succ. lia.
  - cbn [s17_geo].
    assert (Hk : (k' <= n)%nat) by lia.
    pose proof (IHk n Hk) as H.
    replace (n - k')%nat with (S (n - S k'))%nat in H by lia.
    rewrite s17_p16_succ in H.
    lia.
Defined.

(* -- *)
(* 6. Leg A (amplitude tier, sigma_3 = 0), ln2 side: the kick cap          *)
(* -- *)

(* [unconditional] pointwise absorption: (L_n / j) <= L_n for j >= 1 *)
Lemma s17_summand_le : forall (n j : nat), (1 <= j)%nat ->
  ((s17_L n / N.of_nat j) * p2 (n - j) <= s17_L n * p2 (n - j))%N.
Proof.
  intros n j Hj. apply N.mul_le_mono_r.
  assert (Hjpos : (0 < N.of_nat j)%N).
  { destruct j as [|j']. lia.
    rewrite Nat2N.inj_succ. apply N.lt_0_succ. }
  assert (Hdiv : ((N.of_nat j) * (s17_L n / N.of_nat j) <= s17_L n)%N).
  { apply N.Div0.mul_div_le; lia. }
  assert (Hstep : ((s17_L n / N.of_nat j) <= (N.of_nat j) * (s17_L n / N.of_nat j))%N).
  { apply N.le_trans with (1 * (s17_L n / N.of_nat j))%N.
    - rewrite N.mul_1_l. apply N.le_refl.
    - apply N.mul_le_mono_r. lia. }
  apply N.le_trans with ((N.of_nat j) * (s17_L n / N.of_nat j))%N.
  - exact Hstep.
  - exact Hdiv.
Defined.

(* [unconditional] the kick cap: M_n < L_n * 2^n (leg A, ln2 side) *)
Lemma s17_kick_cap_Prop : forall n : nat, (s17_M n < s17_L n * p2 n)%N.
Proof.
  intro n. unfold s17_M.
  assert (Hmono : (s17_sumf (fun j => (s17_L n / N.of_nat j) * p2 (n - j)) n
                   <= s17_sumf (fun j => s17_L n * p2 (n - j)) n)%N).
  { apply s17_sumf_mono. intros j H1 H2. apply s17_summand_le; lia. }
  assert (Hscalar : (s17_sumf (fun j => s17_L n * p2 (n - j)) n
                     = s17_L n * s17_sumf (fun j => p2 (n - j)) n)%N)
    by apply s17_sumf_scalar.
  assert (Hpsum : (s17_sumf (fun j => p2 (n - j)) n = s17_p2sum n n)%N)
    by apply s17_sumf_p2sum.
  assert (Hgeo : (s17_p2sum n n = p2 n - 1)%N).
  { rewrite (s17_p2sum_eq n n) by lia.
    replace (n - n)%nat with 0%nat by lia.
    rewrite s17_p2_0. reflexivity. }
  rewrite Hscalar, Hpsum, Hgeo in Hmono.
  assert (HL : (0 < s17_L n)%N) by (pose proof (s17_L_ge1 n); lia).
  assert (Hst : (p2 n - 1 < p2 n)%N).
  { pose proof (s17_p2_ge1 n). lia. }
  apply N.le_lt_trans with (s17_L n * (p2 n - 1))%N.
  - exact Hmono.
  - exact (proj1 (N.mul_lt_mono_pos_l (s17_L n) (p2 n - 1) (p2 n) HL) Hst).
Defined.

(* -- *)
(* 7. Leg C (multiplier tier): sigma_1 = 1 and sigma_1 = 4                 *)
(* -- *)

(* [unconditional] log2(2^n) = n: the ln2-side multiplier tier is 1*n *)
Lemma hya_sigma17_mult2 : forall n : nat, N.log2 (p2 n) = N.of_nat n.
Proof.
  intro n. unfold p2. apply N.log2_pow2. apply N.le_0_l.
Defined.

(* [unconditional] log2(16^K) = 4K: the BBP-side multiplier tier is 4*K *)
Lemma hya_sigma17_mult16 : forall k : nat, N.log2 (p16 k) = N.of_nat (4 * k)%nat.
Proof.
  intro k. rewrite s17_p16_eq_p2. unfold p2. apply N.log2_pow2. apply N.le_0_l.
Defined.

(* -- *)
(* 8. Leg A (amplitude tier, sigma_3 = 0), BBP window: the four-factor     *)
(*    combination adds zero per-K exponent beyond the multiplier           *)
(* -- *)

(* [unconditional] the amplitude majorant per window term is capped at   *)
(* 8 * D: each denominator divisor (D / (8k+j)) is at most D, and the    *)
(* absolute factor weights 4+2+1+1 sum to 8                              *)
Lemma s17_wfac_le_8D : forall (K k : nat) (D : N), NleS (s17_wfac K k D) (8 * D)%N.
Proof.
  intros K k D. apply s17_nleS_intro.
  unfold s17_wfac.
  assert (Hdpos : forall m : nat, (0 < N.of_nat m)%N -> ((D / N.of_nat m) <= D)%N).
  { intros m Hm.
    assert (Hne : (N.of_nat m <> 0)%N) by lia.
    assert (Hdiv : ((N.of_nat m) * (D / N.of_nat m) <= D)%N).
    { apply N.Div0.mul_div_le; exact Hne. }
    assert (Hstep : ((D / N.of_nat m) <= (N.of_nat m) * (D / N.of_nat m))%N).
    { apply N.le_trans with (1 * (D / N.of_nat m))%N.
      - rewrite N.mul_1_l. apply N.le_refl.
      - apply N.mul_le_mono_r. lia. }
    apply N.le_trans with ((N.of_nat m) * (D / N.of_nat m))%N.
    - exact Hstep.
    - exact Hdiv. }
  assert (Heq1 : (8 * k + 1 = S (8 * k + 0))%nat) by lia.
  assert (Hq1 : ((D / N.of_nat (8 * k + 1)) <= D)%N).
  { rewrite Heq1. apply Hdpos. apply s17_Nofnat_pos. }
  assert (Heq4 : (8 * k + 4 = S (8 * k + 3))%nat) by lia.
  assert (Hq4 : ((D / N.of_nat (8 * k + 4)) <= D)%N).
  { rewrite Heq4. apply Hdpos. apply s17_Nofnat_pos. }
  assert (Heq5 : (8 * k + 5 = S (8 * k + 4))%nat) by lia.
  assert (Hq5 : ((D / N.of_nat (8 * k + 5)) <= D)%N).
  { rewrite Heq5. apply Hdpos. apply s17_Nofnat_pos. }
  assert (Heq6 : (8 * k + 6 = S (8 * k + 5))%nat) by lia.
  assert (Hq6 : ((D / N.of_nat (8 * k + 6)) <= D)%N).
  { rewrite Heq6. apply Hdpos. apply s17_Nofnat_pos. }
  lia.
Defined.

(* [unconditional] the BBP window cap (leg A, BBP side):                  *)
(* s17_BBP_M K < 16 * D_K * 16^K, i.e. the four-factor combination has    *)
(* zero per-K exponential cost: multiplier 4K (base 16) plus constant 4   *)
Lemma hya_sigma17_bbp_cap : forall K : nat,
  NltS (s17_BBP_M K) (16 * s17_D K * p16 K)%N.
Proof.
  intro K. apply s17_nltS_intro.
  unfold s17_BBP_M.
  assert (Hge1 : (1 <= s17_D K)%N) by apply s17_L_ge1.
  assert (HP1 : (1 <= p16 K)%N) by apply s17_p16_ge1.
  (* pointwise majorant *)
  assert (Hmono : (s17_sumf0 (fun k => (p16 (K - k) * s17_wfac K k (s17_D K))%N) K
                   <= s17_sumf0 (fun k => (p16 (K - k) * (8 * s17_D K))%N) K)%N).
  { apply s17_sumf0_mono. intros j Hj. apply N.mul_le_mono_l.
    apply s17_nleS_elim. apply s17_wfac_le_8D. }
  unfold s17_BBP_M in Hmono.
  (* scalar out *)
  assert (Hsc : (s17_sumf0 (fun k => (p16 (K - k) * (8 * s17_D K))%N) K
                 = (s17_sumf0 (fun k => p16 (K - k)) K * (8 * s17_D K))%N))
           by apply s17_sumf0_scalarR.
  rewrite Hsc in Hmono.
  (* geometric identity *)
  rewrite (s17_sumf0_geo K K) in Hmono.
  assert (Hid : (15 * s17_geo K K + p16 (K - K) = p16 (S K))%N)
    by (apply s17_geo_id; lia).
  replace (K - K)%nat with 0%nat in Hid by lia.
  rewrite s17_p16_0, s17_p16_succ in Hid.
  (* 15 * geo + 1 = 16 * p16 K gives geo < 2 * p16 K, via explicit      *)
  (* scaling: 15 * geo < 16 * P <= 15 * (2 * P), then divide by 15      *)
  (* through the lt_mono lemma (no constant-division lia step)          *)
  assert (Hscale : (16 * p16 K <= 15 * (2 * p16 K))%N) by lia.
  assert (Hlt15 : (15 * s17_geo K K < 15 * (2 * p16 K))%N).
  { apply N.lt_le_trans with (16 * p16 K)%N.
    - lia.
    - exact Hscale. }
  assert (H15 : (0 < 15)%N) by lia.
  assert (Hglt : (s17_geo K K < 2 * p16 K)%N).
  { apply (proj2 (N.mul_lt_mono_pos_l 15%N (s17_geo K K) (2 * p16 K) H15)).
    exact Hlt15. }
  assert (H0 : (0 < 8 * s17_D K)%N) by lia.
  assert (Hstep : (8 * s17_D K * s17_geo K K < 8 * s17_D K * (2 * p16 K))%N).
  { apply (proj1 (N.mul_lt_mono_pos_l _ _ _ H0)). exact Hglt. }
  lia.
Defined.

(* -- *)
(* 9. Statement faces (Set-carried, piu_zz_sigma_decay.v pattern)          *)
(* -- *)

(* leg B face: the lattice tier L_n <= 2^(2n), the analytic face          *)
(* (Chebyshev-type psi bound route, GAP-1 family)                         *)
Definition s17_lattice2_face : Set :=
  forall n : nat, NleS (s17_L n) (p2 (2 * n)).

(* the sigma band face at exponent k: M_n < 2^(k*n) for every n          *)
Definition s17_band (k : nat) : Set :=
  forall n : nat, NltS (s17_M n) (p2 (k * n)).

(* the BBP window composite face: the four-factor majorant under the     *)
(* exponent 20K + 16 (4 multiplier + 16 lattice + 12 constant, amplitude *)
(* zero)                                                                  *)
Definition s17_bbpwin_face : Set :=
  forall K : nat, NltS (s17_BBP_M K) (p2 (20 * K + 16)).

(* -- *)
(* 10. Ladder witnesses: the single-witness family kill and the ln2-side  *)
(*     refutation pins                                                    *)
(* -- *)

(* [unconditional] the depth-2 bracket: 2^24 < A_{2,0} = 37324672        *)
(* (value face transcribed from piu_zz_sigma_decay.v:87; the N-arithmetic *)
(* here is independent)                                                   *)
Lemma s17_A20_bracket : NltS (p2 24) s17_A20.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] the single-witness family kill: every band k <= 12    *)
(* on the pi side is refuted by the one depth-2 witness (the 11..4       *)
(* notch-emptying shape of decomp.md section 3, here as a universal)     *)
Theorem hya_sigma17_witness_family_kill :
  forall k : nat, (k <= 12)%nat -> NleS (p2 (2 * k)) s17_A20.
Proof.
  intros k Hk. apply s17_nleS_intro.
  apply N.le_trans with (p2 24)%N.
  - apply s17_p2_le. lia.
  - pose proof (s17_nltS_elim _ _ s17_A20_bracket). lia.
Defined.

(* [unconditional] the 62/25 frontier witness: M_200 >= 2^496 and        *)
(* 62/25 * 200 = 496 exactly                                              *)
Lemma s17_witness_62of25 : NleS (p2 496) (s17_M 200).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] band 2 dies at n=5: M_5 = 1322 >= 2^10 = 1024 *)
Lemma s17_witness_band2 : NleS (p2 10) (s17_M 5).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] band 5/3 dies (strict tie) at n=3: M_3 = 32 = 2^5 *)
Lemma s17_witness_5of3 : NleS (p2 5) (s17_M 3).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] the BBP window numeric anchor at K=1:                 *)
(* D_1 = L_14 = 360360, wfac(0) = 1753752, wfac(1) = 273680,             *)
(* BBP_M 1 = 28333712 (sweep mirror d07, three-run byte-identical)    *)
Lemma s17_bbp_M1_val : s17_BBP_M 1 = 28333712%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] the band-raise lemma: bands are monotone upward in    *)
(* the exponent, so one killed tier kills every tier below and one        *)
(* satisfied tier lifts every tier above                                  *)
Lemma s17_band_raise : forall k1 k2 : nat,
  (k1 <= k2)%nat -> s17_band k1 -> s17_band k2.
Proof.
  intros k1 k2 Hle Hb. unfold s17_band in *. intro n. apply s17_nltS_intro.
  apply N.lt_le_trans with (p2 (k1 * n))%N.
  - apply s17_nltS_elim. exact (Hb n).
  - apply s17_p2_le. apply Nat.mul_le_mono_r. exact Hle.
Defined.

(* -- *)
(* 11. Section conditional form: sigma = 1 + 2 + 0 = 3 composite, the     *)
(*     tier-17 band, and the BBP window composite from the lattice tier   *)
(* -- *)

Section HyaSigma17Face.

(* CONDITIONAL carrier (registered Section-premise exception): the       *)
(* lattice tier sigma_2 = 2, L_n <= 2^(2n), is the analytic face         *)
(* (Chebyshev-type psi bound route).  It is NOT proven here; it rides    *)
(* this premise verbatim and surfaces in the final types below.       *)
Hypothesis hlat2 : s17_lattice2_face.

(* [CONDITIONAL-Section carrier] the sigma = 3 composite face (band 3)  *)
Theorem hya_sigma17_band3_cond : s17_band 3.
Proof.
  intro n. apply s17_nltS_intro.
  apply N.lt_le_trans with (s17_L n * p2 n)%N.
  - exact (s17_kick_cap_Prop n).
  - replace (3 * n)%nat with (2 * n + n)%nat by lia.
    rewrite s17_p2_add.
    apply N.mul_le_mono_r.
    apply s17_nleS_elim. exact (hlat2 n).
Defined.

(* [CONDITIONAL-Section carrier] the tier-17 band: sigma = 3 <= 17      *)
Theorem hya_sigma17_band17_cond : s17_band 17.
Proof.
  apply (s17_band_raise 3 17). lia. exact hya_sigma17_band3_cond.
Defined.

(* [CONDITIONAL-Section carrier] every band k >= 3 from the composite   *)
Theorem hya_sigma17_band_ge3_cond : forall k : nat, (3 <= k)%nat -> s17_band k.
Proof.
  intros k Hk. apply (s17_band_raise 3 k). lia. exact hya_sigma17_band3_cond.
Defined.

(* [CONDITIONAL-Section carrier] the BBP window composite: the four-    *)
(* factor majorant lands under 2^(20K+16): multiplier 4K (base 16,      *)
(* unconditional), amplitude 0 (unconditional), lattice 16K + 12 (the   *)
(* analytic face via hlat2 on the 8K+6 stretch)                         *)
Theorem hya_sigma17_bbpwin_cond : s17_bbpwin_face.
Proof.
  intro K. apply s17_nltS_intro.
  pose proof (s17_nltS_elim _ _ (hya_sigma17_bbp_cap K)) as Hcap.
  assert (HD : (s17_D K <= p2 (2 * (8 * K + 6)))%N)
    by (apply s17_nleS_elim; apply hlat2).
  assert (Hp16 : (p16 K = p2 (4 * K)%nat)%N) by apply s17_p16_eq_p2.
  rewrite Hp16 in Hcap.
  assert (H16 : (16 * s17_D K * p2 (4 * K) <= p2 4 * s17_D K * p2 (4 * K))%N).
  { rewrite <- s17_p2_4. apply N.le_refl. }
  assert (Hmul : (p2 4 * s17_D K * p2 (4 * K)
                  <= p2 4 * p2 (2 * (8 * K + 6)) * p2 (4 * K))%N).
  { apply N.mul_le_mono_r. apply N.mul_le_mono_l. exact HD. }
  assert (Hjoin : (p2 4 * p2 (2 * (8 * K + 6)) * p2 (4 * K)
                   = p2 (4 + (2 * (8 * K + 6) + 4 * K)))%N).
  { rewrite (s17_p2_add 4 (2 * (8 * K + 6) + 4 * K)).
    rewrite (s17_p2_add (2 * (8 * K + 6)) (4 * K)).
    rewrite N.mul_assoc. reflexivity. }
  assert (Hfin : (p2 (4 + (2 * (8 * K + 6) + 4 * K)) = p2 (20 * K + 16))%N)
    by (f_equal; lia).
  lia.
Defined.

End HyaSigma17Face.

(* -- *)
(* 12. Assumption census (abl9 pattern)                             *)
(* -- *)

Print Assumptions s17_nleS_elim.
Print Assumptions s17_nleS_intro.
Print Assumptions s17_nltS_elim.
Print Assumptions s17_nltS_intro.
Print Assumptions s17_Nofnat_pos.
Print Assumptions s17_p2_0.
Print Assumptions s17_p2_succ.
Print Assumptions s17_p2_add.
Print Assumptions s17_p2_4.
Print Assumptions s17_p2_ge1.
Print Assumptions s17_p2_le.
Print Assumptions s17_p16_0.
Print Assumptions s17_p16_succ.
Print Assumptions s17_p16_add.
Print Assumptions s17_p16_ge1.
Print Assumptions s17_p16_eq_p2.
Print Assumptions s17_L_ge1.
Print Assumptions s17_sumf_mono.
Print Assumptions s17_sumf_scalar.
Print Assumptions s17_sumf0_mono.
Print Assumptions s17_sumf0_scalarR.
Print Assumptions s17_sumf_p2sum.
Print Assumptions s17_p2sum_eq.
Print Assumptions s17_sumf0_geo.
Print Assumptions s17_geo_id.
Print Assumptions s17_summand_le.
Print Assumptions s17_kick_cap_Prop.
Print Assumptions hya_sigma17_mult2.
Print Assumptions hya_sigma17_mult16.
Print Assumptions s17_wfac_le_8D.
Print Assumptions hya_sigma17_bbp_cap.
Print Assumptions s17_A20_bracket.
Print Assumptions hya_sigma17_witness_family_kill.
Print Assumptions s17_witness_62of25.
Print Assumptions s17_witness_band2.
Print Assumptions s17_witness_5of3.
Print Assumptions s17_bbp_M1_val.
Print Assumptions s17_band_raise.
Print Assumptions hya_sigma17_band3_cond.
Print Assumptions hya_sigma17_band17_cond.
Print Assumptions hya_sigma17_band_ge3_cond.
Print Assumptions hya_sigma17_bbpwin_cond.
