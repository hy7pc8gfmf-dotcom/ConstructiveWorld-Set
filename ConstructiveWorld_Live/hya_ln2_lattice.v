(* ================================================================================================================================ *)
(* Mission.  Lattice axis face for the ln2 degenerate family: the sigma_2 = 2 tier. The lattice point L_n = lcm(1..n) is the cost   *)
(*           carrier of kick integrality: every kick index j in [1,n] must divide the common denominator, and L_n is the least such *)
(*           (universal property via N.lcm_least). This file casts the axis statement faces, proves the unconditional divisibility  *)
(*           core, proves the supply-form composite (any common denominator D <= 2^(2n) gives M^D_n < 2^(3n)), and runs the in-file *)
(*           divisibility battery (vm_compute per sample, designed-red negatives). The full face L_n <= 2^(2n) for all n is NOT     *)
(*           proven here: it is the analytic face (Chebyshev-type psi bound route, decomp.md section 4 Yi-1, intuition-literature   *)
(*           tag); it rides as a statement face plus per-sample readings only. A conditional 16^n band is derived from the open     *)
(*           doubling divisibility face inside a Section (the prereg downgrade rule allowed shrinking it to face-only; the          *)
(*           derivation landed, so the Section stands, honestly tagged).                                                            *)
(* Dependencies.  Rocq Stdlib (NArith, Lia) + C0_SetOrderQ (BoolEq, NleS, NltS, NeqS carriers) + hya_ln2_sigma (consumption ONLY:   *)
(*                p2, ln2_L, ln2_M, ln2_sumf, ln2_psum, ln2_p2_* helpers, ln2_L_ge1, nleS_elim, nltS_of_lt, hya_ln2_lattice2_face,  *)
(*                hya_ln2_sigma3_face, hya_ln2_sigma3_cond). ZERO modification to any consumed file; this file lives outside the    *)
(*                LIVE tree.                                                                                                        *)
(* References.  SHARED-BRIEF-PI-NORM-(dated).md sections 3-4 (E-a and program axes); wave-red32-005/decomp.md sections 2.2 Q2, 2.3 *)
(*              item 2 and section 4 Yi-1 (the lattice tier as the divisibility cost face; the attack route volume);                *)
(*              wave-red32-005/verdict.md section 4.3 item 1 (the unconditional-supply gap this file supplies around);              *)
(*              hya_ln2_sigma.v lines 269-303 (the lattice2 face this file attacks); prereg-axis1-red32-008.json (md5               *)
(*              20d33f99f140dc109a41a6085f21889d, written before this file).  SETCI-RSI-LN2V2-001 landing wave brief                *)
(*              SHARED-BRIEF-LN2V2-(dated).md (landing date (dated)).                                                           *)
(* Constructivity.  Zero axioms, zero leaves open, zero classical imports. The only conditional content is the Section local premise hdoub  *)
(*                  (the doubling divisibility face, open on disk by design): it appears in the final type of hya_ln2_band16_cond,  *)
(*                  never as an axiom. Every theorem carries an explicit tag: [unconditional], [CONDITIONAL - Section carrier],     *)
(*                  [witness - battery], or [reading - battery]. E-a anchor: nothing here proves normality of ln2 or pi; R4/R5      *)
(*                  walls untouched; battery readings are reading-level and never promoted.                                         *)
(* Build.  coqc -q -native-compiler no -bytecode-compiler yes -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ ConstructiveWorld_Live   *)
(*         "" hya_ln2_lattice.v.                                                                                                    *)
(* ================================================================================================================================ *)

From Stdlib Require Import NArith Lia.
Require Import C0_SetOrderQ.
Require Import hya_ln2_sigma.

(* -- *)
(* 1. N-divisibility Set carrier (house BoolEq idiom, C0_SetOrderQ:93-103)   *)
(* -- *)

(* NdivS a b : Set  mirrors  a | b  through (b mod a = 0) as a boolean face *)
Definition NdivS (a b : N) : Set := BoolEq (N.eqb (b mod a) 0) true.

(* [unconditional] carrier eliminations and introductions *)
Lemma ndivS_elim : forall a b : N, NdivS a b -> (b mod a = 0)%N.
Proof.
  intros a b H. unfold NdivS in H.
  destruct (N.eqb (b mod a) 0) eqn:E.
  - apply N.eqb_eq. exact E.
  - inversion H.
Defined.

Lemma ndivS_intro : forall a b : N, (b mod a = 0)%N -> NdivS a b.
Proof.
  intros a b H. unfold NdivS. rewrite H. exact (booleq_refl true).
Defined.

Lemma neqS_intro : forall x y : N, x = y -> NeqS x y.
Proof.
  intros x y H. unfold NeqS. rewrite H. rewrite N.eqb_refl.
  exact (booleq_refl true).
Defined.

Lemma neqS_elim : forall x y : N, NeqS x y -> x = y.
Proof.
  intros x y H. unfold NeqS in H.
  destruct (N.eqb x y) eqn:E.
  - apply N.eqb_eq. exact E.
  - inversion H.
Defined.

(* [unconditional] produce an NleS face from Prop order (sigma idiom) *)
Lemma nleS_of_le : forall x y : N, (x <= y)%N -> NleS x y.
Proof.
  intros x y Hle. unfold NleS. destruct (N.leb x y) eqn:E.
  - exact (booleq_refl true).
  - apply N.leb_gt in E. lia.
Defined.

(* -- *)
(* 2. divide <-> mod bridges (no stdlib N.divide_mod face; cast here)        *)
(* -- *)

(* [unconditional] (a | b) -> a <> 0 -> b mod a = 0 *)
Lemma hya_divide_mod0 : forall a b : N, (a | b)%N -> (a <> 0)%N -> (b mod a = 0)%N.
Proof.
  intros a b [q HQ] Ha. rewrite HQ.
  assert (Hq : ((q * a) / a = q)%N) by (apply N.div_mul; exact Ha).
  pose proof (N.div_mod (q * a) a Ha) as Hdm.
  rewrite Hq in Hdm. rewrite (N.mul_comm a q) in Hdm.
  lia.
Defined.

(* [unconditional] a <> 0 -> b mod a = 0 -> (a | b) *)
Lemma hya_mod0_divide : forall a b : N, (a <> 0)%N -> (b mod a = 0)%N -> (a | b)%N.
Proof.
  intros a b Ha Hm. exists (b / a)%N.
  pose proof (N.div_mod b a Ha) as Hdm.
  rewrite Hm, N.add_0_r in Hdm.
  rewrite N.mul_comm in Hdm. exact Hdm.
Defined.

(* [unconditional] (x | y) -> y <> 0 -> x <= y *)
Lemma hya_divide_le : forall x y : N, (x | y)%N -> (y <> 0)%N -> (x <= y)%N.
Proof.
  intros x y [q HQ] Hy. rewrite HQ.
  destruct q as [|q'].
  - rewrite N.mul_0_l in HQ. lia.
  - apply N.le_trans with (1 * x)%N.
    + rewrite N.mul_1_l. apply N.le_refl.
    + apply N.mul_le_mono_r. lia.
Defined.

(* [unconditional] product of nonzero N is nonzero (structural, N) *)
Lemma hya_mul_neq0 : forall a b : N, (a <> 0)%N -> (b <> 0)%N -> (a * b <> 0)%N.
Proof.
  intros a b Ha Hb Hprod.
  destruct a as [|]; [apply Ha; reflexivity |].
  destruct b as [|]; [apply Hb; reflexivity |].
  simpl in Hprod. discriminate Hprod.
Defined.

(* [unconditional] positive nat injects to nonzero N (constructor form) *)
Lemma hya_natpos_neq0 : forall b : nat, (1 <= b)%nat -> (N.of_nat b <> 0)%N.
Proof.
  intros b Hb H0.
  destruct b as [|b'].
  { lia. }
  change (N.of_nat (S b')) with (N.pos (Pos.of_succ_nat b')) in H0.
  discriminate H0.
Defined.

(* [unconditional] lcm of positive factors stays under the product *)
Lemma hya_lcm_le_mul_pos : forall a b : N, (1 <= a)%N -> (1 <= b)%N ->
  (N.lcm a b <= a * b)%N.
Proof.
  intros a b Ha Hb.
  assert (Hdiv : (N.lcm a b | a * b)%N).
  { apply (proj2 (N.lcm_divide_iff a b (a * b))).
    split.
    - apply (N.divide_mul_l a a b). apply N.divide_refl.
    - rewrite (N.mul_comm a b). apply (N.divide_mul_l b b a).
      apply N.divide_refl. }
  apply hya_divide_le.
  - exact Hdiv.
  - apply hya_mul_neq0; lia.
Defined.

(* [unconditional] every nat splits even or odd (two lines, no stdlib face) *)
Lemma hya_parity : forall n : nat,
  (exists m : nat, n = (2 * m)%nat) \/ (exists m : nat, n = (2 * m + 1)%nat).
Proof.
  induction n as [|n IH].
  - left. exists 0%nat. lia.
  - destruct IH as [[m Hm]|[m Hm]].
    + right. exists m. rewrite Hm. lia.
    + left. exists (S m). rewrite Hm. lia.
Defined.

(* [unconditional] S(2m) stays under 2^(2m+4): the odd-step slack lemma *)
Lemma hya_small_le_pow2 : forall m : nat, (N.of_nat (S (2 * m)) <= p2 (2 * m + 4))%N.
Proof.
  induction m as [|m IH].
  - change (N.of_nat (S (2 * 0))) with 1%N.
    change (2 * 0 + 4)%nat with 4%nat.
    change (p2 4) with 16%N.
    lia.
  - replace (S (2 * S m))%nat with ((S (2 * m)) + 2)%nat by lia.
    apply N.le_trans with ((p2 (2 * m + 4) + 2)%N).
    { rewrite Nat2N.inj_add.
      apply (proj1 (N.add_le_mono_r (N.of_nat (S (2 * m))) (p2 (2 * m + 4)) 2)).
      exact IH. }
    { apply N.le_trans with (p2 (2 * m + 5))%N.
      { replace (2 * m + 5)%nat with (S (S (2 * m + 3)))%nat by lia.
        replace (2 * m + 4)%nat with (S (2 * m + 3))%nat by lia.
        rewrite ln2_p2_succ. rewrite ln2_p2_succ. rewrite ln2_p2_succ.
        pose proof (ln2_p2_ge1 (2 * m + 3)). lia. }
      { apply ln2_p2_le. lia. } }
Defined.

(* -- *)
(* 3. The binomial mirror (Pascal recursion, nat) and its 2^n bound          *)
(* -- *)

Fixpoint hya_binom (n k : nat) : nat :=
  match n, k with
  | _, O => 1
  | O, S _ => 0
  | S n', S k' => hya_binom n' k' + hya_binom n' (S k')
  end.

(* [unconditional] every row entry is positive inside the triangle *)
Lemma hya_binom_pos : forall n k : nat, (k <= n)%nat -> (1 <= hya_binom n k)%nat.
Proof.
  induction n as [|n IH]; intros k Hk.
  - assert (Hk0 : k = 0%nat) by lia. subst k. cbn [hya_binom]. lia.
  - destruct k as [|k].
    + cbn [hya_binom]. lia.
    + cbn [hya_binom].
      assert (H1 : (1 <= hya_binom n k)%nat) by (apply IH; lia).
      lia.
Defined.

(* [unconditional] the central binomial bound C(n,k) <= 2^n *)
Lemma hya_binom_le_p2 : forall n k : nat, (N.of_nat (hya_binom n k) <= p2 n)%N.
Proof.
  induction n as [|n IH]; intro k.
  - destruct k as [|k].
    + change (N.of_nat (hya_binom 0 0)) with 1%N.
      change (p2 0) with 1%N.
      lia.
    + change (N.of_nat (hya_binom 0 (S k))) with 0%N.
      change (p2 0) with 1%N.
      lia.
  - destruct k as [|k].
    + cbn [hya_binom]. pose proof (ln2_p2_ge1 (S n)). lia.
    + cbn [hya_binom]. rewrite Nat2N.inj_add. rewrite ln2_p2_succ.
      pose proof (IH k). pose proof (IH (S k)). lia.
Defined.

(* -- *)
(* 4. Divisibility core of the lattice axis [unconditional]                  *)
(*    (the definitional cost face: every kick index divides the point)       *)
(* -- *)

Definition hya_ln2_kickdiv_face : Set :=
  forall n j : nat, (1 <= j <= n)%nat -> (N.of_nat j | ln2_L n)%N.

(* [unconditional] every kick index j in [1,n] divides the lattice point *)
Lemma hya_ln2_kickdiv_Prop : hya_ln2_kickdiv_face.
Proof.
  intro n. induction n as [|n IH]; intros j [H1 H2].
  - lia.
  - assert (Hjn : (j <= n)%nat \/ j = (S n)%nat) by lia.
    destruct Hjn as [Hjn | Hj].
    + apply N.divide_trans with (ln2_L n)%N.
      * apply IH. lia.
      * cbn [ln2_L]. apply N.divide_lcm_l.
    + subst j. cbn [ln2_L]. apply N.divide_lcm_r.
Defined.

Theorem hya_ln2_kickdiv : forall n j : nat, (1 <= j <= n)%nat ->
  NdivS (N.of_nat j) (ln2_L n).
Proof.
  intros n j H. apply ndivS_intro. apply hya_divide_mod0.
  - apply hya_ln2_kickdiv_Prop. exact H.
  - lia.
Defined.

(* [unconditional] the cost face: L_n divides every common multiple of      *)
(* [1,n] (lcm_least route) - the lattice point is the least forced          *)
(* denominator, which is exactly where the +2 sigma cost of the kicks       *)
(* comes from (decomp.md 2.3).                                              *)
Lemma hya_ln2_cost_Prop : forall n : nat, forall M : N,
  (forall j : nat, (1 <= j <= n)%nat -> (N.of_nat j | M)%N) -> (ln2_L n | M)%N.
Proof.
  intro n. induction n as [|n IH]; intros M Hcm.
  - cbn [ln2_L]. exists M%N. rewrite N.mul_1_r. reflexivity.
  - cbn [ln2_L]. apply N.lcm_least.
    + apply IH. intros j Hj. apply Hcm. lia.
    + apply Hcm. lia.
Defined.

Theorem hya_ln2_cost : forall n : nat, forall M : N,
  (forall j : nat, (1 <= j <= n)%nat -> (N.of_nat j | M)%N) ->
  NdivS (ln2_L n) M.
Proof.
  intros n M Hcm. apply ndivS_intro. apply hya_divide_mod0.
  - apply hya_ln2_cost_Prop. exact Hcm.
  - pose proof (ln2_L_ge1 n). lia.
Defined.

(* [unconditional] exact-division face: the kick ledger (L_n / j) * j = L_n *)
Theorem hya_ln2_divexact : forall n j : nat, (1 <= j <= n)%nat ->
  NeqS ((ln2_L n / N.of_nat j) * N.of_nat j) (ln2_L n).
Proof.
  intros n j H. apply neqS_intro.
  pose proof (hya_ln2_kickdiv_Prop n j H) as Hd.
  destruct Hd as [q HQ].
  rewrite HQ.
  assert (Hj0 : (N.of_nat j <> 0)%N) by lia.
  rewrite (N.div_mul q (N.of_nat j) Hj0).
  reflexivity.
Defined.

(* -- *)
(* 5. Supply-form composite [unconditional]: divisibility + D <= 2^(2n)      *)
(*    gives the sigma = 3 composite without hlat2 (pure implication)         *)
(* -- *)

(* the kick sum carried by an arbitrary common denominator D *)
Definition ln2_MD (D : N) (n : nat) : N :=
  ln2_sumf (fun j => ((D / N.of_nat j) * p2 (n - j))%N) n.

(* [unconditional] D = L_n collapses MD to the sigma-file kick sum *)
Lemma hya_ln2_MD_L_eq : forall n : nat, ln2_MD (ln2_L n) n = ln2_M n.
Proof.
  intro n. unfold ln2_MD, ln2_M. reflexivity.
Defined.

(* [unconditional] pointwise absorption for any denominator D *)
Lemma hya_ln2_summand_leD : forall (n j : nat) (D : N), (1 <= j)%nat ->
  ((D / N.of_nat j) * p2 (n - j) <= D * p2 (n - j))%N.
Proof.
  intros n j D Hj. apply N.mul_le_mono_r.
  assert (Hdiv : ((N.of_nat j) * (D / N.of_nat j) <= D)%N)
    by apply N.Div0.mul_div_le.
  assert (Hstep : ((D / N.of_nat j) <= (N.of_nat j) * (D / N.of_nat j))%N).
  { apply N.le_trans with (1 * (D / N.of_nat j))%N.
    - rewrite N.mul_1_l. apply N.le_refl.
    - apply N.mul_le_mono_r. lia. }
  apply N.le_trans with ((N.of_nat j) * (D / N.of_nat j))%N.
  - exact Hstep.
  - exact Hdiv.
Defined.

(* [unconditional] generalized kick cap: M^D_n < D * 2^n for any D >= 1     *)
(* (proof mirrors hya_ln2_sigma.v ln2_kick_cap_Prop with D in place of L_n) *)
Lemma hya_ln2_kickcapD_Prop : forall n : nat, forall D : N, (1 <= D)%N ->
  (ln2_MD D n < D * p2 n)%N.
Proof.
  intro n. intros D HD. unfold ln2_MD.
  assert (Hmono : (ln2_sumf (fun j => (D / N.of_nat j) * p2 (n - j)) n
                   <= ln2_sumf (fun j => D * p2 (n - j)) n)%N).
  { apply ln2_sumf_mono. intros j H1 H2. apply hya_ln2_summand_leD. lia. }
  assert (Hscalar : (ln2_sumf (fun j => D * p2 (n - j)) n
                     = D * ln2_sumf (fun j => p2 (n - j)) n)%N)
    by apply ln2_sumf_scalar.
  assert (Hpsum : (ln2_sumf (fun j => p2 (n - j)) n = ln2_psum n n)%N)
    by apply ln2_sumf_psum.
  assert (Hgeo : (ln2_psum n n = p2 n - 1)%N).
  { rewrite (ln2_psum_eq n n) by lia.
    replace (n - n)%nat with 0%nat by lia.
    rewrite ln2_p2_0. reflexivity. }
  rewrite Hscalar, Hpsum, Hgeo in Hmono.
  assert (Hst : (p2 n - 1 < p2 n)%N) by (pose proof (ln2_p2_ge1 n); lia).
  assert (HD0 : (0 < D)%N) by lia.
  apply N.le_lt_trans with (D * (p2 n - 1))%N.
  - exact Hmono.
  - exact (proj1 (N.mul_lt_mono_pos_l D (p2 n - 1) (p2 n) HD0) Hst).
Defined.

(* [unconditional] THE AXIS THESIS as a pure implication: kick divisibility *)
(* plus the 2^(2n) supply forces the sigma = 3 composite (hlat2-free; the   *)
(* supply premise is exactly the lattice tier, carried in the type)         *)
Theorem hya_ln2_sigma3_supply : forall n : nat, forall D : N, (1 <= D)%N ->
  (forall j : nat, (1 <= j <= n)%nat -> (N.of_nat j | D)%N) ->
  NleS D (p2 (2 * n)) -> NltS (ln2_MD D n) (p2 (3 * n)).
Proof.
  intros n D HD Hdiv Hlat.
  apply nltS_of_lt.
  apply N.lt_le_trans with (D * p2 n)%N.
  - apply hya_ln2_kickcapD_Prop. exact HD.
  - replace (3 * n)%nat with ((2 * n) + n)%nat by lia.
    rewrite ln2_p2_add.
    apply N.mul_le_mono_r.
    apply nleS_elim. exact Hlat.
Defined.

(* -- *)
(* 6. Axis statement faces (Definitions; honest open status)                 *)
(* -- *)

(* the sigma_2 = 2 target face: alias of the sigma-file carrier face        *)
(* (hya_ln2_sigma.v:270-271); NOT proven in this file - analytic face       *)
Definition hya_ln2_lattice2_axis_face : Set := hya_ln2_lattice2_face.

(* [unconditional] the axis feeds the sigma composite verbatim              *)
Lemma hya_ln2_sigma3_of_lattice2 : hya_ln2_lattice2_face -> hya_ln2_sigma3_face.
Proof. exact hya_ln2_sigma3_cond. Defined.

(* the doubling divisibility face: L_(2n) | C(2n,n) * L_n.  TRUE per the    *)
(* classical Legendre/Kummer reading of the central binomial coefficient,   *)
(* but that reading needs prime-adic machinery beyond this file's stdlib    *)
(* scope; NOT proven here - statement face only, with battery readings      *)
(* (decomp.md Yi-1 analytic-face registration, honest).                     *)
Definition hya_ln2_doub_face : Set :=
  forall n : nat, NdivS (ln2_L (2 * n)) (N.of_nat (hya_binom (2 * n) n) * ln2_L n).

(* -- *)
(* 7. Conditional tier: the 16^n band from the doubling face                 *)
(*    [CONDITIONAL - Section carrier]                                       *)
(* -- *)

Section HyaLn2DoubBand.

(* CONDITIONAL carrier (registered Section-premise exception): hdoub is the *)
(* open doubling divisibility face; it appears in the final types below,    *)
(* never as an axiom.                                                       *)
Hypothesis hdoub : hya_ln2_doub_face.

(* [CONDITIONAL - Section carrier] the doubling step as an inequality *)
Lemma hya_doub_step_le : forall m : nat,
  (ln2_L (2 * m) <= N.of_nat (hya_binom (2 * m) m) * ln2_L m)%N.
Proof.
  intro m. apply hya_divide_le.
  - apply hya_mod0_divide.
    + pose proof (ln2_L_ge1 (2 * m)). lia.
    + apply ndivS_elim. apply hdoub.
  - apply hya_mul_neq0.
    + apply hya_natpos_neq0. apply hya_binom_pos. lia.
    + pose proof (ln2_L_ge1 m). lia.
Defined.

(* [CONDITIONAL - Section carrier] band by bound: L_n <= 2^(4n) for n <= B *)
Lemma hya_band_by_bound : forall B : nat, forall n : nat,
  (n <= B)%nat -> (ln2_L n <= p2 (4 * n))%N.
Proof.
  induction B as [|B IH]; intros n Hn.
  - replace n with 0%nat by lia.
    change (ln2_L 0) with 1%N.
    change (4 * 0)%nat with 0%nat.
    change (p2 0) with 1%N.
    lia.
  - destruct n as [|[|n]].
    + change (ln2_L 0) with 1%N.
      change (4 * 0)%nat with 0%nat.
      change (p2 0) with 1%N.
      lia.
    + change (ln2_L 1) with 1%N.
      change (4 * 1)%nat with 4%nat.
      change (p2 4) with 16%N.
      lia.
    + destruct (hya_parity (S (S n))) as [[m Hm]|[m Hm]]; rewrite Hm.
      * (* even case: L(2m) <= C(2m,m) * L(m) <= 2^(2m) * 2^(4m) = 2^(6m) <= 2^(8m) *)
        apply N.le_trans with (N.of_nat (hya_binom (2 * m) m) * ln2_L m)%N.
        { apply hya_doub_step_le. }
        { apply N.le_trans with (p2 (2 * m) * ln2_L m)%N.
          { apply N.mul_le_mono_r. apply hya_binom_le_p2. }
          { apply N.le_trans with (p2 (2 * m) * p2 (4 * m))%N.
            { apply N.mul_le_mono_l. apply IH. lia. }
            { apply N.le_trans with (p2 ((2 * m) + (4 * m)))%N.
              { rewrite ln2_p2_add. apply N.le_refl. }
              { apply ln2_p2_le. lia. } } } }
      * (* odd case: L(2m+1) = lcm(L(2m), 2m+1) <= L(2m) * (2m+1) through the   *)
        (* doub chain: 2^(2m) * 2^(4m) * 2^(2m+4) = 2^(8m+4) = 2^(4(2m+1))     *)
        replace (2 * m + 1)%nat with (S (2 * m))%nat by lia.
        cbn [ln2_L].
        apply N.le_trans with (ln2_L (2 * m) * N.of_nat (S (2 * m)))%N.
        { apply hya_lcm_le_mul_pos.
          - pose proof (ln2_L_ge1 (2 * m)). lia.
          - lia. }
        { apply N.le_trans with (N.of_nat (hya_binom (2 * m) m) * ln2_L m
                                 * N.of_nat (S (2 * m)))%N.
          { apply (N.mul_le_mono_r (ln2_L (2 * m))
                     (N.of_nat (hya_binom (2 * m) m) * ln2_L m)%N
                     (N.of_nat (S (2 * m)))).
            apply hya_doub_step_le. }
          { apply N.le_trans with (p2 (2 * m) * ln2_L m * N.of_nat (S (2 * m)))%N.
            { apply (N.mul_le_mono_r (N.of_nat (hya_binom (2 * m) m) * ln2_L m)%N
                       (p2 (2 * m) * ln2_L m)%N (N.of_nat (S (2 * m)))).
              apply (N.mul_le_mono_r (N.of_nat (hya_binom (2 * m) m))
                       (p2 (2 * m)) (ln2_L m)).
              apply hya_binom_le_p2. }
            { apply N.le_trans with (p2 (2 * m) * p2 (4 * m) * N.of_nat (S (2 * m)))%N.
              { apply (N.mul_le_mono_r (p2 (2 * m) * ln2_L m)%N
                         (p2 (2 * m) * p2 (4 * m))%N (N.of_nat (S (2 * m)))).
                apply (N.mul_le_mono_l (ln2_L m) (p2 (4 * m)) (p2 (2 * m))).
                apply IH. lia. }
              { apply N.le_trans with (p2 ((2 * m) + (4 * m)) * N.of_nat (S (2 * m)))%N.
                { pose proof (ln2_p2_add (2 * m) (4 * m)) as Hadd.
                  rewrite <- Hadd. apply N.le_refl. }
                { apply N.le_trans with (p2 ((2 * m) + (4 * m)) * p2 (2 * m + 4))%N.
                  { apply (N.mul_le_mono_l (N.of_nat (S (2 * m))) (p2 (2 * m + 4))
                             (p2 ((2 * m) + (4 * m)))).
                    apply hya_small_le_pow2. }
                  { pose proof (ln2_p2_add ((2 * m) + (4 * m)) (2 * m + 4)) as Hadd2.
                    rewrite <- Hadd2.
                    apply ln2_p2_le. lia. } } } } } }
Defined.

(* [CONDITIONAL - Section carrier] the 16^n band from the doubling face:    *)
(* the full 2^(2n) target stays open on disk (analytic face); this band is  *)
(* the honest conditional corollary of the open doubling supply.            *)
Theorem hya_ln2_band16_cond : forall n : nat, NleS (ln2_L n) (p2 (4 * n)).
Proof.
  intro n. apply nleS_of_le.
  assert (Hnn : (n <= n)%nat) by lia.
  apply (hya_band_by_bound n n Hnn).
Defined.

End HyaLn2DoubBand.

(* -- *)
(* 8. Divisibility battery [witness/reading - vm_compute per sample]         *)
(*    positives: 33 legs; negatives (designed red): 4 legs >= 2              *)
(* -- *)

(* bounded divisibility checker: hya_divb n n = true iff every j in [1,n]   *)
(* divides L_n *)
Fixpoint hya_divb (n j : nat) : bool :=
  match j with
  | O => true
  | S j' => andb (N.eqb (ln2_L n mod N.of_nat (S j')) 0) (hya_divb n j')
  end.

(* [witness - battery] kick-divisibility positives *)
Lemma hya_bat_div_pos_03 : hya_divb 3 3 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_div_pos_05 : hya_divb 5 5 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_div_pos_08 : hya_divb 8 8 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_div_pos_13 : hya_divb 13 13 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_div_pos_21 : hya_divb 21 21 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_div_pos_32 : hya_divb 32 32 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_div_pos_47 : hya_divb 47 47 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_div_pos_64 : hya_divb 64 64 = true.
Proof. vm_compute. reflexivity. Qed.

(* [reading - battery] lattice-band readings L_n <= 2^(2n), reading-level   *)
(* only (the full face stays open; these never promote) *)
Lemma hya_bat_lat_pos_05 : NleS (ln2_L 5) (p2 (2 * 5)).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_lat_pos_08 : NleS (ln2_L 8) (p2 (2 * 8)).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_lat_pos_13 : NleS (ln2_L 13) (p2 (2 * 13)).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_lat_pos_21 : NleS (ln2_L 21) (p2 (2 * 21)).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_lat_pos_32 : NleS (ln2_L 32) (p2 (2 * 32)).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_lat_pos_47 : NleS (ln2_L 47) (p2 (2 * 47)).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_lat_pos_64 : NleS (ln2_L 64) (p2 (2 * 64)).
Proof. vm_compute. reflexivity. Qed.

(* [reading - battery] exact-division readings (L_n / j) * j = L_n *)
Lemma hya_bat_dex_n08_j03 : NeqS ((ln2_L 8 / 3) * 3) (ln2_L 8).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_dex_n13_j05 : NeqS ((ln2_L 13 / 5) * 5) (ln2_L 13).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_dex_n21_j07 : NeqS ((ln2_L 21 / 7) * 7) (ln2_L 21).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_dex_n32_j12 : NeqS ((ln2_L 32 / 12) * 12) (ln2_L 32).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_dex_n64_j21 : NeqS ((ln2_L 64 / 21) * 21) (ln2_L 64).
Proof. vm_compute. reflexivity. Qed.

(* [reading - battery] composite readings M^L_n < 2^(3n) (sigma = 3 face at *)
(* sample n, computed through the arbitrary-denominator carrier MD) *)
Lemma hya_bat_comp_pos_13 : NltS (ln2_MD (ln2_L 13) 13) (p2 (3 * 13)).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_comp_pos_32 : NltS (ln2_MD (ln2_L 32) 32) (p2 (3 * 32)).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_comp_pos_64 : NltS (ln2_MD (ln2_L 64) 64) (p2 (3 * 64)).
Proof. vm_compute. reflexivity. Qed.

(* [reading - battery] doubling-face readings L_(2n) | C(2n,n) * L_n        *)
(* (open face; readings only, never promoted) *)
Lemma hya_bat_doub_pos_01 : NdivS (ln2_L 2) (N.of_nat (hya_binom 2 1) * ln2_L 1).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_doub_pos_02 : NdivS (ln2_L 4) (N.of_nat (hya_binom 4 2) * ln2_L 2).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_doub_pos_03 : NdivS (ln2_L 6) (N.of_nat (hya_binom 6 3) * ln2_L 3).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_doub_pos_04 : NdivS (ln2_L 8) (N.of_nat (hya_binom 8 4) * ln2_L 4).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_doub_pos_05 : NdivS (ln2_L 10) (N.of_nat (hya_binom 10 5) * ln2_L 5).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_doub_pos_06 : NdivS (ln2_L 12) (N.of_nat (hya_binom 12 6) * ln2_L 6).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_doub_pos_07 : NdivS (ln2_L 14) (N.of_nat (hya_binom 14 7) * ln2_L 7).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_doub_pos_08 : NdivS (ln2_L 16) (N.of_nat (hya_binom 16 8) * ln2_L 8).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_doub_pos_10 : NdivS (ln2_L 20) (N.of_nat (hya_binom 20 10) * ln2_L 10).
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_doub_pos_12 : NdivS (ln2_L 24) (N.of_nat (hya_binom 24 12) * ln2_L 12).
Proof. vm_compute. reflexivity. Qed.

(* [witness - battery] negative controls (designed red): each asserts the   *)
(* computed boolean is false; an unexpected true fails the compile loud     *)
Lemma hya_bat_neg_div04 : N.eqb (ln2_L 4 mod 5) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_neg_sigma2of1 : N.leb (ln2_L 5) (p2 5) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_neg_doubplus1 :
  N.eqb (ln2_L 16 mod (N.of_nat (hya_binom 16 8) * ln2_L 8 + 1)) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma hya_bat_neg_kickdiv09 : N.eqb (ln2_L 8 mod 9) 0 = false.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 9. Assumption census (house pattern: every proof exactly once)            *)
(* -- *)

Print Assumptions ndivS_elim.
Print Assumptions ndivS_intro.
Print Assumptions neqS_intro.
Print Assumptions neqS_elim.
Print Assumptions nleS_of_le.
Print Assumptions hya_divide_mod0.
Print Assumptions hya_mod0_divide.
Print Assumptions hya_divide_le.
Print Assumptions hya_mul_neq0.
Print Assumptions hya_natpos_neq0.
Print Assumptions hya_lcm_le_mul_pos.
Print Assumptions hya_parity.
Print Assumptions hya_small_le_pow2.
Print Assumptions hya_binom_pos.
Print Assumptions hya_binom_le_p2.
Print Assumptions hya_ln2_kickdiv_Prop.
Print Assumptions hya_ln2_kickdiv.
Print Assumptions hya_ln2_cost_Prop.
Print Assumptions hya_ln2_cost.
Print Assumptions hya_ln2_divexact.
Print Assumptions hya_ln2_MD_L_eq.
Print Assumptions hya_ln2_summand_leD.
Print Assumptions hya_ln2_kickcapD_Prop.
Print Assumptions hya_ln2_sigma3_supply.
Print Assumptions hya_ln2_sigma3_of_lattice2.
Print Assumptions hya_doub_step_le.
Print Assumptions hya_band_by_bound.
Print Assumptions hya_ln2_band16_cond.
Print Assumptions hya_bat_div_pos_03.
Print Assumptions hya_bat_div_pos_05.
Print Assumptions hya_bat_div_pos_08.
Print Assumptions hya_bat_div_pos_13.
Print Assumptions hya_bat_div_pos_21.
Print Assumptions hya_bat_div_pos_32.
Print Assumptions hya_bat_div_pos_47.
Print Assumptions hya_bat_div_pos_64.
Print Assumptions hya_bat_lat_pos_05.
Print Assumptions hya_bat_lat_pos_08.
Print Assumptions hya_bat_lat_pos_13.
Print Assumptions hya_bat_lat_pos_21.
Print Assumptions hya_bat_lat_pos_32.
Print Assumptions hya_bat_lat_pos_47.
Print Assumptions hya_bat_lat_pos_64.
Print Assumptions hya_bat_dex_n08_j03.
Print Assumptions hya_bat_dex_n13_j05.
Print Assumptions hya_bat_dex_n21_j07.
Print Assumptions hya_bat_dex_n32_j12.
Print Assumptions hya_bat_dex_n64_j21.
Print Assumptions hya_bat_comp_pos_13.
Print Assumptions hya_bat_comp_pos_32.
Print Assumptions hya_bat_comp_pos_64.
Print Assumptions hya_bat_doub_pos_01.
Print Assumptions hya_bat_doub_pos_02.
Print Assumptions hya_bat_doub_pos_03.
Print Assumptions hya_bat_doub_pos_04.
Print Assumptions hya_bat_doub_pos_05.
Print Assumptions hya_bat_doub_pos_06.
Print Assumptions hya_bat_doub_pos_07.
Print Assumptions hya_bat_doub_pos_08.
Print Assumptions hya_bat_doub_pos_10.
Print Assumptions hya_bat_doub_pos_12.
Print Assumptions hya_bat_neg_div04.
Print Assumptions hya_bat_neg_sigma2of1.
Print Assumptions hya_bat_neg_doubplus1.
Print Assumptions hya_bat_neg_kickdiv09.
