(* Mission. hya_ln2_sigma module (Zeng-side pi-normality return batch (dated)-26).
   Dependencies. the standard library; local modules: C0_SetOrderQ.
   References. pi-norm-campaign return packs (dated)-26 (SETCI-RSI-MINT2-PI-ZENG);
     provenance: pi-red32-005-wave-return-(dated)/.
   Constructivity. scan-clean: no postulate, no left unfinished, no sorry; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        Statement face for the sigma quantity of the ln2          *)
(*                 degenerate family (the R2 shortest-account face of the    *)
(*                 sharpening decomposition): the additive split             *)
(*                 sigma = 1 + 2 + 0 = 3, where the 1 is the base-b=2        *)
(*                 multiplier tier (log2(2^n) = n), the 2 is the lattice     *)
(*                 tier L_n = lcm(1..n) <= 2^(2n), and the 0 is the kick     *)
(*                 magnitude tier (the 1/n kick is absorbed geometrically:   *)
(*                 M_n < L_n * 2^n).  The sigma=3 composite face             *)
(*                 M_n < 2^(3n) rides the lattice tier as a Section          *)
(*                 local premise; the carrier statement types stay in Set.      *)
(*                 Companion refutation pins: sigma=2 dies at n=5            *)
(*                 (M_5 = 1322 >= 2^10) and the 62/25 frontier witness       *)
(*                 M_200 >= 2^496 is carried in Coq (decomp d04 mirror).     *)
(* Dependencies.   Rocq Stdlib (NArith, Lia) + C0_SetOrderQ (NleS/NltS       *)
(*                 Set-level boolean-reflection carriers).                   *)
(* References.     SHARED-BRIEF-PI-NORM-(dated).md section 3 (E-a anchor);  *)
(*                 decomp.md section 2.3 (additive split 3 = 1 + 2 + 0);     *)
(*                 wave-insight/ln2/findings/report.md R2 (sigma 17 vs 3,    *)
(*                 14-notch gap); piu_zz_sigma_decay.v (pi-side slot-17      *)
(*                 statement-face pattern this file mirrors on the ln2       *)
(*                 degenerate family); pn3_bailey_crandall.v:83-99           *)
(*                 (ln2_orbit definition face).                              *)
(* Constructivity. Zero axioms, zero leaves open, zero classical imports; the     *)
(*                 only conditional content is the Section local premise        *)
(*                 hlat2 (the registered Section-carrier exception): it      *)
(*                 appears in the final type of hya_ln2_sigma3_cond, never   *)
(*                 as an axiom.  Every theorem carries an explicit tag:      *)
(*                 [unconditional] or [CONDITIONAL·Section carrier].         *)
(*                 E-a anchor: nothing here proves normality of ln2 or pi;   *)
(*                 the lattice tier L_n <= 2^(2n) is an analytic face        *)
(*                 (Chebyshev-type psi bound route) left unproven on disk    *)
(*                 by design.                                                *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes        *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live "" hya_ln2_sigma.v                 *)
(* ========================================================================= *)

From Stdlib Require Import NArith Lia.
Require Import C0_SetOrderQ.

(* -- *)
(* 1. Definitions (computable over N, indexed on a nat mirror)               *)
(* -- *)

(* p2 k = 2^k over N *)
Definition p2 (k : nat) : N := (2 ^ N.of_nat k)%N.

(* L_n = lcm(1..n), L_0 = 1 *)
Fixpoint ln2_L (n : nat) : N :=
  match n with
  | O => 1%N
  | S m => N.lcm (ln2_L m) (N.of_nat (S m))
  end.

(* finite sum over j = 1..k of f j (the kick sum runs on indices >= 1) *)
Fixpoint ln2_sumf (f : nat -> N) (k : nat) : N :=
  match k with
  | O => 0%N
  | S k' => ln2_sumf f k' + f (S k')
  end.

(* pure geometric partial sum: sum_{j=1..k} 2^(n-j) *)
Fixpoint ln2_psum (n k : nat) : N :=
  match k with
  | O => 0%N
  | S k' => ln2_psum n k' + p2 (n - S k')
  end.

(* M_n = sum_{j=1..n} (L_n / j) * 2^(n-j): the fixed-denominator kick sum *)
Definition ln2_M (n : nat) : N :=
  ln2_sumf (fun j => ((ln2_L n / N.of_nat j) * p2 (n - j))%N) n.

(* -- *)
(* 2. Bridge lemmas between the Set faces and Prop arithmetic               *)
(*    (idioms mirror C0_SetOrderQ:382-415)                                  *)
(* -- *)

(* [unconditional] consume an NleS face into Prop *)
Lemma nleS_elim : forall x y : N, NleS x y -> (x <= y)%N.
Proof.
  intros x y H. apply N.leb_le. destruct H. reflexivity.
Defined.

(* [unconditional] produce an NltS face from Prop strict order *)
Lemma nltS_of_lt : forall x y : N, (x < y)%N -> NltS x y.
Proof.
  intros x y Hlt. unfold NltS. destruct (N.ltb x y) eqn:E.
  - exact (booleq_refl true).
  - apply N.ltb_ge in E. lia.
Defined.

(* -- *)
(* 3. Power lemmas for p2                                                   *)
(* -- *)

(* [unconditional] *)
Lemma ln2_p2_0 : p2 0 = 1%N.
Proof. reflexivity. Defined.

(* [unconditional] *)
Lemma ln2_p2_succ : forall k : nat, p2 (S k) = (2 * p2 k)%N.
Proof.
  intro k. unfold p2. rewrite Nat2N.inj_succ.
  rewrite N.pow_succ_r by apply N.le_0_l. reflexivity.
Defined.

(* [unconditional] *)
Lemma ln2_p2_add : forall a b : nat, p2 (a + b) = (p2 a * p2 b)%N.
Proof.
  intros a b. unfold p2. rewrite Nat2N.inj_add.
  rewrite N.pow_add_r by lia. reflexivity.
Defined.

(* [unconditional] 1 <= p2 k *)
Lemma ln2_p2_ge1 : forall k : nat, (1 <= p2 k)%N.
Proof.
  induction k as [|k IH].
  - rewrite ln2_p2_0. apply N.le_refl.
  - rewrite ln2_p2_succ. lia.
Defined.

(* [unconditional] p2 is monotone in its nat index *)
Lemma ln2_p2_le : forall a b : nat, (a <= b)%nat -> (p2 a <= p2 b)%N.
Proof.
  intros a b. revert b. induction a as [|a IH]; intros b H.
  - rewrite ln2_p2_0. apply N.le_trans with (p2 b)%N.
    + pose proof (ln2_p2_ge1 b). lia.
    + apply N.le_refl.
  - destruct b as [|b]. lia.
    rewrite (ln2_p2_succ a), (ln2_p2_succ b).
    assert (Hle : (p2 a <= p2 b)%N) by (apply IH; lia).
    lia.
Defined.

(* -- *)
(* 4. Lattice tier: L_n >= 1 (positivity from the lcm zero-test)            *)
(* -- *)

(* [unconditional] *)
Lemma ln2_L_ge1 : forall n : nat, (1 <= ln2_L n)%N.
Proof.
  induction n as [|m IH].
  - apply N.le_refl.
  - cbn [ln2_L].
    assert (Hne : (N.lcm (ln2_L m) (N.of_nat (S m)) <> 0)%N).
    { intro Hc. apply N.lcm_eq_0 in Hc. destruct Hc as [Hc|Hc].
      - lia.
      - rewrite Nat2N.inj_succ in Hc. lia. }
    lia.
Defined.

(* -- *)
(* 5. Sum infrastructure                                                    *)
(* -- *)

(* [unconditional] monotone pointwise lifting, index window 1..k *)
Lemma ln2_sumf_mono : forall (f g : nat -> N) (k : nat),
  (forall j, (1 <= j)%nat -> (j <= k)%nat -> (f j <= g j)%N) ->
  (ln2_sumf f k <= ln2_sumf g k)%N.
Proof.
  intros f g k. induction k as [|k' IH]; intros Hpt.
  - apply N.le_refl.
  - cbn [ln2_sumf]. apply N.add_le_mono.
    + apply IH. intros j H1 H2. apply Hpt; lia.
    + apply Hpt; lia.
Defined.

(* [unconditional] scalar factor leaves the sum *)
Lemma ln2_sumf_scalar : forall (c : N) (f : nat -> N) (k : nat),
  ln2_sumf (fun j => (c * f j)%N) k = (c * ln2_sumf f k)%N.
Proof.
  intros c f k. induction k as [|k' IH].
  - cbn [ln2_sumf]. rewrite N.mul_0_r. reflexivity.
  - cbn [ln2_sumf]. rewrite IH, N.mul_add_distr_l. reflexivity.
Defined.

(* [unconditional] the geometric partial sum lives in the generic sum *)
Lemma ln2_sumf_psum : forall n k : nat,
  ln2_sumf (fun j => p2 (n - j)) k = ln2_psum n k.
Proof.
  intros n k. revert n. induction k as [|k' IH]; intro n.
  - reflexivity.
  - cbn [ln2_sumf ln2_psum]. rewrite IH. reflexivity.
Defined.

(* [unconditional] closed form of the geometric partial sum: k <= n gives  *)
(* sum_{j=1..k} 2^(n-j) = 2^n - 2^(n-k)                                    *)
Lemma ln2_psum_eq : forall n k : nat, (k <= n)%nat ->
  ln2_psum n k = (p2 n - p2 (n - k))%N.
Proof.
  intros n k. revert n. induction k as [|k' IHk]; intros n Hle.
  - cbn [ln2_psum]. replace (n - 0)%nat with n%nat by lia.
    rewrite N.sub_diag. reflexivity.
  - cbn [ln2_psum]. rewrite IHk by lia.
    replace (n - k')%nat with (S (n - S k'))%nat by lia.
    rewrite ln2_p2_succ.
    assert (Hmono : (p2 (n - S k') <= p2 n)%N) by (apply ln2_p2_le; lia).
    assert (Hnk : (n - k' <= n)%nat) by lia.
    pose proof (ln2_p2_le (n - k') n Hnk) as H2B.
    replace (n - k')%nat with (S (n - S k'))%nat in H2B by lia.
    rewrite ln2_p2_succ in H2B.
    lia.
Defined.

(* -- *)
(* 6. Kick magnitude tier: sigma_3 contribution = 0 (the 1/n kick is        *)
(*    geometrically absorbed: M_n < L_n * 2^n) -- [unconditional]           *)
(* -- *)

(* [unconditional] pointwise absorption: (L_n / j) <= L_n for j >= 1 *)
Lemma ln2_summand_le : forall (n j : nat), (1 <= j)%nat ->
  ((ln2_L n / N.of_nat j) * p2 (n - j) <= ln2_L n * p2 (n - j))%N.
Proof.
  intros n j Hj. apply N.mul_le_mono_r.
  assert (Hjpos : (0 < N.of_nat j)%N).
  { destruct j as [|j']. lia.
    rewrite Nat2N.inj_succ. apply N.lt_0_succ. }
  assert (Hdiv : ((N.of_nat j) * (ln2_L n / N.of_nat j) <= ln2_L n)%N).
  { apply N.Div0.mul_div_le; lia. }
  assert (Hstep : ((ln2_L n / N.of_nat j) <= (N.of_nat j) * (ln2_L n / N.of_nat j))%N).
  { apply N.le_trans with (1 * (ln2_L n / N.of_nat j))%N.
    - rewrite N.mul_1_l. apply N.le_refl.
    - apply N.mul_le_mono_r. lia. }
  apply N.le_trans with ((N.of_nat j) * (ln2_L n / N.of_nat j))%N.
  - exact Hstep.
  - exact Hdiv.
Defined.

(* [unconditional] the kick cap: M_n < L_n * 2^n *)
Lemma ln2_kick_cap_Prop : forall n : nat, (ln2_M n < ln2_L n * p2 n)%N.
Proof.
  intro n. unfold ln2_M.
  assert (Hmono : (ln2_sumf (fun j => (ln2_L n / N.of_nat j) * p2 (n - j)) n
                   <= ln2_sumf (fun j => ln2_L n * p2 (n - j)) n)%N).
  { apply ln2_sumf_mono. intros j H1 H2. apply ln2_summand_le; lia. }
  assert (Hscalar : (ln2_sumf (fun j => ln2_L n * p2 (n - j)) n
                     = ln2_L n * ln2_sumf (fun j => p2 (n - j)) n)%N)
    by apply ln2_sumf_scalar.
  assert (Hpsum : (ln2_sumf (fun j => p2 (n - j)) n = ln2_psum n n)%N)
    by apply ln2_sumf_psum.
  assert (Hgeo : (ln2_psum n n = p2 n - 1)%N).
  { rewrite (ln2_psum_eq n n) by lia.
    replace (n - n)%nat with 0%nat by lia.
    rewrite ln2_p2_0. reflexivity. }
  rewrite Hscalar, Hpsum, Hgeo in Hmono.
  assert (HL : (0 < ln2_L n)%N) by (pose proof (ln2_L_ge1 n); lia).
  assert (Hst : (p2 n - 1 < p2 n)%N).
  { pose proof (ln2_p2_ge1 n). lia. }
  apply N.le_lt_trans with (ln2_L n * (p2 n - 1))%N.
  - exact Hmono.
  - exact (proj1 (N.mul_lt_mono_pos_l (ln2_L n) (p2 n - 1) (p2 n) HL) Hst).
Defined.

(* -- *)
(* 7. Multiplier tier: sigma_1 = 1 (base b = 2 carries exactly n)           *)
(* -- *)

(* [unconditional] log2(2^n) = n: the multiplier tier exponent is 1*n *)
Lemma hya_ln2_sigma1_mult : forall n : nat, N.log2 (p2 n) = N.of_nat n.
Proof.
  intro n. unfold p2. apply N.log2_pow2. apply N.le_0_l.
Defined.

(* -- *)
(* 8. Statement faces (Set-carried, piu_zz_sigma_decay.v pattern)           *)
(* -- *)

(* lattice tier face: L_n <= 2^(2n) -- the analytic sigma_2 = 2 face *)
Definition hya_ln2_lattice2_face : Set :=
  forall n : nat, NleS (ln2_L n) (p2 (2 * n)).

(* sigma=3 composite face: M_n < 2^(3n) *)
Definition hya_ln2_sigma3_face : Set :=
  forall n : nat, NltS (ln2_M n) (p2 (3 * n)).

(* -- *)
(* 9. Refutation tier: machine witnesses (decomp d06/d04 mirrored in Coq)   *)
(* -- *)

(* [unconditional] sigma=2 band dies at n=5: M_5 = 1322 > 2^10 = 1024 *)
Lemma hya_ln2_witness_sigma2 : NltS (p2 10) (ln2_M 5).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] any band k*3 <= 2 dies at n=3: M_3 = 32 = 2^5 *)
Lemma hya_ln2_witness_5of3 : NleS (p2 5) (ln2_M 3).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] the 62/25 frontier witness: M_200 >= 2^496 *)
Lemma hya_ln2_witness_62of25 : NleS (p2 496) (ln2_M 200).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 10. Section conditional form: sigma=3 from the lattice tier              *)
(* -- *)

Section HyaLn2SigmaFace.

(* CONDITIONAL carrier (registered Section-premise exception): the lattice *)
(* tier sigma_2 = 2, L_n <= 2^(2n), is the analytic face (Chebyshev-type   *)
(* psi bound route).  It is NOT proven here; it rides this local premise      *)
(* verbatim and surfaces in the final type of hya_ln2_sigma3_cond.         *)
Hypothesis hlat2 : hya_ln2_lattice2_face.

(* [CONDITIONAL·Section carrier] sigma = 1 + 2 + 0 = 3 composite face *)
Theorem hya_ln2_sigma3_cond : hya_ln2_sigma3_face.
Proof.
  unfold hya_ln2_sigma3_face. intro n. apply nltS_of_lt.
  apply N.lt_le_trans with (ln2_L n * p2 n)%N.
  - exact (ln2_kick_cap_Prop n).
  - replace (3 * n)%nat with (2 * n + n)%nat by lia.
    rewrite ln2_p2_add.
    apply N.mul_le_mono_r.
    apply nleS_elim. exact (hlat2 n).
Defined.

End HyaLn2SigmaFace.

(* -- *)
(* 11. Assumption census (house abl9 pattern)                               *)
(* -- *)

Print Assumptions nleS_elim.
Print Assumptions nltS_of_lt.
Print Assumptions ln2_p2_0.
Print Assumptions ln2_p2_succ.
Print Assumptions ln2_p2_add.
Print Assumptions ln2_p2_ge1.
Print Assumptions ln2_p2_le.
Print Assumptions ln2_L_ge1.
Print Assumptions ln2_sumf_mono.
Print Assumptions ln2_sumf_scalar.
Print Assumptions ln2_sumf_psum.
Print Assumptions ln2_psum_eq.
Print Assumptions ln2_summand_le.
Print Assumptions ln2_kick_cap_Prop.
Print Assumptions hya_ln2_sigma1_mult.
Print Assumptions hya_ln2_witness_sigma2.
Print Assumptions hya_ln2_witness_5of3.
Print Assumptions hya_ln2_witness_62of25.
Print Assumptions hya_ln2_sigma3_cond.
