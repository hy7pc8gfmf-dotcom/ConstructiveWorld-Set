(* ===================================================================== References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer with explicit witnesses.
*)
(* piu_v2_l1_shape.v                                                     *)
(* wave-mu-066 / seat s3 (seat C (L1)) / batch SETCI-RSI-MU-066                *)
(*                                                                       *)
(* Mission.  L1 lemma 2-adic interface (R4 row, one-vote-two-eats with   *)
(*   SLOT-B D2), all on the nat/Q constructive carrier, no Reals, no     *)
(*   classical logic, no axiom:                                          *)
(*   (1) Legendre v2((4n)!) = 4n - s2(4n): binary digit sum s2 at nat    *)
(*       recursion level, vm_compute battery;                            *)
(*   (2) mechanical upper bound theorem v2(g_n) <= v2((4n)!): the gcd    *)
(*       2-adic trivial face, carried by a Section Hypothesis divisor    *)
(*       premise (the real g column stays reading-level, never asserted); *)
(*   (3) published reading check theorem 16@500 <= bound (the reading is *)
(*       quoted at read level only, E-a honest anchor);                  *)
(*   (4) L1 2-adic shape CONDITIONAL theorem: IF the linear ladder holds *)
(*       THEN the L1 2-adic shape supplies the slope s = 0.03 face       *)
(*       (exact Q carrier 3#100); 未证主张-layer label on the ladder   *)
(*       假设面, unconditionalization forbidden;                    *)
(*   (5) v2(lcm(1..N)) = floor(log2 N): lcm 2-part structure by nat      *)
(*       induction, plus the conditional lcm-window discipline face for  *)
(*       the odd(g)|lcm route.                                           *)
(*                                                                       *)
(* Material domain (paths-not-contents, read this session):              *)
(*   LIBRE3-VERDICTS-落岸批.md (XREDLAD volume): section 6.4 v2        *)
(*   channel readings L513-515 (12@200, 13 flat@225..400, 15@450,        *)
(*   16@500), section 7 death-vote-2 L540 (linear-ladder death mode,     *)
(*   s=0.03 breaks 7.05 not 7.00), section 9 vote-2 v2 linear            *)
(*   discriminant table L554 (ladder predicts 17/18/19/20 at             *)
(*   550/600/650/700), vote-3 L1 explicit shape L556 (target form        *)
(*   forall n p, prime p -> p <= 4*n -> v_p g_n <= win_p(4n) + 1),       *)
(*   R4 row L1603 (g column three channels + L1 lemma, one-vote-         *)
(*   two-eats with SLOT-B D2, see also L787/L790 D2 debt).               *)
(*                                                                       *)
(* Zero-recompute law.  Rows 550..700 are the LIBRE3 P3-continuation     *)
(*   machine-vote ticket: this wave does not touch them, no row beyond   *)
(*   500 is computed anywhere in this file; only the published 6.4       *)
(*   readings 13@400 and 16@500 enter as nat literals.                   *)
(*                                                                       *)
(* Honest anchors.  The reading v2(g_500) = 16 is read-level (pilot      *)
(*   reading tag) and is never upgraded to a theorem; the linear ladder  *)
(*   is a 未证主张 (linear-ladder 假设面) and enters only as a     *)
(*   Section Hypothesis; the saturation law is a 未证主张 and is not   *)
(*   assumed here.  Conjecture layer and receipt layer are kept in       *)
(*   separate accounts.                                                  *)
(*                                                                       *)
(* Interface.  Set-side definitions s2/vfact/vp2/lcm1N/factx with        *)
(*   vm_compute battery theorems (three same-value shots plus at least   *)
(*   two negative controls per battery, each shot an independent Qed     *)
(*   lemma so any wrong literal fails the compile loudly).  GRADE C      *)
(*   marks computational witnesses, GRADE M marks structural proofs.     *)
(*   No float anywhere: every numeric face is a nat or Q literal.        *)
(*                                                                       *)
(* Dependencies.  Stdlib Arith (PeanoNat), Lia, QArith.QArith_base       *)
(*   (constructive; coqchk 公理面 <none> verified on the probe           *)
(*   probe_stdlib_names.v first).  Nat.fact is absent from this stdlib   *)
(*   strip, so the factorial integer is self-carried as factx.           *)
(*                                                                       *)
(* Build.  coqc -native-compiler no -q                                   *)
(*   -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live  *)
(*   "" -o <wave>/piu_v2_l1_shape.vo s3/piu_v2_l1_shape.v                *)
(* ===================================================================== *)

From Stdlib Require Import Arith Lia QArith.QArith_base.

Local Open Scope nat_scope.

(* --------------------------------------------------------------------- *)
(* 0. Elementary helpers, self-carried where the strip is thin           *)
(* --------------------------------------------------------------------- *)

Lemma nat_strong_ind : forall P : nat -> Prop,
  (forall n, (forall m, m < n -> P m) -> P n) -> forall n, P n.
Proof.
  intros P H n.
  assert (K : forall b m, m < b -> P m).
  { induction b as [|b IHb]; intros m Hm.
    - lia.
    - apply H. intros m' Hm'. apply IHb. lia. }
  apply (K (S n)). lia.
Qed.  (* GRADE: M *)

Lemma le_total : forall x y : nat, x <= y \/ y <= x.
Proof.
  induction x as [|x IH]; intros [|y].
  - left. lia.
  - left. lia.
  - right. lia.
  - destruct (IH y) as [H|H].
    + left. apply (proj1 (Nat.succ_le_mono x y)). exact H.
    + right. apply (proj1 (Nat.succ_le_mono y x)). exact H.
Qed.  (* GRADE: M *)

Lemma le_antisym_own : forall n m, n <= m -> m <= n -> n = m.
Proof.
  induction n as [|n IH]; intros [|m] H1 H2.
  - reflexivity.
  - lia.
  - lia.
  - f_equal. apply IH.
    + apply (proj2 (Nat.succ_le_mono n m)). exact H1.
    + apply (proj2 (Nat.succ_le_mono m n)). exact H2.
Qed.  (* GRADE: M *)

Lemma div_1_l_own : forall n, Nat.divide 1 n.
Proof. intros n. exists n. lia. Qed.

Lemma div_refl_own : forall n, Nat.divide n n.
Proof. intros n. exists 1. lia. Qed.

Lemma div_trans_own : forall a b c,
  Nat.divide a b -> Nat.divide b c -> Nat.divide a c.
Proof.
  intros a b c [p Hp] [q Hq]. exists (q * p).
  rewrite Hq, Hp. apply Nat.mul_assoc.
Qed.  (* GRADE: M *)

Lemma div_into_mul : forall x y, 0 < x -> Nat.divide y (x * y).
Proof. intros x y Hx. exists x. lia. Qed.

Lemma divides_le : forall d n, Nat.divide d n -> 0 < n -> d <= n.
Proof.
  intros d n [c Hc] Hn.
  destruct d as [|d'].
  - lia.
  - destruct c as [|c'].
    + lia.
    + assert (A : S d' * 1 <= S d' * S c') by (apply Nat.mul_le_mono; lia).
      lia.
Qed.  (* GRADE: M *)

Lemma mul_pos : forall x y, 0 < x -> 0 < y -> 0 < x * y.
Proof.
  intros x y Hx Hy. destruct x as [|x']; [lia|]. destruct y as [|y']; [lia|].
  simpl. lia.
Qed.  (* GRADE: M *)

Lemma pow2_neq0 : forall k, 2 ^ k <> 0.
Proof.
  induction k as [|k IH].
  - simpl. lia.
  - destruct (2 ^ k) as [|t] eqn:E2.
    + exfalso. exact (IH eq_refl).
    + rewrite Nat.pow_succ_r by lia. lia.
Qed.  (* GRADE: M *)

Lemma pow_divides : forall p q, p <= q -> Nat.divide (2 ^ p) (2 ^ q).
Proof.
  intros p q H. exists (2 ^ (q - p)).
  assert (Hq : q = p + (q - p)) by lia.
  rewrite Hq at 1. rewrite Nat.pow_add_r.
  rewrite (Nat.mul_comm (2 ^ (q - p)) (2 ^ p)). reflexivity.
Qed.  (* GRADE: M *)

Lemma div2_le : forall n, 2 * Nat.div2 n <= n.
Proof.
  apply (nat_strong_ind (fun n => 2 * Nat.div2 n <= n)).
  intros n IH.
  destruct n as [| [| m]].
  - simpl. lia.
  - simpl. lia.
  - replace (Nat.div2 (S (S m))) with (S (Nat.div2 m)) by reflexivity.
    specialize (IH m ltac:(lia)). lia.
Qed.  (* GRADE: M *)

Lemma div2_half : forall n, Nat.div2 (S n) <= n.
Proof.
  apply (nat_strong_ind (fun n => Nat.div2 (S n) <= n)).
  intros n IH.
  destruct n as [| [| m]].
  - simpl. lia.
  - simpl. lia.
  - replace (Nat.div2 (S (S (S m)))) with (S (Nat.div2 (S m)))
      by reflexivity.
    specialize (IH m ltac:(lia)). lia.
Qed.  (* GRADE: M *)

Lemma div2_lt_self : forall n, 0 < n -> Nat.div2 n < n.
Proof.
  intros n Hn. assert (H2 : 2 * Nat.div2 n <= n) by apply div2_le.
  destruct (Nat.eq_dec (Nat.div2 n) n) as [He|Hd].
  - rewrite He in H2. lia.
  - lia.
Qed.  (* GRADE: M *)

Lemma bit_le1 : forall n, n - 2 * Nat.div2 n <= 1.
Proof.
  apply (nat_strong_ind (fun n => n - 2 * Nat.div2 n <= 1)).
  intros n IH.
  destruct n as [| [| m]].
  - simpl. lia.
  - simpl. lia.
  - replace (Nat.div2 (S (S m))) with (S (Nat.div2 m)) by reflexivity.
    specialize (IH m ltac:(lia)). lia.
Qed.  (* GRADE: M *)

Lemma even_or_odd2 : forall n, exists m, n = 2 * m \/ n = 2 * m + 1.
Proof.
  induction n as [|n IH].
  - exists 0. left. reflexivity.
  - destruct IH as [m [H|H]].
    + exists m. right. lia.
    + exists (S m). left. lia.
Qed.  (* GRADE: M *)

(* factorial integer, self-carried (this stdlib strip has no Nat.fact) *)
Fixpoint factx (n : nat) : nat :=
  match n with
  | O => 1
  | S m => S m * factx m
  end.

Lemma factx_pos : forall n, 0 < factx n.
Proof.
  induction n as [|n IH].
  - simpl. lia.
  - replace (factx (S n)) with (S n * factx n) by reflexivity.
    apply mul_pos; [lia | exact IH].
Qed.  (* GRADE: M *)

(* --------------------------------------------------------------------- *)
(* 1. Binary digit sum s2, nat recursion level (fuel-carried recursion)  *)
(*    s2(0) = 0, s2(n) = (n mod 2) + s2(floor(n/2))                      *)
(* --------------------------------------------------------------------- *)

Fixpoint s2f (k n : nat) : nat :=
  match k with
  | O => O
  | S k' =>
      match n with
      | O => O
      | S n' => (S n' - 2 * Nat.div2 (S n')) + s2f k' (Nat.div2 (S n'))
      end
  end.

Definition s2 (n : nat) : nat := s2f n n.

Lemma s2f_fuel_irrel : forall k1 k2 n,
  n <= k1 -> n <= k2 -> s2f k1 n = s2f k2 n.
Proof.
  induction k1 as [|k1 IH]; intros k2 n H1 H2.
  - destruct n as [|n].
    + destruct k2 as [|k2]; reflexivity.
    + lia.
  - destruct n as [|n'].
    + destruct k2 as [|k2]; reflexivity.
    + destruct k2 as [|k2].
      * lia.
      * replace (s2f (S k1) (S n'))
          with ((S n' - 2 * Nat.div2 (S n')) + s2f k1 (Nat.div2 (S n')))
          by reflexivity.
        replace (s2f (S k2) (S n'))
          with ((S n' - 2 * Nat.div2 (S n')) + s2f k2 (Nat.div2 (S n')))
          by reflexivity.
        f_equal.
        apply IH; assert (Hh : Nat.div2 (S n') <= n') by apply div2_half; lia.
Qed.  (* GRADE: M *)

Lemma s2_step : forall n, 0 < n ->
  s2 n = (n - 2 * Nat.div2 n) + s2 (Nat.div2 n).
Proof.
  intros n Hn. destruct n as [|n']. lia.
  unfold s2.
  assert (Hh : Nat.div2 (S n') <= n') by apply div2_half.
  assert (Hb : Nat.div2 (S n') <= Nat.div2 (S n')) by lia.
  replace (s2f (S n') (S n'))
    with ((S n' - 2 * Nat.div2 (S n')) + s2f n' (Nat.div2 (S n')))
    by reflexivity.
  rewrite (s2f_fuel_irrel n' (Nat.div2 (S n')) (Nat.div2 (S n')) Hh Hb).
  reflexivity.
Qed.  (* GRADE: M *)

Lemma s2f_le : forall k n, s2f k n <= n.
Proof.
  induction k as [|k IH]; intros n.
  - simpl. lia.
  - destruct n as [|n'].
    + simpl. lia.
    + replace (s2f (S k) (S n'))
        with ((S n' - 2 * Nat.div2 (S n')) + s2f k (Nat.div2 (S n')))
        by reflexivity.
      assert (Hbit : S n' - 2 * Nat.div2 (S n') <= 1) by apply bit_le1.
      assert (Hh : Nat.div2 (S n') <= n') by apply div2_half.
      assert (IHd : s2f k (Nat.div2 (S n')) <= Nat.div2 (S n'))
        by (apply IH).
      lia.
Qed.  (* GRADE: M *)

Lemma s2_le : forall n, s2 n <= n.
Proof. intros n. unfold s2. apply s2f_le. Qed.  (* GRADE: M *)

(* --------------------------------------------------------------------- *)
(* 2. vfact: the v2-of-factorial machine with the canonical Legendre     *)
(*    recursion v2(n!) = floor(n/2) + v2(floor(n/2)!)                    *)
(* --------------------------------------------------------------------- *)

Fixpoint vfactf (k n : nat) : nat :=
  match k with
  | O => O
  | S k' =>
      match n with
      | O => O
      | S n' => Nat.div2 (S n') + vfactf k' (Nat.div2 (S n'))
      end
  end.

Definition vfact (n : nat) : nat := vfactf n n.

Lemma vfactf_fuel_irrel : forall k1 k2 n,
  n <= k1 -> n <= k2 -> vfactf k1 n = vfactf k2 n.
Proof.
  induction k1 as [|k1 IH]; intros k2 n H1 H2.
  - destruct n as [|n].
    + destruct k2 as [|k2]; reflexivity.
    + lia.
  - destruct n as [|n'].
    + destruct k2 as [|k2]; reflexivity.
    + destruct k2 as [|k2].
      * lia.
      * replace (vfactf (S k1) (S n'))
          with (Nat.div2 (S n') + vfactf k1 (Nat.div2 (S n')))
          by reflexivity.
        replace (vfactf (S k2) (S n'))
          with (Nat.div2 (S n') + vfactf k2 (Nat.div2 (S n')))
          by reflexivity.
        f_equal.
        apply IH; assert (Hh : Nat.div2 (S n') <= n') by apply div2_half; lia.
Qed.  (* GRADE: M *)

Lemma vfact_step : forall n, 0 < n ->
  vfact n = Nat.div2 n + vfact (Nat.div2 n).
Proof.
  intros n Hn. destruct n as [|n']. lia.
  unfold vfact.
  assert (Hh : Nat.div2 (S n') <= n') by apply div2_half.
  assert (Hb : Nat.div2 (S n') <= Nat.div2 (S n')) by lia.
  replace (vfactf (S n') (S n'))
    with (Nat.div2 (S n') + vfactf n' (Nat.div2 (S n'))) by reflexivity.
  rewrite (vfactf_fuel_irrel n' (Nat.div2 (S n')) (Nat.div2 (S n')) Hh Hb).
  reflexivity.
Qed.  (* GRADE: M *)

Lemma vfact_ge_div2 : forall n, Nat.div2 n <= vfact n.
Proof.
  intros n. destruct n as [|n'].
  - simpl. lia.
  - rewrite vfact_step by lia. lia.
Qed.  (* GRADE: M *)

(* Theorem (1): Legendre v2(n!) = n - s2(n), nat level *)
Theorem legendre : forall n, vfact n = n - s2 n.
Proof.
  apply (nat_strong_ind (fun n => vfact n = n - s2 n)).
  intros n IH.
  destruct n as [|n'].
  - reflexivity.
  - assert (Hn : 0 < S n') by lia.
    rewrite vfact_step by exact Hn.
    rewrite s2_step by exact Hn.
    assert (Hh : Nat.div2 (S n') < S n') by (apply div2_lt_self; exact Hn).
    assert (H2 : 2 * Nat.div2 (S n') <= S n') by apply div2_le.
    assert (Hs : s2 (Nat.div2 (S n')) <= Nat.div2 (S n')) by apply s2_le.
    specialize (IH (Nat.div2 (S n')) Hh).
    rewrite IH. lia.
Qed.  (* GRADE: M *)

(* Legendre at the 4n window argument *)
Lemma legendre_4n : forall n, vfact (4 * n) = 4 * n - s2 (4 * n).
Proof. intros n. apply legendre. Qed.  (* GRADE: M *)

(* battery: three same-value shots at the 4*500 window, independent Qed  *)
(* lemmas, any wrong literal stops the compile (fail-loud)              *)
Lemma battery_legendre_shot1 : vfact (4 * 500) = 1994.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)

Lemma battery_legendre_shot2 : vfactf 5000 (4 * 500) = 1994.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C, oversupplied fuel lane *)

Lemma battery_legendre_shot3 : 4 * 500 - s2 (4 * 500) = 1994.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C, digit-sum lane *)

(* negative controls, at least two per battery *)
Lemma negctl_legendre_1 : vfact 500 <> 1994.
Proof. intro Hc. vm_compute in Hc. discriminate Hc. Qed.  (* GRADE: C *)

Lemma negctl_legendre_2 : s2 7 <> 4.
Proof. intro Hc. vm_compute in Hc. discriminate Hc. Qed.  (* GRADE: C *)

(* (3) published reading check: the reading 16@500 (LIBRE3 6.4, read    *)
(* level, never upgraded) fits under the mechanical Legendre ceiling at *)
(* the 4*500 window                                                     *)
Lemma reading16_within_bound : 16 <= vfact (4 * 500).
Proof.
  assert (A : vfact (4 * 500) = 1994) by (vm_compute; reflexivity).
  rewrite A. lia.
Qed.  (* GRADE: C *)

(* --------------------------------------------------------------------- *)
(* 3. vp2: the 2-adic exponent machine                                   *)
(* --------------------------------------------------------------------- *)

Fixpoint vp2f (k n : nat) : nat :=
  match k with
  | O => O
  | S k' =>
      match n with
      | O => O
      | S n' =>
          match S n' - 2 * Nat.div2 (S n') with
          | O => S (vp2f k' (Nat.div2 (S n')))
          | S _ => O
          end
      end
  end.

Definition vp2 (n : nat) : nat := vp2f n n.

Lemma vp2f_fuel_irrel : forall k1 k2 n,
  n <= k1 -> n <= k2 -> vp2f k1 n = vp2f k2 n.
Proof.
  induction k1 as [|k1 IH]; intros k2 n H1 H2.
  - destruct n as [|n].
    + destruct k2 as [|k2]; reflexivity.
    + lia.
  - destruct n as [|n'].
    + destruct k2 as [|k2]; reflexivity.
    + destruct k2 as [|k2].
      * lia.
      * replace (vp2f (S k1) (S n'))
          with (match S n' - 2 * Nat.div2 (S n') with
                | O => S (vp2f k1 (Nat.div2 (S n')))
                | S _ => O
                end) by reflexivity.
        replace (vp2f (S k2) (S n'))
          with (match S n' - 2 * Nat.div2 (S n') with
                | O => S (vp2f k2 (Nat.div2 (S n')))
                | S _ => O
                end) by reflexivity.
        destruct (S n' - 2 * Nat.div2 (S n')) eqn:Ebit.
        -- change (S (vp2f k1 (Nat.div2 (S n'))) =
                   S (vp2f k2 (Nat.div2 (S n')))).
           f_equal.
           apply IH; assert (Hh : Nat.div2 (S n') <= n')
             by apply div2_half; lia.
        -- reflexivity.
Qed.  (* GRADE: M *)

Lemma vp2_step_eq : forall n, 0 < n ->
  vp2 n = match n - 2 * Nat.div2 n with
          | O => S (vp2 (Nat.div2 n))
          | S _ => O
          end.
Proof.
  intros n Hn. destruct n as [|n']. lia.
  unfold vp2.
  assert (Hh : Nat.div2 (S n') <= n') by apply div2_half.
  assert (Hb : Nat.div2 (S n') <= Nat.div2 (S n')) by lia.
  replace (vp2f (S n') (S n'))
    with (match S n' - 2 * Nat.div2 (S n') with
          | O => S (vp2f n' (Nat.div2 (S n')))
          | S _ => O
          end) by reflexivity.
  rewrite (vp2f_fuel_irrel n' (Nat.div2 (S n')) (Nat.div2 (S n')) Hh Hb).
  reflexivity.
Qed.  (* GRADE: M *)

Lemma vp2_even : forall n, 0 < n -> n - 2 * Nat.div2 n = 0 ->
  vp2 n = S (vp2 (Nat.div2 n)).
Proof.
  intros n Hn Hb. rewrite vp2_step_eq by exact Hn. rewrite Hb. reflexivity.
Qed.  (* GRADE: M *)

Lemma vp2_odd : forall n, 0 < n -> n - 2 * Nat.div2 n = 1 -> vp2 n = 0.
Proof.
  intros n Hn Hb. rewrite vp2_step_eq by exact Hn. rewrite Hb. reflexivity.
Qed.  (* GRADE: M *)

(* fundamental face: 2^(vp2 n) divides n *)
Lemma vp2_fund : forall n, 0 < n -> Nat.divide (2 ^ vp2 n) n.
Proof.
  apply (nat_strong_ind (fun n => 0 < n -> Nat.divide (2 ^ vp2 n) n)).
  intros n IHn Hn.
  destruct (Nat.eq_dec (n - 2 * Nat.div2 n) 0) as [Hb|Hb].
  - assert (H2d : 2 * Nat.div2 n <= n) by apply div2_le.
    assert (He : n = 2 * Nat.div2 n) by lia.
    assert (Hhlt : Nat.div2 n < n) by (apply div2_lt_self; exact Hn).
    destruct (IHn (Nat.div2 n) Hhlt ltac:(lia)) as [w Hw].
    exists w. rewrite (vp2_even n Hn Hb).
    rewrite Nat.pow_succ_r by lia.
    rewrite He at 1. rewrite Hw at 1. lia.
  - assert (Hbl : n - 2 * Nat.div2 n <= 1) by apply bit_le1.
    assert (Hb1 : n - 2 * Nat.div2 n = 1) by lia.
    rewrite (vp2_odd n Hn Hb1). apply div_1_l_own.
Qed.  (* GRADE: M *)

(* upper bound face: 2^k | n gives k <= vp2 n *)
Lemma vp2_ub : forall n, 0 < n -> forall k,
  Nat.divide (2 ^ k) n -> k <= vp2 n.
Proof.
  apply (nat_strong_ind (fun n => 0 < n ->
    forall k, Nat.divide (2 ^ k) n -> k <= vp2 n)).
  intros n IHn Hn k Hd.
  destruct k as [|k'].
  - lia.
  - destruct (Nat.eq_dec (n - 2 * Nat.div2 n) 0) as [Hb|Hb].
    + assert (H2d : 2 * Nat.div2 n <= n) by apply div2_le.
      assert (He : n = 2 * Nat.div2 n) by lia.
      destruct Hd as [c Hc].
      rewrite Nat.pow_succ_r in Hc by lia.
      assert (Hval : Nat.div2 n = 2 ^ k' * c) by lia.
      assert (Hd2 : Nat.divide (2 ^ k') (Nat.div2 n)) by (exists c; lia).
      assert (Hhlt : Nat.div2 n < n) by (apply div2_lt_self; exact Hn).
      assert (Hpos : 0 < Nat.div2 n).
      { destruct c as [|c'].
        - lia.
        - rewrite Hval. destruct (2 ^ k') as [|t] eqn:E2.
          + exfalso. apply (pow2_neq0 k'). exact E2.
          + apply mul_pos; lia. }
      specialize (IHn (Nat.div2 n) Hhlt Hpos k' Hd2).
      rewrite (vp2_even n Hn Hb). lia.
    + assert (Hbl : n - 2 * Nat.div2 n <= 1) by apply bit_le1.
      assert (Hb1 : n - 2 * Nat.div2 n = 1) by lia.
      destruct Hd as [c Hc].
      rewrite Nat.pow_succ_r in Hc by lia.
      rewrite (vp2_odd n Hn Hb1). lia.
Qed.  (* GRADE: M *)

(* divisor gives exponent inequality *)
Lemma divides_vp2_le : forall d n, 0 < d -> 0 < n ->
  Nat.divide d n -> vp2 d <= vp2 n.
Proof.
  intros d n Hd Hn Hdn.
  assert (Hfund : Nat.divide (2 ^ vp2 d) d) by (apply vp2_fund; exact Hd).
  apply (vp2_ub n Hn (vp2 d)).
  apply (div_trans_own (2 ^ vp2 d) d n); assumption.
Qed.  (* GRADE: M *)

(* odd multiplier cancels out of the 2-part: the prime-2 face without   *)
(* any primality machinery, by induction on the exponent                *)
Lemma odd_cancel_pow : forall x, x - 2 * Nat.div2 x = 1 ->
  forall k y, Nat.divide (2 ^ k) (x * y) <-> Nat.divide (2 ^ k) y.
Proof.
  intros x Hx. induction k as [|k' IH]; intros y.
  - split; intros _; apply div_1_l_own.
  - assert (Hx' : x = S (2 * Nat.div2 x)) by lia.
    split.
    + intros Hd. destruct Hd as [c Hc].
      rewrite Nat.pow_succ_r in Hc by lia.
      destruct y as [|y'].
      * exists 0. lia.
      * assert (Hexp : S (2 * Nat.div2 x) * S y'
                       = S y' + 2 * (Nat.div2 x * S y')) by lia.
        rewrite Hx' in Hc. rewrite Hexp in Hc.
        (* Hc : S y' + 2 * (Nat.div2 x * S y') = 2 * 2^k' * c *)
        assert (Hxy' : x * S y' = 2 * (2 ^ k' * c)).
        { rewrite Hx' at 1. rewrite Hexp. lia. }
        assert (Hy2 : S y' = 2 * (2 ^ k' * c - Nat.div2 x * S y')) by lia.
        assert (Hstep : x * (2 ^ k' * c - Nat.div2 x * S y') = 2 ^ k' * c).
        { assert (H2pos : 2 <> 0) by lia.
          rewrite Hy2 in Hxy'.
          rewrite Nat.mul_assoc in Hxy'.
          rewrite (Nat.mul_comm x 2) in Hxy'.
          rewrite <- (Nat.mul_assoc 2 x (2 ^ k' * c - Nat.div2 x * S y'))
            in Hxy'.
          apply (proj1 (Nat.mul_cancel_l
                  (x * (2 ^ k' * c - Nat.div2 x * S y')) (2 ^ k' * c) 2 H2pos)).
          exact Hxy'. }
        assert (Hyd : Nat.divide (2 ^ k') (2 ^ k' * c - Nat.div2 x * S y')).
        { apply IH. exists c. lia. }
        destruct Hyd as [d Hd].
        exists d. rewrite Nat.pow_succ_r by lia.
        rewrite Hy2, Hd. lia.
    + intros Hd. destruct Hd as [c Hc]. exists (x * c).
      rewrite Hc. rewrite Nat.mul_assoc. reflexivity.
Qed.  (* GRADE: M *)

(* additivity of the 2-adic exponent *)
Lemma vp2_mul : forall x y, 0 < x -> 0 < y ->
  vp2 (x * y) = vp2 x + vp2 y.
Proof.
  apply (nat_strong_ind (fun x =>
    forall y, 0 < x -> 0 < y -> vp2 (x * y) = vp2 x + vp2 y)).
  intros x IHx y Hx Hy.
  destruct (Nat.eq_dec (x - 2 * Nat.div2 x) 0) as [Hb|Hb].
  - assert (H2dx : 2 * Nat.div2 x <= x) by apply div2_le.
    assert (Hx2 : x = 2 * Nat.div2 x) by lia.
    assert (Hlt : Nat.div2 x < x) by (apply div2_lt_self; exact Hx).
    assert (Hx' : 0 < Nat.div2 x) by lia.
    specialize (IHx (Nat.div2 x) Hlt y Hx' Hy).
    transitivity (vp2 (2 * (Nat.div2 x * y))).
    + rewrite Hx2 at 1. rewrite <- Nat.mul_assoc. reflexivity.
    + assert (HL : vp2 (2 * (Nat.div2 x * y)) = S (vp2 (Nat.div2 x * y))).
      { assert (Hpos : 0 < 2 * (Nat.div2 x * y))
          by (apply mul_pos;
              [ lia | apply mul_pos; [ exact Hx' | exact Hy ] ]).
        assert (Hbit : 2 * (Nat.div2 x * y)
                       - 2 * Nat.div2 (2 * (Nat.div2 x * y)) = 0)
          by (rewrite Nat.div2_double; lia).
        assert (H0 : vp2 (2 * (Nat.div2 x * y))
                     = S (vp2 (Nat.div2 (2 * (Nat.div2 x * y)))))
          by (apply (vp2_even (2 * (Nat.div2 x * y)) Hpos Hbit)).
        rewrite Nat.div2_double in H0. exact H0. }
      rewrite HL, IHx, (vp2_even x Hx Hb). reflexivity.
  - assert (Hblx : x - 2 * Nat.div2 x <= 1) by apply bit_le1.
    assert (Hb1 : x - 2 * Nat.div2 x = 1) by lia.
    rewrite (vp2_odd x Hx Hb1).
    assert (Hxy0 : 0 < x * y) by (apply mul_pos; assumption).
    assert (H1 : vp2 y <= vp2 (x * y)).
    { apply (vp2_ub (x * y) Hxy0 (vp2 y)).
      apply (div_trans_own (2 ^ vp2 y) y (x * y));
        [ apply vp2_fund; exact Hy | apply div_into_mul; exact Hx ]. }
    assert (H2 : vp2 (x * y) <= vp2 y).
    { apply (vp2_ub y Hy (vp2 (x * y))).
      apply (proj1 (odd_cancel_pow x Hb1 (vp2 (x * y)) y)).
      apply vp2_fund. exact Hxy0. }
    lia.
Qed.  (* GRADE: M *)

Lemma vp2_2pow : forall k, vp2 (2 ^ k) = k.
Proof.
  induction k as [|k IH].
  - vm_compute. reflexivity.
  - assert (Hk : 0 < 2 ^ k).
    { destruct (2 ^ k) as [|t] eqn:E.
      - exfalso. apply (pow2_neq0 k). exact E.
      - lia. }
    assert (Hpos2 : 0 < 2 * 2 ^ k) by (apply mul_pos; [lia | exact Hk]).
    assert (Hbit : 2 * 2 ^ k - 2 * Nat.div2 (2 * 2 ^ k) = 0)
      by (rewrite Nat.div2_double; lia).
    assert (He : vp2 (2 * 2 ^ k) = S (vp2 (2 ^ k))).
    { rewrite (vp2_even (2 * 2 ^ k) Hpos2 Hbit).
      rewrite Nat.div2_double. reflexivity. }
    rewrite Nat.pow_succ_r by lia. rewrite He, IH. reflexivity.
Qed.  (* GRADE: M *)

(* battery for vp2: three same-value shots, two negative controls *)
Lemma battery_vp2_shot1 : vp2 96 = 5.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)

Lemma battery_vp2_shot2 : vp2 (2 ^ 5 * 3) = 5.
Proof.
  rewrite (vp2_mul (2 ^ 5) 3 ltac:(simpl; lia) ltac:(lia)).
  rewrite vp2_2pow.
  assert (H3 : vp2 3 = 0) by (apply (vp2_odd 3); [ lia | simpl; lia ]).
  rewrite H3. lia.
Qed.  (* GRADE: M *)

Lemma battery_vp2_shot3 : vp2 96 = S (vp2 48).
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)

Lemma negctl_vp2_1 : vp2 96 <> 4.
Proof. intro Hc. vm_compute in Hc. discriminate Hc. Qed.  (* GRADE: C *)

Lemma negctl_vp2_2 : vp2 7 <> 1.
Proof. intro Hc. vm_compute in Hc. discriminate Hc. Qed.  (* GRADE: C *)

(* --------------------------------------------------------------------- *)
(* 4. gcd 2-adic min face and the lcm(1..N) 2-part structure             *)
(* --------------------------------------------------------------------- *)

Lemma gcd_pos_l : forall a b, 0 < a -> 0 < Nat.gcd a b.
Proof.
  intros a b Ha. destruct (Nat.gcd_divide_l a b) as [c Hc].
  destruct (Nat.gcd a b) as [|g0] eqn:Eg.
  - lia.
  - lia.
Qed.  (* GRADE: M *)

Lemma div_exact_by : forall g a, 0 < g -> Nat.divide g a -> a / g * g = a.
Proof.
  intros g a Hg [c Hc].
  assert (Hq : a / g = c).
  { rewrite Hc. apply Nat.div_mul. lia. }
  rewrite Hq. lia.
Qed.  (* GRADE: M *)

(* lcm carried by division through the gcd *)
Definition mylcm (a b : nat) : nat := b * (a / Nat.gcd a b).

Lemma mylcm_divides_l : forall a b, 0 < a -> Nat.divide a (mylcm a b).
Proof.
  intros a b Ha. destruct b as [|b'].
  - exists 0. unfold mylcm. lia.
  - assert (Hg : 0 < Nat.gcd a (S b')) by (apply gcd_pos_l; exact Ha).
    assert (Hda : a / Nat.gcd a (S b') * Nat.gcd a (S b') = a)
      by (apply div_exact_by; [ exact Hg | apply Nat.gcd_divide_l ]).
    assert (Hdb : S b' / Nat.gcd a (S b') * Nat.gcd a (S b') = S b')
      by (apply div_exact_by; [ exact Hg | apply Nat.gcd_divide_r ]).
    exists (S b' / Nat.gcd a (S b')).
    unfold mylcm.
    rewrite <- Hdb at 1.
    rewrite <- Nat.mul_assoc.
    rewrite (Nat.mul_comm (Nat.gcd a (S b')) (a / Nat.gcd a (S b'))).
    rewrite Hda. reflexivity.
Qed.  (* GRADE: M *)

Lemma mylcm_divides_r : forall a b, Nat.divide b (mylcm a b).
Proof.
  intros a b. exists (a / Nat.gcd a b). unfold mylcm. apply Nat.mul_comm.
Qed.

Lemma mylcm_pos : forall a b, 0 < a -> 0 < b -> 0 < mylcm a b.
Proof.
  intros a b Ha Hb.
  assert (Hg : 0 < Nat.gcd a b) by (apply gcd_pos_l; exact Ha).
  assert (Hq : 0 < a / Nat.gcd a b).
  { destruct (a / Nat.gcd a b) as [|q'] eqn:Eq.
    - pose proof (div_exact_by (Nat.gcd a b) a Hg (Nat.gcd_divide_l a b))
        as Hde.
      rewrite Eq in Hde. simpl in Hde. lia.
    - lia. }
  unfold mylcm. apply mul_pos; assumption.
Qed.  (* GRADE: M *)

(* the gcd 2-adic face: vp2(gcd a b) = min(vp2 a, vp2 b) *)
Lemma gcd_min_vp2 : forall a b, 0 < a -> 0 < b ->
  vp2 (Nat.gcd a b) = Nat.min (vp2 a) (vp2 b).
Proof.
  intros a b Ha Hb.
  assert (Hg : 0 < Nat.gcd a b) by (apply gcd_pos_l; exact Ha).
  assert (Hle1 : vp2 (Nat.gcd a b) <= vp2 a)
    by (apply divides_vp2_le; [ exact Hg | exact Ha
                              | apply Nat.gcd_divide_l ]).
  assert (Hle2 : vp2 (Nat.gcd a b) <= vp2 b)
    by (apply divides_vp2_le; [ exact Hg | exact Hb
                              | apply Nat.gcd_divide_r ]).
  destruct (le_total (vp2 a) (vp2 b)) as [Hc|Hc].
  - rewrite (Nat.min_l (vp2 a) (vp2 b) Hc).
    apply le_antisym_own; [ exact Hle1 | ].
    apply (vp2_ub (Nat.gcd a b) Hg (vp2 a)).
    apply (Nat.gcd_greatest a b (2 ^ vp2 a)).
    + apply vp2_fund. exact Ha.
    + apply (div_trans_own (2 ^ vp2 a) (2 ^ vp2 b) b).
      * apply pow_divides. exact Hc.
      * apply vp2_fund. exact Hb.
  - rewrite (Nat.min_r (vp2 a) (vp2 b) Hc).
    apply le_antisym_own; [ exact Hle2 | ].
    apply (vp2_ub (Nat.gcd a b) Hg (vp2 b)).
    apply (Nat.gcd_greatest a b (2 ^ vp2 b)).
    + apply (div_trans_own (2 ^ vp2 b) (2 ^ vp2 a) a).
      * apply pow_divides. lia.
      * apply vp2_fund. exact Ha.
    + apply vp2_fund. exact Hb.
Qed.  (* GRADE: M *)

(* the lcm 2-part max face: vp2(mylcm a b) = max(vp2 a, vp2 b) *)
Lemma mylcm_vp2_max : forall a b, 0 < a -> 0 < b ->
  vp2 (mylcm a b) = Nat.max (vp2 a) (vp2 b).
Proof.
  intros a b Ha Hb.
  assert (Hg : 0 < Nat.gcd a b) by (apply gcd_pos_l; exact Ha).
  assert (Hq : 0 < a / Nat.gcd a b).
  { destruct (a / Nat.gcd a b) as [|q'] eqn:Eq.
    - pose proof (div_exact_by (Nat.gcd a b) a Hg (Nat.gcd_divide_l a b))
        as Hde.
      rewrite Eq in Hde. simpl in Hde. lia.
    - lia. }
  assert (Hmin : vp2 (Nat.gcd a b) = Nat.min (vp2 a) (vp2 b))
    by (apply gcd_min_vp2; assumption).
  assert (Hde : a / Nat.gcd a b * Nat.gcd a b = a)
    by (apply div_exact_by; [ exact Hg | apply Nat.gcd_divide_l ]).
  unfold mylcm.
  rewrite (vp2_mul b (a / Nat.gcd a b) Hb Hq).
  assert (Hlink : vp2 a = vp2 (a / Nat.gcd a b) + vp2 (Nat.gcd a b)).
  { rewrite <- Hde at 1. apply (vp2_mul (a / Nat.gcd a b) (Nat.gcd a b) Hq Hg). }
  rewrite Hlink.
  destruct (le_total (vp2 a) (vp2 b)) as [Hc|Hc].
  - assert (Hga : vp2 (Nat.gcd a b) = vp2 a)
      by (rewrite Hmin; apply Nat.min_l; exact Hc).
    assert (Hz : vp2 (a / Nat.gcd a b) = 0) by lia.
    rewrite Hz, Hga.
    rewrite (Nat.max_r (0 + vp2 a) (vp2 b) ltac:(lia)).
    lia.
  - assert (Hga : vp2 (Nat.gcd a b) = vp2 b)
      by (rewrite Hmin; apply Nat.min_r; exact Hc).
    rewrite (Nat.max_l (vp2 (a / Nat.gcd a b) + vp2 (Nat.gcd a b)) (vp2 b)
               ltac:(lia)).
    rewrite Hga. lia.
Qed.  (* GRADE: M *)

Fixpoint lcm1N (n : nat) : nat :=
  match n with
  | O => 1
  | S m => mylcm (lcm1N m) (S m)
  end.

Lemma lcm1N_pos : forall n, 0 < lcm1N n.
Proof.
  induction n as [|n IH].
  - simpl. lia.
  - replace (lcm1N (S n)) with (mylcm (lcm1N n) (S n)) by reflexivity.
    apply mylcm_pos; [ exact IH | lia ].
Qed.  (* GRADE: M *)

Lemma pow2_le_log2 : forall k n, 0 < n -> 2 ^ k <= n -> k <= Nat.log2 n.
Proof.
  intros k n Hn Hle.
  destruct (le_total k (Nat.log2 n)) as [H|H].
  - exact H.
  - destruct (Nat.eq_dec (Nat.log2 n) k) as [He|Hd].
    + lia.
    + exfalso.
      assert (HSL : S (Nat.log2 n) <= k) by lia.
      assert (Hmono : 2 ^ S (Nat.log2 n) <= 2 ^ k)
        by (apply Nat.pow_le_mono_r; lia).
      destruct (Nat.log2_spec n Hn) as [Hs1 Hs2].
      lia.
Qed.  (* GRADE: M *)

Lemma max_log2_step : forall m,
  Nat.max (Nat.log2 m) (vp2 (S m)) = Nat.log2 (S m).
Proof.
  intros m.
  assert (Ha : vp2 (S m) <= Nat.log2 (S m)).
  { apply pow2_le_log2; [ lia | ].
    apply divides_le; [ apply vp2_fund; lia | lia ]. }
  assert (Hb : Nat.log2 m <= Nat.log2 (S m))
    by (apply Nat.log2_le_mono; lia).
  destruct m as [|m'].
  - assert (Hl0 : Nat.log2 0 = 0) by (vm_compute; reflexivity).
    assert (Hl1 : Nat.log2 1 = 0) by (vm_compute; reflexivity).
    assert (Hv1 : vp2 1 = 0) by (apply (vp2_odd 1); [ lia | simpl; lia ]).
    rewrite Hl0, Hl1, Hv1. reflexivity.
  - destruct (Nat.eq_dec (Nat.log2 (S (S m'))) (Nat.log2 (S m')))
      as [Heq|Hne].
    + rewrite Heq.
      assert (Hle : vp2 (S (S m')) <= Nat.log2 (S m')) by lia.
      rewrite (Nat.max_l (Nat.log2 (S m')) (vp2 (S (S m'))) Hle).
      reflexivity.
    + assert (Hm0 : 0 < S m') by lia.
      destruct (Nat.log2_spec (S m') Hm0) as [F2a F2b].
      destruct (Nat.log2_spec (S (S m')) ltac:(lia)) as [F3a F3b].
      assert (HSL : S (Nat.log2 (S m')) <= Nat.log2 (S (S m'))) by lia.
      assert (Hmono : 2 ^ S (Nat.log2 (S m')) <= 2 ^ Nat.log2 (S (S m')))
        by (apply Nat.pow_le_mono_r; lia).
      assert (Hle2 : S (S m') <= 2 ^ Nat.log2 (S (S m'))) by lia.
      assert (Heq2 : S (S m') = 2 ^ Nat.log2 (S (S m')))
        by (apply le_antisym_own; lia).
      assert (Hv : vp2 (S (S m')) = Nat.log2 (S (S m'))).
      { rewrite Heq2 at 1. apply vp2_2pow. }
      assert (Hle : Nat.log2 (S m') <= Nat.log2 (S (S m'))) by lia.
      rewrite Hv, (Nat.max_r (Nat.log2 (S m')) (Nat.log2 (S (S m'))) Hle).
      reflexivity.
Qed.  (* GRADE: M *)

(* Theorem (5): v2(lcm(1..N)) = floor(log2 N) *)
Lemma vp2_lcm_log2 : forall n, 0 < n -> vp2 (lcm1N n) = Nat.log2 n.
Proof.
  apply (nat_strong_ind (fun n => 0 < n -> vp2 (lcm1N n) = Nat.log2 n)).
  intros n IH Hn.
  destruct n as [|m].
  - lia.
  - destruct m as [|m'].
    + vm_compute. reflexivity.
    + assert (Hm : 0 < S m') by lia.
      specialize (IH (S m') ltac:(lia) Hm).
      replace (lcm1N (S (S m')))
        with (mylcm (lcm1N (S m')) (S (S m'))) by reflexivity.
      rewrite mylcm_vp2_max by (first [ apply lcm1N_pos | lia ]).
      rewrite IH. apply max_log2_step.
Qed.  (* GRADE: M *)

(* battery for the lcm face: three shots, two negative controls *)
Lemma battery_lcm_shot1 : vp2 (lcm1N 10) = 3.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)

Lemma battery_lcm_shot2 : Nat.log2 10 = 3.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)

Lemma battery_lcm_shot3 : vp2 (lcm1N 10) = Nat.log2 10.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)

Lemma negctl_lcm_1 : vp2 (lcm1N 10) <> 4.
Proof. intro Hc. vm_compute in Hc. discriminate Hc. Qed.  (* GRADE: C *)

Lemma negctl_lcm_2 : vp2 (lcm1N 10) <> 2.
Proof. intro Hc. vm_compute in Hc. discriminate Hc. Qed.  (* GRADE: C *)

(* --------------------------------------------------------------------- *)
(* 5. Bridge: vp2(factx n) = vfact n, i.e. the machine v2 of the actual  *)
(*    factorial integer equals the Legendre machine                      *)
(* --------------------------------------------------------------------- *)

Fixpoint sumv2 (n : nat) : nat :=
  match n with
  | O => O
  | S m => vp2 (S m) + sumv2 m
  end.

Lemma sumv2_step : forall j, sumv2 (S j) = vp2 (S j) + sumv2 j.
Proof. intros j. reflexivity. Qed.

Lemma sumv2_pair : forall m,
  sumv2 (2 * m) = m + sumv2 m /\ sumv2 (2 * m + 1) = m + sumv2 m.
Proof.
  induction m as [|m IH].
  - split.
    + simpl. lia.
    + replace (2 * 0 + 1) with 1 by lia.
      rewrite (sumv2_step 0).
      assert (H1 : vp2 1 = 0) by (apply (vp2_odd 1); [ lia | simpl; lia ]).
      rewrite H1. simpl. lia.
  - destruct IH as [He Ho].
    assert (Hbr : 2 * S m = S (2 * m + 1)) by lia.
    assert (Hd1 : Nat.div2 (2 * m + 1) = m).
    { replace (2 * m + 1) with (S (2 * m)) by lia.
      apply Nat.div2_succ_double. }
    assert (Hbit1 : 2 * m + 1 - 2 * Nat.div2 (2 * m + 1) = 1)
      by (rewrite Hd1; lia).
    assert (Hv1 : vp2 (2 * m + 1) = 0)
      by (apply (vp2_odd (2 * m + 1)); [ lia | exact Hbit1 ]).
    assert (Hbit2 : 2 * S m - 2 * Nat.div2 (2 * S m) = 0)
      by (rewrite Nat.div2_double; lia).
    assert (Hpos2 : 0 < 2 * S m) by lia.
    assert (Hv2' : vp2 (S (2 * m + 1)) = S (vp2 (S m))).
    { replace (S (2 * m + 1)) with (2 * S m) by lia.
      rewrite (vp2_even (2 * S m) Hpos2 Hbit2).
      rewrite Nat.div2_double. reflexivity. }
    assert (HeS : sumv2 (2 * S m) = S m + sumv2 (S m)).
    { rewrite Hbr. rewrite (sumv2_step (2 * m + 1)). rewrite Hv2'.
      rewrite Ho. rewrite (sumv2_step m). lia. }
    assert (Hbr2 : 2 * S m + 1 = S (2 * S m)) by lia.
    assert (Hbit3 : S (2 * S m) - 2 * Nat.div2 (S (2 * S m)) = 1)
      by (rewrite Nat.div2_succ_double; lia).
    assert (Hv3 : vp2 (S (2 * S m)) = 0)
      by (apply (vp2_odd (S (2 * S m))); [ lia | exact Hbit3 ]).
    assert (HoS : sumv2 (2 * S m + 1) = S m + sumv2 (S m)).
    { rewrite Hbr2. rewrite (sumv2_step (2 * S m)). rewrite Hv3, HeS. lia. }
    split; assumption.
Qed.  (* GRADE: M *)

Lemma sumv2_univ : forall n, sumv2 n = Nat.div2 n + sumv2 (Nat.div2 n).
Proof.
  intros n. destruct (even_or_odd2 n) as [m [H|H]].
  - rewrite H, (proj1 (sumv2_pair m)), Nat.div2_double. reflexivity.
  - rewrite H, (proj2 (sumv2_pair m)).
    replace (Nat.div2 (2 * m + 1)) with m
      by (replace (2 * m + 1) with (S (2 * m)) by lia;
          symmetry; apply Nat.div2_succ_double).
    reflexivity.
Qed.  (* GRADE: M *)

Lemma sumv2_vfact : forall n, sumv2 n = vfact n.
Proof.
  apply (nat_strong_ind (fun n => sumv2 n = vfact n)).
  intros n IH.
  destruct n as [|n'].
  - reflexivity.
  - assert (Hn : 0 < S n') by lia.
    rewrite sumv2_univ.
    rewrite vfact_step by exact Hn.
    assert (Hh : Nat.div2 (S n') < S n') by (apply div2_lt_self; exact Hn).
    specialize (IH (Nat.div2 (S n')) Hh).
    rewrite IH. reflexivity.
Qed.  (* GRADE: M *)

Lemma vp2_factx_eq_sumv2 : forall n, vp2 (factx n) = sumv2 n.
Proof.
  induction n as [|n IH].
  - replace (factx 0) with 1 by reflexivity.
    assert (H1 : vp2 1 = 0) by (apply (vp2_odd 1); [ lia | simpl; lia ]).
    rewrite H1. reflexivity.
  - replace (factx (S n)) with (S n * factx n) by reflexivity.
    rewrite (vp2_mul (S n) (factx n) ltac:(lia) (factx_pos n)).
    rewrite IH. reflexivity.
Qed.  (* GRADE: M *)

Lemma vp2_factx_eq_vfact : forall n, vp2 (factx n) = vfact n.
Proof. intros n. rewrite vp2_factx_eq_sumv2. apply sumv2_vfact. Qed.  (* GRADE: M *)

(* --------------------------------------------------------------------- *)
(* 6. Mechanical upper bound: v2(g_n) <= v2((4n)!), the gcd 2-adic      *)
(*    trivial face (R4, one-vote-two-eats with SLOT-B D2).  The divisor  *)
(*    premise is a Section Hypothesis carrier; the real g column is a    *)
(*    read-level quantity and is never asserted here.                    *)
(* --------------------------------------------------------------------- *)

Section V2Bound.

Variable g : nat -> nat.
Hypothesis gdiv : forall n, Nat.divide (g n) (factx (4 * n)).

Lemma g_pos : forall n, 0 < g n.
Proof.
  intros n. destruct (gdiv n) as [c Hc].
  destruct (g n) as [|g'] eqn:Eg.
  - pose proof (factx_pos (4 * n)). lia.
  - lia.
Qed.  (* GRADE: M *)

Theorem v2_g_bound : forall n, vp2 (g n) <= vfact (4 * n).
Proof.
  intros n.
  rewrite <- vp2_factx_eq_vfact.
  apply divides_vp2_le; [ apply g_pos | apply factx_pos | apply gdiv ].
Qed.  (* GRADE: M *)

End V2Bound.

(* --------------------------------------------------------------------- *)
(* 7. L1 2-adic shape CONDITIONAL theorem.  [CONJECTURE: linear-ladder 假设面] the     *)
(*    ladder 假设面 anchors the published 6.4 readings (13 flat      *)
(*    through 400, 16@500) as a +3-per-100-rows staircase, exact slope    *)
(*    face s = 3#100 = 0.03 bits/row.  Conditional statement only;       *)
(*    unconditionalization forbidden.                                    *)
(* --------------------------------------------------------------------- *)

Lemma q_slope_face : (0 < (3#100))%Q.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C, exact slope carrier *)

Section L1Shape.

Variable vg : nat -> nat.
Hypothesis ladder : forall k, vg (400 + 100 * k) = 13 + 3 * k.

Theorem l1_2adic_shape_conditional : forall k,
  vg (400 + 100 * k) = 13 + 3 * k /\
  13 + 3 * k <= vfact (4 * (400 + 100 * k)).
Proof.
  intros k. split.
  - apply ladder.
  - assert (Hlow : Nat.div2 (4 * (400 + 100 * k))
                   <= vfact (4 * (400 + 100 * k))) by apply vfact_ge_div2.
    assert (Hd : Nat.div2 (4 * (400 + 100 * k)) = 800 + 200 * k).
    { replace (4 * (400 + 100 * k)) with (2 * (800 + 200 * k)) by lia.
      apply Nat.div2_double. }
    lia.
Qed.  (* GRADE: M, conditional: implication face only *)

End L1Shape.

(* --------------------------------------------------------------------- *)
(* 8. lcm-window discipline face for the odd(g)|lcm route: IF the 2-part *)
(*    of vg comes from the lcm window THEN vg n <= floor(log2(4n)).      *)
(*    Reading-face note: the published 16@500 sits ABOVE floor(log2      *)
(*    (4*500)) = 10, a numeric corollary about the published readings,   *)
(*    read level, no claim on g.                                         *)
(* --------------------------------------------------------------------- *)

Section LcmDiscipline.

Variable vg : nat -> nat.
Hypothesis v2_via_lcm : forall n, 0 < n -> vg n <= vp2 (lcm1N (4 * n)).

Theorem v2_lcm_window_bound : forall n, 0 < n -> vg n <= Nat.log2 (4 * n).
Proof.
  intros n Hn.
  assert (H4 : 0 < 4 * n) by lia.
  rewrite <- (vp2_lcm_log2 (4 * n) H4).
  apply v2_via_lcm. exact Hn.
Qed.  (* GRADE: M, conditional *)

Theorem lcm_window_log2_2000 : Nat.log2 (4 * 500) = 10.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)

Theorem reading16_above_lcm_window : Nat.log2 (4 * 500) < 16.
Proof.
  assert (A : Nat.log2 (4 * 500) = 10) by (vm_compute; reflexivity).
  rewrite A. lia.
Qed.  (* GRADE: C, read-level numeric corollary *)

End LcmDiscipline.

(* --------------------------------------------------------------------- *)
(* receipt: closure faces                                                *)
(* --------------------------------------------------------------------- *)

Print Assumptions legendre.
Print Assumptions legendre_4n.
Print Assumptions reading16_within_bound.
Print Assumptions vp2_factx_eq_vfact.
Print Assumptions v2_g_bound.
Print Assumptions l1_2adic_shape_conditional.
Print Assumptions vp2_lcm_log2.
Print Assumptions v2_lcm_window_bound.
Print Assumptions lcm_window_log2_2000.
Print Assumptions reading16_above_lcm_window.
Print Assumptions q_slope_face.

(* ===================================================================== *)
(* receipt note                                                          *)
(*   All definitions are nat/Q constructive: no axiom, no 承认式, no      *)
(*   Assumption, no classical step, no Reals, no float anywhere in this  *)
(*   file.  The three Section Hypotheses (gdiv, ladder, v2_via_lcm) are  *)
(*   premise carriers per the Section-carrier exception; each carries    *)
(*   its honest label: gdiv = divisor carrier for the read-level g       *)
(*   column, ladder = 未证主张-layer linear staircase, v2_via_lcm =    *)
(*   conditional discipline face.  Batteries: legendre 3 shots + 2       *)
(*   negative controls, vp2 3 shots + 2 negative controls, lcm 3 shots   *)
(*   + 2 negative controls; every shot is an independent Qed lemma       *)
(*   (item-by-item fail-loud).  Rows beyond 500 are never computed       *)
(*   (zero-recompute law respected).                                     *)
(* ===================================================================== *)
