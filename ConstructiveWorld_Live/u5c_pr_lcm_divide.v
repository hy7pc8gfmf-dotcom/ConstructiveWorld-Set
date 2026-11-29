(* =========================================================================
   u5c_pr_lcm_divide -- Hanson's lcm half-step in global form:
   L(2*m) | C(2*m, m) * L(m) for every m >= 1.
   Mission. Coprime-fold divisibility; the boolean prime-power witness
   machine plw_ispw; the annulus level counter plw_lvl_cnt over (m, 2*m];
   the Legendre corridor v_p(fact n) = n/p + v_p(fact (n/p)); the bridge
   plw_maxpow p (2*m) <= plw_maxpow p m + level count; the quotient
   extraction L(2*m) = L(m)*M; the merge machine plw_dvd_of_prime_pows.
   Dependencies. Stdlib Arith/Factorial/Bool/List/Lia; S01_BaseRing (Id,
   id_refl, id_trans, id_cong, And, Or, NatLe, NatLe_lift, NatLe_drop,
   id_eq_SI); HansonLcm; Hanson3Pow; abl_Pr_core_01; abl_Pr_lcmdecomp_04;
   u5c_pr_lcm_absorb.
   References. Hanson 1972 (Acta Arith.), lcm(1,...,n) < 3^n, first step
   L(2n) | C(2n,n) * L(n); statement inventory follows the same-named
   baseline, conclusions lifted to decidable Set carriers.
   Constructivity. Every conclusion is a decidable Set face: divisibility
   as plw_dvd_t d n := Id (Nat.eqb (n mod d) 0) true (mirror of the
   negative limb of the landed pr_prime carrier), order as NatLe,
   equations as Id, existence as sigT over And of Set limbs with no Prop
   component, case splits as Or. Proof bodies run constructive Prop
   derivations (stdlib Nat.divide, list membership and NoDup bookkeeping
   inside proofs) bridged through pr_eq_id / id_eq_SI / NatLe_lift /
   NatLe_drop; the stdlib-mirror premise arrows (p = q -> False) and
   (Nat.divide p x -> False) stay verbatim, as in the landed
   plm_prime_gcd_1 and plw_nodvd_fact. Definitions are transparent; the
   witness-producing carrier statements end Defined, every other proof
   is a Qed bridge with no computational content; zero axioms, zero
   classical logic, no unproved steps; vm_compute only on pins <= 10.
   Build. rocq c -native-compiler no -q -Q <tree root> "" u5c_pr_lcm_divide.v
   ========================================================================= *)
From Stdlib Require Import Arith.Arith Arith.Factorial Bool List Lia.
Require Import S01_BaseRing
  (Id, id_refl, id_trans, id_cong, And, Or, NatLe, NatLe_lift, NatLe_drop,
   NatLe_refl, id_eq_SI).
Require Import HansonLcm.
Require Import Hanson3Pow.
Require Import abl_Pr_core_01.
Require Import abl_Pr_lcmdecomp_04.
Require Import u5c_pr_lcm_absorb.
Import ListNotations.

(* ================= Section 0. Lists, folds, division and divisibility
   helpers; the decidable divisibility carrier ================= *)

(* The decidable divisibility carrier: d divides n, held as the boolean
   decider identity (mirror of the negative limb of the pr_prime carrier). *)
Definition plw_dvd_t (d n : nat) : Set := Id (Nat.eqb (n mod d) 0) true.

(* Bridge out: the carrier read back into the stdlib divide face
   (pure Prop plumbing, consumed strictly inside proof bodies). *)
Lemma plw_dvd_t_drop : forall d n : nat, plw_dvd_t d n -> Nat.divide d n.
Proof.
  intros d n H. destruct d as [| d'].
  - unfold plw_dvd_t in H. rewrite Nat.mod_0_r in H.
    assert (Hn0 : n = 0).
    { apply Nat.eqb_eq. exact (id_eq_SI bool _ _ H). }
    subst n. apply Nat.divide_0_r.
  - apply pr_mod0_dvd; [lia |].
    apply Nat.eqb_eq. exact (id_eq_SI bool _ _ H).
Qed.

(* Bridge in: the stdlib divide face written into the carrier, for a
   positive divisor (pure plumbing, no computational content). *)
Lemma plw_dvd_t_lift : forall d n : nat,
  1 <= d -> Nat.divide d n -> plw_dvd_t d n.
Proof.
  intros d n Hd Hdvd. unfold plw_dvd_t.
  exact (id_trans (id_cong (fun z => Nat.eqb z 0) (pr_dvd_mod0 d n Hd Hdvd))
                  id_refl).
Qed.

Lemma plw_len_map : forall (f : nat -> nat) (l : list nat),
  Id (length (map f l)) (length l).
Proof.
  intros f l. apply pr_eq_id. revert l.
  induction l as [| x l IH].
  - reflexivity.
  - cbn [map length]. rewrite IH. reflexivity.
Qed.

Lemma plw_fold_app : forall (l1 l2 : list nat),
  Id (fold_right Nat.mul 1 (l1 ++ l2))
     (fold_right Nat.mul 1 l1 * fold_right Nat.mul 1 l2).
Proof.
  intros l1 l2. apply pr_eq_id.
  induction l1 as [| x l1 IH].
  - cbn [app fold_right]. lia.
  - cbn [app fold_right]. rewrite IH. ring.
Qed.

Lemma plw_filter_partition : forall (g : nat -> bool) (l : list nat),
  Id (length (filter g l) + length (filter (fun x => negb (g x)) l))
     (length l).
Proof.
  intros g l. apply pr_eq_id.
  induction l as [| x l IH].
  - reflexivity.
  - cbn [filter length]. destruct (g x); cbn [negb length]; lia.
Qed.

Lemma plw_fold_partition : forall (g : nat -> bool) (l : list nat),
  Id (fold_right Nat.mul 1 l)
     (fold_right Nat.mul 1 (filter g l)
      * fold_right Nat.mul 1 (filter (fun x => negb (g x)) l)).
Proof.
  intros g l. apply pr_eq_id.
  induction l as [| x l IH].
  - reflexivity.
  - cbn [filter fold_right].
    destruct (g x); cbn [negb filter fold_right]; rewrite IH; ring.
Qed.

Lemma plw_length_seq : forall (len start : nat),
  Id (length (seq start len)) len.
Proof.
  intros len start. apply pr_eq_id. revert start.
  induction len as [| len IH]; intros start.
  - reflexivity.
  - cbn [seq length]. rewrite IH. reflexivity.
Qed.

Lemma plw_div_0 : forall p : nat, Id (0 / p) 0.
Proof.
  intros p. apply pr_eq_id. destruct p; reflexivity.
Qed.

(* Uniqueness of division, packaged from div_mod_unique. *)
Lemma plw_div_unique_gen : forall n p q r : nat,
  p <> 0 -> r < p -> n = p * q + r -> Id (n / p) q.
Proof.
  intros n p q r Hp Hr Hn. apply pr_eq_id.
  pose proof (Nat.div_mod_eq n p) as H1.
  pose proof (Nat.mod_upper_bound n p ltac:(lia)) as H2.
  assert (Heq : p * (n / p) + n mod p = p * q + r)
    by lia.
  apply (proj1 (Nat.div_mod_unique p (n / p) q (n mod p) r H2 Hr Heq)).
Qed.

(* a*p/p = a for p <> 0. *)
Lemma plw_div_mul : forall a p : nat, p <> 0 -> Id (a * p / p) a.
Proof.
  intros a p Hp.
  apply (plw_div_unique_gen (a * p) p a 0); [exact Hp | lia | lia].
Qed.

(* One step down when p divides n and n >= 1: (n-1)/p = n/p - 1. *)
Lemma plw_div_pred : forall n p : nat, 0 < p -> Nat.divide p n -> 1 <= n ->
  Id ((n - 1) / p) (n / p - 1).
Proof.
  intros n p Hp Hd Hn. apply pr_eq_id.
  assert (Hq1 : 1 <= n / p).
  { destruct (n / p) as [| q] eqn:Eq; [| lia].
    exfalso.
    assert (Hnp : p <= n) by (apply Nat.divide_pos_le; [lia | exact Hd]).
    pose proof (Nat.div_mod_eq n p) as Hdm.
    pose proof (Nat.mod_upper_bound n p ltac:(lia)) as Hmb.
    rewrite Eq, Nat.mul_0_r, Nat.add_0_l in Hdm. lia. }
  destruct (n / p) as [| q] eqn:Eq.
  { exfalso. lia. }
  replace (S q - 1) with q by (destruct q; reflexivity).
  apply (id_eq_SI nat).
  apply (plw_div_unique_gen (n - 1) p q (p - 1)); [lia | lia |].
  pose proof (Nat.div_mod_eq n p) as Hdm.
  assert (Hm0 : n mod p = 0).
  { apply (id_eq_SI nat). apply pr_dvd_mod0; [lia | exact Hd]. }
  rewrite Hm0, Nat.add_0_r, Eq in Hdm. lia.
Qed.

(* Shift invariance when p does not divide n: (n-1)/p = n/p. *)
Lemma plw_div_step : forall n p : nat, 0 < p -> n mod p <> 0 ->
  Id ((n - 1) / p) (n / p).
Proof.
  intros n p Hp Hm. apply pr_eq_id.
  pose proof (Nat.div_mod_eq n p) as H1.
  pose proof (Nat.mod_upper_bound n p ltac:(lia)) as H2.
  apply (id_eq_SI nat).
  apply (plw_div_unique_gen (n - 1) p (n / p) (n mod p - 1)); [lia | lia |].
  lia.
Qed.

(* Doubling, shape one: (2n)/p is 2*(n/p) or 2*(n/p)+1. *)
Lemma plw_div2_even : forall n p : nat, 0 < p ->
  Or (Id ((2 * n) / p) (2 * (n / p)))
     (Id ((2 * n) / p) (2 * (n / p) + 1)).
Proof.
  intros n p Hp.
  pose proof (Nat.div_mod_eq n p) as Hd.
  replace (2 * n) with ((2 * (n / p)) * p + 2 * (n mod p)).
  2:{ rewrite Hd at 3. ring. }
  rewrite Nat.div_add_l by lia.
  pose proof (Nat.mod_upper_bound n p ltac:(lia)) as Hmb.
  pose proof (Nat.Div0.div_lt_upper_bound (2 * (n mod p)) p 2 ltac:(lia)) as Hlt.
  assert (H0 : 0 <= (2 * (n mod p)) / p) by lia.
  destruct (Nat.eq_dec ((2 * (n mod p)) / p) 0) as [E | E].
  - left. apply pr_eq_id. lia.
  - right. assert ((2 * (n mod p)) / p = 1) by lia.
    apply pr_eq_id. lia.
Qed.

(* Doubling, shape two: (2n+1)/p is 2*(n/p) or 2*(n/p)+1. *)
Lemma plw_div2_odd : forall n p : nat, 0 < p ->
  Or (Id ((2 * n + 1) / p) (2 * (n / p)))
     (Id ((2 * n + 1) / p) (2 * (n / p) + 1)).
Proof.
  intros n p Hp.
  pose proof (Nat.div_mod_eq n p) as Hd.
  replace (2 * n + 1) with ((2 * (n / p)) * p + (2 * (n mod p) + 1)).
  2:{ rewrite Hd at 3. ring. }
  rewrite Nat.div_add_l by lia.
  pose proof (Nat.mod_upper_bound n p ltac:(lia)) as Hmb.
  pose proof (Nat.Div0.div_lt_upper_bound (2 * (n mod p) + 1) p 2 ltac:(lia)) as Hlt.
  assert (H0 : 0 <= (2 * (n mod p) + 1) / p) by lia.
  destruct (Nat.eq_dec ((2 * (n mod p) + 1) / p) 0) as [E | E].
  - left. apply pr_eq_id. lia.
  - right. assert ((2 * (n mod p) + 1) / p = 1) by lia.
    apply pr_eq_id. lia.
Qed.

(* 2*(a/p) <= (2*a)/p. *)
Lemma plw_div_double : forall a p : nat, 0 < p ->
  NatLe (2 * (a / p)) ((2 * a) / p).
Proof.
  intros a p Hp. apply NatLe_lift.
  replace (2 * a) with ((2 * (a / p)) * p + 2 * (a mod p))
    by (rewrite (Nat.div_mod_eq a p) at 3; ring).
  rewrite Nat.div_add_l by lia. lia.
Qed.

(* A positive exponent never lowers the base order: a <= b gives a^e <= b^e. *)
Lemma plw_pow_le_base : forall a b e : nat, a <= b -> NatLe (a ^ e) (b ^ e).
Proof.
  intros a b e H. apply NatLe_lift.
  induction e as [| e IH].
  - rewrite Nat.pow_0_r, Nat.pow_0_r. lia.
  - rewrite Nat.pow_succ_r', Nat.pow_succ_r'.
    apply Nat.mul_le_mono; assumption.
Qed.

(* Same base, strictly growing in the exponent. *)
Lemma plw_lt_mul_same : forall p a : nat, 2 <= p -> 1 <= a ->
  NatLe (S a) (p * a).
Proof.
  intros p a Hp Ha. apply NatLe_lift.
  destruct p as [| [| p']].
  - lia.
  - rewrite Nat.mul_succ_l. lia.
  - rewrite Nat.mul_succ_l, Nat.mul_succ_l. lia.
Qed.

(* Subtraction compensation: A <= T gives S T <= S A + (T - A). *)
Lemma plw_succ_add_sub : forall A T : nat, A <= T ->
  NatLe (S T) (S A + (T - A)).
Proof.
  intros A T H. apply NatLe_lift. lia.
Qed.

Lemma plw_pow_ge2 : forall p e : nat, 2 <= p -> 1 <= e -> NatLe 2 (p ^ e).
Proof.
  intros p e Hp He. apply NatLe_lift.
  apply Nat.le_trans with (2 ^ e).
  - apply Nat.le_trans with (2 ^ 1).
    + rewrite Nat.pow_1_r. lia.
    + apply Nat.pow_le_mono_r; lia.
  - apply (NatLe_drop _ _). apply plw_pow_le_base; lia.
Qed.

Lemma plw_fact_pos : forall n : nat, NatLe 1 (fact n).
Proof.
  intro n. apply NatLe_lift.
  induction n as [| n IH].
  - cbn [fact]. lia.
  - cbn [fact]. apply Nat.le_trans with (1 * 1).
    + lia.
    + apply Nat.mul_le_mono; lia.
Qed.

Lemma plw_fold_pos : forall (l : list nat),
  (forall x, In x l -> 1 <= x) -> NatLe 1 (fold_right Nat.mul 1 l).
Proof.
  intros l. induction l as [| x l IH]; intros Hall.
  - apply NatLe_lift. cbn [fold_right]. lia.
  - apply NatLe_lift. cbn [fold_right]. apply Nat.le_trans with (1 * 1).
    + lia.
    + apply Nat.mul_le_mono.
      * apply Hall. apply in_eq.
      * apply (NatLe_drop _ _). apply IH.
        intros y Hy. apply Hall. apply in_cons. exact Hy.
Qed.

(* ================= Section 1. Coprime-fold divisibility ================= *)

Theorem plw_coprime_fold_dvd : forall (l : list nat) (N : nat),
  1 <= N ->
  (forall x, In x l -> Nat.divide x N) ->
  (forall x y, In x l -> In y l -> Nat.gcd x y = 1) ->
  plw_dvd_t (fold_right Nat.mul 1 l) N.
Proof.
  intros l N HN Hdiv Hpw.
  destruct (Nat.eq_dec N 0) as [Ez | Nz].
  - subst N. unfold plw_dvd_t. rewrite Nat.Div0.mod_0_l. apply id_refl.
  - apply plw_dvd_t_lift.
    + (* Every element is at least one, so is the folded product. *)
      apply (NatLe_drop _ _). apply plw_fold_pos.
      intros x Hx.
      apply Nat.neq_0_lt_0. intro Hx0.
      assert (Hxz : x <> 0).
      { intro Hz.
        pose proof (Hdiv x Hx) as Hd0. rewrite Hz in Hd0.
        apply Nz. exact (Nat.divide_0_l _ Hd0). }
      lia.
    + exact (plm_coprime_prod_dvd l N Hdiv
               (fun x y Hx Hy => pr_eq_id nat _ _ (Hpw x y Hx Hy))).
Qed.

(* ================= Section 2. Coprime powers of distinct primes ================= *)

Theorem plw_pow_coprime_of_prime_coprime : forall p q w u : nat,
  pr_prime p -> pr_prime q -> (p = q -> False) ->
  Id (Nat.gcd (p ^ w) (q ^ u)) 1.
Proof.
  intros p q w u Hpp Hqq Hne.
  apply (plm_gcd_pow p q w u).
  exact (id_eq_SI nat _ _ (plm_prime_gcd_1 p q Hpp Hqq Hne)).
Qed.

(* ================= Section 3. The boolean prime-power witness machine ================= *)

Definition plw_multp (p k : nat) : bool := Nat.eqb (k mod p) 0.

(* Fuel-decreasing power witness: k is judged a positive power of p
   (j >= 1, 2 <= p); the recursion reads k = p, or p | k with k / p still
   a positive power, and the fuel cap keeps it structural. *)
Fixpoint plw_ispw_f (p k fuel : nat) : bool :=
  match fuel with
  | 0 => false
  | S f =>
      if Nat.eqb k 1 then false
      else if Nat.eqb k p then true
      else andb (Nat.eqb (k mod p) 0) (plw_ispw_f p (k / p) f)
  end.

Definition plw_ispw (p k : nat) : bool := plw_ispw_f p k (S k).

(* Soundness: a positive judgment yields a positive-exponent witness. *)
Lemma plw_ispw_f_sound : forall fuel p k : nat, 2 <= p ->
  Id (plw_ispw_f p k fuel) true ->
  { j : nat & And (NatLe 1 j) (Id (p ^ j) k) }.
Proof.
  induction fuel as [| f IH]; intros p k Hp H.
  - exfalso. pose proof (id_eq_SI bool _ _ H) as He.
    cbn [plw_ispw_f] in He. discriminate He.
  - pose proof (id_eq_SI bool _ _ H) as He.
    cbn [plw_ispw_f] in He.
    destruct (Nat.eqb k 1) eqn:E1; try rewrite E1 in He; simpl in He.
    + discriminate He.
    + destruct (Nat.eqb k p) eqn:Ep; try rewrite Ep in He; simpl in He.
      * apply Nat.eqb_eq in Ep.
        exists 1. split.
        -- apply NatLe_lift. lia.
        -- apply pr_eq_id. rewrite Nat.pow_1_r. symmetry. exact Ep.
      * apply andb_true_iff in He. destruct He as [Hmod Hrec].
        apply Nat.eqb_eq in Hmod.
        destruct (IH p (k / p) Hp (pr_eq_id bool _ _ Hrec)) as [j [Hj Hkj]].
        pose proof (NatLe_drop _ _ Hj) as Hj'.
        pose proof (id_eq_SI nat _ _ Hkj) as Hkj'.
        exists (S j). split.
        -- apply NatLe_lift. lia.
        -- apply pr_eq_id.
           pose proof (Nat.div_mod_eq k p) as Hdm.
           rewrite Hmod in Hdm.
           rewrite Nat.pow_succ_r', Hkj'. symmetry. lia.
Defined.

Lemma plw_ispw_sound : forall p k : nat, 2 <= p ->
  Id (plw_ispw p k) true -> { j : nat & And (NatLe 1 j) (Id (p ^ j) k) }.
Proof.
  intros p k Hp H. unfold plw_ispw in H.
  exact (plw_ispw_f_sound (S k) p k Hp H).
Defined.

(* Completeness: every positive power is judged true, with fuel at least
   the value itself. *)
Lemma plw_ispw_f_pow : forall j p fuel : nat, 2 <= p -> 1 <= j ->
  p ^ j <= fuel -> Id (plw_ispw_f p (p ^ j) fuel) true.
Proof.
  intros j p fuel Hp Hj Hf. apply pr_eq_id. revert p fuel Hp Hj Hf.
  induction j as [| j IH]; intros p fuel Hp Hj Hf.
  - lia.
  - destruct (Nat.eq_dec j 0) as [E0 | Hj0].
    + subst j. destruct fuel as [| f]; [rewrite Nat.pow_1_r in Hf; lia |].
      rewrite Nat.pow_1_r. cbn [plw_ispw_f].
      rewrite (proj2 (Nat.eqb_neq p 1) ltac:(lia)).
      rewrite Nat.eqb_refl. reflexivity.
    + assert (Hpge : 2 <= p ^ S j).
      { apply (NatLe_drop _ _). apply plw_pow_ge2; lia. }
      destruct fuel as [| f]; [lia |].
      cbn [plw_ispw_f].
      assert (E1 : Nat.eqb (p ^ S j) 1 = false).
      { apply Nat.eqb_neq.
        pose proof (plw_pow_pos p (S j) ltac:(lia)) as Hpos.
        lia. }
      rewrite E1.
      assert (Ep : Nat.eqb (p ^ S j) p = false).
      { apply Nat.eqb_neq. intro E.
        assert (Hc : p ^ j = 1).
        { apply (plw_mul_cancel_l p); [lia |].
          rewrite <- (Nat.pow_succ_r' p j), E, Nat.mul_1_r. reflexivity. }
        assert (Hge : 2 <= p ^ j).
        { apply (NatLe_drop _ _). apply plw_pow_ge2; lia. }
        lia. }
      rewrite Ep.
      assert (Emod : Nat.eqb (p ^ S j mod p) 0 = true).
      { apply Nat.eqb_eq. apply (id_eq_SI nat).
        apply pr_dvd_mod0; [lia | exists (p ^ j); rewrite Nat.mul_comm; reflexivity]. }
      rewrite Emod.
      replace (p ^ S j / p) with (p ^ j).
      2:{ replace (p ^ S j) with (p ^ j * p) by (rewrite Nat.pow_succ_r'; ring).
          symmetry. apply (id_eq_SI nat). apply plw_div_mul. lia. }
      cbn [andb].
      apply IH; [lia | lia | idtac].
      rewrite Nat.pow_succ_r' in Hf.
      assert (HposA : 1 <= p ^ j) by (apply plw_pow_pos; lia).
      assert (HBA : p ^ j < p * p ^ j).
      { apply (NatLe_drop _ _). apply plw_lt_mul_same; lia. }
      lia.
Qed.

Lemma plw_ispw_pow : forall p j : nat, 2 <= p -> 1 <= j ->
  Id (plw_ispw p (p ^ j)) true.
Proof.
  intros p j Hp Hj. unfold plw_ispw.
  apply plw_ispw_f_pow; [exact Hp | exact Hj | lia].
Qed.

(* ================= Section 4. The annulus level counter ================= *)

Definition plw_lvl_pred (p m : nat) : nat -> bool :=
  fun k => andb (Nat.ltb m k) (plw_ispw p k).

Definition plw_lvl_list (p m a n : nat) : list nat :=
  filter (plw_lvl_pred p m) (seq a n).

Definition plw_lvl_cnt (p m a n : nat) : nat :=
  length (plw_lvl_list p m a n).

(* Single-point indicator: whether p itself is a level value in (a, t]. *)
Definition plw_ind_ge (a t p : nat) : nat :=
  if andb (Nat.ltb a p) (Nat.leb p t) then 1 else 0.

(* Lift of a level-counter entry to a positive-exponent power witness. *)
Lemma plw_lvl_pred_pow : forall p m k : nat, pr_prime p ->
  Id (plw_lvl_pred p m k) true ->
  { j : nat & And (NatLe 1 j) (And (Id (p ^ j) k) (NatLe (S m) k)) }.
Proof.
  intros p m k Hpp H.
  pose proof (id_eq_SI bool _ _ H) as He.
  unfold plw_lvl_pred in He.
  apply andb_true_iff in He. destruct He as [Hlt Hik].
  destruct (plw_ispw_sound p k (NatLe_drop _ _ (fst Hpp))
              (pr_eq_id bool _ _ Hik)) as [j [Hj Hkj]].
  exists j. split.
  - exact Hj.
  - split; [exact Hkj | apply NatLe_lift; apply Nat.ltb_lt; exact Hlt].
Defined.

(* Division monotonicity: a <= t gives a/p <= t/p. *)
Lemma plw_div_le_mono_b : forall p a t : nat, 0 < p -> a <= t ->
  NatLe (a / p) (t / p).
Proof.
  intros p a t Hp H. apply NatLe_lift.
  destruct (le_lt_dec (a / p) (t / p)) as [Hle | Hlt].
  - exact Hle.
  - exfalso.
    assert (Hstep : p * (t / p) + p <= p * (a / p))
      by (apply Nat.le_trans with (p * (t / p + 1));
          [rewrite Nat.mul_add_distr_l; lia | apply Nat.mul_le_mono_l; lia]).
    pose proof (Nat.div_mod_eq a p) as Hda.
    pose proof (Nat.div_mod_eq t p) as Hdt.
    pose proof (Nat.mod_upper_bound a p ltac:(lia)) as Hba.
    pose proof (Nat.mod_upper_bound t p ltac:(lia)) as Hbt.
    lia.
Qed.

(* Lower division bridge: x < p*y gives x/p < y. *)
Lemma plw_div_lt_mul : forall p x y : nat, 0 < p -> x < p * y ->
  NatLe (S (x / p)) y.
Proof.
  intros p x y Hp Hlt. apply NatLe_lift.
  destruct (le_lt_dec y (x / p)) as [Hle | Hlt2]; [| exact Hlt2].
  exfalso.
  assert (pm : p * y <= p * (x / p)) by (apply Nat.mul_le_mono_l; exact Hle).
  pose proof (Nat.div_mod_eq x p) as Hda.
  pose proof (Nat.mod_upper_bound x p ltac:(lia)) as Hba.
  lia.
Qed.

(* Upper division bridge: p*y <= t gives y <= t/p. *)
Lemma plw_div_le_mul : forall p y t : nat, 0 < p -> p * y <= t ->
  NatLe y (t / p).
Proof.
  intros p y t Hp H. apply NatLe_lift.
  destruct (le_lt_dec y (t / p)) as [Hle | Hlt].
  - exact Hle.
  - exfalso.
    assert (Hstep : p * (t / p) + p <= p * y).
    { apply Nat.le_trans with (p * (t / p + 1)).
      - rewrite Nat.mul_add_distr_l. lia.
      - apply Nat.mul_le_mono_l. lia. }
    pose proof (Nat.div_mod_eq t p) as Hdt.
    pose proof (Nat.mod_upper_bound t p ltac:(lia)) as Hbt.
    lia.
Qed.

(* Doubling descent identity for the level count: the level list over
   (a, t] equals the single point p (when it is a level value) plus the
   level list over (a/p, t/p], transported along k' |-> p*k'. *)
Lemma plw_lvl_cnt_descent : forall p a t : nat, pr_prime p ->
  1 <= a -> a <= t -> t <= 2 * a + 1 ->
  Id (plw_lvl_cnt p a (S a) (t - a))
     (plw_ind_ge a t p + plw_lvl_cnt p (a / p) (S (a / p)) ((t / p) - (a / p))).
Proof.
  intros p a t Hpp Ha H1 H2.
  pose proof (NatLe_drop _ _ (fst Hpp)) as Hp2.
  assert (Hp1 : 1 < p) by lia.
  assert (Hpp0 : 0 < p) by lia.
  (* Inline stdlib-mirror helpers: filter with no true entry is empty;
     injection of map under a pointwise injective function. *)
  assert (Hfilnone : forall (g : nat -> bool) (l : list nat),
            (forall k, In k l -> g k = false) -> filter g l = []).
  { intros g. induction l as [| x l IHl]; intros Hall.
    - reflexivity.
    - cbn [filter]. rewrite (Hall x (or_introl eq_refl)).
      apply IHl. intros k Hk. apply Hall. apply in_cons. exact Hk. }
  assert (Hndmap : forall (fi : nat -> nat) (l : list nat),
            (forall x y, In x l -> In y l -> fi x = fi y -> x = y) ->
            NoDup l -> NoDup (map fi l)).
  { intros fi. induction l as [| x l IHl]; intros Hinj Hnd; cbn [map].
    - constructor.
    - inversion Hnd as [| x' l' Hnin Hnd']; subst. constructor.
      + intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Hfy Hiny]].
        assert (Hxy : x = y)
          by (apply Hinj; [apply in_eq | apply in_cons; exact Hiny | symmetry; exact Hfy]).
        subst y. contradiction.
      + apply IHl; [| exact Hnd'].
        intros x' y' Hx' Hy' Hf.
        apply Hinj; [apply in_cons; exact Hx' | apply in_cons; exact Hy' | exact Hf]. }
  apply pr_eq_id.
  unfold plw_lvl_cnt, plw_lvl_list.
  set (L := filter (plw_lvl_pred p a) (seq (S a) (t - a))).
  set (R := filter (plw_lvl_pred p (a / p))
                   (seq (S (a / p)) ((t / p) - (a / p)))).
  assert (HnodL : NoDup L) by (unfold L; apply NoDup_filter; apply seq_NoDup).
  assert (HnodR : NoDup R) by (unfold R; apply NoDup_filter; apply seq_NoDup).
  assert (Hsplit : length (filter (fun k => Nat.eqb k p) L) = plw_ind_ge a t p).
  { unfold plw_ind_ge.
    destruct (andb (Nat.ltb a p) (Nat.leb p t)) eqn:Eind.
    - apply andb_true_iff in Eind. destruct Eind as [E1 E2'].
      apply Nat.ltb_lt in E1. apply Nat.leb_le in E2'.
      assert (HinL : In p L).
      { unfold L. apply (proj2 (filter_In (plw_lvl_pred p a) p (seq (S a) (t - a)))).
        split.
        - rewrite in_seq. lia.
        - unfold plw_lvl_pred. apply andb_true_iff. split.
          + apply Nat.ltb_lt. exact E1.
          + unfold plw_ispw. cbn [plw_ispw_f].
            rewrite (proj2 (Nat.eqb_neq p 1) ltac:(lia)).
            rewrite Nat.eqb_refl. reflexivity. }
      assert (Hle1 : length (filter (fun k => Nat.eqb k p) L) <= 1).
      { apply Nat.le_trans with (length [p]).
        - apply NoDup_incl_length.
          + apply NoDup_filter. exact HnodL.
          + intros x Hx.
            destruct (proj1 (filter_In (fun k => Nat.eqb k p) x L) Hx)
              as [_ Hx'].
            apply Nat.eqb_eq in Hx'. left. symmetry. exact Hx'.
        - cbn [length]. lia. }
      assert (Hge1 : 1 <= length (filter (fun k => Nat.eqb k p) L)).
      { assert (HinF : In p (filter (fun k => Nat.eqb k p) L))
          by (apply (proj2 (filter_In (fun k => Nat.eqb k p) p L)); split;
              [exact HinL | apply Nat.eqb_refl]).
        destruct (filter (fun k => Nat.eqb k p) L) as [| y Lf] eqn:EF.
        - destruct HinF.
        - cbn [length]. lia. }
      lia.
    - assert (Hnil : filter (fun k => Nat.eqb k p) L = []).
      { apply Hfilnone. intros k Hk.
        unfold L in Hk.
        destruct (proj1 (filter_In (plw_lvl_pred p a) k (seq (S a) (t - a))) Hk)
          as [HkL Hk'].
        apply andb_true_iff in Hk'. destruct Hk' as [Hklt _].
        apply Nat.ltb_lt in Hklt.
        apply in_seq in HkL.
        apply Nat.eqb_neq. intro Hkp.
        apply andb_false_iff in Eind. destruct Eind as [Ef | Ef].
        - apply Nat.ltb_ge in Ef. lia.
        - apply Nat.leb_gt in Ef. lia. }
      rewrite Hnil. cbn [length]. lia. }
  assert (Hmain : length (filter (fun k => negb (Nat.eqb k p)) L) = length R).
  { assert (HinjR : NoDup (map (fun k' => p * k') R)).
    { apply Hndmap; [| exact HnodR].
      intros x y _ _ Hf. apply (plw_mul_cancel_l p); [lia | exact Hf]. }
    assert (Hincl1 : incl (filter (fun k => negb (Nat.eqb k p)) L)
                          (map (fun k' => p * k') R)).
    { intros k Hk.
      destruct (proj1 (filter_In (fun k => negb (Nat.eqb k p)) k L) Hk)
        as [HkL Hne].
      apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
      unfold L in HkL.
      destruct (proj1 (filter_In (plw_lvl_pred p a) k (seq (S a) (t - a))) HkL)
        as [Hseq Hpred0].
      destruct (plw_lvl_pred_pow p a k Hpp (pr_eq_id bool _ _ Hpred0))
        as [j [Hj [Hkj Hkl]]].
      pose proof (NatLe_drop _ _ Hj) as Hj'.
      pose proof (id_eq_SI nat _ _ Hkj) as Hkj'.
      pose proof (NatLe_drop _ _ Hkl) as Hkl'.
      assert (Hj2 : 2 <= j).
      { destruct j as [| j']; [lia |].
        destruct j' as [| j''].
        - exfalso. apply Hne. rewrite <- Hkj', Nat.pow_succ_r',
            Nat.pow_0_r, Nat.mul_1_r. reflexivity.
        - lia. }
      assert (Hj1 : 1 <= j - 1) by lia.
      assert (Hkk' : k = p * (p ^ (j - 1))).
      { rewrite <- Nat.pow_succ_r'.
        replace (S (j - 1)) with j by lia. symmetry. exact Hkj'. }
      apply in_map_iff. exists (p ^ (j - 1)).
      split; [symmetry; exact Hkk' |].
      unfold R. apply (proj2 (filter_In (plw_lvl_pred p (a / p)) (p ^ (j - 1))
                                  (seq (S (a / p)) ((t / p) - (a / p))))).
      split.
      - rewrite in_seq. split.
        + apply (NatLe_drop _ _). apply plw_div_lt_mul; [lia |].
          rewrite <- Hkk'. exact Hkl'.
        + apply Nat.le_lt_trans with (m := t / p).
          * apply (NatLe_drop _ _). apply plw_div_le_mul; [lia |].
            replace (p * p ^ (j - 1)) with k by exact Hkk'.
            apply in_seq in Hseq. lia.
          * apply Nat.lt_le_trans with (m := S (t / p)).
            -- apply Nat.lt_succ_diag_r.
            -- assert (Hm : a / p <= t / p)
                 by (apply (NatLe_drop _ _); apply plw_div_le_mono_b; lia).
               apply (NatLe_drop _ _). apply plw_succ_add_sub. lia.
      - unfold plw_lvl_pred. apply andb_true_iff. split.
        + apply Nat.ltb_lt. apply (NatLe_drop _ _).
          apply plw_div_lt_mul; [lia |].
          rewrite <- Hkk'. exact Hkl'.
        + exact (id_eq_SI bool _ _ (plw_ispw_pow p (j - 1) Hp2 Hj1)). }
    assert (Hincl2 : incl (map (fun k' => p * k') R)
                          (filter (fun k => negb (Nat.eqb k p)) L)).
    { intros x Hx. apply in_map_iff in Hx. destruct Hx as [k' [Hxk Hk'R]].
      unfold R in Hk'R.
      destruct (proj1 (filter_In (plw_lvl_pred p (a / p)) k'
                        (seq (S (a / p)) ((t / p) - (a / p)))) Hk'R)
        as [Hseq Hpred0].
      apply in_seq in Hseq.
      assert (Hpl : S (a / p) <= k').
      { apply andb_true_iff in Hpred0. apply Nat.ltb_lt.
        exact (proj1 Hpred0). }
      assert (Hxlt : a < x).
      { rewrite <- Hxk.
        pose proof (Nat.div_mod_eq a p) as Hda.
        pose proof (Nat.mod_upper_bound a p ltac:(lia)) as Hba.
        assert (Hx2 : p * (a / p) + p <= p * k').
        { rewrite <- Nat.mul_succ_r. apply Nat.mul_le_mono_l. lia. }
        lia. }
      destruct (plw_lvl_pred_pow p (a / p) k' Hpp (pr_eq_id bool _ _ Hpred0))
        as [j [Hj [Hkj _]]].
      pose proof (NatLe_drop _ _ Hj) as Hj'.
      pose proof (id_eq_SI nat _ _ Hkj) as Hkj'.
      assert (Hxle : x <= t).
      { rewrite <- Hxk.
        assert (Hkle : k' <= t / p) by lia.
        assert (Hpk : p * k' <= p * (t / p)) by (apply Nat.mul_le_mono_l; exact Hkle).
        pose proof (Nat.div_mod_eq t p) as Hdt.
        pose proof (Nat.mod_upper_bound t p ltac:(lia)) as Hbt.
        lia. }
      assert (HinL : In x L).
      { unfold L. apply filter_In. split.
        - apply in_seq. lia.
        - unfold plw_lvl_pred. rewrite <- Hxk. apply andb_true_iff. split.
          + apply Nat.ltb_lt. lia.
          + rewrite <- Hkj', <- Nat.pow_succ_r'.
            exact (id_eq_SI bool _ _ (plw_ispw_pow p (S j) Hp2 ltac:(lia))). }
      apply (proj2 (filter_In (fun k => negb (Nat.eqb k p)) x L)).
      split.
      + exact HinL.
      + apply negb_true_iff. apply Nat.eqb_neq. intro E.
        assert (Hk2 : 2 <= k').
        { rewrite <- Hkj'. apply (NatLe_drop _ _). apply plw_pow_ge2; lia. }
        assert (Hk1 : k' = 1).
        { rewrite <- Hxk in E. apply (plw_mul_cancel_l p); [lia |].
          rewrite Nat.mul_1_r. exact E. }
        lia. }
    pose proof (NoDup_incl_length HinjR Hincl2) as Hlen1.
    rewrite (id_eq_SI nat _ _ (plw_len_map (fun k' => p * k') R)) in Hlen1.
    assert (HndF : NoDup (filter (fun k => negb (Nat.eqb k p)) L))
      by (apply NoDup_filter; exact HnodL).
    pose proof (NoDup_incl_length HndF Hincl1) as Hlen2.
    rewrite (id_eq_SI nat _ _ (plw_len_map (fun k' => p * k') R)) in Hlen2.
    lia. }
  unfold plw_lvl_cnt, plw_lvl_list. fold R. fold L.
  assert (Hpart : length L = length (filter (fun k => Nat.eqb k p) L)
                           + length (filter (fun k => negb (Nat.eqb k p)) L)).
  { symmetry. apply (id_eq_SI nat). apply plw_filter_partition. }
  rewrite Hpart, Hsplit, Hmain. reflexivity.
Qed.

Lemma plw_cnt_exp_bound : forall p a t : nat, pr_prime p ->
  1 <= a -> 2 * a <= t -> t <= 2 * a + 1 ->
  NatLe (plw_ind_ge a t p + 2 * (a / p)) (t / p).
Proof.
  intros p a t [Hp2 Hpd] Ha H1 H2. apply NatLe_lift.
  pose proof (NatLe_drop _ _ Hp2) as Hp2'.
  assert (Hpp0 : 0 < p) by lia.
  pose proof (NatLe_drop _ _ (plw_div_double a p Hpp0)) as Hdbl.
  assert (Hmono : (2 * a) / p <= t / p) by (apply Nat.div_le_mono; lia).
  unfold plw_ind_ge.
  destruct (andb (Nat.ltb a p) (Nat.leb p t)) eqn:Eind.
  - apply andb_true_iff in Eind. destruct Eind as [E1 E2'].
    apply Nat.ltb_lt in E1. apply Nat.leb_le in E2'.
    assert (Ha0 : a / p = 0).
    { apply (id_eq_SI nat). apply (plw_div_unique_gen a p 0 a); lia. }
    rewrite Ha0, Nat.mul_0_r, Nat.add_0_r.
    destruct (t / p) as [| q] eqn:Et; [| lia].
    exfalso.
    pose proof (Nat.div_mod_eq t p) as Hdt.
    pose proof (Nat.mod_upper_bound t p ltac:(lia)) as Hbt.
    rewrite Et, Nat.mul_0_r, Nat.add_0_l in Hdt. lia.
  - lia.
Qed.

(* ================= Section 5. Legendre corridor: factorial extraction
   and the valuation recursion ================= *)

Lemma plw_fact_seq : forall n : nat,
  Id (fact n) (fold_right Nat.mul 1 (seq 1 n)).
Proof.
  intro n. apply pr_eq_id.
  induction n as [| n IH].
  - reflexivity.
  - cbn [fact]. rewrite IH.
    rewrite List.seq_S.
    rewrite (id_eq_SI nat _ _ (plw_fold_app _ _)).
    cbn [fold_right]. replace (1 + n) with (S n) by lia. ring.
Qed.

(* Multiples fold: the product of filter(mod p = 0)(seq 1 n) is
   p^(n/p) times the product of seq 1 (n/p). *)
Lemma plw_mult_fold : forall n p : nat, 2 <= p ->
  Id (fold_right Nat.mul 1 (filter (plw_multp p) (seq 1 n)))
     (p ^ (n / p) * fold_right Nat.mul 1 (seq 1 (n / p))).
Proof.
  intros n. induction n as [| n IH]; intros p Hp; apply pr_eq_id.
  - rewrite (id_eq_SI nat _ _ (plw_div_0 p)).
    cbn [seq filter fold_right].
    rewrite Nat.pow_0_r. reflexivity.
  - rewrite List.seq_S, List.filter_app.
    rewrite (id_eq_SI nat _ _ (plw_fold_app _ _)).
    replace (1 + n) with (S n) by lia.
    cbn [filter].
    destruct (plw_multp p (S n)) eqn:Em.
    + apply Nat.eqb_eq in Em.
      pose proof (Nat.div_mod_eq (S n) p) as Hdm.
      pose proof (Nat.mod_upper_bound (S n) p ltac:(lia)) as Hmb.
      rewrite Em in Hdm.
      assert (Hple : p <= S n).
      { apply (Nat.divide_pos_le p (S n)); [lia |].
        exists (S n / p). rewrite Nat.mul_comm. lia. }
      assert (Hq1 : 1 <= S n / p).
      { destruct (S n / p) as [| q] eqn:Eq; [| lia].
        exfalso. lia. }
      destruct (S n / p) as [| q] eqn:Eq.
      { exfalso. lia. }
      assert (Hsn : S n = p * S q) by lia.
      assert (Hmp : n / p = q).
      { assert (Hstep : (S n - 1) / p = S n / p - 1).
        { apply (id_eq_SI nat). apply plw_div_pred;
            [lia | exists (S q); rewrite Nat.mul_comm; lia | lia]. }
        replace (S n - 1) with n in Hstep by lia.
        rewrite Eq in Hstep. lia. }
      rewrite (IH p Hp), Hmp, Hsn, Nat.pow_succ_r'.
      rewrite List.seq_S.
      rewrite (id_eq_SI nat _ _ (plw_fold_app _ _)).
      cbn [fold_right]. replace (1 + q) with (S q) by lia.
      ring.
    + apply Nat.eqb_neq in Em.
      pose proof (id_eq_SI nat _ _
        (plw_div_step (S n) p ltac:(lia) Em)) as Hstep.
      replace (S n - 1) with n in Hstep by lia.
      rewrite (IH p Hp), Hstep.
      change (fold_right Nat.mul 1 (@nil nat)) with 1. ring.
Qed.

(* The p-free part of the factorial carries no factor p. *)
Lemma plw_nonmult_nodvd : forall p n : nat, pr_prime p ->
  Id (Nat.eqb (fold_right Nat.mul 1
        (filter (fun k => negb (plw_multp p k)) (seq 1 n)) mod p) 0) false.
Proof.
  intros p n Hpp.
  pose proof (NatLe_drop _ _ (fst Hpp)) as Hp2.
  destruct (Nat.eqb (fold_right Nat.mul 1
             (filter (fun k => negb (plw_multp p k)) (seq 1 n)) mod p) 0)
    eqn:E.
  - exfalso. apply Nat.eqb_eq in E.
    assert (Hcore : Nat.divide p (fold_right Nat.mul 1
                  (filter (fun k => negb (plw_multp p k)) (seq 1 n)))).
    { apply pr_mod0_dvd; [lia | exact E]. }
    clear E. revert n Hcore.
    induction n as [| n IH]; intro Hd.
    + cbn [seq filter fold_right] in Hd. apply Nat.divide_1_r in Hd.
      pose proof (plw_pow_pos p 0 ltac:(lia)). lia.
    + rewrite List.seq_S in Hd.
      replace (1 + n) with (S n) in Hd by lia.
      rewrite List.filter_app in Hd. cbn [filter] in Hd.
      destruct (plw_multp p (S n)) eqn:Em.
      * cbn [negb filter] in Hd.
        rewrite (id_eq_SI nat _ _ (plw_fold_app _ _)) in Hd.
        change (fold_right Nat.mul 1 (@nil nat)) with 1 in Hd.
        rewrite Nat.mul_1_r in Hd. exact (IH Hd).
      * cbn [negb filter] in Hd.
        rewrite (id_eq_SI nat _ _ (plw_fold_app _ _)) in Hd.
        change (fold_right Nat.mul 1 (S n :: nil)) with (S n * 1) in Hd.
        rewrite Nat.mul_1_r in Hd.
        assert (Hpp1 : 1 <= p) by lia.
        destruct (plm_prime_dvd_mul p
                    (fold_right Nat.mul 1
                       (filter (fun k => negb (plw_multp p k)) (seq 1 n)))
                    (S n) Hpp Hd) as [H1 | H2].
        -- exact (IH H1).
        -- unfold plw_multp in Em.
           pose proof (id_eq_SI nat _ _
             (pr_dvd_mod0 p (S n) Hpp1 H2)) as Hm0.
           rewrite Hm0 in Em. simpl in Em. discriminate Em.
  - apply id_refl.
Qed.

(* Factorial extraction: fact n = p^(n/p) * fact(n/p) * (p-free part). *)
Lemma plw_fact_extract : forall p n : nat, 2 <= p ->
  Id (fact n) (p ^ (n / p) * fact (n / p)
          * fold_right Nat.mul 1
              (filter (fun k => negb (plw_multp p k)) (seq 1 n))).
Proof.
  intros p n Hp. apply pr_eq_id.
  pose proof (id_eq_SI nat _ _ (plw_fact_seq n)) as Hfs.
  pose proof (id_eq_SI nat _ _ (plw_fold_partition (plw_multp p) (seq 1 n)))
    as Hfp.
  pose proof (id_eq_SI nat _ _ (plw_mult_fold n p Hp)) as Hmf.
  pose proof (id_eq_SI nat _ _ (plw_fact_seq (n / p))) as Hfs2.
  rewrite Hfs. rewrite Hfp. rewrite Hmf. rewrite <- Hfs2. reflexivity.
Qed.

(* Valuation recursion: v_p(fact n) = n/p + v_p(fact (n/p)) for n >= 1. *)
Lemma plw_v_fact_descent : forall p n : nat, pr_prime p -> 1 <= n ->
  Id (plm_v p (fact n)) (n / p + plm_v p (fact (n / p))).
Proof.
  intros p n [Hp2 Hpd] Hn.
  pose proof (NatLe_drop _ _ Hp2) as Hp2'.
  assert (Hp1 : 1 < p) by lia.
  assert (Hx : fact n = p ^ (n / p) * fact (n / p)
          * fold_right Nat.mul 1
              (filter (fun k => negb (plw_multp p k)) (seq 1 n))).
  { apply (id_eq_SI nat). apply plw_fact_extract. exact Hp2'. }
  pose proof (NatLe_drop _ _ (plw_fact_pos n)) as Hf1.
  pose proof (NatLe_drop _ _ (plw_fact_pos (n / p))) as Hf2.
  assert (HR1 : 1 <= fold_right Nat.mul 1
                  (filter (fun k => negb (plw_multp p k)) (seq 1 n))).
  { apply (NatLe_drop _ _). apply plw_fold_pos.
    intros x Hx0.
    destruct (proj1 (filter_In (fun k => negb (plw_multp p k)) x (seq 1 n)) Hx0)
      as [Hxq _].
    apply in_seq in Hxq. lia. }
  assert (HR0 : plm_v p (fold_right Nat.mul 1
                  (filter (fun k => negb (plw_multp p k)) (seq 1 n))) = 0).
  { destruct (plm_v p (fold_right Nat.mul 1
        (filter (fun k => negb (plw_multp p k)) (seq 1 n)))) as [| v] eqn:Ev;
      [reflexivity | exfalso].
    assert (Hd1 : Nat.divide (p ^ 1) (fold_right Nat.mul 1
                  (filter (fun k => negb (plw_multp p k)) (seq 1 n)))).
    { apply (proj2 (plw_v_char p (fold_right Nat.mul 1
            (filter (fun k => negb (plw_multp p k)) (seq 1 n))) 1 Hp1 HR1)).
      lia. }
    rewrite Nat.pow_1_r in Hd1.
    pose proof (id_eq_SI bool _ _
      (plw_nonmult_nodvd p n (pair Hp2 Hpd))) as Hf.
    pose proof (id_eq_SI nat _ _
      (pr_dvd_mod0 p (fold_right Nat.mul 1
         (filter (fun k => negb (plw_multp p k)) (seq 1 n)))
         ltac:(lia) Hd1)) as Hm0.
    rewrite Hm0 in Hf. simpl in Hf. discriminate Hf. }
  apply pr_eq_id.
  rewrite Hx.
  rewrite (plw_v_mul p (p ^ (n / p) * fact (n / p))
             (fold_right Nat.mul 1
                 (filter (fun k => negb (plw_multp p k)) (seq 1 n)))
             (pair Hp2 Hpd)
             (Nat.mul_le_mono _ _ _ _
                (plw_pow_pos p (n / p) ltac:(lia)) Hf2)
             HR1).
  rewrite (plw_v_mul p (p ^ (n / p)) (fact (n / p)) (pair Hp2 Hpd)
             (plw_pow_pos p (n / p) ltac:(lia)) Hf2).
  rewrite plw_pow_v_eq by exact Hp1.
  rewrite HR0, Nat.add_0_r. reflexivity.
Qed.

(* Factorial interval split: fact (a+b) = fact a times the product
   over a+1..a+b. *)
Lemma plw_fact_split : forall a b : nat,
  Id (fact (a + b)) (fact a * fold_right Nat.mul 1 (seq (S a) b)).
Proof.
  intros a b. apply pr_eq_id.
  induction b as [| b IH].
  - rewrite Nat.add_0_r, Nat.mul_1_r. reflexivity.
  - replace (a + S b) with (S (a + b)) by lia.
    cbn [fact].
    rewrite IH.
    rewrite List.seq_S.
    rewrite (id_eq_SI nat _ _ (plw_fold_app _ _)).
    cbn [fold_right].
    replace (S a + b) with (a + S b) by lia.
    ring.
Qed.

(* Bridge between the interval product and h3_prod_from. *)
Lemma plw_h3_seq : forall a n : nat,
  Id (h3_prod_from a n) (fold_right Nat.mul 1 (seq a n)).
Proof.
  intros a n. apply pr_eq_id.
  induction n as [| n IH].
  - reflexivity.
  - rewrite List.seq_S.
    rewrite (id_eq_SI nat _ _ (plw_fold_app _ _)).
    cbn [fold_right h3_prod_from]. rewrite IH.
    ring.
Qed.

Lemma plw_v_1 : forall p : nat, 1 < p -> Id (plm_v p 1) 0.
Proof.
  intros p Hp. destruct (plm_v p 1) as [| v] eqn:Ev.
  - apply id_refl.
  - exfalso.
    assert (Hd : Nat.divide (p ^ S v) 1) by (rewrite <- Ev; apply plm_v_dvd).
    apply Nat.divide_1_r in Hd.
    assert (Hge : 2 <= p ^ S v).
    { apply (NatLe_drop _ _). apply plw_pow_ge2; lia. }
    lia.
Qed.

(* ================= Section 6. Paired even/odd induction: the level count
   enters the binomial valuation ================= *)

Lemma plw_E_pair : forall p a : nat, pr_prime p ->
  And (NatLe (plw_lvl_cnt p a (S a) a + 2 * plm_v p (fact a))
             (plm_v p (fact (2 * a))))
      (NatLe (plw_lvl_cnt p a (S a) (S a) + 2 * plm_v p (fact a))
             (plm_v p (fact (2 * a + 1)))).
Proof.
  intro p.
  apply (well_founded_induction_type Wf_nat.lt_wf
           (fun a => pr_prime p ->
              And (NatLe (plw_lvl_cnt p a (S a) a + 2 * plm_v p (fact a))
                         (plm_v p (fact (2 * a))))
                  (NatLe (plw_lvl_cnt p a (S a) (S a) + 2 * plm_v p (fact a))
                         (plm_v p (fact (2 * a + 1)))))).
  intros a IH Hpp.
  pose proof (NatLe_drop _ _ (fst Hpp)) as Hp2.
  destruct a as [| m].
  - assert (Hp1 : 1 < p) by lia.
    pose proof (id_eq_SI nat _ _ (plw_v_1 p Hp1)) as Hv1.
    split.
    + apply NatLe_lift.
      cbn [plw_lvl_cnt plw_lvl_list seq filter length fact].
      rewrite Hv1. lia.
    + apply NatLe_lift.
      cbn [plw_lvl_cnt plw_lvl_list seq filter length fact
           plw_lvl_pred plw_ispw plw_ispw_f Nat.eqb andb Nat.ltb Nat.leb].
      rewrite Hv1. lia.
  - assert (Hpp0 : 0 < p) by lia.
    remember (S m / p) as ad eqn:Ead.
    assert (Hltad : ad < S m) by (rewrite Ead; apply Nat.div_lt; lia).
    destruct (IH ad Hltad Hpp) as [IH2 IH3].
    pose proof (NatLe_drop _ _ IH2) as IH2'.
    pose proof (NatLe_drop _ _ IH3) as IH3'.
    split.
    + apply NatLe_lift.
      assert (Hdc : plw_lvl_cnt p (S m) (S (S m)) (2 * S m - S m)
                    = plw_ind_ge (S m) (2 * S m) p
                      + plw_lvl_cnt p (S m / p) (S (S m / p))
                          ((2 * S m / p) - (S m / p))).
      { apply (id_eq_SI nat).
        apply (plw_lvl_cnt_descent p (S m) (2 * S m) Hpp);
          lia. }
      replace (2 * S m - S m) with (S m) in Hdc by lia.
      assert (Hv2 : plm_v p (fact (2 * S m))
                    = 2 * S m / p + plm_v p (fact (2 * S m / p))).
      { apply (id_eq_SI nat). apply (plw_v_fact_descent p (2 * S m) Hpp); lia. }
      assert (Hv1 : plm_v p (fact (S m)) = S m / p + plm_v p (fact (S m / p))).
      { apply (id_eq_SI nat). apply (plw_v_fact_descent p (S m) Hpp); lia. }
      pose proof (plw_div2_even (S m) p Hpp0) as Hb2.
      rewrite <- Ead in Hb2.
      assert (Hal : plw_ind_ge (S m) (2 * S m) p + 2 * (S m / p) <= 2 * S m / p).
      { apply (NatLe_drop _ _).
        apply (plw_cnt_exp_bound p (S m) (2 * S m) Hpp); lia. }
      rewrite <- Ead in Hal.
      destruct Hb2 as [Hb2 | Hb2].
      * pose proof (id_eq_SI nat _ _ Hb2) as Hb2'.
        rewrite Hb2' in Hv2, Hdc, Hal.
        replace (2 * ad - S m / p) with ad in Hdc by lia.
        rewrite Hdc, Hv2, Hv1.
        rewrite <- Ead.
        lia.
      * pose proof (id_eq_SI nat _ _ Hb2) as Hb2'.
        rewrite Hb2' in Hv2, Hdc, Hal.
        replace (2 * ad + 1 - S m / p) with (S ad) in Hdc by lia.
        rewrite Hdc, Hv2, Hv1.
        rewrite <- Ead.
        lia.
    + apply NatLe_lift.
      assert (Hdc : plw_lvl_cnt p (S m) (S (S m)) (2 * S m + 1 - S m)
                    = plw_ind_ge (S m) (2 * S m + 1) p
                      + plw_lvl_cnt p (S m / p) (S (S m / p))
                          (((2 * S m + 1) / p) - (S m / p))).
      { apply (id_eq_SI nat).
        apply (plw_lvl_cnt_descent p (S m) (2 * S m + 1) Hpp);
          lia. }
      replace (2 * S m + 1 - S m) with (S (S m)) in Hdc by lia.
      assert (Hv3 : plm_v p (fact (2 * S m + 1))
                    = (2 * S m + 1) / p + plm_v p (fact ((2 * S m + 1) / p))).
      { apply (id_eq_SI nat).
        apply (plw_v_fact_descent p (2 * S m + 1) Hpp); lia. }
      assert (Hv1 : plm_v p (fact (S m)) = S m / p + plm_v p (fact (S m / p))).
      { apply (id_eq_SI nat). apply (plw_v_fact_descent p (S m) Hpp); lia. }
      pose proof (plw_div2_odd (S m) p Hpp0) as Hb3.
      rewrite <- Ead in Hb3.
      assert (Hal : plw_ind_ge (S m) (2 * S m + 1) p + 2 * (S m / p)
                    <= (2 * S m + 1) / p).
      { apply (NatLe_drop _ _).
        apply (plw_cnt_exp_bound p (S m) (2 * S m + 1) Hpp); lia. }
      rewrite <- Ead in Hal.
      destruct Hb3 as [Hb3 | Hb3].
      * pose proof (id_eq_SI nat _ _ Hb3) as Hb3'.
        rewrite Hb3' in Hv3, Hdc, Hal.
        replace (2 * ad - S m / p) with ad in Hdc by lia.
        rewrite Hdc, Hv3, Hv1.
        rewrite <- Ead.
        lia.
      * pose proof (id_eq_SI nat _ _ Hb3) as Hb3'.
        rewrite Hb3' in Hv3, Hdc, Hal.
        replace (2 * ad + 1 - S m / p) with (S ad) in Hdc by lia.
        rewrite Hdc, Hv3, Hv1.
        rewrite <- Ead.
        lia.
Qed.

(* ================= Section 7. The annulus level count is a lower bound
   for the binomial valuation ================= *)

Theorem plw_binom_ge_annulus_levels : forall p m : nat,
  pr_prime p -> 1 <= m ->
  NatLe (plw_lvl_cnt p m (S m) m) (plm_v p (hl_binom (2 * m) m)).
Proof.
  intros p m Hpp Hm. apply NatLe_lift.
  destruct (plw_E_pair p m Hpp) as [HE2 _].
  pose proof (NatLe_drop _ _ HE2) as HE2'.
  assert (Hid : hl_binom (2 * m) m * fact m * fact m = fact (2 * m)).
  { replace (2 * m) with (m + m) by lia.
    pose proof (id_eq_SI nat _ _ (plw_fact_split m m)) as Hsp.
    pose proof (id_eq_SI nat _ _ (plw_h3_seq (S m) m)) as Hh3.
    pose proof (hl_id_eq nat _ _ (h3_prod_binom_fact m m)) as Hhbf.
    rewrite Hsp. rewrite <- Hh3. rewrite Hhbf. ring. }
  rewrite <- Hid in HE2'.
  rewrite (plw_v_mul p (hl_binom (2 * m) m * fact m) (fact m) Hpp
             (Nat.mul_le_mono _ _ _ _
                (plw_binom_pos (2 * m) m ltac:(lia))
                (NatLe_drop _ _ (plw_fact_pos m)))
             (NatLe_drop _ _ (plw_fact_pos m))) in HE2'.
  rewrite (plw_v_mul p (hl_binom (2 * m) m) (fact m) Hpp
             (plw_binom_pos (2 * m) m ltac:(lia))
             (NatLe_drop _ _ (plw_fact_pos m))) in HE2'.
  lia.
Qed.

(* ================= Section 8. The exponent bridge:
   maxpow(2m) <= maxpow(m) + level count ================= *)

Lemma plw_maxpow_split : forall p m j : nat, pr_prime p -> 1 <= m ->
  p ^ j <= 2 * m -> NatLe j (plw_maxpow p m + plw_lvl_cnt p m (S m) m).
Proof.
  intros p m j [Hp2 Hpd] Hm Hpj. apply NatLe_lift.
  pose proof (NatLe_drop _ _ Hp2) as Hp2'.
  assert (Hp1 : 1 < p) by lia.
  assert (Hfilin : forall (g : nat -> bool) (l : list nat) (k : nat),
            In k (filter g l) -> In k l /\ g k = true).
  { intros g. induction l as [| x l IHl]; intros k H.
    - destruct H.
    - cbn [filter] in H. destruct (g x) eqn:Ex; cbn in H.
      + destruct H as [H | H].
        * subst k. split; [apply in_eq | exact Ex].
        * destruct (IHl k H) as [Hin Hg].
          split; [apply in_cons; exact Hin | exact Hg].
      + destruct (IHl k H) as [Hin Hg].
        split; [apply in_cons; exact Hin | exact Hg]. }
  assert (Hndmap : forall (fi : nat -> nat) (l : list nat),
            (forall x y, In x l -> In y l -> fi x = fi y -> x = y) ->
            NoDup l -> NoDup (map fi l)).
  { intros fi. induction l as [| x l IHl]; intros Hinj Hnd; cbn [map].
    - constructor.
    - inversion Hnd as [| x' l' Hnin Hnd']; subst. constructor.
      + intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Hfy Hiny]].
        assert (Hxy : x = y)
          by (apply Hinj; [apply in_eq | apply in_cons; exact Hiny | symmetry; exact Hfy]).
        subst y. contradiction.
      + apply IHl; [| exact Hnd'].
        intros x' y' Hx' Hy' Hf.
        apply Hinj; [apply in_cons; exact Hx' | apply in_cons; exact Hy' | exact Hf]. }
  set (l1 := filter (fun i => Nat.leb (p ^ i) m) (seq 1 j)).
  set (l2 := filter (fun i => negb (Nat.leb (p ^ i) m)) (seq 1 j)).
  assert (Hpart : length l1 + length l2 = j).
  { unfold l1, l2.
    pose proof (id_eq_SI nat _ _
      (plw_filter_partition (fun i => Nat.leb (p ^ i) m) (seq 1 j))) as Hp0.
    rewrite (id_eq_SI nat _ _ (plw_length_seq j 1)) in Hp0.
    exact Hp0. }
  assert (Hl1 : length l1 <= plw_maxpow p m).
  { assert (Hnd : NoDup l1) by (unfold l1; apply NoDup_filter; apply seq_NoDup).
    assert (Hincl : incl l1 (seq 1 (plw_maxpow p m))).
    { intros i Hi. unfold l1 in Hi.
      destruct (proj1 (filter_In (fun i => Nat.leb (p ^ i) m) i (seq 1 j)) Hi)
        as [Hin Hleb].
      apply Nat.leb_le in Hleb.
      apply in_seq in Hin. destruct Hin as [Hgei Hij].
      apply in_seq. split; [lia |].
      destruct (le_lt_dec i (plw_maxpow p m)) as [Hle | Hgt]; [lia |].
      exfalso.
      pose proof (plw_maxpow_ceil p m Hp1) as Hcl.
      assert (Hpj2 : p ^ S (plw_maxpow p m) <= p ^ i)
        by (apply Nat.pow_le_mono_r; lia).
      lia. }
    apply Nat.le_trans with (length (seq 1 (plw_maxpow p m))).
    - apply NoDup_incl_length; assumption.
    - rewrite (id_eq_SI nat _ _ (plw_length_seq (plw_maxpow p m) 1)).
      apply Nat.le_refl. }
  assert (Hl2 : length l2 <= plw_lvl_cnt p m (S m) m).
  { assert (Hmap : NoDup (map (fun i => p ^ i) l2)).
    { apply Hndmap.
      - unfold l2. intros x y Hx Hy Hf.
        destruct (proj1 (filter_In (fun i => negb (Nat.leb (p ^ i) m)) x (seq 1 j)) Hx)
          as [Hxs _].
        destruct (proj1 (filter_In (fun i => negb (Nat.leb (p ^ i) m)) y (seq 1 j)) Hy)
          as [Hys _].
        apply in_seq in Hxs. apply in_seq in Hys.
        destruct (le_lt_dec x y) as [Hle | Hlt].
        + destruct (Nat.eq_dec x y) as [Exy | Nxy]; [exact Exy |].
          exfalso. assert (Hxy : x < y) by lia.
          pose proof (plw_pow_lt_mono p x y Hp1 Hxy). lia.
        + exfalso. pose proof (plw_pow_lt_mono p y x Hp1 Hlt). lia.
      - unfold l2. apply NoDup_filter. apply seq_NoDup. }
    assert (Hincl : incl (map (fun i => p ^ i) l2) (plw_lvl_list p m (S m) m)).
    { intros x Hx. apply in_map_iff in Hx. destruct Hx as [i [Hxi Hin]].
      unfold l2 in Hin.
      destruct (proj1 (filter_In (fun i => negb (Nat.leb (p ^ i) m)) i (seq 1 j)) Hin)
        as [Hinq Hnb].
      apply negb_true_iff in Hnb.
      apply Nat.leb_gt in Hnb.
      apply in_seq in Hinq. destruct Hinq as [Hgei Hij].
      unfold plw_lvl_list.
      apply (proj2 (filter_In (plw_lvl_pred p m) x (seq (S m) m))).
      split.
      - apply in_seq. split.
        + lia.
        + assert (Hpi2 : p ^ i <= 2 * m).
          { apply Nat.le_trans with (p ^ j); [| exact Hpj].
            apply Nat.pow_le_mono_r; [lia |]. lia. }
          lia.
      - unfold plw_lvl_pred. apply andb_true_iff. split.
        + apply Nat.ltb_lt. lia.
        + rewrite <- Hxi.
          exact (id_eq_SI bool _ _ (plw_ispw_pow p i Hp2' Hgei)). }
    pose proof (NoDup_incl_length Hmap Hincl) as Hlen.
    rewrite (id_eq_SI nat _ _ (plw_len_map (fun i => p ^ i) l2)) in Hlen.
    unfold plw_lvl_cnt. exact Hlen. }
  rewrite <- Hpart.
  lia.
Qed.

(* ================= Section 9. The sharpened per-prime step:
   p^maxpow(2m) divides L(m) * C(2m, m) with no slack ================= *)

Theorem plw_lcm2m_pow_dvd_sharp : forall p m : nat, pr_prime p -> 1 <= m ->
  plw_dvd_t (p ^ plw_maxpow p (2 * m))
            (hl_lcm_upto m * hl_binom (2 * m) m).
Proof.
  intros p m Hpp Hm.
  pose proof (NatLe_drop _ _ (fst Hpp)) as Hp2.
  assert (Hp1 : 1 < p) by lia.
  assert (Hfinal : Nat.divide (p ^ plw_maxpow p (2 * m))
                              (hl_lcm_upto m * hl_binom (2 * m) m)).
  { pose proof (plw_maxpow_dvd_upto p (2 * m)) as Hdu.
    destruct Hdu as [Hle2 | Hzero]; [| exfalso; lia].
    pose proof (plw_maxpow_split p m (plw_maxpow p (2 * m)) Hpp Hm Hle2)
      as Hsplit.
    pose proof (NatLe_drop _ _ Hsplit) as Hsplit'.
    assert (Hd1 : Nat.divide (p ^ plw_maxpow p m) (hl_lcm_upto m)).
    { apply (proj2 (plw_pow_dvd_lcm_iff p m (plw_maxpow p m) Hpp Hm)).
      destruct (plw_maxpow_dvd_upto p m) as [H | H0]; [exact H | exfalso; lia]. }
    assert (Hd2 : Nat.divide (p ^ plw_lvl_cnt p m (S m) m) (hl_binom (2 * m) m)).
    { apply (proj2 (plw_v_char p (hl_binom (2 * m) m)
               (plw_lvl_cnt p m (S m) m) Hp1
               (plw_binom_pos (2 * m) m ltac:(lia)))).
      apply (NatLe_drop _ _). apply plw_binom_ge_annulus_levels; assumption. }
    assert (Hcomb : Nat.divide
                      (p ^ (plw_maxpow p m + plw_lvl_cnt p m (S m) m))
                      (hl_lcm_upto m * hl_binom (2 * m) m)).
    { rewrite Nat.pow_add_r. apply plw_dvd_mul_mono; assumption. }
    apply (Nat.divide_trans (p ^ plw_maxpow p (2 * m))
               (p ^ (plw_maxpow p m + plw_lvl_cnt p m (S m) m)));
      [apply plw_pow_le_dvd; lia | exact Hcomb]. }
  apply plw_dvd_t_lift.
  - pose proof (plw_pow_pos p (plw_maxpow p (2 * m)) ltac:(lia)). lia.
  - exact Hfinal.
Qed.

(* ================= Section 10. Quotient extraction:
   L(2m) = L(m) * M with each prime power of M inside C(2m, m) ================= *)

Lemma plw_dvd_lcm_l : forall a b : nat, plw_dvd_t a (Nat.lcm a b).
Proof.
  intros a b. destruct a as [| a'].
  - unfold plw_dvd_t. rewrite Nat.lcm_0_l, Nat.mod_0_r. apply id_refl.
  - apply plw_dvd_t_lift; [lia | apply Nat.divide_lcm_l].
Qed.

Lemma plw_lcm_upto_dvd_mono : forall n k : nat,
  plw_dvd_t (hl_lcm_upto n) (hl_lcm_upto (n + k)).
Proof.
  intros n k. induction k as [| k IH].
  - rewrite Nat.add_0_r.
    apply plw_dvd_t_lift; [apply plw_lcm_pos | apply Nat.divide_refl].
  - replace (n + S k) with (S (n + k)) by lia.
    cbn [hl_lcm_upto].
    apply plw_dvd_t_lift.
    + apply plw_lcm_pos.
    + apply (Nat.divide_trans (hl_lcm_upto n) (hl_lcm_upto (n + k))).
      * exact (plw_dvd_t_drop _ _ IH).
      * exact (plw_dvd_t_drop _ _ (plw_dvd_lcm_l (hl_lcm_upto (n + k))
                                     (S (n + k)))).
Qed.

Theorem plw_lcm2m_split : forall m : nat, 1 <= m ->
  { M : nat & And (Id (hl_lcm_upto (2 * m)) (hl_lcm_upto m * M))
                  (forall p : nat, pr_prime p ->
                     plw_dvd_t (p ^ plm_v p M) (hl_binom (2 * m) m)) }.
Proof.
  intros m Hm.
  assert (Hdv : Nat.divide (hl_lcm_upto m) (hl_lcm_upto (2 * m))).
  { replace (2 * m) with (m + m) by lia.
    exact (plw_dvd_t_drop _ _ (plw_lcm_upto_dvd_mono m m)). }
  (* The quotient is carried as data: M := L(2*m) / L(m). *)
  assert (Hmod0 : hl_lcm_upto (2 * m) mod hl_lcm_upto m = 0).
  { apply Nat.eqb_eq.
    pose proof (plw_lcm_upto_dvd_mono m m) as Hdvd.
    replace (m + m) with (2 * m) in Hdvd by lia.
    exact (id_eq_SI bool _ _ Hdvd). }
  exists (hl_lcm_upto (2 * m) / hl_lcm_upto m). split.
  - apply pr_eq_id.
    exact (proj2 (Nat.Div0.div_exact (hl_lcm_upto (2 * m)) (hl_lcm_upto m))
                  Hmod0).
  - intros p Hpp.
    assert (Hp1 : 1 < p) by (pose proof (NatLe_drop _ _ (fst Hpp)); lia).
    assert (HL : 1 <= hl_lcm_upto m) by apply plw_lcm_pos.
    assert (HC : 1 <= hl_binom (2 * m) m) by (apply plw_binom_pos; lia).
    assert (Hdmeq : hl_lcm_upto (2 * m) = hl_lcm_upto m * (hl_lcm_upto (2 * m) / hl_lcm_upto m))
      by exact (proj2 (Nat.Div0.div_exact (hl_lcm_upto (2 * m)) (hl_lcm_upto m))
                      Hmod0).
    assert (HposM : 1 <= hl_lcm_upto (2 * m) / hl_lcm_upto m).
    { destruct (Nat.eq_dec (hl_lcm_upto (2 * m) / hl_lcm_upto m) 0)
        as [Ez | Nez].
      - exfalso. pose proof (plw_lcm_pos (2 * m)) as Hp2.
        rewrite Ez, Nat.mul_0_r in Hdmeq. lia.
      - lia. }
    assert (Hval : plw_maxpow p (2 * m)
                   = plw_maxpow p m + plm_v p (hl_lcm_upto (2 * m) / hl_lcm_upto m)).
    { rewrite <- (plw_v_lcm_upto p (2 * m) Hpp).
      rewrite <- (plw_v_lcm_upto p m Hpp).
      rewrite Hdmeq at 1.
      rewrite (plw_v_mul p (hl_lcm_upto m)
                 (hl_lcm_upto (2 * m) / hl_lcm_upto m) Hpp HL HposM).
      reflexivity. }
    pose proof (plw_lcm2m_pow_dvd_sharp p m Hpp Hm) as Hsharp.
    assert (HvC : plw_maxpow p (2 * m)
                  <= plm_v p (hl_lcm_upto m * hl_binom (2 * m) m)).
    { apply (plw_v_le_dvd p (hl_lcm_upto m * hl_binom (2 * m) m)
               (plw_maxpow p (2 * m)) Hp1).
      - apply Nat.le_trans with (1 * 1); [lia |].
        apply Nat.mul_le_mono; assumption.
      - exact (plw_dvd_t_drop _ _ Hsharp). }
    rewrite (plw_v_mul p (hl_lcm_upto m) (hl_binom (2 * m) m) Hpp HL HC) in HvC.
    rewrite <- (plw_v_lcm_upto p m Hpp) in Hval.
    apply plw_dvd_t_lift.
    + pose proof (plw_pow_pos p (plm_v p (hl_lcm_upto (2 * m) / hl_lcm_upto m))
                    ltac:(lia)). lia.
    + apply (proj2 (plw_v_char p (hl_binom (2 * m) m)
                      (plm_v p (hl_lcm_upto (2 * m) / hl_lcm_upto m)) Hp1 HC)).
      lia.
Defined.

(* ================= Section 11. The global merge machine: per-prime
   power bounds assemble into one divisibility ================= *)

(* A prime dividing a prime power forces equal bases. *)
Lemma plw_prime_dvd_pow_eq : forall p q d : nat,
  pr_prime p -> pr_prime q -> Nat.divide q (p ^ d) -> Id p q.
Proof.
  intros p q d Hpp Hqq Hd. apply pr_eq_id.
  pose proof (NatLe_drop _ _ (fst Hpp)) as Hp2.
  pose proof (snd Hpp) as Hpd.
  pose proof (NatLe_drop _ _ (fst Hqq)) as Hq2.
  pose proof (snd Hqq) as Hqd.
  assert (Hqle : q <= p ^ d)
    by (apply Nat.divide_pos_le; [apply plw_pow_pos; lia | exact Hd]).
  induction d as [| d IH].
  - rewrite Nat.pow_0_r in Hqle. lia.
  - destruct (plm_prime_dvd_mul q p (p ^ d) Hqq Hd) as [H | H].
    + assert (Hqp : q <= p)
        by (apply Nat.divide_pos_le; [lia | exact H]).
      destruct (le_lt_dec p q) as [Hge | Hlt].
      * lia.
      * exfalso.
        pose proof (id_eq_SI bool _ _
          (Hpd q (NatLe_lift _ _ Hq2) (NatLe_lift _ _ Hlt))) as Hf.
        pose proof (id_eq_SI nat _ _
          (pr_dvd_mod0 q p ltac:(lia) H)) as Hm0.
        rewrite Hm0 in Hf. simpl in Hf. discriminate Hf.
    + assert (Hqle2 : q <= p ^ d)
        by (apply Nat.divide_pos_le; [apply plw_pow_pos; lia | exact H]).
      exact (IH H Hqle2).
Qed.

(* On a distinct base the r-valuation of a p-power vanishes. *)
Lemma plw_v_pow_zero : forall r p d : nat,
  pr_prime r -> pr_prime p -> (p = r -> False) -> Id (plm_v r (p ^ d)) 0.
Proof.
  intros r p d Hrr Hpp Hne. apply pr_eq_id.
  pose proof (NatLe_drop _ _ (fst Hrr)) as Hr2.
  pose proof (NatLe_drop _ _ (fst Hpp)) as Hp2.
  destruct (plm_v r (p ^ d)) as [| v] eqn:Ev; [reflexivity | exfalso].
  assert (Hk1 : 1 <= p ^ d).
  { destruct (Nat.eq_dec (p ^ d) 0) as [Ez | Ez]; [| lia].
    exfalso. rewrite Ez in Ev.
    change (plm_v r 0) with 0 in Ev. discriminate Ev. }
  assert (Hd1 : Nat.divide (r ^ 1) (p ^ d)).
  { apply (proj2 (plw_v_char r (p ^ d) 1 (ltac:(lia)) Hk1)). lia. }
  assert (Hrd2 : Nat.divide r (p ^ d)).
  { apply (Nat.divide_trans r (r ^ 1) (p ^ d));
      [rewrite Nat.pow_1_r; apply Nat.divide_refl | exact Hd1]. }
  apply Hne. exact (id_eq_SI nat _ _
    (plw_prime_dvd_pow_eq p r d Hpp Hrr Hrd2)).
Qed.

(* A prime power is coprime to any part free of that prime. *)
Lemma plw_gcd_powcoprime : forall p d x : nat,
  pr_prime p -> (Nat.divide p x -> False) -> Id (Nat.gcd (p ^ d) x) 1.
Proof.
  intros p d x Hpp Hnd. apply pr_eq_id.
  destruct (Nat.eq_dec (Nat.gcd (p ^ d) x) 1) as [E1 | NE1]; [exact E1 |].
  exfalso.
  pose proof (NatLe_drop _ _ (fst Hpp)) as Hp2.
  assert (Hg1 : 1 <= Nat.gcd (p ^ d) x).
  { apply Nat.neq_0_lt_0. intro Hz.
    assert (Hgd : Nat.divide (Nat.gcd (p ^ d) x) (p ^ d))
      by apply Nat.gcd_divide_l.
    rewrite Hz in Hgd. apply Nat.divide_0_l in Hgd.
    pose proof (plw_pow_pos p d ltac:(lia)) as Hpos. lia. }
  assert (Hg2 : 2 <= Nat.gcd (p ^ d) x) by lia.
  destruct (pr_min_factor_exists (Nat.gcd (p ^ d) x) Hg2) as [r [Hrg Hrr]].
  assert (Hrpd : Nat.divide r (p ^ d)).
  { apply (Nat.divide_trans r (Nat.gcd (p ^ d) x) (p ^ d));
      [exact Hrg | apply Nat.gcd_divide_l]. }
  assert (Hpr : p = r).
  { apply (id_eq_SI nat).
    apply (plw_prime_dvd_pow_eq p r d);
      [exact Hpp | exact Hrr | exact Hrpd]. }
  apply Hnd. apply (Nat.divide_trans p (Nat.gcd (p ^ d) x) x).
  - rewrite <- Hpr in Hrg. exact Hrg.
  - apply Nat.gcd_divide_r.
Qed.

(* Global merge: if the prime-power factor p ^ plm_v p M lands in C for
   every prime p dividing M, then M divides C (strong induction on the
   least prime factor). *)
Theorem plw_dvd_of_prime_pows : forall M C : nat,
  1 <= M ->
  (forall p : nat, pr_prime p -> Nat.divide p M ->
     plw_dvd_t (p ^ plm_v p M) C) ->
  plw_dvd_t M C.
Proof.
  intro M0.
  apply (well_founded_induction_type Wf_nat.lt_wf
           (fun M => forall C : nat, 1 <= M ->
              (forall p : nat, pr_prime p -> Nat.divide p M ->
                 plw_dvd_t (p ^ plm_v p M) C) ->
              plw_dvd_t M C)).
  intros M IH C Hm Hpow.
  destruct M as [| M'].
  - exfalso. lia.
  - destruct (Nat.eq_dec (S M') 1) as [E1 | Hne].
    + rewrite E1. unfold plw_dvd_t. rewrite Nat.mod_1_r. apply id_refl.
    + assert (Hm2 : 2 <= S M') by lia.
      destruct (pr_min_factor_exists (S M') Hm2) as [p [Hpm Hpp]].
      assert (Hp1 : 1 < p) by (pose proof (NatLe_drop _ _ (fst Hpp)); lia).
      assert (Hp0 : 0 < p) by lia.
      pose proof Hpow as Hpow0.
      specialize (Hpow p Hpp Hpm).
      (* The cofactor is carried as data: q := S M' / p ^ plm_v p (S M'). *)
      remember (S M' / p ^ plm_v p (S M')) as q eqn:Eqd.
      assert (Hdv : Nat.divide (p ^ plm_v p (S M')) (S M')) by apply plm_v_dvd.
      assert (Hmodq : S M' mod p ^ plm_v p (S M') = 0).
      { exact (id_eq_SI nat _ _
                 (pr_dvd_mod0 (p ^ plm_v p (S M')) (S M')
                    ltac:(pose proof (plw_pow_pos p (plm_v p (S M')) Hp0); lia)
                    Hdv)). }
      pose proof (Nat.div_mod_eq (S M') (p ^ plm_v p (S M'))) as Hdmq.
      rewrite Hmodq in Hdmq.
      assert (Hq : S M' = p ^ plm_v p (S M') * q) by lia.
      assert (Hq1 : 1 <= q).
      { destruct q as [| q']; [| lia].
        rewrite Nat.mul_0_r in Hq. lia. }
      assert (Hpnd : Nat.divide p q -> False).
      { intros [t Ht].
        remember (plm_v p (S M')) as w eqn:Ew.
        assert (Hbig : Nat.divide (p ^ S w) (S M')).
        { rewrite Hq. exists t. rewrite Ht, Nat.pow_succ_r'. ring. }
        rewrite Ew in Hbig.
        exact (plm_v_max p (S M') Hp1 ltac:(lia) Hbig). }
      assert (HMlt : q < S M').
      { rewrite Hq, Nat.mul_comm.
        assert (Hv1 : 1 <= plm_v p (S M')).
        { destruct (plm_v p (S M')) eqn:Evw; [| lia].
          exfalso. apply (plm_v_max p (S M') Hp1 ltac:(lia)).
          rewrite Evw, Nat.pow_1_r. exact Hpm. }
        assert (H2p : 2 <= p ^ plm_v p (S M')).
        { apply (NatLe_drop _ _). apply plw_pow_ge2; lia. }
        assert (Hq2 : q * 1 < q * p ^ plm_v p (S M')).
        { apply (proj1 (Nat.mul_lt_mono_pos_l q 1 (p ^ plm_v p (S M')) ltac:(lia))); lia. }
        rewrite Nat.mul_1_r in Hq2. exact Hq2. }
      assert (HqM : Nat.divide q (S M')).
      { exists (p ^ plm_v p (S M')). rewrite Hq at 1. ring. }
      assert (HqC : Nat.divide q C).
      { assert (HqC0 : plw_dvd_t q C).
        { apply (IH q HMlt C Hq1).
          intros r Hrr Hrq.
          assert (HrqM : Nat.divide r (S M')).
          { exact (Nat.divide_trans r q (S M') Hrq HqM). }
          specialize (Hpow0 r Hrr HrqM).
          assert (Hne2 : p = r -> False).
          { intro Hpr. rewrite <- Hpr in Hrq. exact (Hpnd Hrq). }
          assert (Hvr : plm_v r (S M') = plm_v r q).
          { rewrite Hq, Nat.mul_comm.
            rewrite (plw_v_mul r q (p ^ plm_v p (S M')) Hrr Hq1
                       (plw_pow_pos p (plm_v p (S M')) ltac:(lia))).
            rewrite (id_eq_SI nat _ _
                       (plw_v_pow_zero r p (plm_v p (S M')) Hrr Hpp Hne2)).
            lia. }
          rewrite <- Hvr. exact Hpow0. }
        exact (plw_dvd_t_drop _ _ HqC0). }
      assert (Hgcd : Nat.gcd (p ^ plm_v p (S M')) q = 1).
      { apply (id_eq_SI nat).
        apply (plw_gcd_powcoprime p (plm_v p (S M')) q);
          [exact Hpp | exact Hpnd]. }
      assert (Hfin : Nat.divide (p ^ plm_v p (S M') * q) C).
      { apply (plm_dvd_mul_coprime (p ^ plm_v p (S M')) q C);
          [exact (plw_dvd_t_drop _ _ Hpow) | exact HqC | exact Hgcd]. }
      remember (p ^ plm_v p (S M') * q) as B2 eqn:EB2.
      assert (Hsq : S M' = q * p ^ plm_v p (S M')).
      { rewrite Hq at 1. rewrite EB2. ring. }
      clear Hq. rename Hsq into Hq.
      assert (HB2 : B2 = p ^ plm_v p (S M') * q) by (rewrite EB2; ring).
      clear EB2.
      apply plw_dvd_t_lift.
      * lia.
      * apply (Nat.divide_trans (S M') B2 C).
        -- rewrite Hq. rewrite HB2. exists 1. ring.
        -- exact Hfin.
Qed.

(* ================= Section 12. Assembly of the global half-step:
   L(2m) divides C(2m, m) * L(m) ================= *)

Theorem plw_lcm2m_divide : forall m : nat, 1 <= m ->
  plw_dvd_t (hl_lcm_upto (2 * m)) (hl_binom (2 * m) m * hl_lcm_upto m).
Proof.
  intros m Hm.
  destruct (plw_lcm2m_split m Hm) as [M [Heq Hpp]].
  assert (HMpos : 1 <= M).
  { destruct M as [| M']; [| lia].
    exfalso. pose proof (plw_lcm_pos (2 * m)) as Hp2.
    pose proof (id_eq_SI nat _ _ Heq) as Heq'.
    rewrite Heq', Nat.mul_0_r in Hp2. lia. }
  assert (HM : Nat.divide M (hl_binom (2 * m) m)).
  { apply (plw_dvd_t_drop _ _).
    apply (plw_dvd_of_prime_pows M (hl_binom (2 * m) m)).
    - exact HMpos.
    - intros p Hp _. apply Hpp. exact Hp. }
  apply plw_dvd_t_lift.
  - pose proof (plw_lcm_pos (2 * m)). lia.
  - assert (Hdv : Nat.divide (hl_lcm_upto (2 * m))
                             (hl_binom (2 * m) m * hl_lcm_upto m)).
    { pose proof (id_eq_SI nat _ _ Heq) as Heq'.
      rewrite Heq', (Nat.mul_comm (hl_binom (2 * m) m) (hl_lcm_upto m)).
      apply plw_dvd_mul_mono; [apply Nat.divide_refl | exact HM]. }
    exact Hdv.
Qed.

(* ================= Section 13. Numeric pins on small instances
   (vm_compute only, arguments at most 10, bases at most 3) ================= *)

Lemma plw_ispw_smoke_2_8 : Id (plw_ispw 2 8) true.
Proof. vm_compute. apply id_refl. Qed.

Lemma plw_ispw_smoke_2_12 : Id (plw_ispw 2 12) false.
Proof. vm_compute. apply id_refl. Qed.

Lemma plw_ispw_smoke_3_9 : Id (plw_ispw 3 9) true.
Proof. vm_compute. apply id_refl. Qed.

(* Annulus level counts: for p = 2 the levels inside (5, 10] number one
   (the value 8), and inside (2, 4] likewise one (the value 4). *)
Lemma plw_lvl_cnt_smoke_2_5 : Id (plw_lvl_cnt 2 5 6 5) 1.
Proof. vm_compute. apply id_refl. Qed.

Lemma plw_lvl_cnt_smoke_2_2 : Id (plw_lvl_cnt 2 2 3 2) 1.
Proof. vm_compute. apply id_refl. Qed.

(* Main-theorem instances: L(10) = 2520 divides C(10,5) * L(5) = 252 * 60;
   L(6) = 60 divides 20 * 3. *)
Lemma plw_lcm2m_divide_smoke_5 :
  plw_dvd_t (hl_lcm_upto 10) (hl_binom 10 5 * hl_lcm_upto 5).
Proof. vm_compute. apply id_refl. Qed.

Lemma plw_lcm2m_divide_smoke_3 :
  plw_dvd_t (hl_lcm_upto 6) (hl_binom 6 3 * hl_lcm_upto 3).
Proof. vm_compute. apply id_refl. Qed.

(* ================= Section 14. Assumption audit, one line per statement ================= *)

Print Assumptions plw_dvd_t_drop.
Print Assumptions plw_dvd_t_lift.
Print Assumptions plw_len_map.
Print Assumptions plw_fold_app.
Print Assumptions plw_filter_partition.
Print Assumptions plw_fold_partition.
Print Assumptions plw_length_seq.
Print Assumptions plw_div_0.
Print Assumptions plw_div_unique_gen.
Print Assumptions plw_div_mul.
Print Assumptions plw_div_pred.
Print Assumptions plw_div_step.
Print Assumptions plw_div2_even.
Print Assumptions plw_div2_odd.
Print Assumptions plw_div_double.
Print Assumptions plw_pow_le_base.
Print Assumptions plw_lt_mul_same.
Print Assumptions plw_succ_add_sub.
Print Assumptions plw_pow_ge2.
Print Assumptions plw_coprime_fold_dvd.
Print Assumptions plw_pow_coprime_of_prime_coprime.
Print Assumptions plw_ispw_f_sound.
Print Assumptions plw_ispw_sound.
Print Assumptions plw_ispw_f_pow.
Print Assumptions plw_ispw_pow.
Print Assumptions plw_lvl_pred_pow.
Print Assumptions plw_div_le_mono_b.
Print Assumptions plw_div_lt_mul.
Print Assumptions plw_div_le_mul.
Print Assumptions plw_lvl_cnt_descent.
Print Assumptions plw_cnt_exp_bound.
Print Assumptions plw_fact_pos.
Print Assumptions plw_fold_pos.
Print Assumptions plw_fact_seq.
Print Assumptions plw_mult_fold.
Print Assumptions plw_nonmult_nodvd.
Print Assumptions plw_fact_extract.
Print Assumptions plw_v_fact_descent.
Print Assumptions plw_fact_split.
Print Assumptions plw_h3_seq.
Print Assumptions plw_v_1.
Print Assumptions plw_E_pair.
Print Assumptions plw_binom_ge_annulus_levels.
Print Assumptions plw_maxpow_split.
Print Assumptions plw_lcm2m_pow_dvd_sharp.
Print Assumptions plw_dvd_lcm_l.
Print Assumptions plw_lcm_upto_dvd_mono.
Print Assumptions plw_lcm2m_split.
Print Assumptions plw_prime_dvd_pow_eq.
Print Assumptions plw_v_pow_zero.
Print Assumptions plw_gcd_powcoprime.
Print Assumptions plw_dvd_of_prime_pows.
Print Assumptions plw_lcm2m_divide.
Print Assumptions plw_ispw_smoke_2_8.
Print Assumptions plw_ispw_smoke_2_12.
Print Assumptions plw_ispw_smoke_3_9.
Print Assumptions plw_lvl_cnt_smoke_2_5.
Print Assumptions plw_lvl_cnt_smoke_2_2.
Print Assumptions plw_lcm2m_divide_smoke_5.
Print Assumptions plw_lcm2m_divide_smoke_3.

(* ================= Section 15. Extraction face: the computational core
   separates out with no Prop component ================= *)

From Stdlib Require Import Extraction.
Separate Extraction plw_ispw.
