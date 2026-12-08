(* ========================================================================= *)
(* Mission:        Clock-order leaf 1 (f1, ticket NMATH-EXEC-20261206, d1    *)
(*                 recipe): the corrected prime-power lcm law in the          *)
(*                 coprime-decomposition form.  For odd, coprime a and b the  *)
(*                 multiplicative order of 16 modulo a*b equals the lcm of    *)
(*                 the two factor orders.  This is the unconditional engine   *)
(*                 behind the d1 step-2 law ord_m(16) = lcm over p^e || m     *)
(*                 (any prime-power decomposition satisfies the coprimality   *)
(*                 side condition intrinsically, so the law holds for every  *)
(*                 k without a k-side condition).                            *)
(*                 The order is the structurally bounded search ord16b       *)
(*                 (searches t = 1..m, total by construction); the d1 draft   *)
(*                 fuel-form ord16/fuel-adequacy shape is re-scoped here:     *)
(*                 adequacy is baked into the search bound via a pigeonhole  *)
(*                 success lemma, removing the Euler/phi(m) invariant the    *)
(*                 d1 L6 risk note flagged.  Mathematical content unchanged. *)
(*                 Registered deviation from d1 draft face shapes (fuel-free *)
(*                 canonical statements).                                    *)
(* Dependencies:   Rocq Stdlib (Bool, PeanoNat, NArith, ZArith, Lia, List),  *)
(*                 C0_SetOrderQ (BoolEq carrier).                            *)
(* References:     d1-clock-structure.md SS1.3 steps 0-2 and SS3 draft;      *)
(*                 pn10 SS1 pinned notation; pn6 fuel/search discipline.     *)
(* Constructivity: Zero assumption imports, zero Admitted, zero Coq.Reals.  Canonical    *)
(*                 statement faces are Set-carried BoolEq and end Defined.   *)
(*                 Supporting divisibility/gcd lemmas are Prop-face proof    *)
(*                 bridges (extraction-erased) and end Qed with this inline  *)
(*                 registration, mirroring the pn0 toolbox convention.       *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" a2_clock_prime_pow_lcm.v             *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith Lia List.
Require Import C0_SetOrderQ.

(* Scope neutralization: C0_SetOrderQ opens Q_scope, which would hijack the *)
(* nat notations +, -, <=, < and numeral patterns of this leaf; every Q     *)
(* construct is avoided on the nat side by closing the scope here (pn6      *)
(* precedent).                                                              *)
Close Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Section 0.  The bounded-search order and its hit predicate          *)
(* ------------------------------------------------------------------ *)

Definition hit16 (m t : nat) : bool :=
  Nat.eqb (Nat.pow 16 t mod m) 1.

Fixpoint go16 (m t fuel : nat) : nat :=
  match fuel with
  | O => O
  | S f => if hit16 m t then t else go16 m (S t) f
  end.

Definition ord16b (m : nat) : nat := go16 m 1 m.

(* ------------------------------------------------------------------ *)
(* Section 1.  Elementary nat helpers (Prop-face proof bridges, Qed     *)
(* with inline registration per the pn0 convention)                    *)
(* ------------------------------------------------------------------ *)

Lemma mul_pos : forall x y : nat, 0 < x -> 0 < y -> 0 < x * y.
Proof. intros [|x] [|y]; simpl; lia. Qed.

Lemma pow16_pos : forall t : nat, 0 < Nat.pow 16 t.
Proof. intros t. apply Nat.pow_lower_bound. lia. Qed.

Lemma pos_id : forall m : nat, Z.pos (Pos.of_nat (S m)) = Z.of_nat (S m).
Proof.
  induction m as [|m IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ.
    change (Pos.of_nat (S (S m))) with (Pos.succ (Pos.of_nat (S m))).
    rewrite Pos2Z.inj_succ. rewrite IH. reflexivity.
Qed.

Lemma eqb_true_intro : forall a b : nat, a = b -> BoolEq (Nat.eqb a b) true.
Proof. intros a b H. rewrite H. rewrite Nat.eqb_refl. apply booleq_refl. Defined.

Lemma gcd_one_r : forall n : nat, Nat.gcd n 1 = 1.
Proof. intros n. apply Nat.divide_1_r. apply Nat.gcd_divide_r. Qed.

Lemma gcd_one_l : forall n : nat, Nat.gcd 1 n = 1.
Proof. intros n. rewrite Nat.gcd_comm. apply gcd_one_r. Qed.

(* Descent: an odd modulus absorbing one factor 2 (Euclid parity halving).
   The quotient parity flips once, then the modulus is even, contradiction. *)
Lemma odd_div_two : forall m q w : nat, Nat.odd m = true -> 2 * w = q * m -> Nat.divide m w.
Proof.
  intros m q w Ho Hprod.
  destruct (Nat.Even_or_Odd q) as [[k Hk] | [k Hk]].
  - (* q even: 2 * w = 2 * k * m cancels down to w = k * m *)
    rewrite Hk in Hprod.
    replace (2 * k) with ((k) + (k)) in Hprod by lia.
    rewrite Nat.mul_add_distr_r in Hprod.
    replace (k * m + k * m) with (2 * (k * m)) in Hprod by lia.
    assert (H2n : 2 <> 0) by lia.
    apply (proj1 (Nat.mul_cancel_l w (k * m) 2 H2n)) in Hprod.
    exists k. exact Hprod.
  - (* q odd: left side even, right side odd, contradiction *)
    exfalso.
    pose proof (Nat.odd_mul q m) as Hom.
    rewrite Ho in Hom.
    rewrite <- Hprod in Hom.
    assert (H2w : Nat.odd (2 * w) = false).
    { rewrite Nat.odd_mul. simpl. reflexivity. }
    rewrite H2w in Hom.
    rewrite Hk in Hom.
    rewrite Nat.odd_add in Hom.
    rewrite Nat.odd_mul in Hom.
    simpl in Hom. discriminate.
Qed.

(* Descent: an odd modulus dividing 2^k * w divides w. *)
Lemma odd_div_pow2 : forall m k w : nat, Nat.odd m = true -> Nat.divide m (Nat.pow 2 k * w) -> Nat.divide m w.
Proof.
  intros m k w Ho Hd. induction k as [|k IH].
  - rewrite Nat.pow_0_r, Nat.mul_1_l in Hd. exact Hd.
  - destruct Hd as [q Hq].
    replace (Nat.pow 2 (S k) * w) with (2 * (Nat.pow 2 k * w)) in Hq
      by (rewrite Nat.pow_succ_r by lia; lia).
    pose proof (odd_div_two m q (Nat.pow 2 k * w) Ho Hq) as IHh.
    exact (IH IHh).
Qed.

(* mod-direction transfer: congruence to one gives divisibility of x - 1. *)
Lemma divide_sub_one : forall m x : nat, 2 <= m -> x mod m = 1 -> Nat.divide m (x - 1).
Proof.
  intros m x Hm Hmod. pose proof (Nat.div_mod x m ltac:(lia)) as H.
  rewrite Hmod in H. rewrite Nat.mul_comm in H.
  exists (x / m). lia.
Qed.

(* Reverse transfer: divisibility of x - 1 gives the congruence to one. *)
Lemma mod_one_of_add : forall m x q : nat, 2 <= m -> x = m * q + 1 -> x mod m = 1.
Proof.
  intros m x q Hm Hx. rewrite Hx. rewrite (Nat.add_comm (m * q) 1).
  rewrite (Nat.mul_comm m q).
  rewrite (Nat.Div0.mod_add 1 q m).
  apply Nat.mod_small. lia.
Qed.

(* Truncated-subtraction commutes with a summand under positivity; this *)
(* toolchain's lia rejects the atom form directly (probe23), so it is    *)
(* proven by destructing x.                                             *)
Lemma sub_add_commute : forall A x : nat, 1 <= x -> A + (x - 1) = (A + x) - 1.
Proof.
  intros A x Hx. destruct x as [|x']; [lia|]. lia.
Qed.

(* Truncated-subtraction distribution over positive factors. *)
Lemma pow_sub_distr : forall x p : nat, 1 <= x -> 1 <= p -> x * (p - 1) + (x - 1) = x * p - 1.
Proof.
  intros x p Hx Hp. destruct p as [|p']; [lia|].
  replace (S p' - 1) with p' by lia.
  assert (Hmul : x * S p' = x * p' + x) by (rewrite Nat.mul_succ_r; reflexivity).
  rewrite Hmul. apply sub_add_commute. exact Hx.
Qed.

(* Iterated exponent congruence: x = 1 mod a lifts over any exponent u. *)
Lemma divides_pow_iter : forall a u x : nat, 1 <= x -> Nat.divide a (x - 1) -> Nat.divide a (Nat.pow x u - 1).
Proof.
  intros a u x Hxpos H0. induction u as [|u IH].
  - rewrite Nat.pow_0_r. apply Nat.divide_0_r.
  - destruct H0 as [s Hs].
    destruct IH as [K HK].
    pose proof (Nat.pow_lower_bound x u ltac:(lia)) as Hpu.
    assert (HKeq : Nat.pow x u = K * a + 1) by lia.
    exists (x * K + s).
    rewrite Nat.pow_succ_r by lia.
    rewrite HKeq.
    rewrite Nat.mul_add_distr_l.
    rewrite Nat.mul_1_r.
    rewrite Nat.mul_assoc.
    rewrite <- sub_add_commute by exact Hxpos.
    rewrite Hs.
    rewrite <- Nat.mul_add_distr_r.
    reflexivity.
Qed.

(* 16^k is a power of two. *)
Lemma pow16_is_pow2 : forall k : nat, Nat.pow 16 k = Nat.pow 2 (4 * k).
Proof. intros k. rewrite Nat.pow_mul_r. replace (2 ^ 4) with 16 by reflexivity. reflexivity. Qed.

(* Monotonicity of 16^t along the exponent. *)
Lemma pow16_mono : forall i j : nat, i <= j -> Nat.pow 16 i <= Nat.pow 16 j.
Proof.
  intros i j Hle.
  replace j with (i + (j - i)) by lia.
  rewrite Nat.pow_add_r.
  assert (H1 : Nat.pow 16 i * 1 <= Nat.pow 16 i * Nat.pow 16 (j - i))
    by (apply Nat.mul_le_mono_l; apply Nat.pow_lower_bound; lia).
  rewrite Nat.mul_1_r in H1. exact H1.
Qed.

(* gcd-multiplicative law: coprime factors keep the product coprime. *)
Lemma gcd_mul_coprime : forall x y z : nat, Nat.gcd x z = 1 -> Nat.gcd y z = 1 -> Nat.gcd (x * y) z = 1.
Proof.
  intros x y z Hxz Hyz.
  set (g := Nat.gcd (x * y) z).
  assert (Hgx : Nat.gcd g x = 1).
  { apply Nat.gcd_unique.
    - apply Nat.divide_1_l.
    - apply Nat.divide_1_l.
    - intros q Hqg Hqx.
      assert (Hqz : Nat.divide q z).
      { apply Nat.divide_trans with g; [exact Hqg | apply Nat.gcd_divide_r]. }
      pose proof (Nat.gcd_greatest x z q Hqx Hqz) as Hd.
      rewrite Hxz in Hd. exact Hd. }
  pose proof (Nat.gcd_divide_l (x * y) z) as Hgl. fold g in Hgl.
  pose proof (Nat.gcd_divide_r (x * y) z) as Hgz2. fold g in Hgz2.
  pose proof (Nat.gauss g x y Hgl Hgx) as Hgy.
  pose proof (Nat.gcd_greatest y z g Hgy Hgz2) as Hgz.
  rewrite Hyz in Hgz. apply Nat.divide_1_r. exact Hgz.
Qed.

(* Coprime combine: two coprime divisors of x multiply into a divisor. *)
Lemma coprime_combine : forall m1 m2 x : nat,
  m1 <> 0 -> m2 <> 0 ->
  Nat.divide m1 x -> Nat.divide m2 x -> Nat.gcd m1 m2 = 1 ->
  Nat.divide (m1 * m2) x.
Proof.
  intros m1 m2 x Hn1 Hn2 H1 H2 Hg.
  pose proof (proj1 (Nat.gcd_1_lcm_mul m1 m2 Hn1 Hn2) Hg) as Hlcm.
  rewrite <- Hlcm. apply Nat.lcm_least; assumption.
Qed.

(* A congruence to one transfers down along a divisibility of moduli. *)
Lemma hit16_down : forall m d t : nat, 2 <= m -> 2 <= d -> Nat.divide d m ->
  hit16 m t = true -> hit16 d t = true.
Proof.
  intros m d t Hm2 Hd2 Hdv Hhit.
  assert (Hmod : Nat.pow 16 t mod m = 1).
  { unfold hit16 in Hhit. apply Nat.eqb_eq. exact Hhit. }
  pose proof (divide_sub_one m (Nat.pow 16 t) Hm2 Hmod) as H1.
  assert (Hdd : Nat.divide d (Nat.pow 16 t - 1))
    by (apply Nat.divide_trans with m; assumption).
  unfold hit16.
  destruct Hdd as [z Hz].
  pose proof (pow16_pos t) as Hpt.
  apply Nat.eqb_eq.
  rewrite (Nat.mul_comm z d) in Hz.
  apply (mod_one_of_add d (Nat.pow 16 t) z Hd2). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 2.  Existence of a hit: pigeonhole over residues            *)
(* ------------------------------------------------------------------ *)

(* Duplicate extraction from a non-NoDup image of a stream prefix. *)
Lemma no_dup_seq_map_dup : forall (f : nat -> nat) (N : nat),
  ~ NoDup (map f (seq 0 N)) ->
  exists i j : nat, (i < j)%nat /\ (j < N)%nat /\ f i = f j.
Proof.
  intros f N. induction N as [|N IH].
  - simpl. intros H. exfalso. exact (H (NoDup_nil nat)).
  - rewrite seq_S, map_app. simpl (0 + N).
    intros Hnd.
    destruct (in_dec Nat.eq_dec (f N) (map f (seq 0 N))) as [Hin | Hnin].
    + apply in_map_iff in Hin. destruct Hin as [y [Hfy Hiny]].
      apply in_seq in Hiny.
      exists y. exists N.
      split; [lia | split; [lia | exact Hfy]].
    + assert (Hprev : ~ NoDup (map f (seq 0 N))).
      { intro Hcontra.
        apply Hnd.
        apply NoDup_app.
        - exact Hcontra.
        - apply NoDup_cons_iff. split.
          + intros Hf0. exact Hf0.
          + apply NoDup_nil.
        - intros a Ha [Heq | Habs].
          * apply Hnin. rewrite Heq. exact Ha.
          * exact Habs. }
      destruct (IH Hprev) as [i [j [Hlt1 [Hlt2 Hfeq]]]].
      exists i. exists j. split; [exact Hlt1 | split; [lia | exact Hfeq]].
Qed.

(* The pigeonhole: for odd m >= 2 some t in 1..m carries 16^t = 1 mod m. *)
Lemma pigeonhole_hit : forall m : nat, Nat.odd m = true -> 2 <= m ->
  exists t : nat, 1 <= t /\ t <= m /\ hit16 m t = true.
Proof.
  intros m Ho Hm.
  set (f := fun t => Nat.pow 16 t mod m).
  assert (Hnd : ~ NoDup (map f (seq 0 (S m)))).
  { intros Hd.
    assert (Hlen : length (map f (seq 0 (S m))) = S m).
    { rewrite length_map, length_seq. reflexivity. }
    assert (Hincl : incl (map f (seq 0 (S m))) (seq 0 m)).
    { intros y Hy.
      apply in_map_iff in Hy. destruct Hy as [t [Htf Hint]].
      apply in_seq in Hint.
      apply in_seq. split; [lia | ].
      unfold f in Htf. subst y.
      pose proof (Nat.mod_upper_bound (Nat.pow 16 t) m ltac:(lia)) as Hb.
      lia. }
    pose proof (NoDup_incl_length Hd Hincl) as Hle.
    rewrite length_seq in Hle. lia. }
  destruct (no_dup_seq_map_dup f (S m) Hnd) as [i [j [Hlt1 [Hlt2 Hfeq]]]].
  assert (Hmono : Nat.pow 16 i <= Nat.pow 16 j) by (apply pow16_mono; lia).
  pose proof (Nat.div_mod (Nat.pow 16 i) m ltac:(lia)) as Hi.
  pose proof (Nat.div_mod (Nat.pow 16 j) m ltac:(lia)) as Hj.
  unfold f in Hfeq.
  rewrite <- Hfeq in Hj.
  assert (Hdivij : Nat.divide m (Nat.pow 16 j - Nat.pow 16 i)).
  { exists (Nat.pow 16 j / m - Nat.pow 16 i / m).
    rewrite Nat.mul_sub_distr_r.
    rewrite Nat.mul_comm in Hi. rewrite Nat.mul_comm in Hj. lia. }
  assert (Hpow : Nat.pow 16 (i + (j - i)) = Nat.pow 16 i * Nat.pow 16 (j - i))
    by (apply Nat.pow_add_r).
  replace (i + (j - i)) with j in Hpow by lia.
  assert (Hfac : Nat.divide m (Nat.pow 16 i * (Nat.pow 16 (j - i) - 1))).
  { rewrite Nat.mul_sub_distr_l.
    rewrite Nat.mul_1_r.
    rewrite <- Hpow.
    exact Hdivij. }
  rewrite pow16_is_pow2 in Hfac.
  assert (Hred : Nat.divide m (Nat.pow 16 (j - i) - 1))
    by (apply (odd_div_pow2 m (4 * i)); assumption).
  exists (j - i). split; [lia | split; [lia |]].
  unfold hit16.
  destruct Hred as [z Hz].
  rewrite (Nat.mul_comm z m) in Hz.
  pose proof (pow16_pos (j - i)) as Hpr.
  apply Nat.eqb_eq.
  apply (mod_one_of_add m (Nat.pow 16 (j - i)) z Hm).
  lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 3.  The bounded-search order: hit, minimality, character    *)
(* ------------------------------------------------------------------ *)

(* If a hit exists inside the search window the search does not give up. *)
Lemma go16_no_giveup : forall m fuel t : nat,
  1 <= t ->
  (exists r : nat, t <= r /\ r < t + fuel /\ hit16 m r = true) ->
  go16 m t fuel <> 0.
Proof.
  intros m fuel. induction fuel as [|fuel IH]; intros t Ht1 [r [Hr1 [Hr2 Hhit]]].
  - simpl in Hr2. lia.
  - simpl. destruct (hit16 m t) eqn:E.
    + lia.
    + apply (IH (S t)); [lia | ].
      assert (Htr : t <> r).
      { intro Hc. subst r. rewrite Hhit in E. discriminate. }
      exists r. split; [lia | split; [lia | exact Hhit]].
Qed.

(* Search result: hit + prefix minimality. *)
Lemma go16_hit_min : forall m fuel t : nat,
  (forall r : nat, 1 <= r -> r < t -> hit16 m r = false) ->
  go16 m t fuel <> 0 ->
  hit16 m (go16 m t fuel) = true /\
  (forall r : nat, 1 <= r -> r < go16 m t fuel -> hit16 m r = false).
Proof.
  intros m fuel. induction fuel as [|fuel IH]; intros t Hinv Hne.
  - simpl in Hne. simpl. destruct (Hne eq_refl).
  - simpl. destruct (hit16 m t) eqn:E.
    + split; [exact E | exact Hinv].
    + apply (IH (S t)).
      * intros r Hr1 Hr2.
        destruct (Nat.eq_dec r t) as [->|Hneq].
        -- exact E.
        -- apply Hinv; lia.
      * simpl in Hne. rewrite E in Hne. simpl in Hne. exact Hne.
Qed.

(* Full specification of the bounded-search order. *)
Lemma ord16b_spec : forall m : nat, Nat.odd m = true -> 2 <= m ->
  hit16 m (ord16b m) = true /\
  1 <= ord16b m /\
  ord16b m <= m /\
  (forall r : nat, 1 <= r -> r < ord16b m -> hit16 m r = false).
Proof.
  intros m Ho Hm.
  destruct (pigeonhole_hit m Ho Hm) as [t [Ht1 [Ht2 Hhit]]].
  assert (Hne : go16 m 1 m <> 0).
  { apply go16_no_giveup; [lia | ].
    exists t. split; [lia | split; [lia | exact Hhit]]. }
  destruct (go16_hit_min m m 1 ltac:(intros r Hr1 Hr2; lia) Hne) as [Hhitmin Hmin].
  unfold ord16b.
  split; [exact Hhitmin | split; [lia | split; [ | exact Hmin]]].
  destruct (Nat.le_gt_cases (go16 m 1 m) m) as [Hle | Hgt].
  - exact Hle.
  - exfalso.
    assert (Hfalse : hit16 m t = false) by (apply Hmin; lia).
    rewrite Hfalse in Hhit. discriminate.
Qed.

(* Order character: any hit exponent is a multiple of the order. *)
Lemma ord16b_char : forall m t : nat, Nat.odd m = true -> 2 <= m ->
  hit16 m t = true -> Nat.divide (ord16b m) t.
Proof.
  intros m t Ho Hm Hhit.
  destruct (ord16b_spec m Ho Hm) as [HhitT [HT1 [HT2 Hmin]]].
  pose proof (Nat.div_mod t (ord16b m) ltac:(lia)) as Hdm.
  remember (t / (ord16b m)) as q eqn:HEq.
  remember (t mod (ord16b m)) as r eqn:HEr.
  assert (Htr : t = q * (ord16b m) + r)
    by (rewrite Hdm, HEq, HEr; rewrite Nat.mul_comm; reflexivity).
  destruct (Nat.eq_dec r 0) as [Hr0 | Hrpos].
  - exists q. rewrite Htr, Hr0, Nat.add_0_r. reflexivity.
  - exfalso.
    (* mod-level route: no truncated-subtraction algebra needed *)
    assert (Hmodt : Nat.pow 16 t mod m = 1)
      by (unfold hit16 in Hhit; apply Nat.eqb_eq; exact Hhit).
    assert (HmodT : Nat.pow 16 (ord16b m) mod m = 1)
      by (unfold hit16 in HhitT; apply Nat.eqb_eq; exact HhitT).
    assert (Hmodq : forall k : nat, Nat.pow (Nat.pow 16 (ord16b m)) k mod m = 1).
    { induction k as [|k' IHk].
      - rewrite Nat.pow_0_r. apply Nat.mod_small. lia.
      - rewrite Nat.pow_succ_r by lia.
        rewrite <- Nat.Div0.mul_mod_idemp_l.
        rewrite HmodT.
        rewrite Nat.mul_1_l.
        exact IHk. }
    rewrite Htr in Hmodt.
    rewrite (Nat.mul_comm q (ord16b m)) in Hmodt.
    rewrite (Nat.pow_add_r 16 (ord16b m * q) r) in Hmodt.
    rewrite (Nat.pow_mul_r 16 (ord16b m) q) in Hmodt.
    rewrite <- Nat.Div0.mul_mod_idemp_l in Hmodt.
    rewrite (Hmodq q) in Hmodt.
    rewrite Nat.mul_1_l in Hmodt.
    (* 16^r mod m = 1 while r is a strictly smaller positive miss-free point *)
    assert (Hhitr : hit16 m r = true).
    { unfold hit16. apply Nat.eqb_eq. exact Hmodt. }
    pose proof (Nat.mod_upper_bound t (ord16b m) ltac:(lia)) as Hrub.
    assert (Hfr : hit16 m r = false) by (apply Hmin; lia).
    rewrite Hhitr in Hfr. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 4.  The canonical face: coprime-decomposition lcm law       *)
(* ------------------------------------------------------------------ *)

Theorem a2_clock_prime_pow_lcm : forall a b : nat,
  Nat.odd a = true -> Nat.odd b = true -> 2 <= a -> 2 <= b ->
  Nat.gcd a b = 1 ->
  BoolEq (Nat.eqb (ord16b (a * b)) (Nat.lcm (ord16b a) (ord16b b))) true.
Proof.
  intros a b Ha Hb Ha2 Hb2 Hgcd.
  assert (Hab : Nat.odd (a * b) = true).
  { rewrite Nat.odd_mul, Ha, Hb. reflexivity. }
  assert (Hab2 : 2 <= a * b).
  { pose proof (mul_pos a b ltac:(lia) ltac:(lia)) as Hp. lia. }
  destruct (ord16b_spec (a * b) Hab Hab2) as [HhitT [HT1 _]].
  destruct (ord16b_spec a Ha Ha2) as [HhitA [HA1 _]].
  destruct (ord16b_spec b Hb Hb2) as [HhitB [HB1 _]].
  set (T := ord16b (a * b)).
  set (A := ord16b a).
  set (B := ord16b b).
  assert (HA : hit16 a T = true).
  { apply (hit16_down (a * b) a T Hab2 Ha2); [apply Nat.divide_factor_l | exact HhitT]. }
  assert (HB : hit16 b T = true).
  { apply (hit16_down (a * b) b T Hab2 Hb2); [apply Nat.divide_factor_r | exact HhitT]. }
  assert (HAT : Nat.divide A T) by (apply (ord16b_char a T Ha Ha2 HA)).
  assert (HBT : Nat.divide B T) by (apply (ord16b_char b T Hb Hb2 HB)).
  assert (HLT : Nat.divide (Nat.lcm A B) T) by (apply Nat.lcm_least; assumption).
  assert (HdaL : Nat.divide a (Nat.pow 16 (Nat.lcm A B) - 1)).
  { destruct (Nat.divide_lcm_l A B) as [u Hu].
    assert (HmodA : Nat.pow 16 A mod a = 1)
      by (unfold hit16 in HhitA; apply Nat.eqb_eq; exact HhitA).
    pose proof (divide_sub_one a (Nat.pow 16 A) Ha2 HmodA) as Hda.
    pose proof (divides_pow_iter a u (Nat.pow 16 A) ltac:(apply pow16_pos) Hda) as Hdu.
    assert (HpowL : Nat.pow 16 (Nat.lcm A B) = Nat.pow (Nat.pow 16 A) u).
    { rewrite Hu at 1. rewrite (Nat.mul_comm u A). rewrite (Nat.pow_mul_r 16 A u). reflexivity. }
    rewrite <- HpowL in Hdu. exact Hdu. }
  assert (HdbL : Nat.divide b (Nat.pow 16 (Nat.lcm A B) - 1)).
  { destruct (Nat.divide_lcm_r A B) as [u Hu].
    assert (HmodB : Nat.pow 16 B mod b = 1)
      by (unfold hit16 in HhitB; apply Nat.eqb_eq; exact HhitB).
    pose proof (divide_sub_one b (Nat.pow 16 B) Hb2 HmodB) as Hdb.
    pose proof (divides_pow_iter b u (Nat.pow 16 B) ltac:(apply pow16_pos) Hdb) as Hdu.
    assert (HpowL : Nat.pow 16 (Nat.lcm A B) = Nat.pow (Nat.pow 16 B) u).
    { rewrite Hu at 1. rewrite (Nat.mul_comm u B). rewrite (Nat.pow_mul_r 16 B u). reflexivity. }
    rewrite <- HpowL in Hdu. exact Hdu. }
  assert (HabL : Nat.divide (a * b) (Nat.pow 16 (Nat.lcm A B) - 1)).
  { apply (coprime_combine a b (Nat.pow 16 (Nat.lcm A B) - 1)); [lia | lia | exact HdaL
    | exact HdbL | exact Hgcd]. }
  assert (HhitTL : hit16 (a * b) (Nat.lcm A B) = true).
  { destruct HabL as [z Hz].
    rewrite (Nat.mul_comm z (a * b)) in Hz.
    pose proof (pow16_pos (Nat.lcm A B)) as Hpr.
    apply Nat.eqb_eq.
    apply (mod_one_of_add (a * b) (Nat.pow 16 (Nat.lcm A B)) z Hab2). lia. }
  assert (HTL : Nat.divide T (Nat.lcm A B)) by (apply (ord16b_char (a * b) (Nat.lcm A B) Hab Hab2 HhitTL)).
  assert (Heq : Nat.lcm A B = T) by (apply Nat.divide_antisym; assumption).
  apply eqb_true_intro. rewrite Heq. reflexivity.
Defined.
