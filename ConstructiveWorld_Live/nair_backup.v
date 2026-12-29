(* Mission. nair_backup module (pi-norm formalization batch, return batch pi-red32-002).
   Dependencies. the standard library; local: ArithRing C0_SetOrderQ hya_ln2_sigma.
   References. pi-norm formalization batch, tickets RED32-007..014 (return batch pi-red32-002).
   Constructivity. admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        The Nair single-point supply infrastructure for the ln2    *)
(*                 lattice tier: the binomial-coefficient route toward the    *)
(*                 bound L_n = lcm(1..n) <= 2^(2n).  This file carries the    *)
(*                 self-contained supporting ladder only: (a) the Pascal      *)
(*                 binomial nair_binom and its factorial identity C(n,k) *    *)
(*                 k! * (n-k)! = n!; (b) the central cap 2*C(2m,m) <=         *)
(*                 2^(2m) (nair_cap_step, nair_central_cap); (c) the odd      *)
(*                 identity C(2m+1,m)*(m+1) = C(2m,m)*(2m+1)                  *)
(*                 (nair_binom_L5); (d) the prime section: Euclid's lemma     *)
(*                 derived from Z.gauss (the stdlib Bezout route, never       *)
(*                 assumed), the exact p-part split t = p^a * w with p not    *)
(*                 dividing w, and the Legendre-type cores p^c | C(2m,m)      *)
(*                 with c + log_p(m) = log_p(2m), likewise p^c | C(2m+1,m)    *)
(*                 with c + log_p(m+1) = log_p(2m+1); (e) the floor-sum       *)
(*                 counting lemmas behind those cores.  The ladder assembly   *)
(*                 toward the lcm bound, the sigma = 3 composite face         *)
(*                 derivation, and the vm_compute battery are not in this     *)
(*                 file.  E-a anchor: a pure size proposition about           *)
(*                 binomials, factorials and floor sums; nothing here         *)
(*                 proves normality of ln2 or pi; the R4/R5 normality        *)
(*                 barriers are untouched (ln2 clear-scaled != ln2 normal).  *)
(* Dependencies.   Rocq Stdlib (NArith, Lia, ArithRing, Arith.Factorial,      *)
(*                 ZArith).  C0_SetOrderQ and hya_ln2_sigma are Required,     *)
(*                 but no name from either appears in the statements or       *)
(*                 proofs below; they are load-path requirements only.        *)
(*                 ZERO modification to any consumed file.  Stdlib faces      *)
(*                 used: Z.gauss (Bezout), Nat.Div0 division lemmas,          *)
(*                 Nat pow/le/mod lemmas, fact (Arith.Factorial).             *)
(* References.     SHARED-BRIEF-PI-NORM.md sections 3-4 (E-a and     *)
(*                 the lattice axis); wave-red32-008/verdict.md sections      *)
(*                 4-5 (the D <= 2^(2n) supply single point and the           *)
(*                 two-leg account); wave-red32-008/route.md section 4.1      *)
(*                 R-C1a (the parity-split ladder route L1-L8; the            *)
(*                 supporting infrastructure is proved here); the             *)
(*                 classical Nair-type binomial argument; and                 *)
(*                 hya_ln2_sigma.v:277 (the lattice2 face target).            *)
(* Constructivity. Zero axioms, zero admits, zero classical imports; every    *)
(*                 lemma in this file is proved.  The Section NairPrime       *)
(*                 hypotheses (p, hp1, hpd) are discharged at End             *)
(*                 NairPrime, so every exported lemma is unconditional for    *)
(*                 every prime p.  Divisibility on nat/N is the existential   *)
(*                 stdlib face; prime is the divisor definition (1 < p and    *)
(*                 every divisor is 1 or p); Euclid's lemma is derived from   *)
(*                 Z.gauss (the stdlib Bezout route), never assumed.          *)
(*                 Assumption census: none.                                   *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes         *)
(*                 -Q ConstructiveWorld_Live "" nair_backup.v;                *)
(*                 C0_SetOrderQ and hya_ln2_sigma on the load path.           *)
(* ========================================================================= *)

From Stdlib Require Import NArith Lia Arith.Factorial.
From Stdlib Require Import ArithRing.
From Stdlib Require Import ZArith.
Require Import C0_SetOrderQ.
Require Import hya_ln2_sigma.

(* -- *)
(* 0. Small nat utilities                                                    *)
(* -- *)

(* [unconditional] product of nonzero nats is nonzero *)
Lemma nair_mulneq0_nat : forall a b : nat, a <> 0 -> b <> 0 -> a * b <> 0.
Proof.
  intros a b Ha Hb Hc.
  destruct a as [|a']. { apply Ha. reflexivity. }
  destruct b as [|b']. { apply Hb. reflexivity. }
  cbn in Hc. discriminate Hc.
Defined.

(* [unconditional] a/a = 1 for positive a *)
Lemma nair_div_self : forall a : nat, 1 <= a -> a / a = 1.
Proof.
  intros a Ha.
  pose proof (Nat.Div0.div_mod a a) as Hdm.
  pose proof (Nat.Div0.mod_same a) as Hm.
  rewrite Hm, Nat.add_0_r in Hdm.
  assert (Ha0 : a <> 0) by lia.
  apply (proj1 (Nat.mul_cancel_l (a / a) 1 a Ha0)).
  rewrite Nat.mul_1_r.
  symmetry.
  exact Hdm.
Defined.

(* [unconditional] a divisor of a positive number stays under it *)
Lemma nair_divide_le_nat : forall d t : nat, Nat.divide d t -> 1 <= t -> d <= t.
Proof.
  intros d t [k Hk] Ht.
  destruct k as [|k']. { rewrite Nat.mul_0_l in Hk. lia. }
  rewrite Nat.mul_succ_l in Hk.
  lia.
Defined.

(* [unconditional] positive power stays positive *)
Lemma nair_pow_ge1_nat : forall q i : nat, 1 <= q -> 1 <= q ^ i.
Proof.
  intros q i Hq. induction i as [|i IH].
  - rewrite Nat.pow_0_r. lia.
  - rewrite Nat.pow_succ_r by lia.
    replace 1%nat with (1 * 1)%nat by lia.
    apply Nat.mul_le_mono; lia.
Defined.

(* [unconditional] positive power is nonzero *)
Lemma nair_pow_neq0_nat : forall q i : nat, 1 <= q -> q ^ i <> 0.
Proof.
  intros q i Hq. pose proof (nair_pow_ge1_nat q i Hq). lia.
Defined.

(* -- *)
(* 1. The Pascal binomial and its factorial identity                         *)
(* -- *)

Fixpoint nair_binom (n k : nat) : nat :=
  match n with
  | O => match k with O => 1 | S _ => 0 end
  | S n' => match k with O => 1 | S k' => nair_binom n' k' + nair_binom n' (S k') end
  end.

(* [unconditional] entries above the triangle vanish *)
Lemma nair_binom_far : forall n k : nat, (n < k)%nat -> nair_binom n k = 0.
Proof.
  induction n as [|n IH]; intros k Hk.
  - destruct k as [|k]. { lia. } cbn [nair_binom]. reflexivity.
  - destruct k as [|k]. { lia. }
    cbn [nair_binom].
    rewrite (IH k) by lia.
    rewrite (IH (S k)) by lia.
    reflexivity.
Defined.

(* [unconditional] factorial step lemmas (add-headed arguments) *)
Lemma nair_fact_one_step : forall n : nat, fact (n + 1) = (n + 1) * fact n.
Proof.
  intro n. replace (n + 1)%nat with (S n)%nat by lia. cbn [fact]. reflexivity.
Defined.

Lemma nair_fact_two_step : forall n : nat, fact (n + 2) = (n + 2) * ((n + 1) * fact n).
Proof.
  intro n.
  replace (n + 2)%nat with (S (n + 1))%nat by lia.
  replace (n + 1)%nat with (S n)%nat by lia.
  cbn [fact].
  reflexivity.
Defined.

(* [unconditional] THE fundamental identity: C(n,k) * k! * (n-k)! = n! *)
Lemma nair_binom_fact : forall n k : nat, (k <= n)%nat ->
  nair_binom n k * fact k * fact (n - k) = fact n.
Proof.
  induction n as [|n IH]; intros k Hk.
  - assert (Hk0 : k = 0%nat) by lia. subst k. reflexivity.
  - destruct k as [|k].
    + cbn [nair_binom]. rewrite Nat.sub_0_r. cbn [fact]. lia.
    + assert (Hk' : (k <= n)%nat) by lia.
      cbn [nair_binom].
      destruct (Nat.eq_dec k n) as [Heq|Hne].
      * (* top edge: k = n, the second Pascal term vanishes *)
        subst k.
        rewrite (nair_binom_far n (S n)) by lia.
        rewrite Nat.sub_diag.
        pose proof (IH n (Nat.le_refl n)) as IHn.
        rewrite Nat.sub_diag in IHn.
        cbn [fact] in IHn |- *.
        rewrite Nat.mul_1_r in IHn.
        rewrite Nat.mul_1_r.
        replace (nair_binom n n + 0)%nat with (nair_binom n n) by lia.
        nia.
      * (* strict interior: both Pascal terms ride the induction assumption *)
        assert (Hlt : (k < n)%nat) by lia.
        pose proof (IH k Hk') as IHA.
        pose proof (IH (S k) Hlt) as IHB.
        replace (S n - S k)%nat with (n - k)%nat in |- * by lia.
        replace (n - k)%nat with (S (n - S k))%nat in IHA |- * by lia.
        change (fact (S k)) with ((S k) * fact k)%nat in IHB |- *.
        change (fact (S n)) with ((S n) * fact n)%nat in |- *.
        change (fact (S (n - S k))) with ((S (n - S k)) * fact (n - S k))%nat in IHA |- *.
        assert (Hnz : fact (n - S k) <> 0) by apply fact_neq_0.
        nia.
Defined.

(* [unconditional] ratio step: C(2m+2,m+1) * (m+1)^2 = C(2m,m) * (2m+1) * (2m+2) *)
Lemma nair_binom_step2 : forall m : nat,
  nair_binom (2*m+2) (m+1) * (m+1) * (m+1) = nair_binom (2*m) m * (2*m+1) * (2*m+2).
Proof.
  intro m.
  pose proof (nair_binom_fact (2*m+2) (m+1) ltac:(lia)) as H2.
  replace (2*m+2 - (m+1))%nat with (m+1)%nat in H2 by lia.
  pose proof (nair_binom_fact (2*m) m ltac:(lia)) as H1.
  replace (2*m - m)%nat with m%nat in H1 by lia.
  rewrite (nair_fact_one_step m) in H2.
  rewrite (nair_fact_two_step (2*m)) in H2.
  rewrite <- H1 in H2.
  assert (Hnz : fact m * fact m <> 0) by (apply nair_mulneq0_nat; apply fact_neq_0).
  assert (Hcancel : nair_binom (2*m+2) (m+1) * ((m+1) * fact m) * ((m+1) * fact m)
                    = (2*m+2) * ((2*m+1) * nair_binom (2*m) m) * (fact m * fact m)).
  { rewrite H2. ring. }
  apply (proj1 (Nat.mul_cancel_r _ _ (fact m * fact m) Hnz)).
  transitivity (nair_binom (2*m+2) (m+1) * ((m+1) * fact m) * ((m+1) * fact m)).
  - ring.
  - rewrite Hcancel. ring.
Defined.

(* [unconditional] ratio step with one (m+1) cancelled (valid for all m) *)
Lemma nair_binom_step2' : forall m : nat,
  nair_binom (2*m+2) (m+1) * (m+1) = nair_binom (2*m) m * 2 * (2*m+1).
Proof.
  intro m.
  pose proof (nair_binom_step2 m) as H.
  assert (Hc : nair_binom (2*m+2) (m+1) * (m+1) * (m+1)
               = (nair_binom (2*m) m * 2 * (2*m+1)) * (m+1)).
  { rewrite H. ring. }
  exact (proj1 (Nat.mul_cancel_r (nair_binom (2*m+2) (m+1) * (m+1))
           (nair_binom (2*m) m * 2 * (2*m+1)) (m+1) ltac:(lia)) Hc).
Defined.

(* [unconditional] L4: the central cap step (from cap(m), m >= 1, to cap(S m)) *)
Lemma nair_cap_step : forall m : nat, 1 <= m ->
  nair_binom (2*m) m * 2 <= 2 ^ (2*m) ->
  nair_binom (2*(S m)) (S m) * 2 <= 2 ^ (2*(S m)).
Proof.
  intros m Hm Hcap.
  assert (Hst2 : nair_binom (2*(S m)) (S m) * (S m)
                 = nair_binom (2*m) m * 2 * (2*m+1)).
  { pose proof (nair_binom_step2' m) as Hst.
    replace (m + 1)%nat with (S m)%nat in Hst by lia.
    replace (2*m + 2)%nat with (2*(S m))%nat in Hst by lia.
    exact Hst. }
  assert (Hexp : 2 ^ (2*(S m)) = 2 ^ (2*m) * 4).
  { replace (2*(S m))%nat with ((2*m) + 2)%nat by lia.
    rewrite Nat.pow_add_r. reflexivity. }
  rewrite Hexp.
  assert (Hfac1 : nair_binom (2*(S m)) (S m) * 2 * (S m)
                  = nair_binom (2*m) m * 2 * (2 * (2*m+1))).
  { transitivity (2 * (nair_binom (2*(S m)) (S m) * (S m))).
    - ring.
    - rewrite Hst2. ring. }
  assert (Hfac2 : nair_binom (2*m) m * 2 * (2 * (2*m+1))
                  <= 2 ^ (2*m) * (2 * (2*m+1))).
    { apply (Nat.mul_le_mono (nair_binom (2*m) m * 2) (2 ^ (2*m))
             (2 * (2*m+1)) (2 * (2*m+1))); [exact Hcap | apply Nat.le_refl]. }
  assert (Hfac3 : 2 ^ (2*m) * (2 * (2*m+1)) <= (2 ^ (2*m) * 4) * (S m)).
  { apply (Nat.le_trans _ (2 ^ (2*m) * (4 * (S m)))).
    - apply Nat.mul_le_mono_l. lia.
    - replace (2 ^ (2*m) * (4 * (S m)))%nat with ((2 ^ (2*m) * 4) * (S m))%nat
        by ring.
      apply Nat.le_refl. }
  assert (Hfac4 : nair_binom (2*(S m)) (S m) * 2 * (S m)
                  <= (2 ^ (2*m) * 4) * (S m)).
    { apply (Nat.le_trans _ (2 ^ (2*m) * (2 * (2*m+1)))).
      - rewrite Hfac1. exact Hfac2.
      - exact Hfac3. }
  assert (Hsm : (0 < S m)%nat) by lia.
  exact (proj2 (Nat.mul_le_mono_pos_r (nair_binom (2*(S m)) (S m) * 2)
                (2 ^ (2*m) * 4) (S m) Hsm) Hfac4).
Defined.

(* [unconditional] L4: the central cap 2*C(2m,m) <= 2^(2m) *)
Lemma nair_central_cap : forall m : nat, 1 <= m -> nair_binom (2*m) m * 2 <= 2 ^ (2*m).
Proof.
  induction m as [|m IH]; intro Hm.
  - lia.
  - destruct m as [|m].
    + vm_compute. reflexivity.
    + apply nair_cap_step.
      * lia.
      * apply IH. lia.
Defined.

(* [unconditional] L5: the odd identity C(2m+1,m)*(m+1) = C(2m,m)*(2m+1) *)
Lemma nair_binom_L5 : forall m : nat,
  nair_binom (2*m+1) m * (m+1) = nair_binom (2*m) m * (2*m+1).
Proof.
  intro m.
  pose proof (nair_binom_fact (2*m+1) m ltac:(lia)) as H2.
  replace (2*m+1 - m)%nat with (m+1)%nat in H2 by lia.
  pose proof (nair_binom_fact (2*m) m ltac:(lia)) as H1.
  replace (2*m - m)%nat with m%nat in H1 by lia.
  rewrite (nair_fact_one_step (2*m)) in H2.
  rewrite (nair_fact_one_step m) in H2.
  rewrite <- H1 in H2.
  assert (Hnz : fact m * fact m <> 0) by (apply nair_mulneq0_nat; apply fact_neq_0).
  nia.
Defined.

(* -- *)
(* 2. The prime section: Euclid, exact p-parts, Legendre core                *)
(* [conditional] carriers: Variable p, hp1 (1 < p), hpd (p prime); discharged at End NairPrime. *)

Section NairPrime.

Variable p : nat.
Hypothesis hp1 : 1 < p.
Hypothesis hpd : forall d : nat, Nat.divide d p -> d = 1 \/ d = p.

(* [unconditional] nat divisibility lifts to Z *)
Lemma nair_zdiv_of : forall a b : nat, Nat.divide a b -> (Z.of_nat a | Z.of_nat b)%Z.
Proof.
  intros a b [k Hk]. exists (Z.of_nat k).
  rewrite Hk, Nat2Z.inj_mul. reflexivity.
Defined.

(* [unconditional] Z divisibility of nonnegative naturals comes back down *)
Lemma nair_div_of_zdiv : forall a b : nat, 1 <= a ->
  (Z.of_nat a | Z.of_nat b)%Z -> Nat.divide a b.
Proof.
  intros a b Ha [q Hq].
  assert (Hb0 : (0 <= Z.of_nat b)%Z) by apply Nat2Z.is_nonneg.
  assert (Hza0 : (0 < Z.of_nat a)%Z) by (apply (proj1 (Nat2Z.inj_lt 0 a)); lia).
  assert (Hq0 : (0 <= q)%Z).
  { apply (proj1 (Z.mul_nonneg_cancel_l (Z.of_nat a) q Hza0)).
    rewrite (Z.mul_comm (Z.of_nat a) q).
    rewrite <- Hq.
    exact Hb0. }
  destruct q as [|q''|q'''].
  - exists 0%nat.
    assert (Hbz : Z.of_nat b = 0%Z) by (rewrite Hq; reflexivity).
    replace 0%Z with (Z.of_nat 0)%Z in Hbz by reflexivity.
    apply Nat2Z.inj in Hbz. lia.
  - exists (Z.to_nat (Z.pos q'')).
    pose proof (Z2Nat.id (Z.pos q'') Hq0) as Hqid.
    rewrite <- Hqid in Hq.
    rewrite <- Nat2Z.inj_mul in Hq.
    apply Nat2Z.inj. exact Hq.
  - lia.
Defined.

(* [unconditional] every nonnegative Z-divisor of the prime is 1 or p *)
Lemma nair_zdiv_prime : forall d : Z, (0 <= d)%Z -> (d | Z.of_nat p)%Z ->
  d = 1%Z \/ d = Z.of_nat p.
Proof.
  intros d Hd0 [q Hq].
  assert (Hq1 : (0 < q)%Z).
  { destruct (Z.le_gt_cases q 0) as [Hle|Hgt].
    - nia.
    - exact Hgt. }
  assert (Hd1 : (0 < d)%Z).
  { destruct (Z.le_gt_cases d 0) as [Hle|Hgt].
    - nia.
    - exact Hgt. }
  pose proof (Z2Nat.id q (Z.lt_le_incl _ _ Hq1)) as Hq2.
  pose proof (Z2Nat.id d (Z.lt_le_incl _ _ Hd1)) as Hd2.
  rewrite <- Hq2, <- Hd2 in Hq.
  rewrite <- Nat2Z.inj_mul in Hq.
  apply Nat2Z.inj in Hq.
  assert (Hdiv : Nat.divide (Z.to_nat d) p).
  { exists (Z.to_nat q). rewrite Hq. reflexivity. }
  destruct (hpd (Z.to_nat d) Hdiv) as [He|He].
  - left. rewrite He in Hd2. symmetry. exact Hd2.
  - right. rewrite He in Hd2. symmetry. exact Hd2.
Defined.

(* [unconditional] Euclid's lemma proper (Z.gauss Bezout route) *)
Lemma nair_euclid1 : forall x y : nat, Nat.divide p (x * y) ->
  Nat.divide p x \/ Nat.divide p y.
Proof.
  intros x y Hd.
  pose proof (nair_zdiv_of _ _ Hd) as Hzd.
  rewrite Nat2Z.inj_mul in Hzd.
  destruct (nair_zdiv_prime (Z.gcd (Z.of_nat x) (Z.of_nat p))
              (Z.gcd_nonneg _ _) (Z.gcd_divide_r _ _)) as [Hg|Hg].
  - (* gcd = 1: Z.gauss gives p | y *)
    right. apply nair_div_of_zdiv; [lia |].
    apply (Z.gauss (Z.of_nat p) (Z.of_nat x) (Z.of_nat y)); [exact Hzd |].
    rewrite <- Hg. apply Z.gcd_comm.
  - (* gcd = p: p divides x *)
    left. apply nair_div_of_zdiv; [lia |].
    rewrite <- Hg. apply Z.gcd_divide_l.
Defined.

(* [unconditional] Euclid for prime powers *)
Lemma nair_euclidE : forall E X Y : nat,
  Nat.divide (p ^ E) (X * Y) -> ~ Nat.divide p Y -> Nat.divide (p ^ E) X.
Proof.
  induction E as [|E IH]; intros X Y Hd HnY.
  - exists X. rewrite Nat.pow_0_r, Nat.mul_1_r. reflexivity.
  - destruct Hd as [t Ht].
    assert (Hp0 : p <> 0) by lia.
    rewrite Nat.pow_succ_r in Ht by lia.
    assert (HpXY : Nat.divide p (X * Y)).
    { exists (t * p ^ E). rewrite Ht. ring. }
    destruct (nair_euclid1 _ _ HpXY) as [Hpx|Hpy].
    + destruct Hpx as [s Hs].
      assert (HsYE : s * Y = t * p ^ E).
      { rewrite Hs in Ht.
        apply (proj1 (Nat.mul_cancel_r (s * Y) (t * p ^ E) p Hp0)).
        transitivity ((s * p) * Y).
        - ring.
        - rewrite Ht. ring. }
      assert (Hdv : Nat.divide (p ^ E) (s * Y)).
      { exists t. exact HsYE. }
      destruct (IH s Y Hdv HnY) as [s' Hs'].
      exists s'.
      rewrite Hs' in Hs.
      rewrite Hs, Nat.pow_succ_r by lia.
      ring.
    + exfalso. apply HnY. exact Hpy.
Defined.

(* [unconditional] the not-divides coprimality gadget *)
Lemma nair_coprime_p : forall w : nat, ~ Nat.divide p w ->
  Z.gcd (Z.of_nat p) (Z.of_nat w) = 1%Z.
Proof.
  intros w Hnd.
  destruct (nair_zdiv_prime (Z.gcd (Z.of_nat p) (Z.of_nat w))
              (Z.gcd_nonneg _ _) (Z.gcd_divide_l _ _)) as [Hg|Hg].
  - exact Hg.
  - exfalso. apply Hnd. apply nair_div_of_zdiv; [lia |].
    rewrite <- Hg. apply Z.gcd_divide_r.
Defined.

(* [unconditional] coprimality lifts to prime powers *)
Lemma nair_coprime_pow : forall a w : nat, ~ Nat.divide p w ->
  Z.gcd (Z.of_nat w) (Z.of_nat (p ^ a)) = 1%Z.
Proof.
  induction a as [|a IH]; intros w Hnd.
  - rewrite Nat.pow_0_r. change (Z.of_nat 1) with 1%Z. apply Z.gcd_1_r.
  - rewrite Nat.pow_succ_r by lia.
    rewrite Nat2Z.inj_mul.
    apply (Z.coprime_mul_r (Z.of_nat w) (Z.of_nat p) (Z.of_nat (p ^ a))).
    + unfold Z.coprime. rewrite Z.gcd_comm. exact (nair_coprime_p w Hnd).
    + unfold Z.coprime. exact (IH w Hnd).
Defined.

(* [unconditional] exact p-part existence *)
Lemma nair_pex_aux : forall B t : nat, t <= B -> 1 <= t ->
  exists a w : nat, t = p ^ a * w /\ ~ Nat.divide p w.
Proof.
  induction B as [|B IH]; intros t HtB Ht1.
  - lia.
  - destruct (Nat.eq_dec (t mod p) 0) as [Emod|Emod].
    + (* p | t: descend on the quotient *)
      assert (Hdv : exists c : nat, t = p * c).
      { apply (proj1 (Nat.Div0.mod_divides t p)). exact Emod. }
      destruct Hdv as [c Hc].
      assert (Hc1 : 1 <= c).
      { destruct c as [|c']. { rewrite Nat.mul_0_r in Hc. lia. } lia. }
      assert (Hge : 2 * c <= p * c) by (apply Nat.mul_le_mono_r; lia).
      assert (HcB : c <= B).
      { rewrite <- Hc in Hge. lia. }
      destruct (IH c HcB Hc1) as [a [w [Haw Hnw]]].
      exists (S a), w.
      split.
      * rewrite Haw in Hc.
        rewrite Nat.mul_assoc in Hc.
        rewrite Nat.pow_succ_r by lia.
        exact Hc.
      * exact Hnw.
    + (* p does not divide t *)
      exists 0, t.
      split.
      * rewrite Nat.pow_0_r. lia.
      * intro Hpd0.
        assert (Hmod0 : t mod p = 0).
        { apply (proj2 (Nat.Div0.mod_divides t p)).
          destruct Hpd0 as [k Hk]. exists k. rewrite Hk. ring. }
        exact (Emod Hmod0).
Defined.

Lemma nair_pex : forall t : nat, 1 <= t ->
  exists a w : nat, t = p ^ a * w /\ ~ Nat.divide p w.
Proof.
  intros t Ht1. apply (nair_pex_aux t t (Nat.le_refl t) Ht1).
Defined.

(* [unconditional] the p-power in the exact split is bounded by any K       *)
(* with p^(K+1) above t                                                     *)
Lemma nair_pex_bound : forall K t a w : nat,
  t = p ^ a * w -> 1 <= w -> t < p ^ S K -> a <= K.
Proof.
  intros K t a w Ht Hw Hlt.
  assert (Hpa : p ^ a <= t).
  { apply (Nat.le_trans _ (p ^ a * w)).
    - nia.
    - rewrite <- Ht. apply Nat.le_refl. }
  assert (Hlt2 : p ^ a < p ^ S K) by (apply (Nat.le_lt_trans _ t); [exact Hpa | exact Hlt]).
  destruct (Nat.le_gt_cases a K) as [Hle|Hgt].
  - exact Hle.
  - exfalso.
    assert (Hge : p ^ S K <= p ^ a) by (apply Nat.pow_le_mono_r; lia).
    lia.
Defined.

(* [unconditional] log_p of m: the largest a with p^a <= m *)
Fixpoint nair_lgp (m : nat) : nat :=
  match m with
  | O => 0
  | S m' => if Nat.leb (p ^ S (nair_lgp m')) (S m') then S (nair_lgp m') else nair_lgp m'
  end.

(* [unconditional] lgp spec, half 1: m < p^(lgp m + 1) for all m *)
Lemma nair_lgp_lt : forall m : nat, m < p ^ S (nair_lgp m).
Proof.
  induction m as [|m IH].
  - cbn [nair_lgp]. rewrite Nat.pow_succ_r by lia. rewrite Nat.pow_0_r. lia.
  - cbn [nair_lgp].
    destruct (Nat.leb (p ^ S (nair_lgp m)) (S m)) eqn:E.
    + apply Nat.leb_le in E.
      apply (Nat.le_lt_trans _ (p ^ S (nair_lgp m))).
      { pose proof IH as HIH. lia. }
      assert (Hx1 : 0 < p ^ S (nair_lgp m)) by (apply nair_pow_ge1_nat; lia).
      assert (Hx2 : 2 <= p ^ S (nair_lgp m)).
      { apply (Nat.le_trans _ p).
        - lia.
        - rewrite <- (Nat.pow_1_r p) at 1. apply (Nat.pow_le_mono_r p 1 (S (nair_lgp m))); lia. }
      rewrite (Nat.pow_succ_r p (S (nair_lgp m))) by lia.
      pose proof (proj1 (Nat.mul_lt_mono_pos_r (p ^ S (nair_lgp m)) 1 p Hx1)
                  ltac:(lia)) as Hmul.
      rewrite Nat.mul_1_l in Hmul.
      exact Hmul.
    + apply Nat.leb_gt in E. exact E.
Defined.

(* [unconditional] lgp spec, half 2: 1 <= m gives p^(lgp m) <= m *)
Lemma nair_lgp_le : forall m : nat, 1 <= m -> p ^ nair_lgp m <= m.
Proof.
  induction m as [|m IH]; intro Hm.
  - lia.
  - cbn [nair_lgp].
    destruct (Nat.leb (p ^ S (nair_lgp m)) (S m)) eqn:E.
    + apply Nat.leb_le. exact E.
    + destruct (Nat.eq_dec m 0) as [Hm0|Hm1].
      * rewrite Hm0. cbn [nair_lgp]. rewrite Nat.pow_0_r. lia.
      * apply (Nat.le_trans _ m).
        { apply IH. lia. }
        lia.
Defined.

(* [unconditional] lgp is monotone *)
Lemma nair_lgp_mono : forall a b : nat, a <= b -> nair_lgp a <= nair_lgp b.
Proof.
  intros a b Hab.
  destruct (Nat.eq_dec a 0) as [Ha0|Hane].
  - rewrite Ha0. apply Nat.le_0_l.
  - destruct (Nat.le_gt_cases (nair_lgp a) (nair_lgp b)) as [Hgood|Hbad].
    + exact Hgood.
    + exfalso.
      assert (Ha1 : 1 <= a) by lia. pose proof (nair_lgp_le a Ha1) as Hla.
      pose proof (nair_lgp_lt b) as Hlb.
      assert (Hmono : p ^ S (nair_lgp b) <= p ^ nair_lgp a).
      { apply Nat.pow_le_mono_r; lia. }
      assert (Hb2 : b < p ^ nair_lgp a).
      { apply (Nat.lt_le_trans _ (p ^ S (nair_lgp b))); [exact Hlb | exact Hmono]. }
      lia.
Defined.

(* [unconditional] the floor sum Sigma_{i=1..K} M / p^i *)
Fixpoint nair_pdivsum (M K : nat) : nat :=
  match K with
  | O => 0
  | S K' => nair_pdivsum M K' + (M / p ^ S K')
  end.

(* [unconditional] the floor sum vanishes at M = 0 *)
Lemma nair_pdivsum_0 : forall K : nat, nair_pdivsum 0 K = 0.
Proof.
  induction K as [|K IH].
  - reflexivity.
  - cbn [nair_pdivsum]. rewrite IH, Nat.Div0.div_0_l. reflexivity.
Defined.

(* [unconditional] floor step, dividing case: (S m)/d = m/d + 1 *)
Lemma nair_div_step_yes : forall m d : nat, 1 <= d -> Nat.divide d (S m) ->
  (S m) / d = m / d + 1.
Proof.
  intros m d Hd [k Hk].
  destruct k as [|k']. { rewrite Nat.mul_0_l in Hk. discriminate Hk. }
  rewrite Nat.mul_succ_l in Hk.
  assert (Hm : m = k' * d + (d - 1)) by lia.
  assert (Htop : (S m) / d = S k').
  { rewrite Hk.
    replace (k' * d + d)%nat with (S k' * d + 0)%nat by lia.
    rewrite Nat.div_add_l by lia.
    rewrite Nat.Div0.div_0_l. lia. }
  assert (Hbot : m / d = k').
  { rewrite Hm. rewrite Nat.div_add_l by lia.
    rewrite Nat.div_small by lia. lia. }
  lia.
Defined.

(* [unconditional] floor step, non-dividing case: (S m)/d = m/d *)
Lemma nair_div_step_no : forall m d : nat, 1 <= d -> ~ Nat.divide d (S m) ->
  (S m) / d = m / d.
Proof.
  intros m d Hd Hnd.
  pose proof (Nat.Div0.div_mod (S m) d) as Hdm.
  pose proof (Nat.mod_upper_bound (S m) d ltac:(lia)) as Hr.
  destruct (Nat.eq_dec (S m mod d) 0) as [E|E].
  - exfalso. apply Hnd.
    destruct (proj1 (Nat.Div0.mod_divides (S m) d) E) as [c Hc].
    exists c. rewrite Hc. ring.
  - assert (Hm : m = d * ((S m) / d) + (S m mod d - 1)) by lia.
    assert (Hm2 : m / d = (S m) / d).
    { replace (d * ((S m) / d))%nat with (((S m) / d) * d)%nat in Hm by ring.
      rewrite Hm at 1. rewrite Nat.div_add_l by lia.
      rewrite (Nat.div_small (S m mod d - 1) d) by lia. lia. }
    symmetry. exact Hm2.
Defined.

(* [unconditional] divisor below the dividend gives quotient >= 1 *)
Lemma nair_div_ge1 : forall M d : nat, 1 <= d -> d <= M -> 1 <= M / d.
Proof.
  intros M d Hd HM.
  rewrite <- (nair_div_self d Hd).
  apply Nat.Div0.div_le_mono. exact HM.
Defined.

(* [unconditional] doubling floors: (2*M)/d >= 2*(M/d) *)
Lemma nair_dbl_floor : forall M d : nat, (2 * M) / d >= 2 * (M / d).
Proof.
  intros M d. destruct d as [|d'].
  - cbn [Nat.div]. lia.
  - pose proof (Nat.Div0.div_mod M (S d')) as Hdm.
    pose proof (Nat.mod_upper_bound M (S d') ltac:(lia)) as Hr.
    rewrite (Nat.mul_comm (S d') (M / S d')) in Hdm.
    replace (2 * M)%nat with ((2 * (M / S d')) * S d' + 2 * (M mod S d'))%nat by lia.
    rewrite Nat.div_add_l by lia.
    lia.
Defined.

(* [unconditional] subadditivity of floors: (a+b)/d >= a/d + b/d *)
Lemma nair_div_sum : forall a b d : nat, (a + b) / d >= a / d + b / d.
Proof.
  intros a b d. destruct d as [|d'].
  - cbn [Nat.div]. lia.
  - pose proof (Nat.Div0.div_mod a (S d')) as Ha.
    pose proof (Nat.Div0.div_mod b (S d')) as Hb.
    pose proof (Nat.mod_upper_bound a (S d') ltac:(lia)) as Hra.
    pose proof (Nat.mod_upper_bound b (S d') ltac:(lia)) as Hrb.
    rewrite (Nat.mul_comm (S d') (a / S d')) in Ha.
    rewrite (Nat.mul_comm (S d') (b / S d')) in Hb.
    replace (a + b)%nat with ((a / S d' + b / S d') * S d' + (a mod S d' + b mod S d'))%nat by lia.
    rewrite Nat.div_add_l by lia.
    lia.
Defined.

(* [unconditional] the floor-sum step under the exact p-part split:        *)
(* pdivsum (S m) K = pdivsum m K + min(a, K) when S m = p^a * w, p not dividing w *)
Lemma nair_pdivsum_succ_min : forall m a w K : nat,
  S m = p ^ a * w -> ~ Nat.divide p w ->
  nair_pdivsum (S m) K = nair_pdivsum m K + Nat.min a K.
Proof.
  intros m a w K Haw Hnw.
  assert (Hge1 : forall i : nat, 1 <= p ^ i) by (intro i; apply nair_pow_ge1_nat; lia).
  induction K as [|K IH].
  - cbn [nair_pdivsum]. rewrite Nat.min_0_r. reflexivity.
  - cbn [nair_pdivsum].
    rewrite IH.
    assert (Hyes : (S K <= a)%nat -> (S m) / p ^ S K = m / p ^ S K + 1).
    { intro Hle.
      assert (Hdvd : Nat.divide (p ^ S K) (S m)).
      { exists (p ^ (a - S K) * w).
        assert (Hpoweq : p ^ S K * p ^ (a - S K) = p ^ a).
        { rewrite <- Nat.pow_add_r.
          replace (S K + (a - S K))%nat with a%nat by lia.
          reflexivity. }
        rewrite Haw, <- Hpoweq. ring. }
      exact (nair_div_step_yes m (p ^ S K) (Hge1 (S K)) Hdvd). }
    assert (Hno : (a < S K)%nat -> (S m) / p ^ S K = m / p ^ S K).
    { intro Hgt.
      assert (Hnd : ~ Nat.divide (p ^ S K) (S m)).
      { intro Hk.
        destruct Hk as [k Hk].
        rewrite Haw in Hk.
        assert (HpSK : p ^ S K = p ^ a * p ^ (S K - a)).
        { rewrite <- Nat.pow_add_r.
          replace (a + (S K - a))%nat with (S K)%nat by lia.
          reflexivity. }
        rewrite HpSK in Hk.
        rewrite Nat.mul_assoc in Hk.
        assert (Hpne : p ^ a <> 0) by (apply nair_pow_neq0_nat; lia).
        assert (Hweq : w = k * p ^ (S K - a)).
        { apply (proj1 (Nat.mul_cancel_l w (k * p ^ (S K - a)) (p ^ a) Hpne)).
          rewrite Hk. ring. }
        assert (Hpos : 1 <= S K - a) by lia.
        apply Hnw.
        exists (k * p ^ (S K - a - 1)).
        assert (Hstep : p ^ (S K - a) = p * p ^ (S K - a - 1)).
        { assert (Hs : (S K - a)%nat = S (S K - a - 1)) by lia.
          rewrite Hs at 1. rewrite Nat.pow_succ_r by lia. reflexivity. }
        rewrite Hweq, Hstep. ring. }
      exact (nair_div_step_no m (p ^ S K) (Hge1 (S K)) Hnd). }
    destruct (Nat.leb_spec (S K) a) as [Hle|Hgt].
    + rewrite (Hyes Hle).
      rewrite (Nat.min_r a K) by lia.
      rewrite (Nat.min_r a (S K)) by lia.
      lia.
    + rewrite (Hno Hgt).
      rewrite (Nat.min_l a K) by lia.
      rewrite (Nat.min_l a (S K)) by lia.
      lia.
Defined.


(* [unconditional] the leg induction: fact(m) = p^(pdivsum m K) * q with     *)
(* p not dividing q, for every m under the bound p^(K+1)                    *)
Lemma nair_leg : forall B K : nat, (p ^ S K > B)%nat ->
  forall m : nat, m <= B ->
  exists q : nat, fact m = p ^ (nair_pdivsum m K) * q /\ ~ Nat.divide p q.
Proof.
  intros B K.
  induction B as [|B IH]; intros Hpow m Hm.
  - assert (Hm0 : m = 0%nat) by lia. subst m.
    exists 1. split.
    + rewrite nair_pdivsum_0, Nat.pow_0_r, Nat.mul_1_r. reflexivity.
    + intro Hk. destruct Hk as [k Hk].
      destruct k as [|k']. { rewrite Nat.mul_0_l in Hk. discriminate Hk. }
      rewrite Nat.mul_succ_l in Hk.
      lia.
  - destruct (Nat.eq_dec m (S B)) as [Heq|Hlt].
    + (* m = S B: the exact p-part step *)
      subst m.
      destruct (nair_pex (S B) ltac:(lia)) as [a [w [Haw Hnw]]].
      assert (Hw1 : 1 <= w).
      { destruct w as [|w']. { rewrite Nat.mul_0_r in Haw. discriminate Haw. } lia. }
      assert (HaK : a <= K) by (apply (nair_pex_bound K (S B) a w Haw Hw1); lia).
      destruct (IH ltac:(lia) B ltac:(lia)) as [q [Hq Hnq]].
      assert (Hps : nair_pdivsum (S B) K = nair_pdivsum B K + a).
      { rewrite (nair_pdivsum_succ_min B a w K Haw Hnw).
        rewrite (Nat.min_l a K) by lia. reflexivity. }
      exists (w * q). split.
      * cbn [fact].
        rewrite Hps, Haw, Hq.
        rewrite Nat.pow_add_r by lia.
        ring.
      * intro Hk. destruct Hk as [k Hk].
        assert (Hd : Nat.divide p (w * q)).
        { exists k. exact Hk. }
        destruct (nair_euclid1 w q Hd) as [H|H]; [exact (Hnw H) | exact (Hnq H)].
    + (* m <= B: the induction assumption *)
      apply (IH ltac:(lia) m ltac:(lia)).
Defined.

(* [unconditional] the even count inequality for the core *)
(* [unconditional] doubling count: 2 * pdivsum m K + (K - lgp m) <= pdivsum (2*m) K *)
Lemma nair_pdivsum_dbl : forall m K : nat, 1 <= m -> (K <= nair_lgp (2*m))%nat ->
  2 * nair_pdivsum m K + (K - nair_lgp m) <= nair_pdivsum (2*m) K.
Proof.
  intros m K Hm HK.
  induction K as [|K IH].
  - cbn [nair_pdivsum]. rewrite Nat.sub_0_l. lia.
  - cbn [nair_pdivsum].
    destruct (Nat.le_gt_cases (S K) (nair_lgp m)) as [Hle|Hgt].
    + specialize (IH (Nat.le_trans K (S K) (nair_lgp (2*m)) (Nat.le_succ_diag_r K) HK)).
      pose proof (nair_dbl_floor m (p ^ S K)) as Hdf.
      lia.
    + specialize (IH (Nat.le_trans K (S K) (nair_lgp (2*m)) (Nat.le_succ_diag_r K) HK)).
      pose proof (nair_dbl_floor m (p ^ S K)) as Hdf.
      assert (Hz : m / p ^ S K = 0).
      { apply Nat.div_small.
        assert (Hlt1 : m < p ^ S (nair_lgp m)) by apply nair_lgp_lt.
        assert (Hle2 : p ^ S (nair_lgp m) <= p ^ S K) by (apply Nat.pow_le_mono_r; lia).
        lia. }
      assert (Hge : 1 <= (2*m) / p ^ S K).
      { apply nair_div_ge1; [apply nair_pow_ge1_nat; lia |].
        apply (Nat.le_trans _ (p ^ nair_lgp (2*m))).
        - apply Nat.pow_le_mono_r; lia.
        - apply nair_lgp_le; lia. }
      lia.
Defined.
Lemma nair_extract : forall A B C X PA PB PC UA UB UC c : nat,
  fact A = p ^ PA * UA -> ~ Nat.divide p UA ->
  fact B = p ^ PB * UB -> ~ Nat.divide p UB ->
  fact C = p ^ PC * UC -> ~ Nat.divide p UC ->
  fact A = X * fact B * fact C ->
  (PB + PC + c <= PA)%nat ->
  exists k : nat, X = k * p ^ c.
Proof.
  intros A B C X PA PB PC UA UB UC c HA HnA HB HnB HC HnC HX Hle.
  assert (Hne0 : forall i : nat, p ^ i <> 0) by (intro i; apply nair_pow_neq0_nat; lia).
  destruct (Nat.le_exists_sub (PB + PC + c) PA Hle) as [e [He _]].
  rewrite HA in HX. rewrite HB, HC in HX.
  rewrite He in HX.
  rewrite Nat.pow_add_r in HX by lia.
  rewrite Nat.pow_add_r in HX by lia.
  rewrite Nat.pow_add_r in HX by lia.
  assert (Hnz : p ^ PB * p ^ PC <> 0) by (apply nair_mulneq0_nat; apply Hne0).
  assert (Hcan : p ^ c * p ^ e * UA = X * UB * UC).
  { apply (proj1 (Nat.mul_cancel_l (p ^ c * p ^ e * UA) (X * UB * UC) (p ^ PB * p ^ PC) Hnz)).
    transitivity (p ^ e * (p ^ PB * p ^ PC * p ^ c) * UA).
    - ring.
    - rewrite HX. ring. }
  assert (Hdv : Nat.divide (p ^ (c + e)) (X * (UB * UC))).
  { exists UA.
    replace (X * (UB * UC))%nat with (X * UB * UC)%nat by ring.
    rewrite <- Hcan. rewrite Nat.pow_add_r by lia. ring. }
  assert (HnUBUC : ~ Nat.divide p (UB * UC)).
  { intro Hkk. destruct Hkk as [k Hkk].
    destruct (nair_euclid1 UB UC (ex_intro _ k Hkk)) as [H|H]; [exact (HnB H) | exact (HnC H)]. }
  destruct (nair_euclidE (c + e) X (UB * UC) Hdv HnUBUC) as [t Ht].
  exists (t * p ^ e).
  rewrite Ht, Nat.pow_add_r by lia.
  ring.
Defined.

(* [unconditional] THE CORE (even): p^c | C(2m,m) with c + log_p(m) =       *)
(* log_p(2m)                                                                *)
Lemma nair_core : forall m : nat, 1 <= m ->
  exists c : nat, c + nair_lgp m = nair_lgp (2*m) /\
    exists k : nat, nair_binom (2*m) m = k * p ^ c.
Proof.
  intros m Hm.
  assert (Hmono : nair_lgp m <= nair_lgp (2*m)) by (apply nair_lgp_mono; lia).
  pose proof (nair_lgp_lt (2*m)) as HKlt.
  pose proof (nair_leg (2*m) (nair_lgp (2*m)) HKlt (2*m) (Nat.le_refl _)) as [UA [HA HnA]].
  pose proof (nair_leg (2*m) (nair_lgp (2*m)) HKlt m ltac:(lia)) as [UB [HB HnB]].
  pose proof (nair_binom_fact (2*m) m ltac:(lia)) as Hbf.
  replace (2*m - m)%nat with m%nat in Hbf by lia.
  assert (Hcount : nair_pdivsum m (nair_lgp (2*m))
                   + nair_pdivsum m (nair_lgp (2*m))
                   + (nair_lgp (2*m) - nair_lgp m)
                   <= nair_pdivsum (2*m) (nair_lgp (2*m))).
  { pose proof (nair_pdivsum_dbl m (nair_lgp (2*m)) Hm (Nat.le_refl _)) as Hd. lia. }
  destruct (nair_extract (2*m) m m (nair_binom (2*m) m)
              (nair_pdivsum (2*m) (nair_lgp (2*m)))
              (nair_pdivsum m (nair_lgp (2*m)))
              (nair_pdivsum m (nair_lgp (2*m)))
              UA UB UB (nair_lgp (2*m) - nair_lgp m)
              HA HnA HB HnB HB HnB (eq_sym Hbf) Hcount) as [k Hk].
  exists (nair_lgp (2*m) - nair_lgp m). split.
  - lia.
  - exists k. exact Hk.
Defined.

(* [unconditional] the odd count inequality for the core *)
Lemma nair_pdivsum_ineq_odd : forall m K : nat, 1 <= m -> (K <= nair_lgp (2*m+1))%nat ->
  nair_pdivsum m K + nair_pdivsum (m+1) K + (K - nair_lgp (m+1))
  <= nair_pdivsum (2*m+1) K.
Proof.
  intros m K Hm HK.
  induction K as [|K IH].
  - cbn [nair_pdivsum]. rewrite Nat.sub_0_l. lia.
  - cbn [nair_pdivsum].
    destruct (Nat.le_gt_cases (S K) (nair_lgp (m+1))) as [Hle|Hgt].
    + specialize (IH (Nat.le_trans K (S K) (nair_lgp (2*m+1))
                        (Nat.le_succ_diag_r K) HK)).
      pose proof (nair_div_sum m (m+1) (p ^ S K)) as Hds.
      replace (m + (m+1))%nat with (2*m+1)%nat in Hds by lia.
      lia.
    + specialize (IH (Nat.le_trans K (S K) (nair_lgp (2*m+1))
                        (Nat.le_succ_diag_r K) HK)).
      pose proof (nair_div_sum m (m+1) (p ^ S K)) as Hds.
      replace (m + (m+1))%nat with (2*m+1)%nat in Hds by lia.
      assert (Hz1 : m / p ^ S K = 0).
      { apply Nat.div_small.
        assert (Hlt1 : m < p ^ S (nair_lgp m)) by apply nair_lgp_lt.
        assert (Hm1 : nair_lgp m <= nair_lgp (m+1)) by (apply nair_lgp_mono; lia).
        assert (Hle2 : p ^ S (nair_lgp m) <= p ^ S (nair_lgp (m+1)))
          by (apply Nat.pow_le_mono_r; lia).
        assert (Hle3 : p ^ S (nair_lgp (m+1)) <= p ^ S K) by (apply Nat.pow_le_mono_r; lia).
        lia. }
      assert (Hz2 : (m+1) / p ^ S K = 0).
      { apply Nat.div_small.
        apply (Nat.lt_le_trans _ (p ^ S (nair_lgp (m+1)))).
        - apply nair_lgp_lt.
        - apply Nat.pow_le_mono_r; lia. }
      assert (Hge : 1 <= (2*m+1) / p ^ S K).
      { apply nair_div_ge1; [apply nair_pow_ge1_nat; lia |].
        apply (Nat.le_trans _ (p ^ nair_lgp (2*m+1))).
        - apply Nat.pow_le_mono_r; lia.
        - apply nair_lgp_le; lia. }
      lia.
Defined.

(* [unconditional] THE CORE (odd): p^c | C(2m+1,m) with c + log_p(m+1) =    *)
(* log_p(2m+1)                                                              *)
Lemma nair_core_odd : forall m : nat, 1 <= m ->
  exists c : nat, c + nair_lgp (m+1) = nair_lgp (2*m+1) /\
    exists k : nat, nair_binom (2*m+1) m = k * p ^ c.
Proof.
  intros m Hm.
  assert (Hmono : nair_lgp (m+1) <= nair_lgp (2*m+1)) by (apply nair_lgp_mono; lia).
  pose proof (nair_lgp_lt (2*m+1)) as HKlt.
  pose proof (nair_leg (2*m+1) (nair_lgp (2*m+1)) HKlt (2*m+1) (Nat.le_refl _))
    as [UA [HA HnA]].
  pose proof (nair_leg (2*m+1) (nair_lgp (2*m+1)) HKlt m ltac:(lia)) as [UB [HB HnB]].
  pose proof (nair_leg (2*m+1) (nair_lgp (2*m+1)) HKlt (m+1) ltac:(lia)) as [UC [HC HnC]].
  pose proof (nair_binom_fact (2*m+1) m ltac:(lia)) as Hbf.
  replace (2*m+1 - m)%nat with (m+1)%nat in Hbf by lia.
  assert (Hcount : nair_pdivsum m (nair_lgp (2*m+1))
                   + nair_pdivsum (m+1) (nair_lgp (2*m+1))
                   + (nair_lgp (2*m+1) - nair_lgp (m+1))
                   <= nair_pdivsum (2*m+1) (nair_lgp (2*m+1)))
    by (apply nair_pdivsum_ineq_odd; lia).
  destruct (nair_extract (2*m+1) m (m+1) (nair_binom (2*m+1) m)
              (nair_pdivsum (2*m+1) (nair_lgp (2*m+1)))
              (nair_pdivsum m (nair_lgp (2*m+1)))
              (nair_pdivsum (m+1) (nair_lgp (2*m+1)))
              UA UB UC (nair_lgp (2*m+1) - nair_lgp (m+1))
              HA HnA HB HnB HC HnC (eq_sym Hbf) Hcount) as [k Hk].
  exists (nair_lgp (2*m+1) - nair_lgp (m+1)). split.
  - lia.
  - exists k. exact Hk.
Defined.

End NairPrime.
