(* Mission. Nair lcm-bound face for the ZBY58 supply line (the lcm
   bounding lemma consumed downstream; statements conserved verbatim).
   Dependencies. the Requires declared in the body (see below).
   References. the ZBY58 supply pack (wave58-passed certification lineage).
   Constructivity. zero axioms, zero admits; statements closed under the
     global context.
   Build. coqc (Rocq 9.3.0) in topological leaf order. *)
(* ========================================================================= *)
(* Mission.        The Nair single-point supply theorem for the ln2 lattice  *)
(*                 tier: L_n = lcm(1..n) <= 2^(2n) for ALL n, proved         *)
(*                 unconditionally by the classical binomial route; this     *)
(*                 closes the wave-red32-008 supply single point and yields  *)
(*                 hya_ln2_sigma3_face unconditionally.                      *)
(* Dependencies.   Rocq Stdlib (NArith, Lia, ArithRing, Arith.Factorial,     *)
(*                 ZArith) + C0_SetOrderQ (NleS/NltS Set carriers) +         *)
(*                 hya_ln2_sigma (consumption ONLY; ZERO modification; the   *)
(*                 file lives outside the LIVE tree).                        *)
(* References.     SHARED-BRIEF-PI-NORM-(dated).md sections 3-4; wave-      *)
(*                 red32-008 verdict.md sections 4-5 + route.md section      *)
(*                 4.1 R-C1a; hya_ln2_sigma.v:270-271; Nair 1982-type        *)
(*                 binomial argument.                                        *)
(* Constructivity. Zero axioms, zero admits, zero classical imports; every   *)
(*                 theorem unconditional; Euclid derived from Z.gauss,       *)
(*                 never assumed; assumption census at the end.              *)
(* Build.          coqc, 900 s piece cap, .vo magic 60bc; the full original  *)
(*                 build command is carried verbatim in the extended header  *)
(*                 notes block below.                                        *)
(* ========================================================================= *)
(* [repair (dated)] LN2V2 repair seat: compact five-field header added    *)
(* above; the original header block below is carried verbatim (comment       *)
(* face only; the code face is untouched byte-for-byte).                     *)
(* ========================================================================= *)
(* Mission.        The Nair single-point supply theorem for the ln2 lattice  *)
(*                 tier: L_n = lcm(1..n) <= 2^(2n) for ALL n, proved         *)
(*                 unconditionally by the classical binomial-coefficient     *)
(*                 route.  The proof ladder: (a) the central cap             *)
(*                 2*C(2m,m) <= 2^(2m) with C the Pascal binomial; (b) the   *)
(*                 doubling divisibility L_(2m) | C(2m,m) * L_m and the odd  *)
(*                 sibling L_(2m+1) | C(2m+1,m) * L_(m+1), both via a        *)
(*                 Legendre-type core: for each prime p, p^c | C(2m,m) with  *)
(*                 c = log_p(2m) - log_p(m), extracted from the exact        *)
(*                 p-part of factorials (Euclid derived from Z.gauss,        *)
(*                 never assumed); (c) ladder assembly by bound induction    *)
(*                 on the parity split.  This closes the unique gap seat of  *)
(*                 wave-red32-008 verdict.md (the D <= 2^(2n) supply single  *)
(*                 point) and yields the sigma = 3 composite face            *)
(*                 hya_ln2_sigma3_face unconditionally in this file (via     *)
(*                 the LIVE conditional hya_ln2_sigma3_cond fed with the     *)
(*                 supply).  The 48-sample vm_compute battery with           *)
(*                 designed-red negative controls rides the same file.       *)
(*                 E-a anchor: this is a pure size proposition about lcm;    *)
(*                 nothing here proves normality of ln2 or pi; R4/R5 walls   *)
(*                 untouched (ln2 clear-scaled != ln2 normal).               *)
(* Dependencies.   Rocq Stdlib (NArith, Lia, ArithRing, Arith.Factorial,     *)
(*                 ZArith) + C0_SetOrderQ (NleS/NltS Set carriers) +         *)
(*                 hya_ln2_sigma (consumption ONLY: p2, ln2_L,               *)
(*                 hya_ln2_lattice2_face, hya_ln2_sigma3_face,               *)
(*                 hya_ln2_sigma3_cond, ln2_L_ge1, ln2_p2_add, ln2_p2_ge1,   *)
(*                 ln2_p2_le, nleS_elim, nltS_of_lt).  ZERO modification to  *)
(*                 any consumed file; this file lives outside the LIVE tree. *)
(* References.     SHARED-BRIEF-PI-NORM-(dated).md sections 3-4 (E-a and    *)
(*                 lattice axis); wave-red32-008/verdict.md sections 4-5     *)
(*                 (the D <= 2^(2n) supply single point and the two-leg      *)
(*                 account); wave-red32-008/route.md section 4.1 R-C1a       *)
(*                 (the parity-split ladder legs L1-L8 this file lands);     *)
(*                 Nair 1982-type binomial argument (the classical route     *)
(*                 named by the dispatch ask); hya_ln2_sigma.v:270-271       *)
(*                 (the lattice2 face verbatim target).                      *)
(* Constructivity. Zero axioms, zero admits, zero classical imports; every   *)
(*                 theorem in this file is unconditional and carries the     *)
(*                 tag [unconditional]; battery witnesses/readings are       *)
(*                 tagged [witness - battery] / [reading - battery] and      *)
(*                 stay reading-level.  Divisibility on nat/N is the         *)
(*                 existential stdlib face; prime is the divisor definition  *)
(*                 (1 < p and every divisor is 1 or p); Euclid's lemma is    *)
(*                 derived from Z.gauss (the stdlib Bezout route), never     *)
(*                 assumed.  Assumption census at the end.                   *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes        *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live "" nair_lcm_bound.v.               *)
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
(* [unconditional] every row entry is positive inside the triangle *)
Lemma nair_binom_pos : forall n k : nat, (k <= n)%nat -> (1 <= nair_binom n k)%nat.
Proof.
  induction n as [|n IH]; intros k Hk.
  - assert (Hk0 : k = 0%nat) by lia. subst k. cbn [nair_binom]. lia.
  - destruct k as [|k].
    + cbn [nair_binom]. lia.
    + cbn [nair_binom].
      assert (H1 : (1 <= nair_binom n k)%nat) by (apply IH; lia).
      lia.
Defined.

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
      * (* strict interior: both Pascal terms ride the induction local premise *)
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
(* -- *)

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
(* pdivsum (S m) K = pdivsum m K + min(a, K) when S m = p^a * w, p nw       *)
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
    + (* m <= B: the induction local premise *)
      apply (IH ltac:(lia) m ltac:(lia)).
Defined.

(* [unconditional] the even count inequality for the core *)
(* [unconditional] the even count inequality for the core *)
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

(* [unconditional] the prime definition (divisor form) *)
Definition nair_prime (t : nat) : Prop :=
  1 < t /\ (forall d : nat, Nat.divide d t -> d = 1 \/ d = t).

(* bounded divisor scan: nair_bpri t k = true iff no d in [2,k] divides t *)
Fixpoint nair_bpri (t k : nat) : bool :=
  match k with
  | O => true
  | S k' => if Nat.leb 2 (S k') then andb (negb (Nat.eqb (t mod (S k')) 0)) (nair_bpri t k')
            else nair_bpri t k'
  end.

(* [unconditional] a false scan exhibits a proper divisor *)
Lemma nair_bpri_false : forall t k : nat, nair_bpri t k = false ->
  exists d : nat, 2 <= d /\ d <= k /\ Nat.divide d t.
Proof.
  intros t k. induction k as [|k IH]; intro Hf.
  - discriminate Hf.
  - cbn [nair_bpri] in Hf.
    destruct (Nat.leb 2 (S k)) eqn:E1.
    + apply Bool.andb_false_iff in Hf. destruct Hf as [Hf|Hf].
      * apply Bool.negb_false_iff in Hf. apply Nat.eqb_eq in Hf.
        apply Nat.leb_le in E1.
        exists (S k). split; [lia | split; [lia |]].
        destruct (proj1 (Nat.Div0.mod_divides t (S k)) Hf) as [c Hc].
        exists c. rewrite Hc. ring.
      * destruct (IH Hf) as [d [H1 [H2 H3]]].
        exists d. split; [exact H1 | split; [lia | exact H3]].
    + destruct (IH Hf) as [d [H1 [H2 H3]]].
      exists d. split; [exact H1 | split; [lia | exact H3]].
Defined.

(* [unconditional] a true scan rejects every divisor in [2,k] *)
Lemma nair_bpri_true : forall t k : nat, nair_bpri t k = true ->
  forall d : nat, 2 <= d -> d <= k -> ~ Nat.divide d t.
Proof.
  intros t k. induction k as [|k IH]; intros Ht d H1 H2 Hd.
  - lia.
  - cbn [nair_bpri] in Ht.
    destruct (Nat.leb 2 (S k)) eqn:E1.
    + apply Bool.andb_true_iff in Ht. destruct Ht as [Ht1 Ht2].
      destruct (Nat.eq_dec d (S k)) as [He|Hne].
      * subst d. destruct Hd as [n Hn].
        assert (Hmod : t mod (S k) = 0).
        { apply (proj2 (Nat.Div0.mod_divides t (S k))). exists n. rewrite Hn. ring. }
        assert (Hb : (t mod (S k)) =? 0 = true) by (apply Nat.eqb_eq; exact Hmod).
        rewrite Hb in Ht1. discriminate Ht1.
      * assert (Hdk : d <= k) by lia.
        apply (IH Ht2 d H1 Hdk Hd).
    + apply Nat.leb_gt in E1.
      assert (Hdk : d <= k) by lia.
      apply (IH Ht d H1 Hdk Hd).
Defined.

(* [unconditional] every t >= 2 is prime or has a proper divisor >= 2 *)
Lemma nair_prime_or_div : forall t : nat, 2 <= t ->
  nair_prime t \/ (exists d : nat, 2 <= d /\ d < t /\ Nat.divide d t).
Proof.
  intros t Ht.
  destruct (nair_bpri t (t-1)) eqn:E.
  - left. split; [lia |].
    intro d. intro Hd.
    destruct (Nat.eq_dec d 1) as [He|Hne].
    + left. exact He.
    + right.
      assert (Hd2 : 2 <= d).
      { destruct d as [|d'].
        - destruct Hd as [n Hn]. rewrite Nat.mul_0_r in Hn. lia.
        - lia. }
      assert (Hdle : d <= t) by (apply nair_divide_le_nat; [exact Hd | lia]).
      destruct (Nat.eq_dec d t) as [He2|Hne2].
      * exact He2.
      * exfalso.
        assert (Hdlt : d <= t - 1) by lia.
        pose proof (nair_bpri_true t (t-1) E d Hd2 Hdlt Hd) as Hc.
        exact Hc.
  - right.
    destruct (nair_bpri_false t (t-1) E) as [d [H1 [H2 H3]]].
    exists d. split; [exact H1 | split; [lia | exact H3]].
Defined.

Lemma nair_pfac_aux : forall B t : nat, t <= B -> 2 <= t ->
  exists p0 : nat, nair_prime p0 /\ Nat.divide p0 t.
Proof.
  induction B as [|B IH]; intros t HtB Ht.
  - lia.
  - destruct (nair_prime_or_div t Ht) as [Hp | [d [H1 [H2 H3]]]].
    + exists t. split; [exact Hp | apply Nat.divide_refl].
    + destruct (IH d ltac:(lia) H1) as [p0 [Hp0 Hd0]].
      exists p0. split; [exact Hp0 |].
      destruct Hd0 as [k Hk]. destruct H3 as [k' Hk'].
      exists (k' * k). rewrite Hk', Hk. ring.
Defined.

Lemma nair_pfac : forall t : nat, 2 <= t ->
  exists p0 : nat, nair_prime p0 /\ Nat.divide p0 t.
Proof.
  intros t Ht. apply (nair_pfac_aux t t (Nat.le_refl t) Ht).
Defined.

(* -- *)
(* 4. N-level bridges and the coprime merge                                  *)
(* -- *)

Lemma nair_nleS_of_le : forall x y : N, (x <= y)%N -> NleS x y.
Proof.
  intros x y Hle. unfold NleS. destruct (N.leb x y) eqn:E.
  - exact (booleq_refl true).
  - apply N.leb_gt in E. lia.
Defined.

Lemma nair_divide_le : forall x y : N, (x | y)%N -> (y <> 0)%N -> (x <= y)%N.
Proof.
  intros x y [q HQ] Hy. rewrite HQ.
  destruct q as [|q'].
  - rewrite N.mul_0_l in HQ. lia.
  - apply N.le_trans with (1 * x)%N.
    + rewrite N.mul_1_l. apply N.le_refl.
    + apply N.mul_le_mono_r. lia.
Defined.

Lemma nair_mul_neq0 : forall a b : N, (a <> 0)%N -> (b <> 0)%N -> (a * b <> 0)%N.
Proof.
  intros a b Ha Hb Hprod.
  destruct a as [|]; [apply Ha; reflexivity |].
  destruct b as [|]; [apply Hb; reflexivity |].
  simpl in Hprod. discriminate Hprod.
Defined.

Lemma nair_natpos_neq0 : forall b : nat, (1 <= b)%nat -> (N.of_nat b <> 0)%N.
Proof.
  intros b Hb H0.
  destruct b as [|b'].
  { lia. }
  change (N.of_nat (S b')) with (N.pos (Pos.of_succ_nat b')) in H0.
  discriminate H0.
Defined.

Lemma nair_kickdiv : forall n j : nat, (1 <= j <= n)%nat -> (N.of_nat j | ln2_L n)%N.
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

Lemma nair_cost : forall n : nat, forall M : N,
  (forall j : nat, (1 <= j <= n)%nat -> (N.of_nat j | M)%N) -> (ln2_L n | M)%N.
Proof.
  intro n. induction n as [|n IH]; intros M Hcm.
  - cbn [ln2_L]. exists M%N. rewrite N.mul_1_r. reflexivity.
  - cbn [ln2_L]. apply N.lcm_least.
    + apply IH. intros j Hj. apply Hcm. lia.
    + apply Hcm. lia.
Defined.

Lemma nair_div_mul_r : forall x y z : N, (x | y)%N -> (x | y * z)%N.
Proof. intros x y z H. apply N.divide_mul_l. exact H. Defined.

Lemma nair_div_compat : forall x y z w : N, (x | y)%N -> (z | w)%N -> (x * z | y * w)%N.
Proof.
  intros x y z w [a Ha] [b Hb]. exists (a * b)%N.
  rewrite Ha, Hb. ring.
Defined.

Lemma nair_Ndiv_of_natdiv : forall a b : nat, Nat.divide a b -> (N.of_nat a | N.of_nat b)%N.
Proof.
  intros a b [k Hk]. exists (N.of_nat k).
  rewrite Hk, Nat2N.inj_mul. reflexivity.
Defined.

Lemma nair_ZofN_Nof_nat : forall t : nat, Z.of_N (N.of_nat t) = Z.of_nat t.
Proof.
  induction t as [|t IH].
  - reflexivity.
  - cbn [N.of_nat Z.of_N Z.of_nat]. reflexivity.
Defined.

Lemma nair_Ndiv_to_Z : forall x y : N, (x | y)%N -> (Z.of_N x | Z.of_N y)%Z.
Proof.
  intros x y [k Hk]. exists (Z.of_N k).
  rewrite Hk, N2Z.inj_mul. reflexivity.
Defined.

(* [unconditional] the coprime merge: two coprime divisors of z multiply to  *)
(* a divisor of z                                                            *)
Lemma nair_N_le_of_nat : forall a b : nat, (a <= b)%nat -> (N.of_nat a <= N.of_nat b)%N.
Proof.
  intros a b H. lia.
Defined.

Lemma nair_Zpos_of_N_ge1 : forall y : N, (1 <= y)%N -> (0 < Z.of_N y)%Z.
Proof.
  intros y Hy. destruct y as [|y']. { exfalso. lia. }
  cbn [Z.of_N]. lia.
Defined.

Lemma nair_merge : forall x y z : N, (x | z)%N -> (y | z)%N -> (1 <= x)%N -> (1 <= y)%N ->
  Z.gcd (Z.of_N x) (Z.of_N y) = 1%Z -> (x * y | z)%N.
Proof.
  intros x y z [k Hk] Hyz Hx1 Hy1 Hcop.
  assert (Hstep : (y | k * x)%N) by (rewrite Hk in Hyz; exact Hyz).
  pose proof (nair_Ndiv_to_Z _ _ Hstep) as HZ1.
  rewrite N2Z.inj_mul in HZ1.
  assert (Hg : Z.gcd (Z.of_N y) (Z.of_N x) = 1%Z).
  { rewrite (Z.gcd_comm (Z.of_N y) (Z.of_N x)). exact Hcop. }
  assert (Hx0 : (0 < Z.of_N x)%Z) by (apply nair_Zpos_of_N_ge1; exact Hx1).
  assert (Hy0 : (0 < Z.of_N y)%Z) by (apply nair_Zpos_of_N_ge1; exact Hy1).
  rewrite (Z.mul_comm (Z.of_N k) (Z.of_N x)) in HZ1.
  destruct (Z.gauss (Z.of_N y) (Z.of_N x) (Z.of_N k) HZ1 Hg) as [q Hq].
  assert (Hq0 : (0 <= q)%Z).
  { apply (proj1 (Z.mul_nonneg_cancel_l (Z.of_N y) q Hy0)).
    rewrite (Z.mul_comm (Z.of_N y) q).
    rewrite <- Hq.
    assert (Hk0 : (0 <= Z.of_N k)%Z) by apply N2Z.is_nonneg.
    lia. }
  destruct q as [|q''|q'''].
  - exists 0%N.
    assert (Hzk : Z.of_N k = Z.of_N 0%N).
    { rewrite Hq. reflexivity. }
    apply N2Z.inj in Hzk.
    rewrite Hk, Hzk. ring.
  - exists (N.pos q'').
    change (Z.pos q'') with (Z.of_N (N.pos q'')) in Hq.
    rewrite <- N2Z.inj_mul in Hq.
    apply N2Z.inj in Hq.
    rewrite Hk, Hq. ring.
  - lia.
Defined.

(* -- *)
(* 5. Per-index absorption and the two ladder divisibility legs              *)
(* -- *)

Lemma nair_absorb_even : forall m j : nat, 1 <= m -> 1 <= j -> (j <= 2*m)%nat ->
  (N.of_nat j | ln2_L m * N.of_nat (nair_binom (2*m) m))%N.
Proof.
  intros m j Hm Hj1 Hj2.
  destruct (Nat.le_gt_cases j m) as [Hjm|Hjm].
  - apply nair_div_mul_r. apply nair_kickdiv. lia.
  - assert (Hj2p : 2 <= j) by lia.
    destruct (nair_pfac j Hj2p) as [p0 [Hpp Hpd0]].
    destruct Hpp as [Hp01 Hpdiv].
    destruct (nair_pex p0 Hp01 j Hj1) as [a [w [Hjw Hnw]]].
    assert (Hw1 : 1 <= w).
    { destruct w as [|w']. { exfalso. lia. } lia. }
    assert (Ha1 : 1 <= a).
    { destruct a as [|a'].
      { exfalso. apply Hnw.
        rewrite Nat.pow_0_r, Nat.mul_1_l in Hjw.
        rewrite <- Hjw. exact Hpd0. }
      lia. }
    assert (Hpa2 : 2 <= p0 ^ a).
    { apply (Nat.le_trans _ (p0 ^ 1)).
      - rewrite Nat.pow_1_r. lia.
      - apply Nat.pow_le_mono_r; lia. }
    assert (Hwm : w <= m).
    { assert (Hge : 2 * w <= p0 ^ a * w) by (apply Nat.mul_le_mono_r; lia).
      rewrite <- Hjw in Hge. lia. }
    destruct (nair_core p0 Hp01 Hpdiv m Hm) as [c [Hclg [k0 Hk0]]].
    assert (HaK : a <= nair_lgp p0 (2*m)).
    { apply (nair_pex_bound p0 Hp01 (nair_lgp p0 (2*m)) j a w Hjw Hw1).
      apply (Nat.le_lt_trans j (2*m) (p0 ^ S (nair_lgp p0 (2*m))) Hj2). apply (nair_lgp_lt p0 Hp01). }
    destruct (Nat.le_gt_cases a (nair_lgp p0 m)) as [Hale|Halt].
    + assert (Hpam : p0 ^ a <= m).
      { apply (Nat.le_trans _ (p0 ^ (nair_lgp p0 m))).
        - apply Nat.pow_le_mono_r; lia.
        - apply nair_lgp_le; lia. }
      assert (Hmrg : (N.of_nat (p0 ^ a) * N.of_nat w | ln2_L m)%N).
      { apply nair_merge.
        - apply nair_kickdiv. lia.
        - apply nair_kickdiv. lia.
        - apply (nair_N_le_of_nat 1 (p0 ^ a)). lia.
        - apply (nair_N_le_of_nat 1 w). lia.
        - rewrite nair_ZofN_Nof_nat, nair_ZofN_Nof_nat.
          rewrite (Z.gcd_comm (Z.of_nat (p0 ^ a)) (Z.of_nat w)).
          apply (nair_coprime_pow p0 Hp01 Hpdiv a w Hnw). }
      rewrite Hjw, Nat2N.inj_mul.
      apply nair_div_mul_r. exact Hmrg.
    + assert (HpowL : p0 ^ (nair_lgp p0 m) <= m) by (apply nair_lgp_le; lia).
      assert (Hpg1 : 1 <= p0 ^ (nair_lgp p0 m)).
      { apply nair_pow_ge1_nat. apply Nat.lt_le_incl. exact Hp01. }
      assert (Hmrg : (N.of_nat w * N.of_nat (p0 ^ (nair_lgp p0 m)) | ln2_L m)%N).
      { apply nair_merge.
        - apply nair_kickdiv. lia.
        - apply nair_kickdiv. lia.
        - apply (nair_N_le_of_nat 1 w). lia.
        - apply (nair_N_le_of_nat 1 (p0 ^ (nair_lgp p0 m))). lia.
        - rewrite nair_ZofN_Nof_nat, nair_ZofN_Nof_nat.
          apply (nair_coprime_pow p0 Hp01 Hpdiv (nair_lgp p0 m) w Hnw). }
      assert (Hcge : a - nair_lgp p0 m <= c) by lia.
      assert (Hbinom : (N.of_nat (p0 ^ (a - nair_lgp p0 m))
                        | N.of_nat (nair_binom (2*m) m))%N).
      { apply nair_Ndiv_of_natdiv.
        replace c%nat with ((a - nair_lgp p0 m) + (c - (a - nair_lgp p0 m)))%nat
          in Hk0 by lia.
        rewrite Nat.pow_add_r in Hk0 by lia.
        exists (k0 * p0 ^ (c - (a - nair_lgp p0 m)))%nat. rewrite Hk0. ring. }
      rewrite Hjw.
      assert (Hpoweq : p0 ^ (nair_lgp p0 m) * p0 ^ (a - nair_lgp p0 m) = p0 ^ a).
      { rewrite <- Nat.pow_add_r.
        replace (nair_lgp p0 m + (a - nair_lgp p0 m))%nat with a%nat by lia.
        reflexivity. }
      assert (Hrw : (p0 ^ a * w)%nat
                    = ((w * p0 ^ (nair_lgp p0 m)) * p0 ^ (a - nair_lgp p0 m))%nat).
      { rewrite <- Hpoweq. ring. }
      rewrite Hrw.
      rewrite Nat2N.inj_mul.
      rewrite <- Nat2N.inj_mul in Hmrg.
      apply nair_div_compat; assumption.
Defined.

Lemma nair_absorb_odd : forall m j : nat, 1 <= m -> 1 <= j -> (j <= 2*m+1)%nat ->
  (N.of_nat j | ln2_L (m+1) * N.of_nat (nair_binom (2*m+1) m))%N.
Proof.
  intros m j Hm Hj1 Hj2.
  destruct (Nat.le_gt_cases j (m+1)) as [Hjm|Hjm].
  - apply nair_div_mul_r. apply nair_kickdiv. lia.
  - assert (Hj2p : 2 <= j) by lia.
    destruct (nair_pfac j Hj2p) as [p0 [Hpp Hpd0]].
    destruct Hpp as [Hp01 Hpdiv].
    destruct (nair_pex p0 Hp01 j Hj1) as [a [w [Hjw Hnw]]].
    assert (Hw1 : 1 <= w).
    { destruct w as [|w']. { rewrite Nat.mul_0_r in Hjw. lia. } lia. }
    assert (Ha1 : 1 <= a).
    { destruct a as [|a'].
      { exfalso. apply Hnw.
        rewrite Nat.pow_0_r, Nat.mul_1_l in Hjw.
        rewrite <- Hjw. exact Hpd0. }
      lia. }
    assert (Hpa2 : 2 <= p0 ^ a).
    { apply (Nat.le_trans _ (p0 ^ 1)).
      - rewrite Nat.pow_1_r. lia.
      - apply Nat.pow_le_mono_r; lia. }
    assert (Hwm : w <= m).
    { assert (Hge : 2 * w <= p0 ^ a * w) by (apply Nat.mul_le_mono_r; lia).
      rewrite <- Hjw in Hge. lia. }
    destruct (nair_core_odd p0 Hp01 Hpdiv m Hm) as [c [Hclg [k0 Hk0]]].
    assert (HaK : a <= nair_lgp p0 (2*m+1)).
    { apply (nair_pex_bound p0 Hp01 (nair_lgp p0 (2*m+1)) j a w Hjw Hw1).
      apply (Nat.le_lt_trans j (2*m+1) (p0 ^ S (nair_lgp p0 (2*m+1))) Hj2). apply (nair_lgp_lt p0 Hp01). }
    destruct (Nat.le_gt_cases a (nair_lgp p0 (m+1))) as [Hale|Halt].
    + assert (Hpam : p0 ^ a <= m+1).
      { apply (Nat.le_trans _ (p0 ^ (nair_lgp p0 (m+1)))).
        - apply Nat.pow_le_mono_r; lia.
        - apply nair_lgp_le; lia. }
      assert (Hmrg : (N.of_nat (p0 ^ a) * N.of_nat w | ln2_L (m+1))%N).
      { apply nair_merge.
        - apply nair_kickdiv. lia.
        - apply nair_kickdiv. lia.
        - apply (nair_N_le_of_nat 1 (p0 ^ a)). lia.
        - apply (nair_N_le_of_nat 1 w). lia.
        - rewrite nair_ZofN_Nof_nat, nair_ZofN_Nof_nat.
          rewrite (Z.gcd_comm (Z.of_nat (p0 ^ a)) (Z.of_nat w)).
          apply (nair_coprime_pow p0 Hp01 Hpdiv a w Hnw). }
      rewrite Hjw, Nat2N.inj_mul.
      apply nair_div_mul_r. exact Hmrg.
    + assert (Hpg1 : 1 <= p0 ^ (nair_lgp p0 (m+1))).
      { apply nair_pow_ge1_nat. apply Nat.lt_le_incl. exact Hp01. }
      assert (HpowL : p0 ^ (nair_lgp p0 (m+1)) <= m+1) by (apply nair_lgp_le; lia).
      assert (Hmrg : (N.of_nat w * N.of_nat (p0 ^ (nair_lgp p0 (m+1))) | ln2_L (m+1))%N).
      { apply nair_merge.
        - apply nair_kickdiv. lia.
        - apply nair_kickdiv. lia.
        - apply (nair_N_le_of_nat 1 w). lia.
        - apply (nair_N_le_of_nat 1 (p0 ^ (nair_lgp p0 (m+1)))). lia.
        - rewrite nair_ZofN_Nof_nat, nair_ZofN_Nof_nat.
          apply (nair_coprime_pow p0 Hp01 Hpdiv (nair_lgp p0 (m+1)) w Hnw). }
      assert (Hcge : a - nair_lgp p0 (m+1) <= c) by lia.
      assert (Hbinom : (N.of_nat (p0 ^ (a - nair_lgp p0 (m+1)))
                        | N.of_nat (nair_binom (2*m+1) m))%N).
      { apply nair_Ndiv_of_natdiv.
        replace c%nat with ((a - nair_lgp p0 (m+1)) + (c - (a - nair_lgp p0 (m+1))))%nat
          in Hk0 by lia.
        rewrite Nat.pow_add_r in Hk0 by lia.
        exists (k0 * p0 ^ (c - (a - nair_lgp p0 (m+1))))%nat. rewrite Hk0. ring. }
      rewrite Hjw.
      assert (Hpoweq : p0 ^ (nair_lgp p0 (m+1)) * p0 ^ (a - nair_lgp p0 (m+1)) = p0 ^ a).
      { rewrite <- Nat.pow_add_r.
        replace (nair_lgp p0 (m+1) + (a - nair_lgp p0 (m+1)))%nat with a%nat by lia.
        reflexivity. }
      assert (Hrw : (p0 ^ a * w)%nat
                    = ((w * p0 ^ (nair_lgp p0 (m+1))) * p0 ^ (a - nair_lgp p0 (m+1)))%nat).
      { rewrite <- Hpoweq. ring. }
      rewrite Hrw.
      rewrite Nat2N.inj_mul.
      rewrite <- Nat2N.inj_mul in Hmrg.
      apply nair_div_compat; assumption.
Defined.

Lemma nair_l1 : forall m : nat, 1 <= m ->
  (ln2_L (2*m) | ln2_L m * N.of_nat (nair_binom (2*m) m))%N.
Proof.
  intros m Hm.
  apply nair_cost.
  intros j Hj.
  apply (nair_absorb_even m j Hm); lia.
Defined.

Lemma nair_l1_le : forall m : nat, 1 <= m ->
  (ln2_L (2*m) <= ln2_L m * N.of_nat (nair_binom (2*m) m))%N.
Proof.
  intros m Hm.
  apply nair_divide_le.
  - apply (nair_l1 m Hm).
  - apply nair_mul_neq0.
    + pose proof (ln2_L_ge1 m). lia.
    + apply nair_natpos_neq0. apply nair_binom_pos. lia.
Defined.

Lemma nair_l2 : forall m : nat, 1 <= m ->
  (ln2_L (2*m+1) | ln2_L (m+1) * N.of_nat (nair_binom (2*m+1) m))%N.
Proof.
  intros m Hm.
  apply nair_cost.
  intros j Hj.
  apply (nair_absorb_odd m j Hm); lia.
Defined.

Lemma nair_l2_le : forall m : nat, 1 <= m ->
  (ln2_L (2*m+1) <= ln2_L (m+1) * N.of_nat (nair_binom (2*m+1) m))%N.
Proof.
  intros m Hm.
  apply nair_divide_le.
  - apply (nair_l2 m Hm).
  - apply nair_mul_neq0.
    + pose proof (ln2_L_ge1 (m+1)). lia.
    + apply nair_natpos_neq0. apply nair_binom_pos. lia.
Defined.

(* -- *)
(* 6. The parity ladder and the supply theorem                               *)
(* -- *)

Lemma nair_Nof_pow2 : forall k : nat, N.of_nat (2 ^ k) = p2 k.
Proof.
  intro k. induction k as [|k IH].
  - reflexivity.
  - rewrite Nat.pow_succ_r by lia.
    rewrite Nat2N.inj_mul.
    change (N.of_nat 2) with 2%N.
    rewrite IH, ln2_p2_succ.
    reflexivity.
Defined.

Lemma nair_capN : forall m : nat, 1 <= m ->
  (N.of_nat (nair_binom (2*m) m) * 2 <= p2 (2*m))%N.
Proof.
  intros m Hm.
  pose proof (nair_central_cap m Hm) as Hc.
  rewrite <- (nair_Nof_pow2 (2*m)).
  change 2%N with (N.of_nat 2)%N.
  rewrite <- (Nat2N.inj_mul (nair_binom (2*m) m) 2).
  apply nair_N_le_of_nat.
  exact Hc.
Defined.

(* [unconditional] every nat splits even or odd *)
Lemma nair_parity : forall n : nat,
  (exists m : nat, n = (2 * m)%nat) \/ (exists m : nat, n = (2 * m + 1)%nat).
Proof.
  induction n as [|n IH].
  - left. exists 0%nat. lia.
  - destruct IH as [[m Hm]|[m Hm]].
    + right. exists m. rewrite Hm. lia.
    + left. exists (S m). rewrite Hm. lia.
Defined.

Lemma nair_lat_bound : forall B n : nat, (n <= B)%nat -> NleS (ln2_L n) (p2 (2 * n)).
Proof.
  intros B. induction B as [|B IH]; intros n Hn.
  - assert (Hn0 : n = 0%nat) by lia. subst n. vm_compute. reflexivity.
  - destruct n as [|n].
    + vm_compute. reflexivity.
    + destruct n as [|m].
      * vm_compute. reflexivity.
      * apply nair_nleS_of_le.
          destruct (nair_parity (S (S m))) as [[q Hq]|[q Hq]]; rewrite Hq.
        -- (* even: n = 2*q, q >= 1 *)
           assert (Hq1 : 1 <= q) by lia.
           replace (2 * (2*q))%nat with (2*q + 2*q)%nat by lia.
           pose proof (nair_capN q Hq1) as HcapN.
            assert (Hs1 : (ln2_L (2*q) * 2
                             <= (ln2_L q * N.of_nat (nair_binom (2*q) q)) * 2)%N).
            { apply N.mul_le_mono_r. apply (nair_l1_le q Hq1). }
            assert (Hs2 : ((ln2_L q * N.of_nat (nair_binom (2*q) q)) * 2
                           <= (N.of_nat (nair_binom (2*q) q) * 2) * ln2_L q)%N).
            { replace ((N.of_nat (nair_binom (2*q) q) * 2) * ln2_L q)%N
                with ((ln2_L q * N.of_nat (nair_binom (2*q) q)) * 2)%N by ring.
              apply N.le_refl. }
            assert (Hs3 : ((N.of_nat (nair_binom (2*q) q) * 2) * ln2_L q
                           <= p2 (2*q) * ln2_L q)%N).
            { apply N.mul_le_mono_r. exact HcapN. }
            assert (Hs4 : (p2 (2*q) * ln2_L q <= p2 (2*q) * p2 (2*q))%N).
            { assert (HqB : (q <= B)%nat) by lia.
              apply N.mul_le_mono_l. apply nleS_elim. apply (IH q HqB). }
            assert (Hchain : (ln2_L (2*q) * 2 <= p2 (2*q) * p2 (2*q))%N).
            { apply (N.le_trans _ ((ln2_L q * N.of_nat (nair_binom (2*q) q)) * 2)%N).
              - exact Hs1.
              - apply (N.le_trans _ ((N.of_nat (nair_binom (2*q) q) * 2) * ln2_L q)%N).
                + exact Hs2.
                + apply (N.le_trans _ (p2 (2*q) * ln2_L q)%N).
                  ++ exact Hs3.
                  ++ exact Hs4. }
           assert (Hfin : (ln2_L (2*q) * 1 <= p2 (2*q + 2*q))%N).
           { apply (N.le_trans _ (ln2_L (2*q) * 2)%N).
             - apply N.mul_le_mono_l. lia.
             - rewrite <- (ln2_p2_add (2*q) (2*q)) in Hchain.
               exact Hchain. }
           rewrite N.mul_1_r in Hfin.
           exact Hfin.
        -- (* odd: n = 2*q+1, q >= 1 *)
           assert (Hq1 : 1 <= q) by lia.
           replace (2 * (2*q+1))%nat with (2*(q+1) + 2*q)%nat by lia.
           pose proof (nair_capN q Hq1) as HcapN.
           pose proof (f_equal N.of_nat (nair_binom_L5 q)) as H5N.
           rewrite Nat2N.inj_mul in H5N.
           rewrite Nat2N.inj_mul in H5N.
            assert (Hinner : (N.of_nat (nair_binom (2*q+1) q) * 2 * N.of_nat (q+1)
                              <= p2 (2*q) * N.of_nat (2*q+1))%N).
            { rewrite (N.mul_comm (N.of_nat (nair_binom (2*q+1) q)) 2%N).
              rewrite <- N.mul_assoc.
              rewrite H5N.
              rewrite N.mul_assoc.
              rewrite (N.mul_comm (N.of_nat (nair_binom (2*q) q)) 2%N) in HcapN.
              apply N.mul_le_mono_r. exact HcapN. }
            assert (Hp2pos : (0 < p2 (2*(q+1) + 2*q))%N) by (pose proof (ln2_p2_ge1 (2*(q+1) + 2*q)); lia).
            assert (Hs1 : ((ln2_L (2*q+1) * 2) * N.of_nat (q+1)
                           <= ((ln2_L (q+1) * N.of_nat (nair_binom (2*q+1) q)) * 2) * N.of_nat (q+1))%N).
            { apply N.mul_le_mono_r. apply N.mul_le_mono_r. apply (nair_l2_le q Hq1). }
            assert (Hs2 : (((ln2_L (q+1) * N.of_nat (nair_binom (2*q+1) q)) * 2) * N.of_nat (q+1)
                           <= ln2_L (q+1) * ((N.of_nat (nair_binom (2*q+1) q) * 2) * N.of_nat (q+1)))%N).
            { replace (ln2_L (q+1) * ((N.of_nat (nair_binom (2*q+1) q) * 2) * N.of_nat (q+1)))%N
                with (((ln2_L (q+1) * N.of_nat (nair_binom (2*q+1) q)) * 2) * N.of_nat (q+1))%N
                by ring.
              apply N.le_refl. }
            assert (Hs3 : (ln2_L (q+1) * ((N.of_nat (nair_binom (2*q+1) q) * 2) * N.of_nat (q+1))
                           <= p2 (2*(q+1)) * ((N.of_nat (nair_binom (2*q+1) q) * 2) * N.of_nat (q+1)))%N).
            assert (HqB2 : ((q+1) <= B)%nat) by lia.
            { apply N.mul_le_mono_r. apply nleS_elim. apply (IH (q+1) HqB2). }
            assert (Hs4 : (p2 (2*(q+1)) * ((N.of_nat (nair_binom (2*q+1) q) * 2) * N.of_nat (q+1))
                           <= p2 (2*(q+1)) * (p2 (2*q) * N.of_nat (2*q+1)))%N).
            { apply N.mul_le_mono_l. exact Hinner. }
            assert (Hs5 : (p2 (2*(q+1)) * (p2 (2*q) * N.of_nat (2*q+1))
                           <= p2 (2*(q+1) + 2*q) * N.of_nat (2*q+1))%N).
            { rewrite (ln2_p2_add (2*(q+1)) (2*q)). rewrite (N.mul_assoc (p2 (2*(q+1))) (p2 (2*q)) (N.of_nat (2*q+1))). apply N.le_refl. }
            assert (Hchain : ((ln2_L (2*q+1) * 2) * N.of_nat (q+1)
                              <= p2 (2*(q+1) + 2*q) * N.of_nat (2*q+1))%N).
            { apply (N.le_trans _ (((ln2_L (q+1) * N.of_nat (nair_binom (2*q+1) q)) * 2) * N.of_nat (q+1))%N).
              - exact Hs1.
              - apply (N.le_trans _ (ln2_L (q+1) * ((N.of_nat (nair_binom (2*q+1) q) * 2) * N.of_nat (q+1)))%N).
                ++ exact Hs2.
                ++ apply (N.le_trans _ (p2 (2*(q+1)) * ((N.of_nat (nair_binom (2*q+1) q) * 2) * N.of_nat (q+1)))%N).
                   ** exact Hs3.
                   ** apply (N.le_trans _ (p2 (2*(q+1)) * (p2 (2*q) * N.of_nat (2*q+1)))%N).
                      -- exact Hs4.
                      -- exact Hs5. }
            assert (Hgt2 : (2*q+1 < 2*(q+1))%nat) by lia.
            assert (Hgt2N : (N.of_nat (2*q+1) < N.of_nat (2*(q+1)))%N) by lia.
            assert (Hstrict : (p2 (2*(q+1) + 2*q) * N.of_nat (2*q+1)
                               < p2 (2*(q+1) + 2*q) * N.of_nat (2*(q+1)))%N).
            { pose proof (proj1 (N.mul_lt_mono_pos_l (p2 (2*(q+1) + 2*q))
                         (N.of_nat (2*q+1)) (N.of_nat (2*(q+1))) Hp2pos) Hgt2N) as Hstrict.
              exact Hstrict. }
            assert (Hfin : ((ln2_L (2*q+1) * 2) * N.of_nat (q+1)
                            < (p2 (2*(q+1) + 2*q) * 2) * N.of_nat (q+1))%N).
            { apply (N.le_lt_trans ((ln2_L (2*q+1) * 2) * N.of_nat (q+1))
                       (p2 (2*(q+1) + 2*q) * N.of_nat (2*q+1))
                       ((p2 (2*(q+1) + 2*q) * 2) * N.of_nat (q+1))).
              - exact Hchain.
              - replace (p2 (2*(q+1) + 2*q) * 2 * N.of_nat (q+1))%N
                  with (p2 (2*(q+1) + 2*q) * N.of_nat (2*(q+1)))%N by lia.
                exact Hstrict. }
            assert (Hpos1 : (0 < N.of_nat (q+1))%N) by lia.
            assert (Hfin2 : (ln2_L (2*q+1) * 2 < p2 (2*(q+1) + 2*q) * 2)%N).
            { apply (proj2 (N.mul_lt_mono_pos_r (N.of_nat (q+1)) (ln2_L (2*q+1) * 2)
                       (p2 (2*(q+1) + 2*q) * 2) Hpos1) Hfin). }
            assert (Hpos2 : (0 < 2)%N) by lia.
            apply N.lt_le_incl.
            apply (proj2 (N.mul_lt_mono_pos_r 2%N (ln2_L (2*q+1))
                      (p2 (2*(q+1) + 2*q)) Hpos2) Hfin2).
Defined.

Theorem nair_lattice2_supply : hya_ln2_lattice2_face.
Proof.
  intro n. exact (nair_lat_bound n n (Nat.le_refl n)).
Defined.
Theorem nair_sigma3_face_unconditional : hya_ln2_sigma3_face.
Proof.
  exact (hya_ln2_sigma3_cond nair_lattice2_supply).
Defined.

(* -- *)
(* 7. The 48-sample battery (vm_compute per sample) with designed-red        *)
(*    negative controls                                                     *)
(* -- *)

Lemma nair_bat_pos_01 : NleS (ln2_L 1) (p2 (2 * 1)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_02 : NleS (ln2_L 2) (p2 (2 * 2)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_03 : NleS (ln2_L 3) (p2 (2 * 3)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_04 : NleS (ln2_L 4) (p2 (2 * 4)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_05 : NleS (ln2_L 5) (p2 (2 * 5)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_06 : NleS (ln2_L 6) (p2 (2 * 6)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_07 : NleS (ln2_L 7) (p2 (2 * 7)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_08 : NleS (ln2_L 8) (p2 (2 * 8)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_09 : NleS (ln2_L 9) (p2 (2 * 9)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_10 : NleS (ln2_L 10) (p2 (2 * 10)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_11 : NleS (ln2_L 11) (p2 (2 * 11)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_12 : NleS (ln2_L 12) (p2 (2 * 12)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_13 : NleS (ln2_L 13) (p2 (2 * 13)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_14 : NleS (ln2_L 14) (p2 (2 * 14)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_15 : NleS (ln2_L 15) (p2 (2 * 15)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_16 : NleS (ln2_L 16) (p2 (2 * 16)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_17 : NleS (ln2_L 17) (p2 (2 * 17)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_18 : NleS (ln2_L 18) (p2 (2 * 18)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_19 : NleS (ln2_L 19) (p2 (2 * 19)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_20 : NleS (ln2_L 20) (p2 (2 * 20)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_21 : NleS (ln2_L 21) (p2 (2 * 21)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_22 : NleS (ln2_L 22) (p2 (2 * 22)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_23 : NleS (ln2_L 23) (p2 (2 * 23)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_24 : NleS (ln2_L 24) (p2 (2 * 24)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_25 : NleS (ln2_L 25) (p2 (2 * 25)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_26 : NleS (ln2_L 26) (p2 (2 * 26)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_27 : NleS (ln2_L 27) (p2 (2 * 27)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_28 : NleS (ln2_L 28) (p2 (2 * 28)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_29 : NleS (ln2_L 29) (p2 (2 * 29)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_30 : NleS (ln2_L 30) (p2 (2 * 30)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_31 : NleS (ln2_L 31) (p2 (2 * 31)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_32 : NleS (ln2_L 32) (p2 (2 * 32)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_33 : NleS (ln2_L 33) (p2 (2 * 33)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_34 : NleS (ln2_L 34) (p2 (2 * 34)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_35 : NleS (ln2_L 35) (p2 (2 * 35)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_36 : NleS (ln2_L 36) (p2 (2 * 36)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_37 : NleS (ln2_L 37) (p2 (2 * 37)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_38 : NleS (ln2_L 38) (p2 (2 * 38)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_39 : NleS (ln2_L 39) (p2 (2 * 39)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_40 : NleS (ln2_L 40) (p2 (2 * 40)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_41 : NleS (ln2_L 41) (p2 (2 * 41)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_42 : NleS (ln2_L 42) (p2 (2 * 42)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_43 : NleS (ln2_L 43) (p2 (2 * 43)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_44 : NleS (ln2_L 44) (p2 (2 * 44)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_45 : NleS (ln2_L 45) (p2 (2 * 45)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_46 : NleS (ln2_L 46) (p2 (2 * 46)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_47 : NleS (ln2_L 47) (p2 (2 * 47)).
Proof. vm_compute. reflexivity. Qed.
Lemma nair_bat_pos_48 : NleS (ln2_L 48) (p2 (2 * 48)).
Proof. vm_compute. reflexivity. Qed.

(* [witness - battery] negative controls (designed red): each asserts the    *)
(* computed boolean is false; an unexpected true fails the compile loud.     *)
(* neg1: the sigma=2 band dies at n=5 (L_5 = 60 > 2^5 = 32).                 *)
Lemma nair_bat_neg_sigma2of1 : N.leb (ln2_L 5) (p2 5) = false.
Proof. vm_compute. reflexivity. Qed.
(* neg2: the sigma=2 band with exponent 18 dies at n=13                      *)
(* (L_13 = 360360 > 2^18 = 262144).                                          *)
Lemma nair_bat_neg_band18 : N.leb (ln2_L 13) (p2 18) = false.
Proof. vm_compute. reflexivity. Qed.
(* neg3: the sigma=2 band with exponent 66 dies at n=48                      *)
(* (L_48 = 442720643463713815200 > 2^66).                                    *)
Lemma nair_bat_neg_band66 : N.leb (ln2_L 48) (p2 66) = false.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 8. Assumption census (house pattern: every proof exactly once)            *)
(* -- *)

Print Assumptions nair_mulneq0_nat.
Print Assumptions nair_div_self.
Print Assumptions nair_divide_le_nat.
Print Assumptions nair_pow_ge1_nat.
Print Assumptions nair_pow_neq0_nat.
Print Assumptions nair_binom_far.
Print Assumptions nair_fact_one_step.
Print Assumptions nair_fact_two_step.
Print Assumptions nair_binom_fact.
Print Assumptions nair_binom_step2.
Print Assumptions nair_binom_step2'.
Print Assumptions nair_cap_step.
Print Assumptions nair_central_cap.
Print Assumptions nair_binom_L5.
Print Assumptions nair_zdiv_of.
Print Assumptions nair_div_of_zdiv.
Print Assumptions nair_zdiv_prime.
Print Assumptions nair_euclid1.
Print Assumptions nair_euclidE.
Print Assumptions nair_coprime_p.
Print Assumptions nair_coprime_pow.
Print Assumptions nair_pex_aux.
Print Assumptions nair_pex.
Print Assumptions nair_pex_bound.
Print Assumptions nair_lgp_lt.
Print Assumptions nair_lgp_le.
Print Assumptions nair_lgp_mono.
Print Assumptions nair_pdivsum_0.
Print Assumptions nair_div_step_yes.
Print Assumptions nair_div_step_no.
Print Assumptions nair_div_ge1.
Print Assumptions nair_dbl_floor.
Print Assumptions nair_div_sum.
Print Assumptions nair_pdivsum_succ_min.
Print Assumptions nair_leg.
Print Assumptions nair_pdivsum_dbl.
Print Assumptions nair_extract.
Print Assumptions nair_core.
Print Assumptions nair_pdivsum_ineq_odd.
Print Assumptions nair_core_odd.
Print Assumptions nair_bpri_false.
Print Assumptions nair_bpri_true.
Print Assumptions nair_prime_or_div.
Print Assumptions nair_pfac_aux.
Print Assumptions nair_pfac.
Print Assumptions nair_nleS_of_le.
Print Assumptions nair_divide_le.
Print Assumptions nair_mul_neq0.
Print Assumptions nair_natpos_neq0.
Print Assumptions nair_kickdiv.
Print Assumptions nair_cost.
Print Assumptions nair_div_mul_r.
Print Assumptions nair_div_compat.
Print Assumptions nair_Ndiv_of_natdiv.
Print Assumptions nair_ZofN_Nof_nat.
Print Assumptions nair_Ndiv_to_Z.
Print Assumptions nair_merge.
Print Assumptions nair_absorb_even.
Print Assumptions nair_absorb_odd.
Print Assumptions nair_l1.
Print Assumptions nair_l1_le.
Print Assumptions nair_l2.
Print Assumptions nair_l2_le.
Print Assumptions nair_Nof_pow2.
Print Assumptions nair_capN.
Print Assumptions nair_lat_bound.
Print Assumptions nair_lattice2_supply.
Print Assumptions nair_sigma3_face_unconditional.
Print Assumptions nair_bat_pos_01.
Print Assumptions nair_bat_pos_02.
Print Assumptions nair_bat_pos_03.
Print Assumptions nair_bat_pos_04.
Print Assumptions nair_bat_pos_05.
Print Assumptions nair_bat_pos_06.
Print Assumptions nair_bat_pos_07.
Print Assumptions nair_bat_pos_08.
Print Assumptions nair_bat_pos_09.
Print Assumptions nair_bat_pos_10.
Print Assumptions nair_bat_pos_11.
Print Assumptions nair_bat_pos_12.
Print Assumptions nair_bat_pos_13.
Print Assumptions nair_bat_pos_14.
Print Assumptions nair_bat_pos_15.
Print Assumptions nair_bat_pos_16.
Print Assumptions nair_bat_pos_17.
Print Assumptions nair_bat_pos_18.
Print Assumptions nair_bat_pos_19.
Print Assumptions nair_bat_pos_20.
Print Assumptions nair_bat_pos_21.
Print Assumptions nair_bat_pos_22.
Print Assumptions nair_bat_pos_23.
Print Assumptions nair_bat_pos_24.
Print Assumptions nair_bat_pos_25.
Print Assumptions nair_bat_pos_26.
Print Assumptions nair_bat_pos_27.
Print Assumptions nair_bat_pos_28.
Print Assumptions nair_bat_pos_29.
Print Assumptions nair_bat_pos_30.
Print Assumptions nair_bat_pos_31.
Print Assumptions nair_bat_pos_32.
Print Assumptions nair_bat_pos_33.
Print Assumptions nair_bat_pos_34.
Print Assumptions nair_bat_pos_35.
Print Assumptions nair_bat_pos_36.
Print Assumptions nair_bat_pos_37.
Print Assumptions nair_bat_pos_38.
Print Assumptions nair_bat_pos_39.
Print Assumptions nair_bat_pos_40.
Print Assumptions nair_bat_pos_41.
Print Assumptions nair_bat_pos_42.
Print Assumptions nair_bat_pos_43.
Print Assumptions nair_bat_pos_44.
Print Assumptions nair_bat_pos_45.
Print Assumptions nair_bat_pos_46.
Print Assumptions nair_bat_pos_47.
Print Assumptions nair_bat_pos_48.
Print Assumptions nair_bat_neg_sigma2of1.
Print Assumptions nair_bat_neg_band18.
Print Assumptions nair_bat_neg_band66.
