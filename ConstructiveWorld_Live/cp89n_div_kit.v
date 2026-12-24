(* Mission. cp89 supply face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith Lia.

Local Open Scope N_scope.

(* ---------- the prime specification ---------- *)

(* The structural prime predicate: an integer at least 2, and every
   factorization into two positive factors has a factor equal to 1. *)
Definition cp89c_primespec (p : N) :=
  (2 <= p)%N /\
  (forall d e : N, (0 < d)%N -> (0 < e)%N -> (d * e = p)%N -> d = 1%N \/ e = 1%N).

(* ---------- the least common multiple of the integers from 1 to m ---------- *)

(* the least common multiple of 1, 2, ..., n, as a fold of N.lcm *)
Fixpoint lcm_nat (n : nat) : N :=
  match n with
  | O => 1%N
  | S k => N.lcm (lcm_nat k) (N.of_nat (Nat.succ k))
  end.

Definition lcm_upto (m : N) : N := lcm_nat (N.to_nat m).

Lemma lcm_nat_S : forall n, lcm_nat (Nat.succ n) = N.lcm (lcm_nat n) (N.of_nat (Nat.succ n)).
Proof. intros n. reflexivity. Qed.

Lemma divide_lcm_upto : forall m k, (1 <= k)%N -> (k <= m)%N -> N.divide k (lcm_upto m).
Proof.
  assert (Hgen : forall (n : nat) (k : N),
    (1 <= k)%N -> (k <= N.of_nat n)%N -> (k | lcm_nat n)%N).
  { induction n as [|n IH]; intros k H1 H2.
    - exfalso. assert (H0 : (k <= 0)%N) by (cbn [N.of_nat] in H2; exact H2). lia.
    - rewrite Nat2N.inj_succ in H2.
      rewrite lcm_nat_S, Nat2N.inj_succ.
      destruct (N.eq_dec k (N.succ (N.of_nat n))) as [He|Hne].
      + rewrite He. apply N.divide_lcm_r.
      + apply N.divide_trans with (lcm_nat n).
        * apply IH; [exact H1 | lia].
        * apply N.divide_lcm_l. }
  intros m k H1 H2. unfold lcm_upto. apply Hgen; [exact H1 |].
  rewrite N2Nat.id. exact H2.
Qed.

(* ---------- the successor step of a power ---------- *)

Lemma cp89c_pow_succ : forall (p e : N),
  (N.pow p (N.succ e))%N = (p * N.pow p e)%N.
Proof. intros p e. apply N.pow_succ_r'. Qed.

(* ---------- divisibility conversions between N and Z ---------- *)

Lemma cp89c_Zdivide_of : forall a b : N, (a | b)%N -> (Z.of_N a | Z.of_N b)%Z.
Proof.
  intros a b [q Hq]. exists (Z.of_N q).
  rewrite <- N2Z.inj_mul. rewrite Hq. reflexivity.
Qed.

Lemma cp89c_Ndivide_of : forall a b : Z, (0 <= a)%Z -> (0 <= b)%Z -> (a | b)%Z ->
  (Z.to_N a | Z.to_N b)%N.
Proof.
  intros a b Ha Hb [q Hq].
  destruct (Z.eq_dec a 0%Z) as [Ea|NEa].
  - assert (Hb0 : b = 0%Z).
    { destruct (Z.eq_dec b 0%Z) as [Eb|NEb]; [exact Eb|].
      exfalso. rewrite Ea in Hq. rewrite Z.mul_0_r in Hq. lia. }
    exists (Z.to_N q). rewrite Ea, Hb0. symmetry. apply N.mul_0_r.
  - assert (Hq0 : (0 <= q)%Z) by nia.
    exists (Z.to_N q). rewrite Hq. apply Z2N.inj_mul; lia.
Qed.

Lemma cp89c_Zgcd_of_Ngcd : forall a b : N,
  Z.gcd (Z.of_N a) (Z.of_N b) = Z.of_N (N.gcd a b).
Proof.
  intros a b.
  assert (Hnn : (0 <= Z.gcd (Z.of_N a) (Z.of_N b))%Z) by apply Z.gcd_nonneg.
  (* transfer of divisibility from Z down to N for a nonnegative divisor *)
  assert (Hdown : forall (z : Z) (x : N), (0 <= z)%Z -> (z | Z.of_N x)%Z ->
    (Z.to_N z | x)%N).
  { intros z x Hz Hd. rewrite <- (N2Z.id x).
    apply cp89c_Ndivide_of; [exact Hz | lia | exact Hd]. }
  (* each gcd divides the other in N, so the two are equal *)
  assert (H1 : (Z.to_N (Z.gcd (Z.of_N a) (Z.of_N b)) | N.gcd a b)%N).
  { apply N.gcd_greatest.
    - apply Hdown; [exact Hnn | apply Z.gcd_divide_l].
    - apply Hdown; [exact Hnn | apply Z.gcd_divide_r]. }
  assert (H2 : (N.gcd a b | Z.to_N (Z.gcd (Z.of_N a) (Z.of_N b)))%N).
  { rewrite <- (N2Z.id (N.gcd a b)).
    apply cp89c_Ndivide_of; [lia | exact Hnn |].
    apply Z.gcd_greatest; apply cp89c_Zdivide_of; [apply N.gcd_divide_l | apply N.gcd_divide_r]. }
  assert (Heq : Z.to_N (Z.gcd (Z.of_N a) (Z.of_N b)) = N.gcd a b)
    by (apply N.divide_antisym; assumption).
  rewrite <- Heq. symmetry. apply Z2N.id. exact Hnn.
Qed.

(* ---------- a strict product bound ---------- *)

Lemma cp89n_lt_mul : forall d e, (0 < d)%N -> (1 < e)%N -> (d < d * e)%N.
Proof.
  intros d e Hd He.
  assert (H : (d * 1 < d * e)%N) by (apply N.mul_lt_mono_pos_l; assumption).
  rewrite N.mul_1_r in H. exact H.
Qed.

(* ---------- the first divisor in a bounded interval ---------- *)

(* The first integer among d, d + 1, ..., d + fuel - 1 whose remainder
   modulo n is zero; the value 1 when the interval is empty. *)
Fixpoint cp89n_first_divisor (n d : N) (fuel : nat) : N :=
  match fuel with
  | O => 1%N
  | S f => if N.eqb (N.modulo n d) 0%N then d else cp89n_first_divisor n (N.succ d) f
  end.

(* When the interval starts above 1, the value 1 is returned only when no
   integer of the interval divides n. *)
Lemma cp89n_first_divisor_none : forall (fuel : nat) (n d : N), (1 < d)%N ->
  cp89n_first_divisor n d fuel = 1%N ->
  forall e, (d <= e < d + N.of_nat fuel)%N -> ~ (e | n)%N.
Proof.
  induction fuel as [|f IH]; intros n d Hd Hnone e He.
  - cbn [N.of_nat] in He. lia.
  - cbn [cp89n_first_divisor] in Hnone.
    destruct (N.eqb (N.modulo n d) 0%N) eqn:E.
    + exfalso. lia.
    + destruct (N.eq_dec e d) as [Eed|Ene].
      * intros Hdvd. apply N.eqb_neq in E. apply E.
        apply N.Lcm0.mod_divide. rewrite <- Eed. exact Hdvd.
      * apply (IH n (N.succ d)); [lia | exact Hnone | rewrite Nat2N.inj_succ in He; lia].
Qed.

Lemma cp89n_first_divisor_some : forall (fuel : nat) (n d : N),
  cp89n_first_divisor n d fuel <> 1%N ->
  exists e, (d <= e < d + N.of_nat fuel)%N /\ (e | n)%N.
Proof.
  induction fuel as [|f IH]; intros n d Hne; cbn [cp89n_first_divisor] in Hne.
  - exfalso. apply Hne. reflexivity.
  - destruct (N.eqb (N.modulo n d) 0%N) eqn:E.
    + exists d. split.
      * rewrite Nat2N.inj_succ. lia.
      * apply N.Lcm0.mod_divide. apply N.eqb_eq. exact E.
    + destruct (IH n (N.succ d) Hne) as [e [He1 He2]].
      exists e. split; [rewrite Nat2N.inj_succ; lia | exact He2].
Qed.

(* ---------- the divisors of a prime ---------- *)

Lemma cp89n_divisor_of_prime : forall p g, cp89c_primespec p -> (g | p)%N ->
  g = 1%N \/ p = g.
Proof.
  intros p g [H2 Hsp] [e He].
  assert (He0 : (0 < e)%N).
  { destruct e as [|e']; [exfalso; rewrite N.mul_0_l in He; lia | lia]. }
  assert (Hg0 : (0 < g)%N).
  { destruct g as [|g']; [exfalso; rewrite N.mul_0_r in He; lia | lia]. }
  destruct (Hsp e g He0 Hg0 (eq_sym He)) as [H | H].
  - right. rewrite H, N.mul_1_l in He. exact He.
  - left; exact H.
Qed.

(* ---------- every integer at least 2 has a prime divisor ---------- *)

(* Search for a divisor of k in the interval from 2 to k - 1. When there is
   none, every factorization of k has a factor equal to 1 and k is prime.
   Otherwise the first divisor e satisfies 2 <= e < k, and induction on the
   bound gives a prime divisor of e, which divides k. *)
Lemma cp89c_prime_divisor : forall k : N, (2 <= k)%N ->
  exists p : N, cp89c_primespec p /\ (p | k)%N.
Proof.
  assert (Hb : forall (n : nat) (k : N), (k <= N.of_nat n)%N -> (2 <= k)%N ->
    exists p : N, cp89c_primespec p /\ (p | k)%N).
  { induction n as [|n IH]; intros k Hk Hk2.
    - exfalso. assert (H0 : (k <= 0)%N) by (cbn [N.of_nat] in Hk; exact Hk). lia.
    - destruct (N.eq_dec (cp89n_first_divisor k 2 (N.to_nat (k - 2))) 1%N)
        as [Hnone | Hsome].
      + exists k. split.
        * split; [exact Hk2 |].
          intros d e Hd He Hde.
          destruct (N.eq_dec d 1%N) as [Ed|Ed]; [left; exact Ed |].
          destruct (N.eq_dec e 1%N) as [Ee|Ee]; [right; exact Ee |].
          exfalso.
          assert (Hlt : (d < k)%N) by (rewrite <- Hde; apply cp89n_lt_mul; lia).
          assert (H21 : (1 < 2)%N) by lia.
          apply (cp89n_first_divisor_none _ k 2 H21 Hnone d).
          -- rewrite N2Nat.id. lia.
          -- exists e. rewrite <- Hde. apply N.mul_comm.
        * apply N.divide_refl.
      + destruct (cp89n_first_divisor_some _ k 2 Hsome) as [e [He1 He2]].
        rewrite N2Nat.id in He1. rewrite Nat2N.inj_succ in Hk.
        assert (Hen : (e <= N.of_nat n)%N) by lia.
        assert (He2' : (2 <= e)%N) by lia.
        destruct (IH e Hen He2') as [p [Hp Hpe]].
        exists p. split; [exact Hp |].
        exact (N.divide_trans p e k Hpe He2). }
  intros k Hk.
  destruct (Hb (N.to_nat k) k) as [p [Hp Hpe]].
  - rewrite N2Nat.id. apply N.le_refl.
  - exact Hk.
  - exists p. split; assumption.
Qed.

(* ---------- a prime dividing a prime power is that prime ---------- *)

(* Induction on the exponent. A prime q dividing p * p^e either equals p
   or is coprime with p: a common divisor of q and p divides the prime p,
   hence is 1 or p. By Gauss's lemma, q then divides p^e. *)
Lemma cp89n_prime_divides_pow : forall p, cp89c_primespec p ->
  forall e q : N, cp89c_primespec q -> (q | N.pow p e)%N -> q = 1%N \/ q = p.
Proof.
  intros p Hp. induction e as [|e IH] using N.peano_ind; intros q Hq Hdiv.
  - left. rewrite N.pow_0_r in Hdiv. apply N.divide_1_r. exact Hdiv.
  - rewrite cp89c_pow_succ in Hdiv.
    destruct (N.eq_dec q p) as [Eqp|Enp]; [right; exact Eqp |].
    assert (Hg : N.gcd q p = 1%N).
    { destruct (cp89n_divisor_of_prime p (N.gcd q p) Hp (N.gcd_divide_r q p))
        as [Hg1 | Hpg].
      - exact Hg1.
      - exfalso. apply Enp.
        assert (Hpq : (p | q)%N) by (rewrite Hpg; apply N.gcd_divide_l).
        destruct (cp89n_divisor_of_prime q p Hq Hpq) as [Hp1 | Hqp].
        + destruct Hp as [H2 _]. exfalso. rewrite Hp1 in H2. lia.
        + exact Hqp. }
    exact (IH q Hq (N.gauss q p (N.pow p e) Hdiv Hg)).
Qed.

Lemma cp89c_ppow_prime_eq : forall p e q : N, cp89c_primespec p -> cp89c_primespec q ->
  (1 <= e)%N -> (q | N.pow p e)%N -> q = p.
Proof.
  intros p e q Hp Hq He Hdiv.
  destruct (cp89n_prime_divides_pow p Hp e q Hq Hdiv) as [Hq1 | Hqp].
  - exfalso. destruct Hq as [H2 _]. rewrite Hq1 in H2. lia.
  - exact Hqp.
Qed.
