(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith Lia.

Require Import cp89n_div_kit.

Local Open Scope N_scope.

(* ---------- cancellation, powers, Gauss ---------- *)

Lemma cp89_div_cancel_l : forall c a b, c <> 0%N -> (c * a | c * b)%N -> (a | b)%N.
Proof.
  intros c a b Hc [t Ht]. exists t.
  apply (proj1 (N.mul_cancel_l b (t * a) c Hc)).
  rewrite Ht. ring.
Qed.

Lemma cp89_pow_divide_mono : forall p b c, (b <= c)%N -> (N.pow p b | N.pow p c)%N.
Proof.
  intros p b c H. replace c with (b + (c - b))%N by lia.
  rewrite N.pow_add_r. apply N.divide_factor_l.
Qed.

Lemma cp89_gauss_coprime : forall a b c, N.gcd a b = 1%N -> (a | b * c)%N -> (a | c)%N.
Proof.
  intros a b c Hg Hd.
  assert (Hdz : (Z.of_N a | Z.of_N b * Z.of_N c)%Z).
  { rewrite <- N2Z.inj_mul. apply cp89c_Zdivide_of. exact Hd. }
  assert (Hgz : Z.gcd (Z.of_N a) (Z.of_N b) = 1%Z).
  { rewrite cp89c_Zgcd_of_Ngcd, Hg. reflexivity. }
  pose proof (Z.gauss (Z.of_N a) (Z.of_N b) (Z.of_N c) Hdz Hgz) as Hr.
  rewrite <- (N2Z.id a), <- (N2Z.id c).
  exact (cp89c_Ndivide_of (Z.of_N a) (Z.of_N c) ltac:(lia) ltac:(lia) Hr).
Qed.

(* ---------- prime divisors ---------- *)

Lemma cp89_divides_prime : forall p g, cp89c_primespec p -> (g | p)%N -> g = 1%N \/ p = g.
Proof.
  intros p g [H2 Hsp] [e He].
  assert (He0 : (0 < e)%N).
  { destruct e; [rewrite N.mul_0_l in He; lia | lia]. }
  assert (Hg0 : (0 < g)%N).
  { destruct g; [rewrite N.mul_0_r in He; lia | lia]. }
  destruct (Hsp e g He0 Hg0 (eq_sym He)) as [H | H].
  - right. rewrite H, N.mul_1_l in He. exact He.
  - left; exact H.
Qed.

Lemma cp89_euclid : forall p a b, cp89c_primespec p -> (p | a * b)%N -> (p | a)%N \/ (p | b)%N.
Proof.
  intros p a b Hp Hd.
  destruct (cp89_divides_prime p (N.gcd p a) Hp (N.gcd_divide_l p a)) as [H1 | Hpeq].
  - right. exact (cp89_gauss_coprime p a b H1 Hd).
  - left. apply N.divide_gcd_iff. symmetry. exact Hpeq.
Qed.

Lemma cp89_divisor_pp : forall p n g, cp89c_primespec p -> (g | N.pow p n)%N -> g = 1%N \/ (p | g)%N.
Proof.
  intros p n g Hp. revert g. induction n as [|n IH] using N.peano_ind; intros g Hg.
  - left. rewrite N.pow_0_r in Hg. exact (N.divide_1_r g Hg).
  - rewrite cp89c_pow_succ in Hg.
    destruct (N.eq_dec g 1%N) as [E|E]; [left; exact E|].
    assert (Hp2 : (2 <= p)%N) by (destruct Hp as [H _]; exact H).
    assert (Hg2 : (2 <= g)%N).
    { destruct (N.eq_dec g 0%N) as [E0|E0]; [|lia].
      exfalso. subst g. destruct Hg as [e He]. rewrite N.mul_0_r in He.
      rewrite N.mul_eq_0 in He. destruct He as [H | H]; [lia|].
      assert (Hpn : N.pow p n <> 0%N) by (apply N.pow_nonzero; lia). lia. }
    destruct (cp89c_prime_divisor g Hg2) as [P [HP HPg]].
    assert (HPd : (P | p * N.pow p n)%N) by exact (N.divide_trans P g _ HPg Hg).
    destruct (cp89_euclid P p (N.pow p n) HP HPd) as [Hpp | Hpn].
    + assert (HP1 : (P | N.pow p 1)%N) by (rewrite N.pow_1_r; exact Hpp).
      assert (HPp : P = p).
      { apply (cp89c_ppow_prime_eq p 1 P); [exact Hp | exact HP | lia | exact HP1]. }
      right. rewrite HPp in HPg. exact HPg.
    + destruct (IH P Hpn) as [H1 | H2].
      * exfalso. destruct HP as [HP2 _]. rewrite H1 in HP2. lia.
      * right. exact (N.divide_trans p P g H2 HPg).
Qed.

Lemma cp89_gcd_ppow_coprime : forall p n k, cp89c_primespec p -> ~ (p | k)%N ->
  N.gcd (N.pow p n) k = 1%N.
Proof.
  intros p n k Hp Hnk.
  destruct (cp89_divisor_pp p n (N.gcd (N.pow p n) k) Hp (N.gcd_divide_l _ _)) as [H | H].
  - exact H.
  - exfalso. apply Hnk.
    exact (N.divide_trans p (N.gcd (N.pow p n) k) k H (N.gcd_divide_r _ _)).
Qed.

(* ---------- least common multiples ---------- *)

Lemma cp89_divide_mul_l : forall p n m, (n | m)%N -> (p * n | p * m)%N.
Proof. intros p n m [t Ht]. exists t. rewrite Ht. ring. Qed.

Lemma cp89_lcm_div_prod : forall a b, (N.lcm a b | a * b)%N.
Proof.
  intros a b. unfold N.lcm. apply cp89_divide_mul_l.
  destruct (N.eq_dec b 0%N) as [E|E]; [rewrite E; apply N.divide_0_r|].
  destruct (N.gcd_divide_r a b) as [q Hq].
  assert (Hg0 : N.gcd a b <> 0%N).
  { intro H0. rewrite H0 in Hq. rewrite N.mul_0_r in Hq. lia. }
  assert (Hd : b / N.gcd a b = q).
  { rewrite <- (N.div_mul q (N.gcd a b) Hg0). f_equal. exact Hq. }
  exists (N.gcd a b). rewrite Hd, N.mul_comm. exact Hq.
Qed.

(* ---------- the exact power of a prime dividing a number ---------- *)

Definition cp89_pex (p f k : N) := (N.pow p f | k)%N /\ ~ (N.pow p (N.succ f) | k)%N.

Lemma cp89_pex_exists : forall p, cp89c_primespec p -> forall n k, (1 <= k)%N -> (k <= n)%N ->
  exists f, cp89_pex p f k.
Proof.
  intros p Hp. pose proof Hp as Hp'. destruct Hp' as [Hp2 _].
  induction n as [|n IH] using N.peano_ind; intros k Hk1 Hkn.
  - exfalso. lia.
  - destruct (cp89_divides_prime p (N.gcd p k) Hp (N.gcd_divide_l p k)) as [Hg1 | Hpg].
    + exists 0%N. split.
      * rewrite N.pow_0_r. apply N.divide_1_l.
      * rewrite N.pow_1_r. intro Hc.
        pose proof (proj1 (N.divide_gcd_iff p k) Hc) as Hg.
        rewrite Hg1 in Hg. lia.
    + assert (Hpk : (p | k)%N) by (apply N.divide_gcd_iff; symmetry; exact Hpg).
      destruct Hpk as [q Hq].
      assert (Hq1 : (1 <= q)%N).
      { destruct (N.eq_dec q 0%N) as [E|E]; [rewrite E, N.mul_0_l in Hq; lia|lia]. }
      assert (Hqn : (q <= n)%N) by nia.
      destruct (IH q Hq1 Hqn) as [f [Hf1 Hf2]].
      exists (N.succ f). split.
      * rewrite cp89c_pow_succ. destruct Hf1 as [t Ht].
        exists t. rewrite Hq, Ht. ring.
      * intro Hc. destruct Hc as [t Ht]. apply Hf2.
        apply (cp89_div_cancel_l p (N.pow p (N.succ f)) q); [lia|].
        exists t. rewrite (N.mul_comm p q), <- Hq; rewrite Ht at 1;
        rewrite cp89c_pow_succ; reflexivity.
Qed.

Lemma cp89_pex_split : forall p f k, cp89c_primespec p -> cp89_pex p f k -> (1 <= k)%N ->
  k = (N.pow p f * (k / N.pow p f))%N /\ ~ (p | (k / N.pow p f))%N.
Proof.
  intros p f k Hp [Hd1 Hd2] Hk1. destruct Hp as [Hp2 _].
  assert (Hf0 : N.pow p f <> 0%N) by (apply N.pow_nonzero; lia).
  destruct Hd1 as [t Ht].
  assert (Hdiv : k / N.pow p f = t) by (rewrite Ht; apply N.div_mul; exact Hf0).
  split.
  - rewrite Hdiv. rewrite N.mul_comm. exact Ht.
  - intro Hc. rewrite Hdiv in Hc. apply Hd2. rewrite cp89c_pow_succ.
    destruct Hc as [s Hs]. exists s. rewrite Ht, Hs. ring.
Qed.

(* ---------- a prime power dividing a least common multiple ---------- *)

Lemma cp89_ppow_lcm_half : forall p e f a0 c, cp89c_primespec p -> ~ (p | a0)%N ->
  (N.pow p e | N.lcm (N.pow p f * a0) (N.pow p f * c))%N -> (e <= f)%N \/ (N.pow p (e - f) | c)%N.
Proof.
  intros p e f a0 c Hp Hpa H. pose proof (proj1 Hp) as Hp2.
  rewrite N.lcm_mul_mono_l in H.
  destruct (N.le_gt_cases e f) as [Hle|Hgt]; [left; exact Hle|].
  right.
  assert (Hf0 : N.pow p f <> 0%N) by (apply N.pow_nonzero; lia).
  assert (Hc : (N.pow p (e - f) | N.lcm a0 c)%N).
  { apply (cp89_div_cancel_l (N.pow p f)); [exact Hf0|].
    assert (Hsplit : (N.pow p e = N.pow p f * N.pow p (e - f))%N)
      by (rewrite <- N.pow_add_r; f_equal; lia).
    rewrite Hsplit in H. exact H. }
  apply (cp89_gauss_coprime (N.pow p (e - f)) a0 c).
  - apply cp89_gcd_ppow_coprime; assumption.
  - exact (N.divide_trans _ (N.lcm a0 c) _ Hc (cp89_lcm_div_prod a0 c)).
Qed.

Lemma cp89_ppow_lcm_ord : forall p e a b fa fb, cp89c_primespec p ->
  (N.pow p e | N.lcm a b)%N -> cp89_pex p fa a -> cp89_pex p fb b -> (fa <= fb)%N ->
  (N.pow p e | a)%N \/ (N.pow p e | b)%N.
Proof.
  intros p e a b fa fb Hp H Hfa Hfb Hfab. pose proof (proj1 Hp) as Hp2.
  destruct (N.eq_dec a 0%N) as [Ea|Ea]; [left; rewrite Ea; apply N.divide_0_r|].
  destruct (N.eq_dec b 0%N) as [Eb|Eb]; [right; rewrite Eb; apply N.divide_0_r|].
  assert (Ha1 : (1 <= a)%N) by lia. assert (Hb1 : (1 <= b)%N) by lia.
  destruct (cp89_pex_split p fa a Hp Hfa Ha1) as [Ha Hpa].
  destruct (cp89_pex_split p fb b Hp Hfb Hb1) as [Hb Hpb].
  pose proof (cp89_pow_divide_mono p) as Hd.
  rewrite Ha, Hb in H.
  assert (Hfb' : (N.pow p fb * (b / N.pow p fb)
                  = N.pow p fa * (N.pow p (fb - fa) * (b / N.pow p fb)))%N)
    by (rewrite N.mul_assoc, <- N.pow_add_r; f_equal; f_equal; lia).
  rewrite Hfb' in H.
  destruct (cp89_ppow_lcm_half p e fa (a / N.pow p fa) (N.pow p (fb - fa) * (b / N.pow p fb)) Hp Hpa H)
    as [Hle | Hc2].
  - left. exact (N.divide_trans _ (N.pow p fa) _ (Hd e fa Hle) (proj1 Hfa)).
  - destruct (N.le_gt_cases e fb) as [Hleb | Hgtb].
    + right. exact (N.divide_trans _ (N.pow p fb) _ (Hd e fb Hleb) (proj1 Hfb)).
    + exfalso.
      assert (Hc3 : (N.pow p (e - fb) | b / N.pow p fb)%N).
      { apply (cp89_div_cancel_l (N.pow p (fb - fa))); [apply N.pow_nonzero; lia|].
        replace (N.pow p (fb - fa) * N.pow p (e - fb))%N with (N.pow p (e - fa))%N
          by (rewrite <- N.pow_add_r; f_equal; lia).
        exact Hc2. }
      apply (proj2 Hfb). rewrite cp89c_pow_succ. rewrite Hb.
      rewrite (N.mul_comm p (N.pow p fb)). apply cp89_divide_mul_l.
      pose proof (Hd 1 (e - fb) ltac:(lia)) as Hp1. rewrite N.pow_1_r in Hp1.
      exact (N.divide_trans p (N.pow p (e - fb)) _ Hp1 Hc3).
Qed.

Lemma cp89_ppow_lcm : forall p e a b, cp89c_primespec p -> (1 <= e)%N ->
  (N.pow p e | N.lcm a b)%N -> (N.pow p e | a)%N \/ (N.pow p e | b)%N.
Proof.
  intros p e a b Hp He H.
  assert (Hz : forall x, x = 0%N -> (N.pow p e | x)%N)
    by (intros x Ex; rewrite Ex; apply N.divide_0_r).
  destruct (N.eq_dec a 0%N) as [Ea|Ea]; [left; exact (Hz a Ea)|].
  destruct (N.eq_dec b 0%N) as [Eb|Eb]; [right; exact (Hz b Eb)|].
  assert (Ha1 : (1 <= a)%N) by lia. assert (Hb1 : (1 <= b)%N) by lia.
  destruct (cp89_pex_exists p Hp a a Ha1 (N.le_refl a)) as [fa Hfa].
  destruct (cp89_pex_exists p Hp b b Hb1 (N.le_refl b)) as [fb Hfb].
  destruct (N.le_gt_cases fa fb) as [Hle | Hgt].
  - exact (cp89_ppow_lcm_ord p e a b fa fb Hp H Hfa Hfb Hle).
  - rewrite N.lcm_comm in H.
    destruct (cp89_ppow_lcm_ord p e b a fb fa Hp H Hfb Hfa ltac:(lia)) as [Hb | Ha];
      [right | left]; assumption.
Qed.

(* ---------- the least common multiple of 1 .. q ---------- *)

Lemma cp89_lcm_upto_succ : forall q, lcm_upto (N.succ q) = N.lcm (lcm_upto q) (N.succ q).
Proof.
  intro q. unfold lcm_upto.
  rewrite N2Nat.inj_succ, lcm_nat_S, Nat2N.inj_succ, N2Nat.id. reflexivity.
Qed.

Lemma cp89_ppow_le_lcm_upto : forall q p e, cp89c_primespec p -> (1 <= e)%N ->
  (N.pow p e | lcm_upto q)%N -> (N.pow p e <= q)%N.
Proof.
  intros q p e Hp He. revert p e Hp He.
  induction q as [|q IH] using N.peano_ind; intros p e Hp He H.
  - exfalso. destruct Hp as [Hp2 _].
    change (N.pow p e | 1%N)%N in H.
    pose proof (N.divide_1_r (N.pow p e) H) as H1.
    pose proof (N.pow_le_mono_r p 1 e ltac:(lia) He) as H2.
    rewrite N.pow_1_r in H2. lia.
  - rewrite cp89_lcm_upto_succ in H.
    destruct (cp89_ppow_lcm p e (lcm_upto q) (N.succ q) Hp He H) as [Hd | Hd].
    + specialize (IH p e Hp He Hd). lia.
    + apply N.divide_pos_le; [lia | exact Hd].
Qed.

Lemma cp89_ppow_notdivides_below : forall p e, cp89c_primespec p -> (1 <= e)%N ->
  ~ (N.pow p e | lcm_upto (N.pred (N.pow p e)))%N.
Proof.
  intros p e Hp He Hd.
  pose proof (cp89_ppow_le_lcm_upto (N.pred (N.pow p e)) p e Hp He Hd) as Hb.
  pose proof (proj1 Hp) as Hp2.
  pose proof (N.succ_pred (N.pow p e) ltac:(apply N.pow_nonzero; lia)) as Hs.
  lia.
Qed.
