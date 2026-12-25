(* Mission: Wall bridge/pin face of the closure.
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List Arith Lia PeanoNat.

Require Import cwb_wall_xfer_cap_data.
Require Import cwb_cp89_lnkit.
Require Import cp89c_s6_leaf_fseg_upper_data.
Require Import cp89n_div_kit.
Require Import cp89c_s6_leaf_ppow.
Require Import cp89c_s6_leaf_fseg_upper.

Local Open Scope N_scope.

(* ==================== the gap-E kernel faces ==================== *)

(* the exact gap count at 12003, pinned for the budget join downstream;
   one in-kernel reduction pass over the grid, no VM worker roundtrip *)
Lemma xfer_gapE_pin : (xfer_Ecount 12003)%N = 1493%N.
Proof. compute. reflexivity. Qed.

(* the gap count at 12003 sits under the slope allowance evaluated at
   the first certified rank point 12004; the count face slope 13/100
   dominates the exact supremum 124459/1000000 of E(4n)/(4n) *)
Lemma xfer_gapE_true : (xfer_Ecount 12003 * 10000 <= 1300 * 12004)%N.
Proof.
  rewrite xfer_gapE_pin.
  apply N.leb_le. reflexivity.
Qed.

(* ==================== the walker semantics ==================== *)


(* the fd soundness: a completed walk to n excludes every divisor of n
   whose square is at most n *)
Lemma xfer_fd_sound : forall (f : nat) (n d : N), (2 <= d)%N ->
  xfer_fd n d f = n ->
  (forall g : N, (2 <= g)%N -> (g < d)%N -> ~ (g | n)%N) ->
  forall g : N, (2 <= g)%N -> (g * g <= n)%N -> ~ (g | n)%N.
Proof.
  induction f as [|f IH]; intros n d Hd Hval Hpre g Hg Hgg.
  - cbn [xfer_fd] in Hval.
    (* exhaustion returns 0, which differs from n >= 4 *)
    exfalso.
    assert (Hn : (4 <= n)%N) by lia.
    lia.
  - cbn [xfer_fd] in Hval.
    destruct (N.ltb n (d * d)) eqn:E1.
    + apply N.ltb_lt in E1.
      (* n < d*d, so g < d and the walk precondition applies *)
      assert (Hgd : (g < d)%N).
      { destruct (N.le_gt_cases d g) as [Hle | Hlt]; [| exact Hlt].
        exfalso.
        assert (H1 : (d * d <= g * g)%N) by (apply N.mul_le_mono; assumption).
        nia. }
      exact (Hpre g Hg Hgd).
    + apply N.ltb_ge in E1.
      destruct (N.eqb (N.modulo n d) 0%N) eqn:E2.
      * (* the walk returns d here, so d = n; but d*d <= n and d >= 2
           force d = 1, contradiction *)
        exfalso.
        nia.
      * apply N.eqb_neq in E2.
        assert (Hd0 : d <> 0%N) by lia.
        assert (Hnd : ~ (d | n)%N).
        { intro Hdv.
          apply (proj2 (N.Lcm0.mod_divide n d)) in Hdv.
          apply E2. exact Hdv. }
        assert (Hpre' : forall g' : N, (2 <= g')%N -> (g' < N.succ d)%N ->
                        ~ (g' | n)%N).
        { intros g' Hg' Hlt'.
          destruct (N.eq_dec g' d) as [Eg | NEg].
          - rewrite Eg. exact Hnd.
          - assert (Hlt2 : (g' < d)%N) by lia.
            exact (Hpre g' Hg' Hlt2). }
        assert (H2 : (2 <= N.succ d)%N) by lia.
        exact (IH n (N.succ d) H2 Hval Hpre' g Hg Hgg).
Qed.

(* the bounded first-divisor walk on a prime exits with the prime
   itself: within the grid range the exit test fires by d = 317 *)
Lemma xfer_fd_of_prime : forall (fuel : nat) (p d : N), cp89c_primespec p ->
  (2 <= d)%N -> (d <= 317)%N -> (p <= 100000)%N ->
  (N.of_nat fuel + d >= 319)%N ->
  (forall g : N, (2 <= g)%N -> (g < d)%N -> ~ (g | p)%N) ->
  xfer_fd p d fuel = p.
Proof.
  assert (Hp2 : forall p : N, cp89c_primespec p -> (1 < p)%N).
  { intros p [H2 _]. lia. }
  assert (Hkey : (100000 < 317 * 317)%N)
    by (apply N.ltb_lt; reflexivity).
  induction fuel as [|f IH]; intros p d Hp Hd2 Hd317 Hp100 Hf Hpre.
  - cbn [N.of_nat] in Hf. exfalso. lia.
  - cbn [xfer_fd].
    destruct (N.ltb p (d * d)) eqn:E1.
    + reflexivity.
    + apply N.ltb_ge in E1.
      assert (Hd316 : (d <= 316)%N).
      { destruct (N.le_gt_cases d 316) as [Hle | Hgt]; [exact Hle |].
        exfalso.
        assert (Hdd : (317 * 317 <= d * d)%N)
          by (apply N.mul_le_mono; lia).
        lia. }
      assert (Hd0 : d <> 0%N) by lia.
      assert (Hdp : (d < p)%N).
      { pose proof (Hp2 p Hp) as H2p. nia. }
      assert (Hnd : ~ (d | p)%N).
      { intro Hdv.
        destruct (cp89n_divisor_of_prime p d Hp Hdv) as [H1c | Hpc].
        - exfalso. lia.
        - exfalso. nia. }
      destruct (N.eqb (N.modulo p d) 0%N) eqn:E2.
      * exfalso.
        apply N.eqb_eq in E2.
        exact (Hnd (proj1 (N.Lcm0.mod_divide p d) E2)).
      * apply N.eqb_neq in E2.
        assert (Hpre' : forall g : N, (2 <= g)%N -> (g < N.succ d)%N ->
                        ~ (g | p)%N).
        { intros g Hg Hlt'.
          destruct (N.eq_dec g d) as [Eg | NEg].
          - rewrite Eg. exact Hnd.
          - assert (Hlt2 : (g < d)%N) by lia.
            exact (Hpre g Hg Hlt2). }
        assert (Hconv : N.of_nat (S f) = N.succ (N.of_nat f)) by (destruct f; reflexivity).
        assert (Hf' : (N.of_nat f + N.succ d >= 319)%N) by lia.
        assert (Hd2' : (2 <= N.succ d)%N) by lia.
        assert (Hd317' : (N.succ d <= 317)%N) by lia.
        exact (IH p (N.succ d) Hp Hd2' Hd317' Hp100 Hf' Hpre').
Qed.

(* the boolean primality certificate is the structural prime spec *)
Lemma xfer_isprime_spec : forall p : N, xfer_isprime p = true ->
  cp89c_primespec p.
Proof.
  intros p H. unfold xfer_isprime in H.
  apply andb_true_iff in H as [H1 H2].
  apply N.ltb_lt in H1.
  apply N.eqb_eq in H2.
  assert (Hpre : forall g : N, (2 <= g)%N -> (g < 2)%N -> ~ (g | p)%N).
  { intros g Hg Hlt. exfalso. lia. }
  pose proof (xfer_fd_sound 400 p 2 (N.le_refl 2) H2 Hpre) as Hs.
  split.
  - lia.
  - intros d e Hd He Hde.
    destruct (N.le_gt_cases 2 d) as [Hd2 | Hd1].
    + destruct (N.le_gt_cases 2 e) as [He2 | He1].
      * exfalso.
        destruct (N.le_gt_cases d e) as [Hde2 | Hed2].
        -- assert (Hdd : (d * d <= p)%N).
           { rewrite <- Hde. apply N.mul_le_mono.
             - apply N.le_refl.
             - exact Hde2. }
           apply (Hs d Hd2 Hdd).
           exists e. exact (eq_trans (eq_sym Hde) (N.mul_comm d e)).
        -- assert (Hee : (e * e <= p)%N).
           { rewrite <- Hde. apply N.mul_le_mono.
             - lia.
             - apply N.le_refl. }
           apply (Hs e He2 Hee).
           exists d. exact (eq_sym Hde).
      * right. lia.
    + left. lia.
Qed.

(* the strip extraction: a completed strip to 1 gives the power form *)
Lemma xfer_strip_extract : forall (f : nat) (q p : N), p <> 0%N ->
  xfer_strip q p f = 1%N ->
  (q = 1%N \/ exists k : N, (1 <= k)%N /\ q = N.pow p k).
Proof.
  induction f as [|f IH]; intros q p Hp0 H.
  - cbn [xfer_strip] in H. left. exact H.
  - cbn [xfer_strip] in H.
    destruct (N.eqb (N.modulo q p) 0%N) eqn:E.
    + apply N.eqb_eq in E.
      pose proof (N.div_mod q p Hp0) as Hdm.
      assert (Hq : (q = p * (q / p))%N) by lia.
      specialize (IH (q / p) p Hp0 H).
      destruct IH as [H1 | [k [Hk Hke]]].
      * right. exists 1%N. split; [apply N.le_refl |].
        rewrite Hq, H1, N.mul_1_r, N.pow_1_r. reflexivity.
      * right. exists (N.succ k). split.
        -- lia.
        -- rewrite Hq, Hke, cp89c_pow_succ. reflexivity.
    + left. exact H.
Qed.

(* the exponent is bounded by its own power *)
Lemma xfer_e_le_pow : forall p e : N, (2 <= p)%N -> (e <= N.pow p e)%N.
Proof.
  intros p e Hp.
  assert (Hp0 : p <> 0%N) by (apply xfer_ge2_ne_0; exact Hp).
  induction e as [|e IH] using N.peano_ind.
  - cbn [N.pow]. lia.
  - rewrite N.pow_succ_r'.
    assert (H2 : (2 * N.pow p e <= p * N.pow p e)%N).
    { apply N.mul_le_mono_r. exact Hp. }
    destruct (N.eq_dec e 0%N) as [E0 | NE0].
    + rewrite E0, N.pow_0_r, N.mul_1_r. lia.
    + pose proof (N.mul_le_mono_r e (N.pow p e) 2 IH) as H3.
      lia.
Qed.

(* every power of a prime at least two is at least one *)
Lemma xfer_pow_ge_1 : forall p b : N, (2 <= p)%N -> (1 <= N.pow p b)%N.
Proof.
  intros p b Hp.
  assert (Hp0 : p <> 0%N) by (apply xfer_ge2_ne_0; exact Hp).
  rewrite <- (N.pow_0_r p).
  apply N.pow_le_mono_r; [exact Hp0 | apply N.le_0_l].
Qed.

(* the N-to-nat order transfer used for the fuel bounds *)
Lemma xfer_nat_le_of_N_le : forall a b : N, (a <= b)%N ->
  (N.to_nat a <= N.to_nat b)%nat.
Proof.
  intros a b H.
  assert (Hra : forall x : N, Z.of_N x = Z.of_nat (N.to_nat x)).
  { intro x. transitivity (Z.of_N (N.of_nat (N.to_nat x)));
      [f_equal; symmetry; apply N2Nat.id |].
    destruct (N.to_nat x); reflexivity. }
  pose proof (proj1 (N2Z.inj_le a b) H) as Hz. rewrite !Hra in Hz.
  apply (proj2 (Nat2Z.inj_le (N.to_nat a) (N.to_nat b))). exact Hz.
Qed.

(* a prime power is a single prime to a single exponent *)
Lemma xfer_div_ppow_shape : forall p e g : N, cp89c_primespec p ->
  (g | N.pow p e)%N -> exists j : N, (j <= e)%N /\ g = N.pow p j.
Proof.
  intros p e. induction e as [|e IH] using N.peano_ind; intros g Hp Hg.
  - exists 0%N. split; [apply N.le_refl |].
    rewrite N.pow_0_r in Hg |- *. apply N.divide_1_r. exact Hg.
  - destruct (cp89_divisor_pp p (N.succ e) g Hp Hg) as [H1 | H2].
    + exists 0%N. split.
      * apply N.le_0_l.
      * rewrite H1, N.pow_0_r. reflexivity.
    + rewrite cp89c_pow_succ in Hg.
      destruct Hg as [t Ht]. destruct H2 as [g' Hg2].
      assert (Hp0 : p <> 0%N) by (apply xfer_ge2_ne_0; exact (proj1 Hp)).
      assert (Hg'd : (g' | N.pow p e)%N).
      { apply (cp89_div_cancel_l p g' (N.pow p e) Hp0).
        exists t. rewrite Ht, Hg2. ring. }
      destruct (IH g' Hp Hg'd) as [j [Hj Hg'j]].
      exists (N.succ j). split.
      * lia.
      * rewrite Hg2, Hg'j, cp89c_pow_succ, N.mul_comm. reflexivity.
Qed.

(* the p-adic index is monotone under divisibility of powers *)
Lemma xfer_pow_div_index : forall p a b : N, cp89c_primespec p ->
  (N.pow p a | N.pow p b)%N -> (a <= b)%N.
Proof.
  intros p a b Hp Hdiv.
  destruct (N.le_gt_cases a b) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  assert (Hp0 : p <> 0%N) by (apply xfer_ge2_ne_0; exact (proj1 Hp)).
  destruct Hdiv as [t Ht].
  assert (Hpa : (N.pow p a = N.pow p b * N.pow p (a - b))%N).
  { rewrite <- N.pow_add_r. f_equal. lia. }
  rewrite Hpa in Ht.
  assert (Hpb0 : N.pow p b <> 0%N).
  { intro H0. pose proof (xfer_pow_ge_1 p b (proj1 Hp)). lia. }
  assert (HW : (N.pow p (a - b) * t = 1%N)).
  { rewrite (N.mul_comm (N.pow p (a - b)) t).
    apply (proj1 (N.mul_cancel_l (t * N.pow p (a - b)) 1%N (N.pow p b) Hpb0)).
    rewrite N.mul_1_r.
    rewrite N.mul_assoc.
    rewrite (N.mul_comm (N.pow p b) t).
    rewrite <- N.mul_assoc. symmetry. exact Ht. }
  assert (Hab1 : (1 <= N.pow p (a - b))%N)
    by (apply xfer_pow_ge_1; exact (proj1 Hp)).
  assert (Ht1 : (1 <= t)%N).
  { destruct t as [|t']; [rewrite N.mul_0_r in HW; lia | lia]. }
  assert (Hpe : (N.pow p (a - b) = 1%N)).
  { assert (HXX : (N.pow p (a - b) * 1 <= N.pow p (a - b) * t)%N).
    { apply N.mul_le_mono; [apply N.le_refl | exact Ht1]. }
    rewrite N.mul_1_r in HXX. rewrite HW in HXX.
    pose proof Hab1. lia. }
  assert (Hab0 : (a - b = 0)%N).
  { destruct (N.eq_dec (a - b) 0%N) as [E | NE]; [exact E |].
    exfalso.
    assert (Hge : (1 <= a - b)%N) by lia.
    pose proof (N.pow_le_mono_r p 1 (a - b) Hp0 Hge) as H1p.
    rewrite N.pow_1_r, Hpe in H1p.
    pose proof (proj1 Hp). lia. }
  lia.
Qed.

(* the strip of a prime power by its own prime reaches one *)
Lemma xfer_strip_of_ppow : forall (fuel : nat) (p e : N), cp89c_primespec p ->
  (N.to_nat e <= fuel)%nat -> xfer_strip (N.pow p e) p fuel = 1%N.
Proof.
  assert (Hp2 : forall p : N, cp89c_primespec p -> (1 < p)%N).
  { intros p [H2 _]. lia. }
  assert (Hp0f : forall p : N, cp89c_primespec p -> p <> 0%N).
  { intros p Hp. apply (xfer_ge2_ne_0 p (proj1 Hp)). }
  induction fuel as [|f IH]; intros p e Hp Hf.
  - assert (Hn0 : (N.to_nat e = 0)%nat) by lia.
    pose proof (xfer_N_nat0 e Hn0) as He0.
    rewrite He0, N.pow_0_r. reflexivity.
  - destruct (N.eq_dec e 0%N) as [E0 | NE0].
    + (* the empty power: 1 mod p differs from 0, the strip returns 1 *)
      rewrite E0, N.pow_0_r. cbn [xfer_strip].
      rewrite (N.mod_small 1 p (Hp2 p Hp)). reflexivity.
    + assert (Hge : (1 <= e)%N) by lia.
      assert (Hep : (e = N.succ (N.pred e))%N).
      { symmetry. apply N.succ_pred. exact (xfer_ge1_ne_0 e Hge). }
      assert (Hmod : (N.pow p e mod p = 0%N)%N).
      { rewrite Hep, cp89c_pow_succ.
        apply (proj2 (N.Lcm0.mod_divide (p * N.pow p (N.pred e)) p)).
        exists (N.pow p (N.pred e)). ring. }
      assert (Hdiv : (N.pow p e / p = N.pow p (N.pred e))%N).
      { rewrite Hep at 1.
        rewrite cp89c_pow_succ, N.mul_comm.
        apply N.div_mul. apply Hp0f. exact Hp. }
      cbn [xfer_strip]. rewrite Hmod. cbn [N.eqb].
      rewrite Hdiv.
      apply (IH p (N.pred e) Hp).
      assert (Hconv : (N.to_nat (N.succ (N.pred e))
                       = S (N.to_nat (N.pred e)))%nat).
      { exact (N2Nat.inj_succ (N.pred e)). }
      rewrite Hep, Hconv in Hf. lia.
Qed.

(* the fd walk on a prime power returns the base prime *)
Lemma xfer_fd_of_ppow_aux : forall (fuel : nat) (p e d : N),
  cp89c_primespec p -> (1 <= e)%N -> (2 <= d)%N -> (d <= p)%N ->
  (p + 2 <= d + N.of_nat fuel)%N ->
  (forall g : N, (2 <= g)%N -> (g < d)%N -> ~ (g | N.pow p e)%N) ->
  xfer_fd (N.pow p e) d fuel = p.
Proof.
  assert (Hp2 : forall p : N, cp89c_primespec p -> (1 < p)%N).
  { intros p [H2 _]. lia. }
  assert (Hp0f : forall p : N, cp89c_primespec p -> p <> 0%N).
  { intros p Hp. apply (xfer_ge2_ne_0 p (proj1 Hp)). }
  induction fuel as [|f IH]; intros p e d Hp He Hd2 Hdp Hf Hpre.
  - cbn [N.of_nat] in Hf. exfalso. lia.
  - cbn [xfer_fd].
    destruct (N.ltb (N.pow p e) (d * d)) eqn:E1.
    + apply N.ltb_lt in E1.
      (* p^e < d*d <= p*p forces e = 1, so the walk returns p^e = p *)
      assert (He1 : (e = 1)%N).
      { destruct (N.le_gt_cases e 1) as [Hle | Hgt]; [lia |].
        exfalso.
        assert (Hge2 : (2 <= e)%N) by lia.
        assert (H1 : (N.pow p 2 <= N.pow p e)%N)
          by (apply N.pow_le_mono_r; lia).
        assert (H2 : (d * d <= N.pow p 2)%N).
        { assert (Hp2f : (N.pow p 2 = p * p)%N).
          { replace 2%N with (1 + 1)%N by reflexivity.
            rewrite N.pow_add_r, !N.pow_1_r. reflexivity. }
          rewrite Hp2f. apply N.mul_le_mono; exact Hdp. }
        lia. }
      rewrite He1, N.pow_1_r. reflexivity.
    + apply N.ltb_ge in E1.
      assert (Hd0 : d <> 0%N) by lia.
      destruct (N.eqb (N.pow p e mod d) 0%N) eqn:E2.
      * apply N.eqb_eq in E2.
        assert (Hdd : (d | N.pow p e)%N).
        { apply (proj1 (N.Lcm0.mod_divide _ _)). exact E2. }
        destruct (xfer_div_ppow_shape p e d Hp Hdd) as [j [Hj Hdj]].
        assert (Hj1 : (j <= 1)%N).
        { destruct (N.le_gt_cases j 1) as [Hle | Hgt]; [exact Hle |].
          exfalso.
          assert (Hge2 : (2 <= j)%N) by lia.
          assert (H1 : (N.pow p 2 <= N.pow p j)%N)
            by (apply N.pow_le_mono_r; lia).
          rewrite <- Hdj in H1.
          pose proof (N.pow_lt_mono_r p 1 2 (Hp2 p Hp) ltac:(lia)) as H3.
          rewrite N.pow_1_r in H3. lia. }
        destruct (N.eq_dec j 0%N) as [Ej0 | Ej0].
        -- exfalso. rewrite Ej0, N.pow_0_r in Hdj. lia.
        -- assert (Hj0 : j = 1%N) by lia.
           rewrite Hdj, Hj0, N.pow_1_r. reflexivity.
      * apply N.eqb_neq in E2.
        assert (Hdp' : (d < p)%N).
        { destruct (N.eq_dec d p) as [E | NE]; [| lia].
          exfalso. rewrite E in E2. apply E2.
          assert (Hep : (e = N.succ (N.pred e))%N).
          { symmetry. apply N.succ_pred. exact (xfer_ge1_ne_0 e He). }
          rewrite Hep, cp89c_pow_succ.
          apply (proj2 (N.Lcm0.mod_divide (p * N.pow p (N.pred e)) p)).
          exists (N.pow p (N.pred e)). ring. }
        assert (Hpre' : forall g : N, (2 <= g)%N -> (g < N.succ d)%N ->
                        ~ (g | N.pow p e)%N).
        { intros g Hg Hlt'.
          destruct (N.eq_dec g d) as [Eg | NEg].
          - intro Hdv.
            rewrite Eg in Hdv.
            exact (E2 (proj2 (N.Lcm0.mod_divide (N.pow p e) d) Hdv)).
          - assert (Hlt2 : (g < d)%N) by lia.
            exact (Hpre g Hg Hlt2). }
        assert (Hconv : N.of_nat (S f) = N.succ (N.of_nat f)) by (destruct f; reflexivity).
        assert (Hf' : (p + 2 <= N.succ d + N.of_nat f)%N) by lia.
        assert (Hd2' : (2 <= N.succ d)%N) by lia.
        assert (Hdp'' : (N.succ d <= p)%N) by lia.
        exact (IH p e (N.succ d) Hp He Hd2' Hdp'' Hf' Hpre').
Qed.

(* the boolean prime-power certificate holds on canonical prime powers
   inside the grid range *)
Lemma xfer_isppow_true : forall p e : N, cp89c_primespec p -> (1 <= e)%N ->
  (N.pow p e <= 100000)%N ->
  xfer_isppow (N.pow p e) = true.
Proof.
  assert (Hkey17 : (N.pow 2 17 = 131072)%N) by reflexivity.
  assert (Hkey16 : (N.pow 2 16 = 65536)%N) by reflexivity.
  intros p e Hp He Hrange.
  assert (Hp0 : p <> 0%N) by (apply xfer_ge2_ne_0; exact (proj1 Hp)).
  assert (H2p : (2 <= p)%N) by (destruct Hp as [H2 _]; exact H2).
  assert (Hple : (p <= N.pow p e)%N).
  { pose proof (N.pow_le_mono_r p 1 e Hp0 He) as H2.
    rewrite N.pow_1_r in H2. exact H2. }
  destruct (N.eq_dec e 1%N) as [E1 | NE1].
  - rewrite E1, N.pow_1_r in Hrange |- *.
    unfold xfer_isppow. apply andb_true_iff. split.
    + apply N.ltb_lt. lia.
    + apply N.eqb_eq.
      rewrite (xfer_fd_of_prime 400 p 2 Hp (N.le_refl 2)
                 ltac:(lia) Hrange ltac:(lia)
                 ltac:(intros g Hg Hlt; exfalso; lia)).
      assert (Hshape : xfer_strip (N.pow p 1) p 500 = 1%N).
      { apply xfer_strip_of_ppow; [exact Hp | cbn [N.to_nat]; lia]. }
      rewrite N.pow_1_r in Hshape. exact Hshape.
  - assert (Hge2 : (2 <= e)%N) by lia.
    assert (Hp316 : (p <= 316)%N).
    { destruct (N.le_gt_cases p 316) as [Hle | Hgt]; [exact Hle |].
      exfalso.
      assert (H1 : (N.pow p 2 <= N.pow p e)%N)
        by (apply N.pow_le_mono_r; lia).
      assert (H2 : (317 * 317 <= p * p)%N)
        by (apply N.mul_le_mono; lia).
      lia. }
    assert (He16 : (e <= 16)%N).
    { destruct (N.le_gt_cases e 16) as [Hle | Hgt]; [exact Hle |].
      exfalso.
      assert (H1 : (N.pow 2 e <= N.pow p e)%N)
        by (apply N.pow_le_mono_l; assumption).
      assert (H2 : (N.pow 2 17 <= N.pow 2 e)%N)
        by (apply N.pow_le_mono_r; lia).
      lia. }
    unfold xfer_isppow. apply andb_true_iff. split.
    + apply N.ltb_lt. lia.
    + apply N.eqb_eq.
      assert (Hc : N.of_nat 400 = 400%N) by reflexivity.
      rewrite (xfer_fd_of_ppow_aux 400 p e 2 Hp He (N.le_refl 2) H2p
                 ltac:(lia)
                 ltac:(intros g Hg Hlt; exfalso; lia)).
      apply xfer_strip_of_ppow; [exact Hp |].
      pose proof (xfer_nat_le_of_N_le e 16 He16) as Hmono.
      assert (Hn : (N.to_nat 16 = 16)%nat) by reflexivity.
      lia.
Qed.

(* ==================== the replay lift ==================== *)

(* the frozen replay face at the unfolded type: every kernel conversion
   between xfer_evreplay and forallb xfer_evok events_scaled whnf-drives
   the whole grid walk (the per-event fd walks of xfer_isprime included),
   which never terminates in practice, so the leaf re-certifies the
   boolean once through the frozen leaf's own kernel channel and every
   later consumption is syntactic *)
Lemma xfer_forallb_events : forallb xfer_evok events_scaled = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* the replay face lifts to a per-event universal statement over any
   prefix-preserving list form; the grid instance is xfer_evreplay_forall *)
Lemma xfer_evreplay_forall_gen : forall (l : list (N * N * N * N))
                                        (ev : N * N * N * N),
  forallb xfer_evok l = true -> In ev l -> xfer_evok ev = true.
Proof.
  induction l as [|evq rest IH]; intros ev Hb Hin.
  - destruct Hin.
  - destruct Hin as [Hev | Hin].
    + subst evq. cbn [forallb] in Hb.
      apply andb_true_iff in Hb as [H1 _]. exact H1.
    + cbn [forallb] in Hb.
      apply andb_true_iff in Hb as [_ H2].
      exact (IH ev H2 Hin).
Qed.

(* the grid instance: the lift applied to the full event list, with the
   premise consumed syntactically from the unfolded kernel face *)
Lemma xfer_evreplay_forall : forall ev : N * N * N * N,
  In ev events_scaled -> xfer_evok ev = true.
Proof.
  intros ev Hin.
  exact (xfer_evreplay_forall_gen events_scaled ev xfer_forallb_events Hin).
Qed.

(* the per-event bundle *)
Lemma xfer_cap_spec : forall q0 p cu cl : N,
  In (q0, p, cu, cl) events_scaled ->
  cp89c_primespec p
  /\ (2 <= q0)%N
  /\ (q0 = 1%N \/ exists f : N, (1 <= f)%N /\ q0 = N.pow p f)
  /\ (N.pow p xfer_B <= N.pow 2 (xfer_capA cu))%N.
Proof.
  intros q0 p cu cl Hin.
  pose proof (xfer_evreplay_forall (q0, p, cu, cl) Hin) as Hok.
  unfold xfer_evok in Hok.
  apply andb_true_iff in Hok as [H0 H1].
  apply andb_true_iff in H1 as [H1 H2].
  apply andb_true_iff in H2 as [H2 H3].
  apply N.ltb_lt in H0.
  pose proof (xfer_isprime_spec p H1) as Hsp.
  assert (Hp0 : p <> 0%N) by (apply xfer_ge2_ne_0; exact (proj1 Hsp)).
  apply N.eqb_eq in H2.
  pose proof (xfer_strip_extract _ _ _ Hp0 H2) as Hsh.
  apply N.leb_le in H3.
  split; [exact Hsp | split; [lia | split; [exact Hsh | exact H3]]].
Qed.

(* the frozen cover face at the unfolded type: the same kernel
   conversion pathology applies (whnf of xfer_cover_run drives the full
   200000-point merge walk), so the leaf re-certifies the boolean once
   through the frozen leaf's own kernel channel *)
Lemma xfer_cover_run_unfolded : xfer_cover 2 200000 xfer_q0s = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* the roster cover walk reaches every canonical prime power below
   the grid end: proof by induction on the walk state *)
Lemma xfer_cover_reach : forall (fuel : nat) (m0 m : N) (l : list N),
  xfer_cover m0 fuel l = true ->
  (2 <= m0)%N -> (m0 <= m)%N -> (m < 100000)%N ->
  (m + 1 <= m0 + N.of_nat fuel)%N ->
  xfer_isppow m = true ->
  In m l.
Proof.
  induction fuel as [|f IH]; intros m0 m l Hval H2m0 Hle Hlt Hfuel Hpow.
  - cbn [N.of_nat] in Hfuel. exfalso. lia.
  - cbn [xfer_cover] in Hval.
    destruct (N.ltb 100000 m0) eqn:E.
    + apply N.ltb_lt in E. exfalso. lia.
    + destruct l as [|q l'].
      * destruct (xfer_isppow m0) eqn:Ei.
        -- exfalso. try rewrite Ei in Hval. cbn in Hval. discriminate.
        -- assert (Hne : m0 <> m).
           { intro Em. rewrite <- Em in Hpow. congruence. }
           assert (Hconv : N.of_nat (S f) = N.succ (N.of_nat f))
             by (destruct f; reflexivity).
           assert (Hfuel' : (m + 1 <= N.succ m0 + N.of_nat f)%N) by lia.
           assert (H2' : (2 <= N.succ m0)%N) by lia.
           assert (Hle' : (N.succ m0 <= m)%N) by lia.
           pose proof (IH (N.succ m0) m nil Hval H2' Hle' Hlt Hfuel' Hpow)
             as Habs.
           destruct Habs.
      * destruct (xfer_isppow m0) eqn:Ei.
        -- destruct (N.eqb q m0) eqn:Eq.
           ++ apply N.eqb_eq in Eq.
              destruct (N.eq_dec m m0) as [Em | NE].
              ** rewrite Em. left. exact Eq.
              ** assert (Hconv : N.of_nat (S f) = N.succ (N.of_nat f))
                   by (destruct f; reflexivity).
                 assert (Hfuel' : (m + 1 <= N.succ m0 + N.of_nat f)%N) by lia.
                 assert (H2' : (2 <= N.succ m0)%N) by lia.
                 assert (Hle' : (N.succ m0 <= m)%N) by lia.
                 pose proof (IH (N.succ m0) m l' Hval H2' Hle' Hlt Hfuel' Hpow)
                   as Hin.
                 apply in_cons. exact Hin.
           ++ exfalso. try rewrite Eq in Hval. cbn in Hval. discriminate.
        -- assert (Hconv : N.of_nat (S f) = N.succ (N.of_nat f))
             by (destruct f; reflexivity).
           assert (Hne : m0 <> m).
           { intro Em. rewrite <- Em in Hpow. congruence. }
           assert (Hfuel' : (m + 1 <= N.succ m0 + N.of_nat f)%N) by lia.
           assert (H2' : (2 <= N.succ m0)%N) by lia.
           assert (Hle' : (N.succ m0 <= m)%N) by lia.
           pose proof (IH (N.succ m0) m (q :: l') Hval H2' Hle' Hlt Hfuel' Hpow)
             as Hin.
           exact Hin.
Qed.
(* the assembled completeness face: every canonical prime power below
   the grid end sits on the grid, and the s6 lookup finds it with the
   canonical base *)
Lemma xfer_event_at_ppow : forall m p e : N, (2 <= m)%N -> (m < 100000)%N ->
  cp89c_primespec p -> (1 <= e)%N -> m = N.pow p e ->
  exists cu cl : N, cp89f_find_event m = Some (m, p, cu, cl).
Proof.
  intros m p e H2m Hlt Hp He Hme.
  assert (Hrange : (N.pow p e <= 100000)%N) by (rewrite <- Hme; lia).
  assert (Hpin : (m + 1 <= 2 + N.of_nat 200000)%N).
  { assert (Hc : N.of_nat 200000 = 200000%N) by reflexivity.
    rewrite Hc. lia. }
  assert (Hispp : xfer_isppow m = true).
  { rewrite Hme. exact (xfer_isppow_true p e Hp He Hrange). }
  pose proof (xfer_cover_reach 200000 2 m xfer_q0s
                xfer_cover_run_unfolded (N.le_refl 2) H2m Hlt Hpin
                Hispp) as Hhit.
  unfold xfer_q0s in Hhit.
  apply in_map_iff in Hhit.
  destruct Hhit as [ev [Hev Hin]].
  destruct ev as [[[q0' p'] cu'] cl'].
  unfold xfer_fst4 in Hev.
  cbn in Hev.
  assert (Hne : cp89f_find_event m <> None).
  { intro Hnone.
    pose proof (find_none
                  (fun ev => N.eqb (match ev with
                                    | (q0, _, _, _) => q0 end) m)
                  events_scaled Hnone) as Hfn.
    specialize (Hfn (q0', p', cu', cl') Hin).
    rewrite Hev, N.eqb_refl in Hfn. discriminate Hfn. }
  destruct (cp89f_find_event m) as [o |] eqn:Ef.
  - destruct o as [[[q1 p1] cu1] cl1].
    pose proof Ef as Efx.
    apply find_some in Efx.
    destruct Efx as [Hin1 Hpred1].
    apply N.eqb_eq in Hpred1.
    cbn [xfer_fst4] in Hpred1.
    pose proof (xfer_cap_spec q1 p1 cu1 cl1 Hin1) as [Hsp1 [Hq02 [Hsh1 Hcap1]]].
    destruct Hsh1 as [Hq1 | [f1 [Hf1 Hq1p1]]].
    + exfalso. lia.
    + assert (Hf1' : (f1 = N.succ (N.pred f1))%N)
        by (symmetry; apply N.succ_pred; exact (xfer_ge1_ne_0 f1 Hf1)).
      assert (Hdiv : (p1 | N.pow p e)%N).
      { rewrite <- Hme, <- Hpred1, Hq1p1, Hf1', cp89c_pow_succ.
        exists (N.pow p1 (N.pred f1)). ring. }
      assert (Hp1eq : p1 = p)
        by (exact (cp89c_ppow_prime_eq p e p1 Hp Hsp1 He Hdiv)).
      exists cu1, cl1.
      rewrite Hpred1, Hp1eq. reflexivity.
  - exfalso. exact (Hne eq_refl).
Qed.

(* ==================== the assumption audit ==================== *)

Print Assumptions xfer_gapE_true.
Print Assumptions xfer_gapE_pin.
Print Assumptions xfer_forallb_events.
Print Assumptions xfer_cover_run_unfolded.
Print Assumptions xfer_fd_sound.
Print Assumptions xfer_fd_of_prime.
Print Assumptions xfer_isprime_spec.
Print Assumptions xfer_strip_extract.
Print Assumptions xfer_e_le_pow.
Print Assumptions xfer_pow_ge_1.
Print Assumptions xfer_nat_le_of_N_le.
Print Assumptions xfer_div_ppow_shape.
Print Assumptions xfer_pow_div_index.
Print Assumptions xfer_strip_of_ppow.
Print Assumptions xfer_fd_of_ppow_aux.
Print Assumptions xfer_isppow_true.
Print Assumptions xfer_evreplay_forall_gen.
Print Assumptions xfer_evreplay_forall.
Print Assumptions xfer_cap_spec.
Print Assumptions xfer_cover_reach.
Print Assumptions xfer_event_at_ppow.
