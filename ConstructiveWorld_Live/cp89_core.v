(* ===================================================================== *)
(* File name: cp89_core.v                                                *)
(* Mission: CP1989 core module, Part 1 increment (fully proven, zero     *)
(*   open goals): the N-level divisibility toolkit for the Chebyshev wall    *)
(*   and prime window casting. Carries the trial-division primality      *)
(*   specification face, prime-divisor extraction, the prime-power       *)
(*   split, the Gauss coprime-product lemma, the divides-of-prime-power  *)
(*   condition lemma, the lcm universality and the constancy lemma (the  *)
(*   psi constancy on prime-power-free stretches), all N/Q/Prop carried. *)
(* Statement inventory (all proven here): N2R kit faces (Qmake_le_N,     *)
(*   Qmake_lt_N, Q2R_nonneg, N2R_nonneg, N2R_1); lcm kit faces           *)
(*   (lcm_upto, divide_lcm_upto, lcm_upto_mono); psiN, primeb, primeb_spec, *)
(*   primes_upto, primorial_upto, prod_primes_window, window_lo;         *)
(*   cp89c_primespec, cp89c_prime_divisor, cp89c_ppow_prime_eq,          *)
(*   cp89c_split_ppow, cp89c_gauss_n, cp89c_ispp, cp89c_Kgen,            *)
(*   cp89c_lcm_universal, cp89c_constancy.                               *)
(* Remaining for the full contract (NOT in this increment, routes        *)
(*   designed per the PROOF-SPEC statement inventory): thetaN/pdiffN;    *)
(*   cp89_v/cp89_F/cp89_sigmaN/cp89_omega machine faces; the generic     *)
(*   constructive ln-kit (atanh two-sided and ln2 partial sums via MVT); *)
(*   the per-prime rational certificates tied to the certs_gen event     *)
(*   grid (the cleared-identity kit_ub_int p = U(p) * Dp2 and its lower  *)
(*   twin); the events-completeness checker (merge of the emitted grid   *)
(*   against the in-coq prime-power list); the Legendre equality        *)
(*   lcm_upto m = the event base product; the finite-segment transports  *)
(*   of 2.41 (upper 27/26 on [114,1e5), lower 25/26 on [227,1e5)) and    *)
(*   the small-segment sup against c_P; the analytic layer (Stirling     *)
(*   with explicit error, Lemma 3, Theorem 2/Corollary 1) for the tail.  *)
(* Dependencies: stdlib (NArith, ZArith, QArith, Qreals, PeanoNat,       *)
(*   Reals, Rpower, MVT, Lia, Lra, Znumtheory); the certs_gen emitted    *)
(*   data leaves are not consumed and their unused Require was removed.  *)
(* Build form: coqc -native-compiler no -q -Q "workdir" "" cp89_core.v   *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List.
From Stdlib Require Import Qreduction Qreals.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Reals Rpower MVT.
From Stdlib Require Import Lia Lra.
From Stdlib Require Import Znumtheory.

Local Open Scope Q_scope.
Local Open Scope R_scope.
Local Notation pow := N.pow (only parsing).

(* ==================== Part 1: N arithmetic kit ==================== *)

Definition N2R (n : N) : R := Q2R (Qmake (Z.of_N n) 1%positive).

Lemma Qmake_le_N : forall a b : N,
  (Qmake (Z.of_N a) 1%positive <= Qmake (Z.of_N b) 1%positive)%Q <-> (a <= b)%N.
Proof.
  red. simpl. intros a b. split.
  - intro H. red in H. simpl in H.
    rewrite !Z.mul_1_r in H. exact (proj2 (N2Z.inj_le a b) H).
  - intro H. assert (Hq : (Qmake (Z.of_N a) 1%positive <= Qmake (Z.of_N b) 1%positive)%Q).
    { red. simpl. revert H. zify. lia. }
    exact Hq.
Qed.

Lemma Qmake_lt_N : forall a b : N,
  (Qmake (Z.of_N a) 1%positive < Qmake (Z.of_N b) 1%positive)%Q <-> (a < b)%N.
Proof.
  red. simpl. intros a b. split.
  - intro H. red in H. simpl in H.
    rewrite !Z.mul_1_r in H. exact (proj2 (N2Z.inj_lt a b) H).
  - intro H. assert (Hq : (Qmake (Z.of_N a) 1%positive < Qmake (Z.of_N b) 1%positive)%Q).
    { red. simpl. revert H. zify. lia. }
    exact Hq.
Qed.

Lemma IPR_2_eq : forall q : positive, IPR_2 q = (2 * IPR q)%R.
Proof.
  intros q. induction q as [p IH|p IH|]; unfold IPR, IPR_2; lra.
Qed.

Lemma IPR_pos : forall q : positive, (0 <= IPR q)%R.
Proof.
  intros q. induction q as [p IH|p IH|]; unfold IPR.
  - rewrite IPR_2_eq. lra.
  - rewrite IPR_2_eq. lra.
  - lra.
Qed.

Lemma IZR_0_lt_pos : forall q : positive, (0 < IZR (Z.pos q))%R.
Proof.
  intros q. apply IZR_lt.
  assert (Hz : (0 < Z.pos q)%Z) by (zify; lia).
  exact Hz.
Qed.

Lemma Q2R_nonneg : forall x : Q, (0 <= x)%Q -> (0 <= Q2R x)%R.
Proof.
  intros [xn xd] Hx. unfold Q2R.
  assert (Hnum : (0 <= IZR xn)%R).
  { apply IZR_le. red in Hx. simpl in Hx.
    rewrite Z.mul_1_r in Hx. exact Hx. }
  assert (Hden : (0 < IZR (Z.pos xd))%R) by apply IZR_0_lt_pos.
  change (0 <= IZR xn * / IZR (Z.pos xd))%R.
  apply Rle_mult_inv_pos.
  - exact Hnum.
  - exact Hden.
Qed.

Lemma Qmake_0_le : forall n : N, (0 <= Qmake (Z.of_N n) 1)%Q.
Proof.
  intros n. red. simpl. destruct n as [|p]; cbn; lia.
Qed.

Lemma N2R_nonneg : forall n : N, (0 <= N2R n)%R.
Proof. intros n. exact (Q2R_nonneg (Qmake (Z.of_N n) 1%positive) (Qmake_0_le n)). Qed.

Lemma N2R_1 : N2R 1 = 1%R.
Proof.
  unfold N2R, Q2R. simpl. apply Rinv_r. apply IZR_nz.
Qed.

(* lcm of 1..m: fold of N.lcm over the naturals 1..m (binary carrier). *)
Fixpoint lcm_nat (n : nat) : N :=
  match n with
  | O => 1%N
  | S k => N.lcm (lcm_nat k) (N.of_nat (Nat.succ k))
  end.

Definition lcm_upto (m : N) : N := lcm_nat (N.to_nat m).

Lemma lcm_nat_S : forall n, lcm_nat (Nat.succ n) = N.lcm (lcm_nat n) (N.of_nat (Nat.succ n)).
Proof. intros n. reflexivity. Qed.

Lemma lcm_nat_divides : forall n k, (k < n)%nat -> N.divide (N.of_nat (Nat.succ k)) (lcm_nat n).
Proof.
  induction n as [|n IH]; intros k Hk.
  - lia.
  - destruct (Nat.eq_dec k n) as [He|Hne].
    + subst. simpl. apply N.divide_lcm_r.
    + assert (Hk' : (k < n)%nat) by lia.
      simpl. apply N.divide_trans with (lcm_nat n).
      * apply IH. exact Hk'.
      * apply N.divide_lcm_l.
Qed.

Lemma lcm_nat_divides_N : forall n k, (1 <= k)%N -> (k <= N.of_nat n)%N -> N.divide k (lcm_nat n).
Proof.
  induction n as [|n IH]; intros k H1 H2.
  - cbn [N.of_nat] in H2. apply N.le_0_r in H2. subst. lia.
  - rewrite Nat2N.inj_succ in H2.
    destruct (N.eq_dec k (N.succ (N.of_nat n))) as [He|Hne].
    + rewrite He, lcm_nat_S, Nat2N.inj_succ. apply N.divide_lcm_r.
    + assert (Hk' : (k <= N.of_nat n)%N) by lia.
      assert (IH' : N.divide k (lcm_nat n)) by (apply IH; assumption).
      rewrite lcm_nat_S, Nat2N.inj_succ.
      apply N.divide_trans with (lcm_nat n).
      * exact IH'.
      * apply N.divide_lcm_l.
Qed.

Lemma divide_lcm_upto : forall m k, (1 <= k)%N -> (k <= m)%N -> N.divide k (lcm_upto m).
Proof.
  intros m k H1 H2. unfold lcm_upto.
  apply lcm_nat_divides_N.
  - exact H1.
  - rewrite <- (N2Nat.id m) in H2. exact H2.
Qed.

Lemma lcm_nat_div : forall k n, (k <= n)%nat -> N.divide (lcm_nat k) (lcm_nat n).
Proof.
  intros k n H. induction n as [|n IH].
  - inversion H. apply N.divide_refl.
  - destruct (Nat.eq_dec k (Nat.succ n)) as [He|Hne].
    + rewrite He. apply N.divide_refl.
    + replace (Nat.succ n) with (n + 1)%nat in H by apply Nat.add_1_r.
      replace (Nat.succ n) with (n + 1)%nat in Hne by apply Nat.add_1_r.
      assert (Hk' : (k <= n)%nat) by lia.
      apply N.divide_trans with (lcm_nat n).
      * apply IH. exact Hk'.
      * apply N.divide_lcm_l.
Qed.

Lemma lcm_nat_ge1 : forall n, (1 <= lcm_nat n)%N.
Proof.
  induction n as [|n IH].
  - cbn. lia.
  - rewrite lcm_nat_S.
    destruct (N.lcm (lcm_nat n) (N.of_nat (Nat.succ n))) as [|q] eqn:El.
    + exfalso.
      destruct (proj1 (N.lcm_eq_0 (lcm_nat n) (N.of_nat (Nat.succ n))) El) as [Hl|Hr].
      * revert IH. rewrite Hl. lia.
      * cbn in Hr. discriminate.
    + apply N.leb_le. destruct q; reflexivity.
Qed.

Lemma ge1_lt0 : forall x : N, (1 <= x)%N -> (0 < x)%N.
Proof.
  intros x H. apply N.lt_le_trans with 1%N.
  - lia.
  - exact H.
Qed.

Lemma lcm_upto_mono : forall a b, (a <= b)%N -> (lcm_upto a <= lcm_upto b)%N.
Proof.
  intros a b H. unfold lcm_upto.
  assert (Hk : (N.to_nat a <= N.to_nat b)%nat) by (revert H; zify; lia).
  assert (Hd : N.divide (lcm_nat (N.to_nat a)) (lcm_nat (N.to_nat b)))
    by (apply lcm_nat_div; exact Hk).
  apply N.divide_pos_le.
  - apply ge1_lt0, lcm_nat_ge1.
  - exact Hd.
Qed.

(* psi at integer arguments: the contract face. *)
Definition psiN (m : N) : R := ln (N2R (lcm_upto m)).

(* primality by trial division with nat fuel: d scans while d^2 <= n,
   so n = 2 reports prime without ever testing the divisor n itself. *)
Fixpoint prime_aux (fuel : nat) (d n : N) : bool :=
  match fuel with
  | O => false
  | S f =>
      if N.leb (N.pow d 2) n
      then (if N.eqb (N.modulo n d) 0
            then false
            else prime_aux f (N.succ d) n)
      else true
  end.

Definition primeb (n : N) : bool := andb (N.ltb 1 n) (prime_aux (N.to_nat n) 2 n).

(* ascending index list 1..m as N (nat fuel, of_nat mapped back) *)
Definition n_range (m : N) : list N := map N.of_nat (seq 1 (N.to_nat m)).

(* ascending prime list and primorial up to m *)
Definition primes_upto (m : N) : list N :=
  filter (fun k => primeb k) (n_range m).

Definition primorial_upto (m : N) : N :=
  fold_right (fun k acc => if primeb k then (k * acc)%N else acc) 1%N (n_range m).

(* the window product: primes p with 2p > 3n and p <= 2n *)
Definition prod_primes_window (n : N) : N :=
  fold_right (fun k acc =>
                if andb (primeb k) (andb (N.ltb (3 * n) (2 * k)) (N.leb k (2 * n)))
                then (k * acc)%N else acc)
             1%N (n_range (2 * n)).

Definition window_lo (n : N) : N := (3 * n) / 2.

(* ==================== Part 2: primeb specification face ==================== *)

(* The structural prime predicate used across the toolkit. *)
Definition cp89c_primespec (p : N) : Prop :=
  (2 <= p)%N /\
  (forall d e : N, (0 < d)%N -> (0 < e)%N -> (d * e = p)%N -> d = 1%N \/ e = 1%N).

(* d^2 normalization: N.pow with literal exponent 2 as a product. *)
Lemma cp89c_pow2 : forall d : N, N.pow d 2 = (d * d)%N.
Proof. intro d. apply N.pow_2_r. Qed.

(* One trial-division step maintains the no-divisor-below-d invariant. *)
Lemma prime_aux_true_spec :
  forall (fuel : nat) (d n : N), (2 <= d)%N ->
  (forall k : N, (2 <= k)%N -> (k < d)%N -> N.modulo n k <> 0%N) ->
  prime_aux fuel d n = true ->
  forall d0 e0 : N, (1 < d0)%N -> (1 < e0)%N -> (d0 * e0 = n)%N -> False.
Proof.
  induction fuel as [|f IH]; intros d n Hd Hinv Hrun d0 e0 Hd0 He0 Hprod.
  - discriminate.
  - unfold prime_aux in Hrun.
    destruct (N.leb (N.pow d 2) n) eqn:Hle.
    + (* d^2 <= n: the scan either detects the divisor d or recurses *)
      destruct (N.eqb (N.modulo n d) 0) eqn:Hmod.
      * simpl in Hrun. discriminate.
      * revert d0 e0 Hd0 He0 Hprod. apply (IH (N.succ d) n).
        -- zify. lia.
        -- intros k Hk1 Hk2. destruct (N.eq_dec k d) as [->|Hne].
           ++ rewrite N.eqb_neq in Hmod. exact Hmod.
           ++ apply Hinv; zify; lia.
        -- exact Hrun.
    + (* terminal: d^2 > n, so any proper decomposition has a factor < d *)
      rewrite N.leb_gt, cp89c_pow2 in Hle.
      destruct (N.le_gt_cases d0 e0) as [Hde|Hde].
      * assert (Hsq : (d0 * d0 < d * d)%N).
        { assert (H1 : (d0 * d0 <= e0 * d0)%N) by (apply N.mul_le_mono_r; exact Hde).
          rewrite (N.mul_comm e0 d0) in H1. rewrite Hprod in H1. lia. }
        apply (Hinv d0).
        -- zify. lia.
        -- destruct (N.le_gt_cases d d0) as [Hge|Hlt].
           ++ assert (Hc : (d * d <= d0 * d0)%N).
              { eapply N.le_trans with (d0 * d)%N.
                - apply N.mul_le_mono_r. exact Hge.
                - apply N.mul_le_mono_l. exact Hge. }
              lia.
           ++ exact Hlt.
        -- assert (Hmod0 : N.modulo n d0 = 0%N).
           { rewrite <- Hprod, (N.mul_comm d0 e0). apply N.mod_mul. zify. lia. }
           exact Hmod0.
      * assert (Hsq : (e0 * e0 < d * d)%N).
        { assert (H1 : (e0 * e0 <= d0 * e0)%N) by (apply N.mul_le_mono_r; lia).
          rewrite Hprod in H1. lia. }
        apply (Hinv e0).
        -- zify. lia.
        -- destruct (N.le_gt_cases d e0) as [Hge|Hlt].
           ++ assert (Hc : (d * d <= e0 * e0)%N).
              { eapply N.le_trans with (e0 * d)%N.
                - apply N.mul_le_mono_r. exact Hge.
                - apply N.mul_le_mono_l. lia. }
              lia.
           ++ exact Hlt.
        -- assert (Hmod0 : N.modulo n e0 = 0%N).
           { rewrite <- Hprod. apply N.mod_mul. zify. lia. }
           exact Hmod0.
Qed.

Lemma cp89c_sq_gt : forall n : N, (n < (n + 1) * (n + 1))%N.
Proof.
  intro n. zify. nia.
Qed.

(* Fuel sufficiency: from d the trial scan reaches the terminal d*d > n
   within the fuel bound, so a true verdict excludes proper factors. *)
Lemma prime_aux_enough :
  forall (fuel : nat) (d n : N), (n + 1 <= d + N.of_nat fuel)%N -> (2 <= d)%N ->
  (forall k : N, (2 <= k)%N -> (k < d)%N -> N.modulo n k <> 0%N) ->
  (forall d0 e0 : N, (1 < d0)%N -> (1 < e0)%N -> (d0 * e0 = n)%N -> False) ->
  prime_aux (S fuel) d n = true.
Proof.
  induction fuel as [|f IH]; intros d n Hfuel Hd Hinv Hspec.
  - unfold prime_aux. rewrite cp89c_pow2.
    destruct (N.leb (d * d) n) eqn:Hle.
    + rewrite N.leb_le in Hle.
      exfalso.
      assert (Hge : (n + 1 <= d)%N) by lia.
      assert (Hc1 : ((n + 1) * (n + 1) <= d * (n + 1))%N)
        by (apply N.mul_le_mono_r; exact Hge).
      assert (Hc2 : (d * (n + 1) <= d * d)%N) by (apply N.mul_le_mono_l; exact Hge).
      assert (Hgt : (n < (n + 1) * (n + 1))%N) by (apply cp89c_sq_gt).
      lia.
    + reflexivity.
  - unfold prime_aux. rewrite cp89c_pow2.
    destruct (N.leb (d * d) n) eqn:Hle.
    + rewrite N.leb_le in Hle.
      destruct (N.eqb (N.modulo n d) 0) eqn:Hmod.
      * exfalso.
        rewrite N.eqb_eq in Hmod.
        assert (Hdecomp : n = (d * (n / d) + n mod d)%N) by (apply N.div_mod; lia).
        rewrite Hmod in Hdecomp. simpl in Hdecomp.
        assert (Hq : (n / d >= 2)%N).
        { destruct (N.le_gt_cases (n / d) 1%N) as [Hleq|Hgtq].
          - exfalso.
            assert (Hnd : (d * (n / d) <= d * 1)%N) by (apply N.mul_le_mono_l; exact Hleq).
            rewrite N.mul_1_r in Hnd.
            rewrite Hdecomp in Hle.
            assert (Hle2 : (d * d <= d * (n / d))%N) by lia.
            assert (Hpos : (0 < d)%N) by lia.
            assert (Hcancel : (d <= 1)%N).
            { apply (proj2 (N.mul_le_mono_pos_r d 1 d Hpos)). lia. }
            lia.
          - lia. }
        apply (Hspec d (n / d)%N).
        -- zify. lia.
        -- lia.
        -- zify. lia.
      * apply (IH (N.succ d) n).
        -- zify. lia.
        -- zify. lia.
        -- intros k Hk1 Hk2. destruct (N.eq_dec k d) as [->|Hne].
           ++ rewrite N.eqb_neq in Hmod. exact Hmod.
           ++ apply Hinv; zify; lia.
        -- exact Hspec.
    + reflexivity.
Qed.

(* The contract specification face of the trial-division primality test. *)
Lemma primeb_spec : forall n : N,
  primeb n = true <->
  (2 <= n)%N /\
  (forall d e : N, (0 < d)%N -> (0 < e)%N -> (d * e = n)%N -> d = 1%N \/ e = 1%N).
Proof.
  intro n. unfold primeb. split.
  - intro Hand. apply andb_prop in Hand. destruct Hand as [H1 H2].
    rewrite N.ltb_lt in H1.
    split.
    + zify. lia.
    + intros d e Hd0 He0 Hprod.
      destruct (N.eq_dec d 1%N) as [Hd1c|Hd1];
        [|destruct (N.eq_dec e 1%N) as [He1c|He1]].
      * left. exact Hd1c.
      * right. exact He1c.
      * exfalso.
        assert (Hle2 : (2 <= 2)%N) by lia.
        assert (Hinv2 : forall k : N, (2 <= k)%N -> (k < 2)%N -> N.modulo n k <> 0%N)
          by (intros k Hk1 Hk2; lia).
        assert (Hdlt : (1 < d)%N) by lia.
        assert (Helt : (1 < e)%N) by lia.
        exact (prime_aux_true_spec (N.to_nat n) 2 n Hle2 Hinv2 H2 d e Hdlt Helt Hprod).
  - intros [H2 Hspec]. apply andb_true_intro. split.
    + apply N.ltb_lt. zify. lia.
    + destruct (N.to_nat n) as [|f] eqn:Hf.
      * assert (Hn0 : n = 0%N) by (rewrite <- (N2Nat.id n); rewrite Hf; reflexivity).
        zify. lia.
      * apply (prime_aux_enough f 2 n).
        -- assert (Ho : N.of_nat (S f) = n%N).
           { rewrite <- (N2Nat.id n). rewrite Hf. reflexivity. }
           rewrite Nat2N.inj_succ in Ho. zify. lia.
        -- zify. lia.
        -- intros k Hk1 Hk2. lia.
        -- intros d0 e0 Hd0' He0' Hprod'.
           assert (Hc : d0 = 1%N \/ e0 = 1%N) by (apply Hspec; lia).
           destruct Hc as [Hc|Hc]; zify; lia.
Qed.

Lemma cp89c_primespec_iff : forall p : N, cp89c_primespec p <-> primeb p = true.
Proof.
  intro p. unfold cp89c_primespec. destruct (primeb_spec p) as [D1 D2].
  split.
  - intros [H1 H2]. apply D2. split; assumption.
  - intro H. destruct (D1 H) as [A B]. split; assumption.
Qed.

(* Extraction of a bounded divisor from a failed trial-division scan. *)
Lemma prime_aux_false_div :
  forall (fuel : nat) (d n : N), prime_aux (S fuel) d n = false ->
  (2 <= n)%N -> (2 <= d)%N -> (d <= n)%N -> (n + 1 <= d + N.of_nat fuel)%N ->
  exists d0 : N, (2 <= d0)%N /\ (d0 * d0 <= n)%N /\ N.modulo n d0 = 0%N.
Proof.
  induction fuel as [|f IH]; intros d n Hrun Hn Hd Hdn Hfuel.
  - exfalso.
    assert (Hge : (n + 1 <= d)%N) by lia.
    assert (Hc1 : ((n + 1) * (n + 1) <= d * (n + 1))%N)
      by (apply N.mul_le_mono_r; exact Hge).
    assert (Hc2 : (d * (n + 1) <= d * d)%N) by (apply N.mul_le_mono_l; exact Hge).
    assert (Hsq : (n < (n + 1) * (n + 1))%N) by (apply cp89c_sq_gt).
    assert (Hterm : (n < d * d)%N) by lia.
    unfold prime_aux in Hrun. rewrite cp89c_pow2 in Hrun.
    rewrite (proj2 (N.leb_gt (d * d) n) Hterm) in Hrun.
    discriminate.
  - unfold prime_aux in Hrun. rewrite cp89c_pow2 in Hrun.
    destruct (N.leb (d * d) n) eqn:Hle.
    + rewrite N.leb_le in Hle.
      destruct (N.eqb (N.modulo n d) 0) eqn:Hmod.
      * exists d. rewrite N.eqb_eq in Hmod.
        split; [zify; lia | split; [exact Hle | exact Hmod]].
      * apply (IH (N.succ d) n).
        -- exact Hrun.
        -- exact Hn.
        -- zify. lia.
        -- assert (H2 : (2 * d <= d * d)%N) by (zify; nia).
           lia.
        -- zify. lia.
    + discriminate.
Qed.

Lemma primeb_false_div : forall n : N, (2 <= n)%N -> primeb n = false ->
  exists d0 : N, (2 <= d0)%N /\ (d0 * d0 <= n)%N /\ (d0 < n)%N /\
                 N.modulo n d0 = 0%N.
Proof.
  intros n Hn Hpr. unfold primeb in Hpr.
  apply andb_false_iff in Hpr. destruct Hpr as [H1|Hrun].
  - rewrite N.ltb_ge in H1. lia.
  - destruct (N.to_nat n) as [|f] eqn:Hf.
    * assert (Hn0 : n = 0%N) by (rewrite <- (N2Nat.id n); rewrite Hf; reflexivity).
      zify. lia.
    * assert (Hr : prime_aux (S f) 2 n = false) by exact Hrun.
      assert (Ho : N.of_nat (S f) = n%N).
      { rewrite <- (N2Nat.id n). rewrite Hf. reflexivity. }
      rewrite Nat2N.inj_succ in Ho.
      assert (Hpre2 : (2 <= 2)%N) by lia.
      assert (Hdn2 : (2 <= n)%N) by lia.
      assert (Hfu : (n + 1 <= 2 + N.of_nat f)%N) by (zify; lia).
      destruct (prime_aux_false_div f 2 n Hr Hn Hpre2 Hdn2 Hfu)
        as [d0 [Hb [Hsq Hmod]]].
      exists d0. split; [exact Hb|]. split; [exact Hsq|].
      destruct (N.le_gt_cases n d0) as [Hge|Hlt];
        [|split; [exact Hlt | exact Hmod]].
      exfalso.
      assert (Hc : (n * n <= d0 * d0)%N).
      { eapply N.le_trans with (d0 * n)%N.
        - apply N.mul_le_mono_r. exact Hge.
        - apply N.mul_le_mono_l. exact Hge. }
      lia.
Qed.

(* Every integer at least 2 has a prime divisor. *)
Lemma cp89c_prime_divisor : forall k : N, (2 <= k)%N ->
  exists p : N, cp89c_primespec p /\ (p | k)%N.
Proof.
  intro k. intro Hk.
  assert (Hb : forall (n : nat) (j : N), (j <= N.of_nat n)%N -> (2 <= j)%N ->
    exists p : N, cp89c_primespec p /\ (p | j)%N).
  { induction n as [|n IHn].
    - intros j Hle Hj. zify. lia.
    - intros j Hle Hj.
      destruct (primeb j) eqn:Hpr.
      + exists j. split.
        * apply cp89c_primespec_iff. exact Hpr.
        * apply N.divide_refl.
      + destruct (primeb_false_div j Hj Hpr) as [d0 [H2d0 [Hsq [Hlt Hmod]]]].
        assert (Hle' : (d0 <= N.of_nat n)%N).
        { rewrite Nat2N.inj_succ in Hle. zify. lia. }
        destruct (IHn d0 Hle' H2d0) as [p [Hps Hpd]].
        exists p. split; [exact Hps |].
        apply N.divide_trans with d0; [exact Hpd |].
        exists (j / d0)%N.
        assert (Hdm : j = (d0 * (j / d0) + j mod d0)%N) by (apply N.div_mod; lia).
        rewrite Hmod in Hdm. lia.
  }
  destruct (Hb (N.to_nat k) k) as [p [Hps Hpd]].
  - rewrite N2Nat.id. lia.
  - exact Hk.
  - exists p. split; assumption.
Qed.

Lemma cp89c_pow_succ : forall (p e : N),
  (N.pow p (N.succ e))%N = (p * N.pow p e)%N.
Proof. intros. apply N.pow_succ_r'. Qed.

Lemma cp89c_Zdivide_of : forall a b : N, (a | b)%N -> (Z.of_N a | Z.of_N b)%Z.
Proof.
  intros a b H. destruct H as [q Hq]. exists (Z.of_N q).
  rewrite <- N2Z.inj_mul. rewrite Hq. reflexivity.
Qed.

Lemma cp89c_Ndivide_of : forall a b : Z, (0 <= a)%Z -> (0 <= b)%Z -> (a | b)%Z ->
  (Z.to_N a | Z.to_N b)%N.
Proof.
  intros a b Ha Hb H. destruct H as [q Hq].
  destruct (Z.eq_dec a 0%Z) as [Ea|NEa].
  - assert (Hb0 : b = 0%Z).
    { destruct (Z.eq_dec b 0%Z) as [Eb|NEb]; [exact Eb|].
      exfalso. rewrite Ea in Hq. rewrite Z.mul_0_r in Hq. zify. lia. }
    exists (Z.to_N q). rewrite Ea. rewrite Hb0.
    symmetry. apply N.mul_0_r.
  - assert (Hapos : (0 < a)%Z) by lia.
    assert (Hq0 : (0 <= q)%Z).
    { destruct (Z.le_gt_cases 0 q) as [Hq'|Hq']; [exact Hq'|].
      exfalso. zify. nia. }
    exists (Z.to_N q). rewrite Hq. apply (Z2N.inj_mul q a Hq0 Ha).
Qed.

Lemma cp89c_Zgcd_of_Ngcd : forall a b : N,
  Z.gcd (Z.of_N a) (Z.of_N b) = Z.of_N (N.gcd a b).
Proof.
  intros a b.
  assert (His : Zis_gcd (Z.of_N a) (Z.of_N b) (Z.of_N (N.gcd a b))).
  { apply Zis_gcd_intro.
    - apply cp89c_Zdivide_of. apply N.gcd_divide_l.
    - apply cp89c_Zdivide_of. apply N.gcd_divide_r.
    - intros z Hz1 Hz2. destruct z as [|zp|zn].
      + destruct Hz1 as [w1 Hw1]. rewrite Z.mul_0_r in Hw1.
        assert (Ha0 : a = 0%N).
        { destruct a as [|pa]; [reflexivity|]. zify. lia. }
        destruct Hz2 as [w2 Hw2]. rewrite Z.mul_0_r in Hw2.
        assert (Hb0 : b = 0%N).
        { destruct b as [|pb]; [reflexivity|]. zify. lia. }
        rewrite Ha0, Hb0. exists 0%Z. reflexivity.
      + assert (Hzn1 : (N.pos zp | a)%N).
        { rewrite <- (N2Z.id a).
          apply (cp89c_Ndivide_of (Z.pos zp) (Z.of_N a)); [lia|lia|exact Hz1]. }
        assert (Hzn2 : (N.pos zp | b)%N).
        { rewrite <- (N2Z.id b).
          apply (cp89c_Ndivide_of (Z.pos zp) (Z.of_N b)); [lia|lia|exact Hz2]. }
        apply (cp89c_Zdivide_of (N.pos zp) (N.gcd a b)).
        apply N.gcd_greatest; assumption.
      + assert (Hzp1 : (Z.pos zn | Z.of_N a)%Z).
        { change (Zneg zn) with (Z.opp (Z.pos zn)) in Hz1.
          apply (proj1 (Z.divide_opp_l (Z.pos zn) (Z.of_N a))). exact Hz1. }
        assert (Hzp2 : (Z.pos zn | Z.of_N b)%Z).
        { change (Zneg zn) with (Z.opp (Z.pos zn)) in Hz2.
          apply (proj1 (Z.divide_opp_l (Z.pos zn) (Z.of_N b))). exact Hz2. }
        assert (Hzn1 : (N.pos zn | a)%N).
        { rewrite <- (N2Z.id a).
          apply (cp89c_Ndivide_of (Z.pos zn) (Z.of_N a)); [lia|lia|exact Hzp1]. }
        assert (Hzn2 : (N.pos zn | b)%N).
        { rewrite <- (N2Z.id b).
          apply (cp89c_Ndivide_of (Z.pos zn) (Z.of_N b)); [lia|lia|exact Hzp2]. }
        change (Zneg zn) with (Z.opp (Z.pos zn)).
        apply (proj2 (Z.divide_opp_l (Z.pos zn) (Z.of_N (N.gcd a b)))).
        apply (cp89c_Zdivide_of (N.pos zn) (N.gcd a b)).
        apply N.gcd_greatest; assumption. }
  destruct (Zis_gcd_uniqueness_apart_sign _ _ _ _ His (Zgcd_is_gcd _ _)) as [E|E].
  - symmetry. exact E.
  - assert (Hpos : (0 <= Z.gcd (Z.of_N a) (Z.of_N b))%Z) by (apply Z.gcd_nonneg).
    assert (Hng : (0 <= Z.of_N (N.gcd a b))%Z) by (zify; lia).
    assert (Hz2 : (0 <= - Z.gcd (Z.of_N a) (Z.of_N b))%Z) by (rewrite <- E; lia).
    assert (HG0 : Z.gcd (Z.of_N a) (Z.of_N b) = 0%Z) by lia.
    rewrite HG0 in E. rewrite Z.opp_0 in E.
    rewrite HG0. rewrite <- E. reflexivity.
Qed.

Lemma cp89c_ppow_prime_eq : forall p e q : N, cp89c_primespec p -> cp89c_primespec q ->
  (1 <= e)%N -> (q | N.pow p e)%N -> q = p.
Proof.
  intros p e q Hq Hp'.
  assert (Hb : forall (n : nat) (e : N), (e <= N.of_nat n)%N -> (1 <= e)%N ->
    (q | N.pow p e)%N -> q = p).
  { induction n as [|n IHn]; intros f He H1 Hdiv.
    - zify. lia.
    - destruct Hq as [Hq2 Hqspec]. destruct Hp' as [Hp2 Hpspec].
      destruct (N.le_gt_cases f 1%N) as [Hf1|Hfgt].
      + (* f = 1 *)
        assert (Hfeq : f = 1%N) by lia.
        rewrite Hfeq, N.pow_1_r in Hdiv. destruct Hdiv as [c Hc].
        assert (Hcpos : (0 < c)%N).
        { destruct (N.eq_dec c 0%N) as [E0|EN0].
          - exfalso. clear He H1.
            rewrite E0 in Hc. rewrite N.mul_0_l in Hc. zify. lia.
          - clear Hc. zify. lia. }
        assert (Hqlt : (0 < q)%N) by lia.
        assert (Hcsym : (c * q = p)%N) by (symmetry; exact Hc).
        destruct (Hqspec c q Hcpos Hqlt Hcsym) as [Hcc|Hcc].
        -- rewrite Hcc in Hc. rewrite N.mul_1_l in Hc. symmetry. exact Hc.
        -- zify. lia.
      + (* f >= 2: the Gauss step, then the induction *)
        assert (Hf2 : (2 <= f)%N) by lia.
        assert (Hfsucc : N.succ (N.pred f) = f) by (apply N.succ_pred_pos; lia).
        rewrite <- Hfsucc, cp89c_pow_succ in Hdiv.
        destruct (N.eq_dec q p) as [Hqe|Hne].
        { rewrite Hqe. reflexivity. }
        assert (Hg : N.gcd q p = 1%N).
        { destruct (N.eq_dec (N.gcd q p) 1%N) as [E|NE]; [exact E|].
          exfalso.
          assert (Hposgcd : (0 < N.gcd q p)%N).
          { destruct (N.eq_dec (N.gcd q p) 0%N) as [E0|NE0].
            - exfalso. destruct (N.gcd_divide_l q p) as [w Hw].
              rewrite E0 in Hw. rewrite N.mul_0_r in Hw. zify. lia.
            - zify. lia. }
          destruct (N.gcd_divide_l q p) as [q1 Hq1].
          destruct (Hpspec (N.gcd q p) q1) as [Hcc|Hcc].
          + exact Hposgcd.
          + destruct (N.eq_dec q1 0%N) as [E1|E1].
            * exfalso. rewrite E1 in Hq1. rewrite N.mul_0_l in Hq1. zify. lia.
            * lia.
          + symmetry. rewrite N.mul_comm. exact Hq1.
          + exfalso. apply NE. exact Hcc.
          + rewrite Hcc in Hq1. rewrite N.mul_1_l in Hq1.
            assert (Hgd : (N.gcd q p | p)%N) by apply N.gcd_divide_r.
            destruct Hgd as [p1 Hp1].
            assert (Hp1pos : (0 < p1)%N).
            { destruct (N.eq_dec p1 0%N) as [E1|E1].
              - exfalso. rewrite E1 in Hp1. rewrite N.mul_0_l in Hp1. zify. lia.
              - lia. }
            assert (Hinst : (N.gcd q p = 1%N \/ p1 = 1%N)).
            { apply Hqspec.
              - exact Hposgcd.
              - exact Hp1pos.
              - symmetry. rewrite N.mul_comm. exact Hp1. }
            destruct Hinst as [Hcc2|Hcc2].
            * exfalso. apply NE. exact Hcc2.
            * rewrite Hcc2 in Hp1. rewrite N.mul_1_l in Hp1.
              assert (Hinst2 : (N.gcd q p = 1%N \/ q1 = 1%N)).
              { apply Hpspec.
                - exact Hposgcd.
                - rewrite Hcc. lia.
                - symmetry. rewrite Hcc. rewrite N.mul_1_r. exact Hq1. }
              destruct Hinst2 as [Hcc3|Hcc3].
              - exfalso. apply NE. exact Hcc3.
              - rewrite Hp1 in Hne. rewrite <- Hq1 in Hne.
                apply Hne. reflexivity. }
        assert (Hgz : Z.gcd (Z.of_N q) (Z.of_N p) = 1%Z).
        { rewrite cp89c_Zgcd_of_Ngcd, Hg. reflexivity. }
        assert (HdivZ : (Z.of_N q | Z.of_N p * Z.of_N (N.pow p (N.pred f)))%Z).
        { rewrite <- N2Z.inj_mul. apply cp89c_Zdivide_of. exact Hdiv. }
        destruct (Z.gauss (Z.of_N q) (Z.of_N p) (Z.of_N (N.pow p (N.pred f))) HdivZ Hgz)
          as [w Hw].
        assert (Hdown : (q | N.pow p (N.pred f))%N).
        { rewrite <- (N2Z.id q), <- (N2Z.id (N.pow p (N.pred f))).
          apply (cp89c_Ndivide_of (Z.of_N q) (Z.of_N (N.pow p (N.pred f)))).
          - lia.
          - lia.
          - exists w. exact Hw. }
        apply (IHn (N.pred f)).
        { rewrite Nat2N.inj_succ in He. zify. lia. }
        { zify. lia. }
        { exact Hdown. } }
  intros H1e Hdiv'.
  assert (Hfin : q = p).
  { apply (Hb (N.to_nat e) e).
    - rewrite N2Nat.id. lia.
    - exact H1e.
    - exact Hdiv'. }
  exact Hfin.
Qed.

Lemma cp89c_split_ppow : forall p k : N, cp89c_primespec p -> (1 <= k)%N -> (p | k)%N ->
  exists e s : N, (k = (N.pow p e * s)%N) /\ (1 <= e)%N /\ ~ (p | s)%N.
Proof.
  intros p k Hp H1 Hdiv.
  assert (Hb : forall (n : nat) (j : N), (j <= N.of_nat n)%N -> (1 <= j)%N -> (p | j)%N ->
    exists e s : N, (j = (N.pow p e * s)%N) /\ (1 <= e)%N /\ ~ (p | s)%N).
  { induction n as [|n IHn].
    - intros j Hle Hj _. zify. lia.
    - intros j Hle Hj Hd. destruct Hd as [k1 Hk1].
      assert (Hk1pos : (1 <= k1)%N).
      { destruct (N.eq_dec k1 0%N) as [H0|H0']; [subst k1; zify; lia|].
        zify. lia. }
      destruct (N.eq_dec (N.modulo k1 p) 0%N) as [Hmod|Hmod].
      + assert (Hd1 : (p | k1)%N).
        { assert (Hdm : k1 = (p * (k1 / p)%N + k1 mod p)%N) by (apply N.div_mod; lia).
          rewrite Hmod in Hdm. exists (k1 / p)%N. lia. }
        assert (Hp2 : (2 <= p)%N) by (destruct Hp as [A B]; exact A).
        assert (Hk1pos0 : (0 < k1)%N) by lia.
        assert (Hk1lt : (k1 < j)%N).
        { rewrite Hk1.
          apply (N.lt_le_trans k1 (N.succ k1) (k1 * p)).
          - apply N.lt_succ_diag_r.
          - eapply N.le_trans with (k1 * 2)%N.
            + assert (H2k : (N.succ k1 <= k1 * 2)%N) by lia.
              exact H2k.
            + apply N.mul_le_mono_l. lia. }
        assert (Hsbound : (k1 <= N.of_nat n)%N).
        { rewrite Nat2N.inj_succ in Hle. zify. lia. }
        destruct (IHn k1 Hsbound Hk1pos Hd1) as [e [s [Heq [He Hns]]]].
        exists (N.succ e), s. rewrite cp89c_pow_succ.
        rewrite Hk1, Heq. split; [ring | split; [zify; lia | exact Hns]].
      + exists 1%N, k1. split.
        * rewrite N.pow_1_r, N.mul_comm. exact Hk1.
        * split; [zify; lia|].
          intros Hd1. destruct Hd1 as [q Hq].
          apply Hmod. rewrite Hq. apply N.mod_mul. zify. lia.
  }
  assert (Hbnd : (k <= N.of_nat (N.to_nat k))%N) by (rewrite N2Nat.id; lia).
  destruct (Hb (N.to_nat k) k Hbnd H1 Hdiv) as [e [s [Heq [He Hns]]]].
  exists e, s. split; [exact Heq | split; [exact He | exact Hns]].
Qed.

Lemma cp89c_gauss_n : forall a b X : N, N.gcd a b = 1%N ->
  (a | X)%N -> (b | X)%N -> (a * b | X)%N.
Proof.
  intros a b X Hg Ha Hb.
  destruct Ha as [q1 Hq1].
  rewrite Hq1 in Hb. rewrite N.mul_comm in Hb.
  assert (Hbz : (Z.of_N b | Z.of_N a * Z.of_N q1)%Z).
  { rewrite <- N2Z.inj_mul. apply cp89c_Zdivide_of. exact Hb. }
  assert (Hgz : Z.gcd (Z.of_N b) (Z.of_N a) = 1%Z).
  { rewrite cp89c_Zgcd_of_Ngcd, N.gcd_comm, Hg. reflexivity. }
  destruct (Z.gauss (Z.of_N b) (Z.of_N a) (Z.of_N q1) Hbz Hgz) as [q Hq].
  assert (Hdown : (b | q1)%N).
  { rewrite <- (N2Z.id b), <- (N2Z.id q1).
    apply (cp89c_Ndivide_of (Z.of_N b) (Z.of_N q1)).
    - lia.
    - lia.
    - exists q. exact Hq. }
  destruct Hdown as [q2 Hq2].
  exists q2. rewrite Hq1, Hq2. ring.
Qed.

Definition cp89c_ispp (q : N) : Prop :=
  exists p e : N, cp89c_primespec p /\ (1 <= e)%N /\ (p ^ e = q)%N.

Lemma cp89c_Kgen : forall k X : N, (1 <= k)%N ->
  (forall p e : N, cp89c_primespec p -> (1 <= e)%N -> (p ^ e | k)%N -> (p ^ e | X)%N) ->
  (k | X)%N.
Proof.
  intros k X H1 H.
  assert (Hb : forall (n : nat) (j : N), (j <= N.of_nat n)%N -> (1 <= j)%N ->
    (forall p e : N, cp89c_primespec p -> (1 <= e)%N -> (p ^ e | j)%N -> (p ^ e | X)%N) ->
    (j | X)%N).
  { induction n as [|n IHn].
    - intros j Hle Hj _. zify. lia.
    - intros j Hle Hj Hh. destruct j as [|j']; [zify; lia|].
      destruct (N.eq_dec (N.pos j') 1%N) as [H1j|H1j].
      + rewrite H1j. apply N.divide_1_l.
      + assert (Hk2 : (2 <= N.pos j')%N) by (zify; lia).
        destruct (cp89c_prime_divisor (N.pos j') Hk2) as [p [Hps Hpd]].
        destruct (cp89c_split_ppow p (N.pos j') Hps Hj Hpd)
          as [e [s [Heq [He Hns]]]].
        assert (HpeX : (N.pow p e | X)%N).
        { apply (Hh p e Hps He).
          rewrite Heq.
          apply (N.divide_mul_l (N.pow p e) (N.pow p e) s).
          apply N.divide_refl. }
        match goal with |- ?G => idtac "BEFORE-HS1:" G end.
        assert (Hs1 : (1 <= s)%N).
        { destruct (N.eq_dec s 0%N) as [Hs0|Hs0].
          - exfalso. rewrite Hs0 in Heq. rewrite N.mul_0_r in Heq. zify. lia.
          - lia. }
        assert (Hslt : (s < N.pos j')%N).
        { assert (Hp2c : (2 <= p)%N) by (destruct Hps as [A B]; exact A).
          assert (Hpe2 : (p ^ 1 <= p ^ e)%N).
          { apply N.pow_le_mono_r.
            - lia.
            - exact He. }
          rewrite N.pow_1_r in Hpe2. zify. nia. }
        assert (Hsbound : (s <= N.of_nat n)%N).
        { rewrite Nat2N.inj_succ in Hle.
          apply (proj1 (N.lt_succ_r s (N.of_nat n))).
          apply (N.lt_le_trans s (N.pos j') (N.succ (N.of_nat n)) Hslt Hle). }
        assert (HsX : (s | X)%N).
        { apply (IHn s Hsbound Hs1).
          intros p' e' Hp' He' Hd'.
          apply (Hh p' e' Hp' He').
          apply (N.divide_trans (p' ^ e')%N s (N.pos j')).
          - exact Hd'.
          - rewrite Heq. rewrite N.mul_comm.
            apply (N.divide_mul_l s s (p ^ e)%N).
            apply N.divide_refl. }
        assert (Hg1 : N.gcd (N.pow p e) s = 1%N).
        { destruct (N.eq_dec (N.gcd (N.pow p e) s) 1%N) as [E|NE]; [exact E|].
          exfalso.
          assert (Hgpos : (2 <= N.gcd (N.pow p e) s)%N).
          { destruct (N.le_gt_cases (N.gcd (N.pow p e) s) 1%N) as [Hcg|Hcg]; [|lia].
            exfalso.
            assert (E0 : N.gcd (N.pow p e) s = 0%N) by lia.
            assert (Hp2c : (2 <= p)%N) by (destruct Hps as [A B]; exact A).
            assert (Hnz : N.pow p e <> 0%N).
            { apply N.pow_nonzero. destruct p as [|p'].
              - zify. lia.
              - discriminate. }
            destruct (N.gcd_divide_l (N.pow p e) s) as [w Hw].
            rewrite E0 in Hw. rewrite N.mul_0_r in Hw. zify. lia. }
          destruct (cp89c_prime_divisor (N.gcd (N.pow p e) s) Hgpos) as [q [Hqs Hqg]].
          assert (Hqp : q = p%N).
          { apply (cp89c_ppow_prime_eq p e q Hps Hqs He).
            apply N.divide_trans with (N.gcd (N.pow p e) s);
              [exact Hqg | apply N.gcd_divide_l]. }
          subst q. apply Hns.
          apply N.divide_trans with (N.gcd (N.pow p e) s);
            [exact Hqg | apply N.gcd_divide_r]. }
        rewrite Heq. apply (cp89c_gauss_n (N.pow p e) s X Hg1 HpeX HsX).
  }
  assert (Hbnd : (k <= N.of_nat (N.to_nat k))%N) by (rewrite N2Nat.id; lia).
  apply (Hb (N.to_nat k) k Hbnd H1 H).
Qed.

Lemma cp89c_lcm_universal : forall m X : N,
  (forall k : N, (1 <= k)%N -> (k <= m)%N -> (k | X)%N) -> (lcm_upto m | X)%N.
Proof.
  intros m X H. unfold lcm_upto.
  assert (Hgen : forall n : nat,
    (forall k : N, (1 <= k)%N -> (k <= N.of_nat n)%N -> (k | X)%N) ->
    (lcm_nat n | X)%N).
  { induction n as [|n IHn].
    - intros Hk. apply N.divide_1_l.
    - intros Hk. rewrite lcm_nat_S.
      apply (proj2 (N.lcm_divide_iff (lcm_nat n) (N.of_nat (Nat.succ n)) X)).
      split.
      + apply IHn. intros k Hk1 Hk2. apply Hk; try assumption. zify. lia.
      + apply Hk; [rewrite Nat2N.inj_succ; zify; lia | apply N.le_refl]. }
  apply (Hgen (N.to_nat m)).
  intros k Hk1 Hk2. rewrite N2Nat.id in Hk2. apply H; assumption.
Qed.

Lemma cp89c_constancy : forall a b : N, (a <= b)%N ->
  (forall k : N, (a < k)%N -> (k <= b)%N -> ~ cp89c_ispp k) ->
  lcm_upto a = lcm_upto b.
Proof.
  intros a b Hab Hno.
  assert (H1 : (lcm_upto a | lcm_upto b)%N).
  { assert (Hnat : (N.to_nat a <= N.to_nat b)%nat) by (revert Hab; zify; lia).
    unfold lcm_upto. apply lcm_nat_div. exact Hnat. }
  assert (H2 : (lcm_upto b | lcm_upto a)%N).
  { apply cp89c_lcm_universal. intros k Hk1 Hk2.
    destruct (N.le_gt_cases k a) as [Hka|Hka].
    - apply divide_lcm_upto; assumption.
    - apply cp89c_Kgen; [zify; lia|].
      intros p e Hps He Hpe.
      assert (Hp2 : (2 <= p)%N) by (destruct Hps as [A B]; exact A).
      assert (Hpe1 : (p ^ 1 <= p ^ e)%N).
      { apply N.pow_le_mono_r.
        - zify. lia.
        - exact He. }
      rewrite N.pow_1_r in Hpe1.
      apply divide_lcm_upto.
      * apply (N.le_trans 1%N (p ^ 1)%N (p ^ e)%N).
        -- rewrite N.pow_1_r. lia.
        -- apply N.pow_le_mono_r; [lia | exact He].
      * destruct (N.le_gt_cases (N.pow p e) a) as [Hpea|Hpea].
        -- exact Hpea.
        -- exfalso.
          assert (Hpek : (N.pow p e <= k)%N).
          { apply (N.divide_pos_le (N.pow p e) k).
            - assert (Hk1pos0 : (0 < k)%N) by lia. exact Hk1pos0.
            - exact Hpe. }
          apply (Hno (N.pow p e) Hpea).
          { zify. lia. }
          exists p, e. split; [exact Hps | split; [exact He | reflexivity]]. }
  apply N.divide_antisym; [exact H1 | exact H2].
Qed.
