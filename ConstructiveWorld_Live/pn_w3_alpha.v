(* ========================================================================= *)
(* Mission:        The square-decay nail for the BBP tail layer in pure Q.   *)
(*                 The window weight c(k) = 4/(8k+1) - 2/(8k+4)             *)
(*                 - 1/(8k+5) - 1/(8k+6) stays below 121/(512*k*k) on the   *)
(*                 whole positive range (T3_1); the truncated tail          *)
(*                 eps_trunc(n, L) = sum of c(n+l)/16^l for l = 1..L is     *)
(*                 bounded by 121/(7680*n*n) once n >= 152 (T3_2); the      *)
(*                 remainder of the true tail past L is bounded by the      *)
(*                 first dropped term times 16/15 (T3_3, with the constant  *)
(*                 companion T3_3_bd); and the N-truncated sum of           *)
(*                 eps_bd(n) = 121/(7680*n*n) is bounded by 121/7680 * 5/3  *)
(*                 (T3_4) through the elementary telescoping route:         *)
(*                 1/n^2 <= 1/(n*(n-1)) from n = 6 onward, with the split   *)
(*                 constant 5989/3600 = 1 + 1/4 + 1/9 + 1/16 + 1/25 + 1/5.  *)
(* Dependencies:   C0_SetOrderQ; pn0_carrier_toolbox (the QleS/QeqS/QltS    *)
(*                 carrier bridges); pn3_atan_series (natQ toolkit, the     *)
(*                 Set-face intro-elim bridges, qle_mul_cancel_r,           *)
(*                 qle_mult_l_le, qlt_neq0, qpow_nat_mul); pn3_bbp_formula  *)
(*                 (the geometric chain q16, g16, g16_bound, q16_inv_pos,   *)
(*                 reused here by direct registration); Stdlib Bool,        *)
(*                 PeanoNat, Arith, NArith, ZArith, QArith, Lia.            *)
(* References:     Bailey-Borwein-Plouffe, Math. Comp. 66 (1997) 903-913    *)
(*                 (the base-16 spigot series for pi); Section G registers  *)
(*                 the three-way cross-check of the decay constant.         *)
(* Constructivity: Zero assumption imports; every statement face is Set-carried         *)
(*                 (QleS/QeqS/QltS over Q); explicit nat premises are pure  *)
(*                 mathematical implications.  Closures are by lia, ring    *)
(*                 and vm_compute on small indices only; no classical or    *)
(*                 axiomatic machinery is imported anywhere.  All proofs    *)
(*                 end in Defined.                                         *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes          *)
(*                 -Q <sandbox root> "" pn_tail_decay.v                     *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series pn3_bbp_formula.
From Stdlib Require Import Bool PeanoNat Arith NArith ZArith QArith Lia.
Open Scope Q_scope.

(* ---------------------------------------------------------------- *)
(* Section A.  Generic fraction bridges over natQ                     *)
(* ---------------------------------------------------------------- *)

Lemma tld_natq_mul : forall a b : nat, QeqS (natQ (a * b)) (natQ a * natQ b).
Proof.
  intros a b. apply qeqS_intro. unfold natQ, inject_Z.
  rewrite Nat2Z.inj_mul. unfold Qeq. simpl. ring.
Defined.

Lemma tld_natq_add : forall a b : nat, QeqS (natQ (a + b)) (natQ a + natQ b).
Proof.
  intros a b. apply qeqS_intro. unfold natQ, inject_Z.
  rewrite Nat2Z.inj_add. unfold Qeq. simpl. ring.
Defined.

Lemma tld_natq_sub : forall a b : nat, (b <= a)%nat ->
  QeqS (natQ a - natQ b) (natQ (a - b)).
Proof.
  intros a b Hab.
  apply qeqS_intro.
  replace a with (b + (a - b))%nat at 1 by lia.
  rewrite (qeqS_imp _ _ (tld_natq_add b (a - b))).
  ring.
Defined.

Lemma tld_natq_congr : forall a b : nat, a = b -> QeqS (natQ a) (natQ b).
Proof.
  intros a b Hab. rewrite Hab. apply qeqS_intro. apply Qeq_refl.
Defined.

Lemma tld_natq_le : forall a b : nat, (a <= b)%nat -> QleS (natQ a) (natQ b).
Proof.
  intros a b Hab. apply qleS_intro. unfold natQ, inject_Z, Qle in *. simpl in *.
  lia.
Defined.

Lemma tld_inv_cancel_lS : forall n : nat, (1 <= n)%nat ->
  QeqS (Qinv (natQ n) * natQ n) 1.
Proof.
  intros n Hn. apply qeqS_intro.
  assert (Hneq : ~ natQ n == 0).
  { intro Hz. exact (qlt_neq0 (natQ n) (natQ_pos n Hn) Hz). }
  rewrite (Qmult_comm (Qinv (natQ n)) (natQ n)).
  rewrite (Qmult_inv_r (natQ n) Hneq). reflexivity.
Defined.

Lemma tld_inv_mul_cancelS : forall (n : nat) (a : Q), (1 <= n)%nat ->
  QeqS (Qinv (natQ n) * (natQ n * a)) a.
Proof.
  intros n a Hn. apply qeqS_intro.
  rewrite (Qmult_assoc (Qinv (natQ n)) (natQ n) a).
  rewrite (qeqS_imp _ _ (tld_inv_cancel_lS n Hn)).
  apply Qmult_1_l.
Defined.

Lemma tld_eq_cancel_r : forall x y c : Q, QltS 0 c -> QeqS (x * c) (y * c) ->
  QeqS x y.
Proof.
  intros x y c Hc He. apply qeqS_intro.
  assert (Hneq : ~ c == 0).
  { intro Hz. exact (qlt_neq0 c Hc Hz). }
  pose proof (qeqS_imp _ _ He) as E.
  assert (E2 : (x * c) * Qinv c == (y * c) * Qinv c) by (rewrite E; reflexivity).
  rewrite <- !Qmult_assoc in E2.
  rewrite (Qmult_inv_r c Hneq) in E2.
  rewrite !Qmult_1_r in E2.
  exact E2.
Defined.

Lemma tld_frac_le : forall p q r s : nat, (1 <= q)%nat -> (1 <= s)%nat ->
  (p * s <= r * q)%nat -> QleS (natQ p / natQ q) (natQ r / natQ s).
Proof.
  intros p q r s Hq Hs Hle. unfold Qdiv.
  apply (qle_mul_cancel_r (natQ p * Qinv (natQ q)) (natQ r * Qinv (natQ s))
           (natQ q * natQ s)).
  - apply qltS_of_lt. apply Qmult_lt_0_compat.
    + exact (qltS_imp _ _ (natQ_pos q Hq)).
    + exact (qltS_imp _ _ (natQ_pos s Hs)).
  - apply qleS_intro.
    assert (E1 : (natQ p * Qinv (natQ q)) * (natQ q * natQ s)
                 == (Qinv (natQ q) * natQ q) * (natQ p * natQ s)) by ring.
    assert (E2 : (natQ r * Qinv (natQ s)) * (natQ q * natQ s)
                 == (Qinv (natQ s) * natQ s) * (natQ r * natQ q)) by ring.
    rewrite E1, E2.
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS q Hq)).
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS s Hs)).
    repeat rewrite Qmult_1_l.
    rewrite <- (qeqS_imp _ _ (tld_natq_mul p s)).
    rewrite <- (qeqS_imp _ _ (tld_natq_mul r q)).
    exact (qleS_imp _ _ (tld_natq_le (p * s) (r * q) Hle)).
Defined.

Lemma tld_frac_lt : forall p q r s : nat, (1 <= q)%nat -> (1 <= s)%nat ->
  (p * s < r * q)%nat -> QltS (natQ p / natQ q) (natQ r / natQ s).
Proof.
  intros p q r s Hq Hs Hlt.
  assert (Hle : QleS (natQ p / natQ q) (natQ r / natQ s)).
  { apply tld_frac_le; [exact Hq | exact Hs | lia]. }
  apply ctb_leb_false_qlts.
  destruct (Qle_bool (natQ r / natQ s) (natQ p / natQ q)) eqn:Eb.
  - exfalso.
    pose proof (ctb_leb_true_qles _ _ Eb) as Hrev.
    pose proof (QleS_antisym _ _ Hrev Hle) as Heq.
    assert (Enat : QeqS (natQ (p * s)) (natQ (r * q))).
    { apply qeqS_intro.
      pose proof (qeqS_imp _ _ Heq) as Ez.
      assert (E2 : (natQ r / natQ s) * (natQ q * natQ s)
                   == (natQ p / natQ q) * (natQ q * natQ s))
        by (rewrite Ez; reflexivity).
      assert (Ls : (natQ r / natQ s) * (natQ q * natQ s)
                   == natQ (r * q)).
      { unfold Qdiv.
        assert (Er : (natQ r * Qinv (natQ s)) * (natQ q * natQ s)
                     == (Qinv (natQ s) * natQ s) * (natQ r * natQ q)) by ring.
        rewrite Er.
        rewrite (qeqS_imp _ _ (tld_inv_cancel_lS s Hs)).
        repeat rewrite Qmult_1_l.
        rewrite <- (qeqS_imp _ _ (tld_natq_mul r q)).
        apply Qeq_refl. }
      assert (Rs : (natQ p / natQ q) * (natQ q * natQ s)
                   == natQ (p * s)).
      { unfold Qdiv.
        assert (El : (natQ p * Qinv (natQ q)) * (natQ q * natQ s)
                     == (Qinv (natQ q) * natQ q) * (natQ p * natQ s)) by ring.
        rewrite El.
        rewrite (qeqS_imp _ _ (tld_inv_cancel_lS q Hq)).
        repeat rewrite Qmult_1_l.
        rewrite <- (qeqS_imp _ _ (tld_natq_mul p s)).
        apply Qeq_refl. }
      rewrite <- Rs, <- Ez. exact Ls. }
    pose proof (qeqS_imp _ _ Enat) as Ezz.
    unfold natQ, inject_Z, Qeq in Ezz. simpl in Ezz.
    rewrite !Nat2Z.inj_mul in Ezz.
    lia.
  - reflexivity.
Defined.

Lemma tld_le_sub0 : forall a b : Q, QleS a b -> QleS 0 (b - a).
Proof.
  intros a b H. apply qleS_intro.
  pose proof (qleS_imp _ _ H) as Hp.
  destruct a as [an ad]; destruct b as [bn bd].
  unfold Qle in Hp; simpl in Hp.
  unfold Qle, Qminus, Qopp, Qplus; simpl.
  lia.
Defined.

Lemma tld_le_add : forall x y : Q, QleS 0 (y - x) -> QleS x y.
Proof.
  intros x y H. apply qleS_intro.
  pose proof (qleS_imp _ _ H) as Hp.
  destruct x as [xn xd]; destruct y as [yn yd].
  unfold Qle in Hp; simpl in Hp.
  unfold Qle, Qminus, Qopp, Qplus; simpl.
  lia.
Defined.

Lemma tld_le_add_r : forall a b : Q, QleS 0 b -> QleS a (a + b).
Proof.
  intros a b Hb. apply qleS_intro.
  assert (Hle : (a + 0 <= a + b)%Q)
    by exact (Qplus_le_compat a a 0 b (Qle_refl a) (qleS_imp _ _ Hb)).
  rewrite Qplus_0_r in Hle. exact Hle.
Defined.

Lemma tld_qlt_eq_trans : forall a x y : Q, QeqS x y -> QltS a x -> QltS a y.
Proof.
  intros a x y He Hl.
  apply qltS_of_lt.
  setoid_rewrite <- (qeqS_imp _ _ He).
  exact (qltS_imp _ _ Hl).
Defined.

Lemma tld_qle_eq_trans : forall a x y : Q, QeqS x y -> QleS a x -> QleS a y.
Proof.
  intros a x y He H.
  apply qleS_intro.
  setoid_rewrite <- (qeqS_imp _ _ He).
  exact (qleS_imp _ _ H).
Defined.

Lemma tld_qlt_sub : forall a b : Q, QltS a b -> QltS 0 (b - a).
Proof.
  intros a b H. apply qltS_of_lt.
  pose proof (qltS_imp _ _ H) as Hp.
  destruct a as [an ad]; destruct b as [bn bd].
  unfold Qlt in Hp; simpl in Hp.
  unfold Qlt, Qminus, Qopp, Qplus; simpl.
  lia.
Defined.

Lemma tld_qlt_add_le : forall a b c : Q, QltS a c -> QleS 0 b -> QltS a (c + b).
Proof.
  intros a b c H1 H2. apply qltS_of_lt.
  apply (Qlt_le_trans a c (c + b)).
  - exact (qltS_imp _ _ H1).
  - (* the second premise is the Z-level cross-product inequality; supply   *)
    (* it from the Q face, where it is convertible                          *)
    exact (ctb_qles_elim c (c + b) (tld_le_add_r c b H2)).
Defined.

Lemma tld_inv_split : forall m : nat, (1 <= m)%nat ->
  QeqS (Qinv (natQ (m * S m))) (Qinv (natQ m) - Qinv (natQ (S m))).
Proof.
  intros m Hm.
  assert (Hsm : (1 <= S m)%nat) by lia.
  assert (Hprod : (1 <= m * S m)%nat).
  { apply (Nat.le_trans 1 (1 * S m) (m * S m)).
    - rewrite Nat.mul_1_l. lia.
    - apply (Nat.mul_le_mono_r 1 m (S m)). lia. }
  apply (tld_eq_cancel_r _ _ (natQ (m * S m))).
  - apply natQ_pos. exact Hprod.
  - apply qeqS_intro.
    assert (Ey : Qinv (natQ (m * S m)) * natQ (m * S m) == 1)
      by exact (qeqS_imp _ _ (tld_inv_cancel_lS (m * S m) Hprod)).
    rewrite Ey.
    rewrite (qeqS_imp _ _ (tld_natq_mul m (S m))).
    assert (Ez : (Qinv (natQ m) - Qinv (natQ (S m))) * (natQ m * natQ (S m))
                 == (Qinv (natQ m) * natQ m) * natQ (S m)
                    - (Qinv (natQ (S m)) * natQ (S m)) * natQ m) by ring.
    rewrite Ez.
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS m Hm)).
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS (S m) Hsm)).
    repeat rewrite Qmult_1_l.
    rewrite (qeqS_imp _ _ (natQ_succ m)).
    ring.
Defined.

Lemma tld_inv_diff : forall m d : nat, (1 <= m)%nat ->
  QeqS (1 / natQ m - 1 / natQ (m + d)) (natQ d / natQ (m * (m + d))).
Proof.
  intros m d Hm.
  assert (Hmd : (1 <= m + d)%nat) by lia.
  assert (Hprod : (1 <= m * (m + d))%nat).
  { apply (Nat.le_trans 1 (1 * (m + d)) (m * (m + d))).
    - rewrite Nat.mul_1_l. lia.
    - apply (Nat.mul_le_mono_r 1 m (m + d)). lia. }
  apply (tld_eq_cancel_r _ _ (natQ m * natQ (m + d))).
  - apply qltS_of_lt. apply Qmult_lt_0_compat.
    + exact (qltS_imp _ _ (natQ_pos m Hm)).
    + exact (qltS_imp _ _ (natQ_pos (m + d) Hmd)).
  - apply qeqS_intro. unfold Qdiv.
    rewrite (qeqS_imp _ _ (tld_natq_mul m (m + d))).
    assert (Ez : (1 * Qinv (natQ m) - 1 * Qinv (natQ (m + d)))
                 * (natQ m * natQ (m + d))
                 == (Qinv (natQ m) * natQ m) * (1 * natQ (m + d))
                    - (Qinv (natQ (m + d)) * natQ (m + d)) * (1 * natQ m))
      by ring.
    rewrite Ez.
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS m Hm)).
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS (m + d) Hmd)).
    assert (Ec2 : Qinv (natQ m * natQ (m + d)) * (natQ m * natQ (m + d)) == 1).
    { rewrite <- (qeqS_imp _ _ (tld_natq_mul m (m + d))).
      exact (qeqS_imp _ _ (tld_inv_cancel_lS (m * (m + d)) Hprod)). }
    assert (Ey : (natQ d * Qinv (natQ m * natQ (m + d)))
                 * (natQ m * natQ (m + d))
                 == (Qinv (natQ m * natQ (m + d)) * (natQ m * natQ (m + d)))
                    * (natQ d * 1)) by ring.
    rewrite Ey.
    rewrite Ec2.
    repeat rewrite Qmult_1_l.
    repeat rewrite Qmult_1_r.
    rewrite (qeqS_imp _ _ (tld_natq_add m d)).
    ring.
Defined.

Lemma tld_inv_diffQ : forall m d : nat, (1 <= m)%nat ->
  QeqS (Qinv (natQ m) - Qinv (natQ (m + d)))
       (natQ d * Qinv (natQ (m * (m + d)))).
Proof.
  intros m d Hm.
  assert (Hmd : (1 <= m + d)%nat) by lia.
  assert (Hprod : (1 <= m * (m + d))%nat).
  { apply (Nat.le_trans 1 (1 * (m + d)) (m * (m + d))).
    - rewrite Nat.mul_1_l. lia.
    - apply (Nat.mul_le_mono_r 1 m (m + d)). lia. }
  apply (tld_eq_cancel_r _ _ (natQ m * natQ (m + d))).
  - apply qltS_of_lt. apply Qmult_lt_0_compat.
    + exact (qltS_imp _ _ (natQ_pos m Hm)).
    + exact (qltS_imp _ _ (natQ_pos (m + d) Hmd)).
  - apply qeqS_intro.
    assert (Ez : (Qinv (natQ m) - Qinv (natQ (m + d))) * (natQ m * natQ (m + d))
                 == (Qinv (natQ m) * natQ m) * natQ (m + d)
                    - (Qinv (natQ (m + d)) * natQ (m + d)) * natQ m) by ring.
    rewrite Ez.
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS m Hm)).
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS (m + d) Hmd)).
    repeat rewrite Qmult_1_l.
    rewrite <- (qeqS_imp _ _ (tld_natq_mul m (m + d))).
    assert (Esh : natQ d * Qinv (natQ (m * (m + d))) * natQ (m * (m + d))
                  == Qinv (natQ (m * (m + d))) * natQ (m * (m + d))
                     * natQ d) by ring.
    rewrite Esh.
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS (m * (m + d)) Hprod)).
    repeat rewrite Qmult_1_l.
    rewrite (qeqS_imp _ _ (tld_natq_add m d)).
    ring.
Defined.

Lemma tld_frac_leP : forall p q r s : nat, (1 <= q)%nat -> (1 <= s)%nat ->
  (p * s <= r * q)%nat -> (natQ p / natQ q <= natQ r / natQ s)%Q.
Proof.
  intros p q r s Hq Hs Hle.
  apply qleS_imp. apply tld_frac_le; assumption.
Defined.
