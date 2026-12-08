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

Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series pn3_bbp_formula pn_w3_alpha pn_w3_beta.
From Stdlib Require Import Bool PeanoNat Arith NArith ZArith QArith Lia.
Open Scope Q_scope.

Theorem T3_1 : forall k : nat, (152 <= k)%nat ->
  QleS (c k) (121 / natQ (512 * k * k)).
Proof.
  intros k Hk.
  assert (Hk1 : (1 <= k)%nat) by lia.
  apply qleS_intro.
  rewrite (qeqS_imp _ _ (tld_c_frac k Hk1)).
  assert (E121 : natQ 121 == 121) by (vm_compute; reflexivity).
  rewrite <- E121.
  apply (tld_frac_leP (960*k*k + 1208*k + 376)
          ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6)) 121 (512*k*k)).
  - lia.
  - lia.
  - (* the collected polynomial comparison, carried over Z where the    *)
    (* numerals are handled natively                                    *)
    apply (proj2 (Nat2Z.inj_le _ _)).
  repeat (rewrite Nat2Z.inj_mul || rewrite Nat2Z.inj_add).
  assert (H4 : (61440 * (Z.of_nat k * Z.of_nat k * Z.of_nat k * Z.of_nat k)
                <= 61952 * (Z.of_nat k * Z.of_nat k * Z.of_nat k * Z.of_nat k))%Z)
    by lia.
  assert (H3 : (77312 * (Z.of_nat k * Z.of_nat k * Z.of_nat k)
                <= 991232 * (Z.of_nat k * Z.of_nat k * Z.of_nat k))%Z) by lia.
  assert (H2 : (24064 * (Z.of_nat k * Z.of_nat k)
                <= 86152 * (Z.of_nat k * Z.of_nat k))%Z) by lia.
  lia.
Defined.

(* ---------------------------------------------------------------- *)
(* Section D.  The geometric layer sum and the tail bound T3_2        *)
(* ---------------------------------------------------------------- *)

Fixpoint gsum (L : nat) : Q :=
  match L return Q with
  | 0%nat => 0
  | S L'%nat => gsum L' + Qinv (q16 (S L'))
  end.

Lemma gsum_succ_g16 : forall L : nat, QeqS (gsum L + 1) (g16 (S L)).
Proof.
  induction L as [|L IH].
  - apply qeqS_intro. vm_compute. reflexivity.
  - apply qeqS_intro. simpl [gsum g16].
    pose proof (qeqS_imp _ _ IH) as E. rewrite <- E. ring.
Defined.

Lemma gsum_bd : forall L : nat, QleS (gsum L) (1#15).
Proof.
  intro L.
  pose proof (qleS_imp _ _ (g16_bound (S L))) as HB.
  rewrite <- (qeqS_imp _ _ (gsum_succ_g16 L)) in HB.
  (* HB : gsum L + 1 <= 16/15; the gap 16/15 - (gsum L + 1) is at least    *)
  (* zero, and it equals 1/15 - gsum L by concrete rearrangement          *)
  assert (HZ : QleS 0 ((16#15) - (gsum L + 1)))
    by (apply tld_le_sub0; apply ctb_qles_intro; exact HB).
  assert (E1615b : ((16#15) - 1 == (1#15))%Q) by (vm_compute; reflexivity).
  assert (Ereg : QeqS ((16#15) - (gsum L + 1)) ((1#15) - gsum L)).
  { apply qeqS_intro. rewrite <- E1615b. ring. }
  pose proof (qleS_imp _ _ HZ) as HZP.
  rewrite (qeqS_imp _ _ Ereg) in HZP.
  apply tld_le_add.
  exact (ctb_qles_intro _ _ HZP).
Defined.

Fixpoint eps_trunc (n L : nat) : Q :=
  match L return Q with
  | 0%nat => 0
  | S L'%nat => eps_trunc n L' + c (n + S L') / q16 (S L')
  end.

Lemma c_shift_bd : forall n l : nat, (152 <= n)%nat ->
  QleS (c (n + l) * Qinv (q16 l)) (121 * Qinv (natQ (512 * n * n)) * Qinv (q16 l)).
Proof.
  intros n l Hn.
  apply qleS_intro.
  assert (Hk : (152 <= n + l)%nat) by lia.
  pose proof (T3_1 (n + l) Hk) as H1.
  (* the denominator 512*(n+l)^2 dominates 512*n^2, so the bound tightens *)
  assert (Hden : QleS (Qinv (natQ (512 * (n + l) * (n + l))))
                      (Qinv (natQ (512 * n * n))))
    by (apply natQ_inv_antitone; lia).
  assert (H2 : (121 * Qinv (natQ (512 * (n + l) * (n + l)))
                <= 121 * Qinv (natQ (512 * n * n)))%Q).
  { apply (qle_mult_l_le 121 _ _).
    - unfold Qle. simpl. lia.
    - exact (qleS_imp _ _ Hden). }
  pose proof (qleS_transS (c (n + l))
                (121 * Qinv (natQ (512 * (n + l) * (n + l))))
                (121 * Qinv (natQ (512 * n * n))) H1
                (ctb_qles_intro _ _ H2)) as HS.
  assert (Hw : Qle 0 (Qinv (q16 l)))
    by (apply Qlt_le_weak; exact (qltS_imp _ _ (q16_inv_pos l))).
  exact (qle_mult_r_le _ _ _ Hw (qleS_imp _ _ HS)).
Defined.

Lemma eps_trunc_sum_bd : forall n L : nat, (152 <= n)%nat ->
  QleS (eps_trunc n L) (121 * Qinv (natQ (512 * n * n)) * gsum L).
Proof.
  intros n L Hn. induction L as [|L IH].
  - apply qleS_intro. simpl [eps_trunc gsum].
    rewrite Qmult_0_r. apply Qle_refl.
  - simpl [eps_trunc gsum].
    apply (qleS_transS _
             (121 * Qinv (natQ (512 * n * n)) * gsum L
              + c (n + S L) * Qinv (q16 (S L)))).
    + apply qleS_intro. apply (Qplus_le_compat _ _ _ _).
      * exact (qleS_imp _ _ IH).
      * apply Qle_refl.
    + apply qleS_intro.
      assert (Erg : 121 * Qinv (natQ (512 * n * n))
                    * (gsum L + Qinv (q16 (S L)))
                    == 121 * Qinv (natQ (512 * n * n)) * gsum L
                       + 121 * Qinv (natQ (512 * n * n)) * Qinv (q16 (S L)))
        by ring.
      rewrite Erg.
      exact (Qplus_le_compat _ _ _ _ (Qle_refl _)
               (qleS_imp _ _ (c_shift_bd n (S L) Hn))).
Defined.

Lemma tld_bd15_fin : forall n : nat,
  QeqS (121 * Qinv (natQ (512 * n * n)) * Qinv (natQ 15))
       (121 * Qinv (natQ (7680 * n * n))).
Proof.
  intro n. apply qeqS_intro.
  assert (Ed : (7680 = 15 * 512)%nat) by (vm_compute; reflexivity).
  replace (7680 * n * n)%nat with (15 * ((512 * n) * n))%nat
    by (rewrite Ed; ring).
  rewrite (qeqS_imp _ _ (tld_natq_mul 15 ((512 * n) * n))).
  rewrite !Qinv_mult_distr.
  rewrite (qeqS_imp _ _ (tld_natq_mul (512 * n) n)).
  rewrite !Qinv_mult_distr.
  rewrite (qeqS_imp _ _ (tld_natq_mul 512 n)).
  rewrite !Qinv_mult_distr.
  ring.
Defined.

Lemma tld_q15 : QeqS (Qinv (natQ 15)) (1#15).
Proof.
  apply qeqS_intro. vm_compute. reflexivity.
Defined.

Theorem T3_2 : forall n L : nat, (152 <= n)%nat ->
  QleS (eps_trunc n L) (121 / natQ (7680 * n * n)).
Proof.
  intros n L Hn.
  apply (qleS_transS (eps_trunc n L)
           (121 * Qinv (natQ ((512 * n) * n)) * gsum L)
           (121 / natQ (7680 * n * n))).
  - (* the truncated tail stays below the intermediate product, by the   *)
    (* per-term shift bound and the geometric sum bound                  *)
    exact (eps_trunc_sum_bd n L Hn).
  - (* the intermediate product stays below 121/(7680*n*n): turn the     *)
    (* division form into the Qinv product form by tld_bd15_fin, then    *)
    (* scale the bound gsum L <= 1/15 by the nonnegative factor          *)
    apply qleS_intro. unfold Qdiv.
    rewrite <- (qeqS_imp _ _ (tld_bd15_fin n)).
    apply (qle_mult_l_le (121 * Qinv (natQ ((512 * n) * n)))
                         (gsum L) (Qinv (natQ 15))).
    + (* the scaling factor is nonnegative *)
      apply Qmult_le_0_compat.
      * unfold Qle. simpl. lia.
      * apply Qlt_le_weak. apply qltS_imp. apply natQ_inv_pos. lia.
    + (* gsum L <= 1/15, read in the Qinv (natQ 15) form *)
      exact (qleS_imp _ _ (tld_qle_eq_trans (gsum L) (1#15) (Qinv (natQ 15))
                (qeqS_sym _ _ tld_q15) (gsum_bd L))).
Defined.

(* ---------------------------------------------------------------- *)
(* Section E.  The true-tail remainder and its bound T3_3             *)
(* ---------------------------------------------------------------- *)

Fixpoint eps_rest (n L M : nat) : Q :=
  match M return Q with
  | 0%nat => 0
  | S M'%nat => eps_rest n L M' + c (n + L + S M') / q16 (L + S M')
  end.

Lemma q16_split : forall L M : nat, QeqS (q16 (L + S M)) (q16 (S L) * q16 M).
Proof.
  intros L M. unfold q16.
  replace (L + S M)%nat with (S L + M)%nat by lia.
  exact (qpow_nat_mul (16#1) (S L) M).
Defined.

Lemma eps_rest_sum_bd : forall n L M : nat, (1 <= L)%nat ->
  QleS (eps_rest n L M) (c (n + S L) / q16 (S L) * g16 M).
Proof.
  intros n L M HL. induction M as [|M IH].
  - apply qleS_intro. simpl [eps_rest g16]. rewrite Qmult_0_r. apply Qle_refl.
  - simpl [eps_rest g16].
    apply (qleS_transS _
             (c (n + S L) / q16 (S L) * g16 M
              + c (n + L + S M) / q16 (L + S M))).
    + apply qleS_intro. apply (Qplus_le_compat _ _ _ _).
      * exact (qleS_imp _ _ IH).
      * apply Qle_refl.
    + apply qleS_intro.
      assert (Ha1 : (1 <= n + S L)%nat) by lia.
      assert (Hab : (n + S L <= n + L + S M)%nat) by lia.
      assert (Hmono : QleS (c (n + L + S M)) (c (n + S L)))
        by exact (c_anti_le (n + S L) (n + L + S M) Ha1 Hab).
      assert (Hw : Qle 0 (Qinv (q16 (L + S M))))
        by (apply Qlt_le_weak; exact (qltS_imp _ _ (q16_inv_pos (L + S M)))).
      pose proof (qle_mult_r_le _ _ _ Hw (qleS_imp _ _ Hmono)) as HS.
      rewrite (qeqS_imp _ _ (q16_split L M)) in HS.
      rewrite Qinv_mult_distr in HS.
      assert (Eass : c (n + S L) * (Qinv (q16 (S L)) * Qinv (q16 M))
                     == c (n + S L) * Qinv (q16 (S L)) * Qinv (q16 M)) by ring.
      rewrite Eass in HS.
      assert (EL : c (n + L + S M) / q16 (L + S M)
                   == c (n + L + S M) * (Qinv (q16 (S L)) * Qinv (q16 M))).
      { unfold Qdiv. rewrite (qeqS_imp _ _ (q16_split L M)).
        rewrite Qinv_mult_distr. reflexivity. }
      rewrite EL.
      assert (Erg : c (n + S L) / q16 (S L) * (g16 M + Qinv (q16 M))
                    == c (n + S L) / q16 (S L) * g16 M
                       + c (n + S L) / q16 (S L) * Qinv (q16 M))
        by (unfold Qdiv; ring).
      rewrite Erg.
      exact (Qplus_le_compat _ _ _ _ (Qle_refl _) HS).
Defined.

Theorem T3_3 : forall n L M : nat, (1 <= L)%nat ->
  QleS (eps_rest n L M) (c (n + S L) / q16 (S L) * (16#15)).
Proof.
  intros n L M HL.
  apply (qleS_transS _ (c (n + S L) / q16 (S L) * g16 M)).
  - exact (eps_rest_sum_bd n L M HL).
  - apply qleS_intro.
    assert (HB0 : QleS 0 (c (n + S L) / q16 (S L))).
    { apply qleS_intro. unfold Qdiv. apply Qmult_le_0_compat.
      - apply Qlt_le_weak. apply qltS_imp. apply c_pos. lia.
      - apply Qlt_le_weak. exact (qltS_imp _ _ (q16_inv_pos (S L))). }
    exact (qle_mult_l_le _ _ _ (qleS_imp _ _ HB0) (qleS_imp _ _ (g16_bound M))).
Defined.

Theorem T3_3_bd : forall n L M : nat, (152 <= n)%nat -> (1 <= L)%nat ->
  QleS (eps_rest n L M) (121 / natQ (512 * n * n) / q16 (S L) * (16#15)).
Proof.
  intros n L M Hn HL.
  apply (qleS_transS _ (c (n + S L) / q16 (S L) * (16#15))).
  - exact (T3_3 n L M HL).
  - apply qleS_intro.
    assert (Hw : Qle 0 (16#15)) by (unfold Qle; simpl; lia).
    exact (qle_mult_r_le _ _ _ Hw (qleS_imp _ _ (c_shift_bd n (S L) Hn))).
Defined.

(* ---------------------------------------------------------------- *)
(* Section F.  The N-truncated sum of eps_bd and its bound T3_4       *)
(* ---------------------------------------------------------------- *)
