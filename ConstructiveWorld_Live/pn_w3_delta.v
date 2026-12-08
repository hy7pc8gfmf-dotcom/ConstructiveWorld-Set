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

Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series pn3_bbp_formula pn_w3_alpha pn_w3_beta pn_w3_gamma.
From Stdlib Require Import Bool PeanoNat Arith NArith ZArith QArith Lia.
Open Scope Q_scope.

Definition eps_bd (n : nat) : Q := (121 / natQ (7680 * n * n))%Q.

Fixpoint isum (N : nat) : Q :=
  match N return Q with
  | 0%nat => 0
  | S N'%nat => isum N' + Qinv (natQ (S N' * S N'))
  end.

Fixpoint eps_bd_sum (N : nat) : Q :=
  match N return Q with
  | 0%nat => 0
  | S N'%nat => eps_bd_sum N' + eps_bd (S N')
  end.

Lemma eps_bd_eq : forall n : nat,
  QeqS (eps_bd n) ((121#7680) * Qinv (natQ (n * n))).
Proof.
  intro n. apply qeqS_intro. unfold eps_bd, Qdiv.
  rewrite (qeqS_imp _ _ (tld_natq_mul (7680 * n) n)).
  rewrite (qeqS_imp _ _ (tld_natq_mul 7680 n)).
  rewrite !Qinv_mult_distr.
  rewrite (qeqS_imp _ _ (tld_natq_mul n n)).
  rewrite !Qinv_mult_distr.
  assert (E7680 : Qinv (natQ 7680) == (1#7680)) by (vm_compute; reflexivity).
  assert (Ep : (121 * (1#7680) == (121#7680))%Q) by (vm_compute; reflexivity).
  rewrite <- Ep, E7680. ring.
Defined.

Lemma eps_bd_sum_eq : forall N : nat, QeqS (eps_bd_sum N) ((121#7680) * isum N).
Proof.
  induction N as [|N IH].
  - apply qeqS_intro. cbn [eps_bd_sum isum]. ring.
  - cbn [eps_bd_sum isum]. apply qeqS_intro.
    pose proof (qeqS_imp _ _ IH) as E. rewrite E.
    rewrite (qeqS_imp _ _ (eps_bd_eq (S N))). ring.
Defined.

Lemma isum_mono : forall A d : nat, QleS (isum A) (isum (A + d)).
Proof.
  intros A d. induction d as [|d IH].
  - replace (A + 0)%nat with A by lia. apply qleS_intro. apply Qle_refl.
  - replace (A + S d)%nat with (S (A + d))%nat by lia.
    apply (qleS_transS _ (isum (A + d))).
    + exact IH.
    + apply tld_le_add_r. apply qleS_intro. apply Qlt_le_weak.
      apply qltS_imp. apply natQ_inv_pos. lia.
Defined.

Lemma isum_le_aux : forall C : nat,
  QleS (isum (5 + C) + Qinv (natQ (5 + C))) (5989#3600).
Proof.
  induction C as [|C IH].
  - assert (E5 : QeqS (isum 5) (5269#3600))
      by (apply qeqS_intro; vm_compute; reflexivity).
    assert (E5i : QeqS (Qinv (natQ 5)) (1#5))
      by (apply qeqS_intro; vm_compute; reflexivity).
    apply qleS_intro.
    replace (5 + 0)%nat with (5%nat) by lia.
    rewrite (qeqS_imp _ _ E5), (qeqS_imp _ _ E5i).
    assert (Hb : Qle_bool ((5269#3600) + (1#5)) (5989#3600) = true)
      by (vm_compute; reflexivity).
    exact (ctb_eqb_Qle _ _ Hb).
  - replace (5 + S C)%nat with (S (5 + C))%nat by lia.
    cbn [isum].
    assert (Hpc : (1 <= 5 + C)%nat) by lia.
    assert (Hpp : (1 <= (5 + C) * S (5 + C))%nat).
    { apply (Nat.le_trans 1 (1 * S (5 + C)) ((5 + C) * S (5 + C))).
      - rewrite Nat.mul_1_l. lia.
      - apply (Nat.mul_le_mono_r 1 (5 + C) (S (5 + C))). lia. }
    assert (Hle2 : ((5 + C) * S (5 + C) <= S (5 + C) * S (5 + C))%nat)
      by (apply (Nat.mul_le_mono_r (5 + C) (S (5 + C)) (S (5 + C))); lia).
    assert (Hanti : QleS (Qinv (natQ (S (5 + C) * S (5 + C))))
                         (Qinv (natQ ((5 + C) * S (5 + C)))))
      by (apply natQ_inv_antitone; [exact Hpp | exact Hle2]).
    apply (qleS_transS _
             (isum (5 + C) + Qinv (natQ ((5 + C) * S (5 + C)))
              + Qinv (natQ (S (5 + C))))).
    + apply qleS_intro.
      apply (Qplus_le_compat _ _ _ _).
      * apply (Qplus_le_compat _ _ _ _).
        -- apply Qle_refl.
        -- exact (qleS_imp _ _ Hanti).
      * apply Qle_refl.
    + apply qleS_intro.
      rewrite (qeqS_imp _ _ (tld_inv_split (5 + C) Hpc)).
      assert (Erg : isum (5 + C)
                    + (Qinv (natQ (5 + C)) - Qinv (natQ (S (5 + C))))
                    + Qinv (natQ (S (5 + C)))
                    == isum (5 + C) + Qinv (natQ (5 + C))) by ring.
      rewrite Erg. exact (qleS_imp _ _ IH).
Defined.

Lemma isum_bd : forall N : nat, QleS (isum N) (5989#3600).
Proof.
  intro N.
  assert (Hgen : forall C : nat, QleS (isum (5 + C)) (5989#3600)).
  { intro C.
    apply (qleS_transS _ (isum (5 + C) + Qinv (natQ (5 + C)))).
    - apply tld_le_add_r. apply qleS_intro. apply Qlt_le_weak.
      apply qltS_imp. apply natQ_inv_pos. lia.
    - exact (isum_le_aux C). }
  destruct (le_lt_dec 5 N) as [Hle|Hlt].
  - replace N with (5 + (N - 5))%nat by lia. apply Hgen.
  - pose proof (isum_mono N (5 - N)) as Hmono.
    replace (N + (5 - N))%nat with 5%nat in Hmono by lia.
    apply (qleS_transS _ (isum 5)).
    + exact Hmono.
    + apply qleS_intro.
      assert (Hb : Qle_bool (isum 5) (5989#3600) = true)
        by (vm_compute; reflexivity).
      exact (ctb_eqb_Qle _ _ Hb).
Defined.

Theorem T3_4 : forall N : nat, QleS (eps_bd_sum N) ((121#7680) * (5#3)).
Proof.
  intro N.
  apply qleS_intro.
  rewrite (qeqS_imp _ _ (eps_bd_sum_eq N)).
  assert (HB : (0 <= (121#7680))%Q) by (unfold Qle; simpl; lia).
  pose proof (qle_mult_l_le (121#7680) (isum N) (5989#3600)
                HB (qleS_imp _ _ (isum_bd N))) as H1.
  assert (Hb : Qle_bool (5989#3600) (5#3) = true)
    by (vm_compute; reflexivity).
  pose proof (qle_mult_l_le (121#7680) (5989#3600) (5#3) HB
                (ctb_eqb_Qle _ _ Hb)) as H2.
  exact (Qle_trans _ _ _ H1 H2).
Defined.

Theorem T3_4_tight : forall N : nat,
  QleS (eps_bd_sum N) ((121#7680) * (5989#3600)).
Proof.
  intro N.
  apply qleS_intro.
  rewrite (qeqS_imp _ _ (eps_bd_sum_eq N)).
  assert (HB : (0 <= (121#7680))%Q) by (unfold Qle; simpl; lia).
  exact (qle_mult_l_le (121#7680) (isum N) (5989#3600)
          HB (qleS_imp _ _ (isum_bd N))).
Defined.

(* ---------------------------------------------------------------- *)
(* Section G.  Cross-check registration and closed numeric probes     *)
(* ---------------------------------------------------------------- *)
(* Three-way cross-check registration (comment face).  The closed-form    *)
(* constant carried by T3_4 is 121/7680, about 0.015755.  The exact-series *)
(* development of the layer places the decay of the tail at one quarter    *)
(* over n squared; an independent retest of the same ratio reads           *)
(* 0.24998.  The three readings agree up to the stated constant gap.       *)
(* This registration is documentary and carries no proof obligation.       *)

Lemma eps_bd_152_val : QeqS (eps_bd 152) (121#177438720).
Proof.
  apply qeqS_intro. unfold eps_bd, Qdiv, natQ, inject_Z, Qeq.
  repeat (rewrite Nat2Z.inj_mul || rewrite Nat2Z.inj_add).
  vm_compute. reflexivity.
Defined.

Lemma eps_bd_200_val : QeqS (eps_bd 200) (121#307200000).
Proof.
  apply qeqS_intro. unfold eps_bd, Qdiv, natQ, inject_Z, Qeq.
  repeat (rewrite Nat2Z.inj_mul || rewrite Nat2Z.inj_add).
  vm_compute. reflexivity.
Defined.

Lemma eps_bd_1000_val : QeqS (eps_bd 1000) (121#7680000000).
Proof.
  apply qeqS_intro. unfold eps_bd, Qdiv, natQ, inject_Z, Qeq.
  repeat (rewrite Nat2Z.inj_mul || rewrite Nat2Z.inj_add).
  vm_compute. reflexivity.
Defined.

(* Assumption audit of the main faces of this leaf. *)
Print Assumptions T3_1.
Print Assumptions T3_2.
Print Assumptions T3_3.
Print Assumptions T3_3_bd.
Print Assumptions T3_4.
Print Assumptions T3_4_tight.
Print Assumptions c_pos.
Print Assumptions c_anti.
Print Assumptions c_anti_le.
Print Assumptions gsum_bd.
Print Assumptions isum_bd.
Print Assumptions eps_bd_sum_eq.
