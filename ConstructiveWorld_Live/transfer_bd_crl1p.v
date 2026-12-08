(* ========================================================================= *)
(* transfer_bd_crl1p.v                                                       *)
(* Mission.  the adopted C-RL1-prime transfer bound: the truncated tail      *)
(*           eps_trunc(n, L) plus the certified remainder bound rem_bd(n, L) *)
(*           stays below 1/(64*(n+1)^2) for all n >= 1, with the strict      *)
(*           variant feeding the extinction band leaf.                       *)
(* Dependencies.  C0_SetOrderQ, pn0_carrier_toolbox, pn3_atan_series,        *)
(*           pn3_bbp_formula, pn_w3_alpha, pn_w3_beta, pn_w3_gamma,          *)
(*           coef_sharp; Stdlib Bool PeanoNat NArith ZArith QArith Lia.      *)
(* References.  c1-transfer-refine.md sections 2.2, 2.4 and 3.1 (bridge L2). *)
(* Constructivity. zero assumption imports, Set-carried faces only, proofs end Defined. *)
(* Build.    coqc -native-compiler no -bytecode-compiler yes                 *)
(*           -q -Q <sandbox> "" transfer_bd_crl1p.v                          *)
(* ========================================================================= *)
(* Transfer-bound convention (pinned for this leaf).  The tail bound for    *)
(* eps_n = sum_{l>=1} a_(n+l)/16^l (pn10 section-1 scale, first factor      *)
(* 16^(-1)) is quoted in the adopted C-RL1-prime form:                      *)
(*     eps_n <= 1/(64*(n+1)^2)                for all n >= 1.               *)
(* The alternative W3 form eps_n <= 121/(7680*n^2) is machine-certified as  *)
(* T3_4 (pn_w3_delta.v:152) and stays the certified reference face: the     *)
(* pointwise dominance 1/(64*(n+1)^2) <= 121/(7680*n^2) holds for every     *)
(* n >= 1 (bridge lemma rl1p_le_w3), so every conclusion drawn from the     *)
(* reference form remains derivable under the adopted form.  Both forms     *)
(* are never mixed inside one derivation chain; the other tail scale        *)
(* (no 16^(-1) first factor) is a different convention and must not appear  *)
(* in this leaf.                                                            *)
(* ========================================================================= *)
Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series pn3_bbp_formula pn_w3_alpha pn_w3_beta pn_w3_gamma coef_sharp.
From Stdlib Require Import Bool PeanoNat Arith NArith ZArith QArith Lia.
Open Scope Q_scope.

Definition rem_bd (n L : nat) : Q :=
  Qinv (q16 L) / natQ (64 * (n + L + 1) * (n + L + 1)).

Definition eps_br (n L : nat) : Q := eps_trunc n L + rem_bd n L.

Lemma natQ_le_inj : forall a b : nat, (a <= b)%nat -> Qle (natQ a) (natQ b).
Proof.
  intros a b Hle. unfold Qle, natQ, inject_Z, Qnum, Qden. simpl.
  assert (Hz : (Z.of_nat a <= Z.of_nat b)%Z)
    by (apply (proj1 (Nat2Z.inj_le _ _)); exact Hle).
  lia.
Defined.

Lemma natQ_lt_inj : forall a b : nat, (a < b)%nat -> Qlt (natQ a) (natQ b).
Proof.
  intros a b Hlt. unfold Qlt, natQ, inject_Z, Qnum, Qden. simpl.
  assert (Hz : (Z.of_nat a < Z.of_nat b)%Z)
    by (apply (proj1 (Nat2Z.inj_lt _ _)); exact Hlt).
  lia.
Defined.

Lemma qlt_add_l : forall x y z : Q, x < y -> z + x < z + y.
Proof.
  intros x y z Hlt.
  assert (Hle : z + x <= z + y).
  { apply (Qplus_le_compat z z x y (Qle_refl z) (Qlt_le_weak x y Hlt)). }
  destruct (Qle_lt_or_eq (z + x) (z + y) Hle) as [Hlt2 | Heq].
  - exact Hlt2.
  - exfalso.
    assert (Econ : x == y).
    { assert (E1 : ((z + x) + (- z))%Q == x) by ring.
      assert (E2 : ((z + y) + (- z))%Q == y) by ring.
      assert (E3 : ((z + x) + (- z))%Q == ((z + y) + (- z))%Q) by (rewrite Heq; ring).
      rewrite E1 in E3. rewrite E2 in E3. exact E3. }
    apply (Qlt_not_eq x y Hlt). exact Econ.
Defined.

Lemma qlt_mult_l : forall x y c : Q, QltS 0 c -> x < y -> c * x < c * y.
Proof.
  intros x y c Hc0 Hlt.
  assert (Hle : c * x <= c * y).
  { apply qleS_imp. apply (qle_mult_l c x y).
    - apply qleS_of_le. apply Qlt_le_weak. apply qltS_imp. exact Hc0.
    - apply qleS_of_le. apply Qlt_le_weak. exact Hlt. }
  destruct (Qle_lt_or_eq (c * x) (c * y) Hle) as [Hlt2 | Heq].
  - exact Hlt2.
  - exfalso. apply (Qlt_not_eq x y Hlt).
    assert (Heq2 : QeqS (x * c) (y * c)).
    { apply qeqS_intro. rewrite (Qmult_comm y c). rewrite <- Heq. ring. }
    exact (qeqS_imp _ _ (tld_eq_cancel_r x y c Hc0 Heq2)).
Defined.

Lemma qle_cancel_lt : forall a b c : Q, QltS 0 c ->
  QltS (a * c) (b * c) -> QltS a b.
Proof.
  intros a b c Hc0 Hlt.
  apply qltS_of_lt.
  pose proof (qltS_imp _ _ Hlt) as HltR.
  assert (Hle : a <= b).
  { apply qleS_imp.
    apply (qle_mul_cancel_r _ _ c Hc0).
    apply qleS_of_le.
    apply (Qlt_le_weak (a * c) (b * c)). exact HltR. }
  destruct (Qle_lt_or_eq a b Hle) as [Hlt2 | Heq].
  - exact Hlt2.
  - exfalso. apply (Qlt_not_eq (a * c) (b * c) HltR).
    rewrite Heq. apply Qeq_refl.
Defined.

(* Geometric identity: gsum L + 16^(-L)/15 == 1/15 (the exact telescoping). *)
Lemma gsum_geom_L : forall L : nat,
  QeqS (gsum L + Qinv (q16 L) * Qinv (natQ 15)) (1#15).
Proof.
  induction L as [|L IH].
  - apply qeqS_intro. cbn [gsum]. vm_compute. reflexivity.
  - cbn [gsum]. apply qeqS_intro.
    pose proof (qeqS_imp _ _ IH) as E.
    assert (Eq16 : QeqS (q16 (S L)) (q16 L * (16#1))).
    { apply qeqS_intro. unfold q16.
      replace (S L)%nat with (L + 1)%nat by lia.
      rewrite (qeqS_imp _ _ (qpow_nat_mul (16#1) L 1)).
      assert (E1q : QeqS (qpow_nat (16#1) 1) (16#1))
        by (apply qeqS_intro; vm_compute; reflexivity).
      rewrite (qeqS_imp _ _ E1q). ring. }
    assert (Einv : QeqS (Qinv (q16 (S L)) * (16#1)) (Qinv (q16 L))).
    { apply qeqS_intro.
      rewrite (qeqS_imp _ _ Eq16). rewrite Qinv_mult_distr.
      assert (E6116 : Qinv (16#1) * (16#1) == 1)
        by (vm_compute; reflexivity).
      assert (Erg : (Qinv (q16 L) * Qinv (16#1)) * (16#1)
                    == Qinv (q16 L) * (Qinv (16#1) * (16#1))) by ring.
      rewrite Erg. rewrite E6116. ring. }
    rewrite <- (qeqS_imp _ _ Einv) in E.
    assert (Escale : QeqS (1 + Qinv (natQ 15)) ((16#1) * Qinv (natQ 15)))
      by (apply qeqS_intro; vm_compute; reflexivity).
    assert (Erg1 : gsum L + Qinv (q16 (S L)) + Qinv (q16 (S L)) * Qinv (natQ 15)
                   == gsum L + Qinv (q16 (S L)) * (1 + Qinv (natQ 15))) by ring.
    rewrite Erg1.
    rewrite (qeqS_imp _ _ Escale).
    assert (Erg2 : gsum L + Qinv (q16 (S L)) * ((16#1) * Qinv (natQ 15))
                   == gsum L + (Qinv (q16 (S L)) * (16#1)) * Qinv (natQ 15)) by ring.
    rewrite Erg2. exact E.
Defined.

(* Per-term shift: c(n+l)*(n+1)^2 <= 15/64 for n >= 1, l >= 1.              *)
Lemma term_shift : forall n l : nat, (1 <= n)%nat -> (1 <= l)%nat ->
  QleS (c (n + l) * natQ ((n+1) * (n+1))) (15#64).
Proof.
  intros n l Hn Hl.
  assert (Hkl : (1 <= n + l)%nat) by lia.
  assert (Hc0 : Qle 0 (c (n + l))).
  { apply Qlt_le_weak. exact (qltS_imp _ _ (c_pos (n + l) Hkl)). }
  assert (Hmono : QleS (c (n + l) * natQ ((n+1) * (n+1)))
                       (c (n + l) * natQ ((n+l) * (n+l)))).
  { apply qleS_intro. apply (qle_mult_l_le (c (n + l)) _ _ Hc0).
    apply natQ_le_inj.
    assert (Hmm : ((n+1) * (n+1) <= (n+l) * (n+l))%nat)
      by (apply Nat.mul_le_mono; lia).
    exact Hmm. }
  apply (qleS_transS _ (c (n + l) * natQ ((n+l) * (n+l)))).
  - exact Hmono.
  - pose proof (coef_sharp (n + l) Hkl) as HS.
    pose proof (qltS_imp _ _ HS) as HSr.
    rewrite (qeqS_imp _ _ (acoef_eq_c (n + l) Hkl)) in HSr.
    apply qleS_of_le. apply Qlt_le_weak. exact HSr.
Defined.

(* Truncated tail, scaled by (n+1)^2: <= (15/64) * gsum L.                  *)
Lemma trunc_scaled : forall n L : nat, (1 <= n)%nat ->
  QleS (eps_trunc n L * natQ ((n+1) * (n+1))) ((15#64) * gsum L).
Proof.
  intros n L Hn. induction L as [|L IH].
  - apply qleS_intro. cbn [eps_trunc gsum].
    rewrite Qmult_0_l. rewrite Qmult_0_r. apply Qle_refl.
  - cbn [eps_trunc gsum].
    assert (Hkl : (1 <= n + S L)%nat) by lia.
    assert (Hl1 : (1 <= S L)%nat) by lia.
    assert (Hw0 : Qle 0 (Qinv (q16 (S L)))).
    { apply Qlt_le_weak. exact (qltS_imp _ _ (q16_inv_pos (S L))). }
    apply (qleS_transS _
      (eps_trunc n L * natQ ((n+1)*(n+1))
       + c (n + S L) / q16 (S L) * natQ ((n+1)*(n+1)))).
    + apply qleS_intro.
      assert (Ed1 : (eps_trunc n L + c (n + S L) / q16 (S L))
                    * natQ ((n+1)*(n+1))
                    == eps_trunc n L * natQ ((n+1)*(n+1))
                       + c (n + S L) / q16 (S L) * natQ ((n+1)*(n+1))) by ring.
      rewrite Ed1. apply Qle_refl.
    + apply qleS_intro.
      assert (Ed2 : (15#64) * (gsum L + Qinv (q16 (S L)))
                    == (15#64) * gsum L + (15#64) * Qinv (q16 (S L))) by ring.
      rewrite Ed2.
      apply (Qplus_le_compat _ _ _ _).
      * exact (qleS_imp _ _ IH).
      * unfold Qdiv.
        assert (Eas : c (n + S L) * Qinv (q16 (S L)) * natQ ((n+1)*(n+1))
                      == (c (n + S L) * natQ ((n+1)*(n+1))) * Qinv (q16 (S L)))
          by ring.
        rewrite Eas.
        apply (qle_mult_r_le _ _ _ Hw0
                (qleS_imp _ _ (term_shift n (S L) Hn Hl1))).
Defined.

(* Remainder bound, scaled by (n+1)^2: <= 16^(-L)/64.                       *)
(* The scaled cancellation identity used by the strict variant.             *)
Lemma rem_scaled_eq : forall n L : nat,
  QeqS (Qinv (natQ (64 * (n+L+1)*(n+L+1))) * natQ ((n+L+1)*(n+L+1)))
       (Qinv (natQ 64)).
Proof.
  intros n L.
  assert (Hj1 : (1 <= n + L + 1)%nat) by lia.
  apply qeqS_intro.
  rewrite (qeqS_imp _ _ (tld_natq_mul (64 * (n + L + 1)) (n + L + 1))).
  rewrite Qinv_mult_distr.
  rewrite (qeqS_imp _ _ (tld_natq_mul 64 (n + L + 1))).
  rewrite Qinv_mult_distr.
  rewrite (qeqS_imp _ _ (tld_natq_mul (n + L + 1) (n + L + 1))).
  assert (Erg : (Qinv (natQ 64) * Qinv (natQ (n + L + 1))) * Qinv (natQ (n + L + 1))
                * (natQ (n + L + 1) * natQ (n + L + 1))
                == Qinv (natQ 64)
                   * ((Qinv (natQ (n + L + 1)) * natQ (n + L + 1))
                      * (Qinv (natQ (n + L + 1)) * natQ (n + L + 1)))) by ring.
  rewrite Erg.
  rewrite (qeqS_imp _ _ (tld_inv_cancel_lS (n + L + 1) Hj1)). ring.
Defined.

Lemma rem_scaled : forall n L : nat, (1 <= n)%nat ->
  QleS (rem_bd n L * natQ ((n+1) * (n+1))) (Qinv (q16 L) * Qinv (natQ 64)).
Proof.
  intros n L Hn.
  assert (Hx0 : QltS 0 (natQ (64 * (n + L + 1) * (n + L + 1))))
    by (apply natQ_pos; lia).
  assert (Hnn : ((n+1) * (n+1) <= (n + L + 1) * (n + L + 1))%nat)
    by (apply Nat.mul_le_mono; lia).
  assert (H64 : (1 <= 64 * (n + L + 1) * (n + L + 1))%nat).
  { apply tld_nat_pos_mul.
    - lia.
    - lia. }
  assert (Ebr : QleS (Qinv (natQ (64 * (n+L+1)*(n+L+1))) * natQ ((n+1)*(n+1)))
                     (Qinv (natQ (64 * (n+L+1)*(n+L+1))) * natQ ((n+L+1)*(n+L+1)))).
  { apply qleS_intro.
    apply (qle_mult_l_le _ _ _
             (Qlt_le_weak _ _ (qltS_imp _ _ (natQ_inv_pos _ H64)))
             (natQ_le_inj _ _ Hnn)). }
  unfold rem_bd, Qdiv. apply qleS_intro.
  assert (Erg3 : Qinv (q16 L) * Qinv (natQ (64 * (n+L+1)*(n+L+1)))
                 * natQ ((n+1)*(n+1))
                 == Qinv (q16 L) * (Qinv (natQ (64 * (n+L+1)*(n+L+1)))
                                     * natQ ((n+1)*(n+1)))) by ring.
  rewrite Erg3.
  assert (Hbr2 : QleS (Qinv (natQ (64 * (n+L+1)*(n+L+1))) * natQ ((n+1)*(n+1)))
                      (Qinv (natQ 64))).
  { apply (qleS_transS _
           (Qinv (natQ (64 * (n+L+1)*(n+L+1))) * natQ ((n+L+1)*(n+L+1)))).
    - exact Ebr.
    - apply qleS_intro.
      rewrite (qeqS_imp _ _ (rem_scaled_eq n L)). apply Qle_refl. }
  apply (qle_mult_l_le _ _ _ (Qlt_le_weak _ _ (qltS_imp _ _ (q16_inv_pos L)))
           (qleS_imp _ _ Hbr2)).
Defined.

Lemma gsum_sub : forall L : nat,
  QeqS (gsum L) ((1#15) - Qinv (q16 L) * Qinv (natQ 15)).
Proof.
  intro L. apply qeqS_intro.
  pose proof (qeqS_imp _ _ (gsum_geom_L L)) as Eg0.
  assert (Erg : gsum L == (gsum L + Qinv (q16 L) * Qinv (natQ 15))
                - Qinv (q16 L) * Qinv (natQ 15)) by ring.
  rewrite Erg. rewrite Eg0. ring.
Defined.

Lemma asum_eq : forall L : nat,
  QeqS ((15#64) * gsum L + Qinv (q16 L) * Qinv (natQ 64)) (Qinv (natQ 64)).
Proof.
  intro L.
  assert (Epro : QeqS ((15#64) * (1#15)) (1#64))
    by (apply qeqS_intro; vm_compute; reflexivity).
  assert (E64u : QeqS ((15#64) * Qinv (natQ 15)) (Qinv (natQ 64)))
    by (apply qeqS_intro; vm_compute; reflexivity).
  apply qeqS_intro.
  rewrite (qeqS_imp _ _ (gsum_sub L)).
  assert (Erg3 : (15#64) * ((1#15) - Qinv (q16 L) * Qinv (natQ 15))
                 + Qinv (q16 L) * Qinv (natQ 64)
                 == (15#64) * (1#15) - (15#64) * (Qinv (q16 L) * Qinv (natQ 15))
                    + Qinv (q16 L) * Qinv (natQ 64)) by ring.
  rewrite Erg3. rewrite (qeqS_imp _ _ Epro).
  assert (Erg4 : (1#64) - (15#64) * (Qinv (q16 L) * Qinv (natQ 15))
                 + Qinv (q16 L) * Qinv (natQ 64)
                 == (1#64) - Qinv (q16 L) * ((15#64) * Qinv (natQ 15))
                    + Qinv (q16 L) * Qinv (natQ 64)) by ring.
  rewrite Erg4. rewrite (qeqS_imp _ _ E64u).
  assert (Einv64 : Qinv (natQ 64) == (1#64)) by (vm_compute; reflexivity).
  assert (Ez : ((1#64) - Qinv (q16 L) * Qinv (natQ 64)
                + Qinv (q16 L) * Qinv (natQ 64)) == (1#64)) by ring.
  rewrite Ez. rewrite Einv64. ring.
Defined.

Lemma qeq_le_raw : forall x y : Q, QeqS x y -> x <= y.
Proof.
  intros x y H. unfold Qle.
  pose proof (ctb_qeqs_num_den x y H) as E.
  assert (E2 : ((Qnum x * QDen y) <= (Qnum y * QDen x))%Z).
  { rewrite E at 1. apply Z.le_refl. }
  exact E2.
Defined.

Theorem transfer_bd_crl1p : forall n L : nat, (1 <= n)%nat ->
  QleS (eps_trunc n L + rem_bd n L) (Qinv (natQ 64) / natQ ((n+1) * (n+1))).
Proof.
  intros n L Hn.
  assert (Hx0 : QltS 0 (natQ ((n+1) * (n+1)))) by (apply natQ_pos; lia).
  assert (HSc : ((eps_trunc n L + rem_bd n L) * natQ ((n+1)*(n+1)))%Q
                <= ((Qinv (natQ 64) / natQ ((n+1)*(n+1)))
                    * natQ ((n+1)*(n+1)))%Q).
  { assert (EcQ : ((Qinv (natQ 64) / natQ ((n+1)*(n+1))) * natQ ((n+1)*(n+1)))%Q
                  == Qinv (natQ 64)).
    { unfold Qdiv.
      assert (Ec1 : QeqS (natQ ((n+1)*(n+1)) * Qinv (natQ ((n+1)*(n+1)))) 1).
      { apply qeqS_intro. apply Qmult_inv_r. intro Hzz.
        apply (qlt_neq0 _ Hx0 Hzz). }
      assert (Erg : Qinv (natQ 64) * Qinv (natQ ((n+1)*(n+1))) * natQ ((n+1)*(n+1))
                    == Qinv (natQ 64)
                       * (natQ ((n+1)*(n+1)) * Qinv (natQ ((n+1)*(n+1))))) by ring.
      rewrite Erg. rewrite (qeqS_imp _ _ Ec1). ring. }
    rewrite EcQ.
    apply (Qle_trans _ ((15#64) * gsum L + Qinv (q16 L) * Qinv (natQ 64))).
    - assert (Ed1 : (eps_trunc n L + rem_bd n L) * natQ ((n+1)*(n+1))
                    == eps_trunc n L * natQ ((n+1)*(n+1))
                       + rem_bd n L * natQ ((n+1)*(n+1))) by ring.
      rewrite Ed1. apply Qplus_le_compat.
      + exact (qleS_imp _ _ (trunc_scaled n L Hn)).
      + exact (qleS_imp _ _ (rem_scaled n L Hn)).
    - exact (qeq_le_raw _ _ (asum_eq L)). }
  apply (qle_mul_cancel_r _ _ (natQ ((n+1)*(n+1))) Hx0).
  apply qleS_of_le. exact HSc.
Defined.

Theorem transfer_bd_strict : forall n L : nat, (1 <= n)%nat -> (1 <= L)%nat ->
  QltS (eps_trunc n L + rem_bd n L) (Qinv (natQ 64) / natQ ((n+1) * (n+1))).
Proof.
  intros n L Hn HL.
  assert (Hx0 : QltS 0 (natQ ((n+1) * (n+1)))) by (apply natQ_pos; lia).
  assert (HM : (1 <= (n + L + 1) * (n + L + 1))%nat) by lia.
  assert (Hnn : ((n+1) * (n+1) < (n + L + 1) * (n + L + 1))%nat).
  { assert (Hd : ((n+1) * (n+1) < (n + L + 1) * (n+1))%nat)
      by (apply Nat.mul_lt_mono_pos_r; lia).
    assert (Hd2 : ((n + L + 1) * (n+1) <= (n + L + 1) * (n + L + 1))%nat)
      by (apply Nat.mul_le_mono_l; lia).
    lia. }
  assert (Hst : QltS (Qinv (natQ (64 * (n+L+1)*(n+L+1))) * natQ ((n+1)*(n+1)))
                     (Qinv (natQ 64))).
  { apply qltS_of_lt.
    assert (Eswap : QeqS (Qinv (natQ (64 * (n+L+1)*(n+L+1))) * natQ ((n+1)*(n+1)))
                          (natQ ((n+1)*(n+1)) / natQ (64 * (n + L + 1) * (n + L + 1)))).
    { apply qeqS_intro. unfold Qdiv. ring. }
    assert (H64 : (1 <= 64 * (n + L + 1) * (n + L + 1))%nat).
    { apply tld_nat_pos_mul. - lia. - lia. }
    assert (HS3 : QltS (natQ ((n+1)*(n+1)) / natQ (64 * (n + L + 1) * (n + L + 1)))
                        (natQ 1 / natQ 64)).
    { apply (frac_ltP ((n+1)*(n+1)) (64 * (n + L + 1) * (n + L + 1)) 1 64).
      - exact H64.
      - lia.
      - lia. }
    assert (Eone64 : QeqS (natQ 1 / natQ 64) (1#64))
      by (apply qeqS_intro; vm_compute; reflexivity).
    pose proof (qltS_imp _ _ HS3) as H3r.
    rewrite (qeqS_imp _ _ Eone64) in H3r.
    rewrite <- (qeqS_imp _ _ Eswap) in H3r.
    exact H3r. }
  assert (EcQ : QeqS ((Qinv (natQ 64) / natQ ((n+1)*(n+1))) * natQ ((n+1)*(n+1)))
                     (Qinv (natQ 64))).
  { apply qeqS_intro. unfold Qdiv.
    assert (Ec1 : QeqS (natQ ((n+1)*(n+1)) * Qinv (natQ ((n+1)*(n+1)))) 1).
    { apply qeqS_intro. apply Qmult_inv_r. intro Hzz. apply (qlt_neq0 _ Hx0 Hzz). }
    assert (Erg : Qinv (natQ 64) * Qinv (natQ ((n+1)*(n+1))) * natQ ((n+1)*(n+1))
                  == Qinv (natQ 64)
                     * (natQ ((n+1)*(n+1)) * Qinv (natQ ((n+1)*(n+1))))) by ring.
    rewrite Erg. rewrite (qeqS_imp _ _ Ec1). ring. }
  assert (HTle : QleS ((eps_trunc n L + rem_bd n L) * natQ ((n+1)*(n+1)))
                      ((15#64) * gsum L + rem_bd n L * natQ ((n+1)*(n+1)))).
  { apply qleS_intro.
    assert (Ed1 : (eps_trunc n L + rem_bd n L) * natQ ((n+1)*(n+1))
                  == eps_trunc n L * natQ ((n+1)*(n+1))
                     + rem_bd n L * natQ ((n+1)*(n+1))) by ring.
    rewrite Ed1.
    apply (Qplus_le_compat _ _ _ _).
    + exact (qleS_imp _ _ (trunc_scaled n L Hn)).
    + apply Qle_refl. }
  apply (qle_cancel_lt _ _ (natQ ((n+1)*(n+1)))).
  - exact Hx0.
  - apply qltS_of_lt.
    assert (Hstr2 : QltS (rem_bd n L * natQ ((n+1)*(n+1)))
                         (Qinv (q16 L) * Qinv (natQ 64))).
    { apply qltS_of_lt.
      unfold rem_bd, Qdiv.
      assert (Erc : Qinv (q16 L) * Qinv (natQ (64 * (n+L+1)*(n+L+1)))
                    * natQ ((n+1)*(n+1))
                    == Qinv (q16 L)
                       * (Qinv (natQ (64 * (n+L+1)*(n+L+1))) * natQ ((n+1)*(n+1)))) by ring.
      rewrite Erc.
      apply (qlt_mult_l _ _ (Qinv (q16 L))).
      - exact (q16_inv_pos L).
      - pose proof (qltS_imp _ _ Hst) as HstR. exact HstR. }
    pose proof (qeqS_imp _ _ (asum_eq L)) as HAeq.
    pose proof (qeqS_imp _ _ EcQ) as EcQr.
    (* (15/64)*gsum + rem_bd*X <= A + rem_bd*X < A + B == RHS*X *)
    assert (Hle1 : (15#64) * gsum L + rem_bd n L * natQ ((n+1)*(n+1))
                   <= (15#64) * gsum L + Qinv (q16 L) * Qinv (natQ 64)).
    { apply (Qplus_le_compat _ _ _ _ (Qle_refl _) (qleS_imp _ _ (rem_scaled n L Hn))). }
    assert (Hlt2 : (15#64) * gsum L + rem_bd n L * natQ ((n+1)*(n+1))
                   < (15#64) * gsum L + Qinv (q16 L) * Qinv (natQ 64)).
    { apply (qlt_add_l _ _ _ (qltS_imp _ _ Hstr2)). }
    rewrite HAeq in Hlt2.
    rewrite <- EcQr in Hlt2.
    pose proof (qleS_imp _ _ HTle) as HTleR.
    exact (Qle_lt_trans _ _ _ HTleR Hlt2).
Defined.

Print Assumptions transfer_bd_crl1p.
Print Assumptions transfer_bd_strict.
Print Assumptions asum_eq.
Print Assumptions gsum_sub.
Print Assumptions gsum_geom_L.
Print Assumptions trunc_scaled.
Print Assumptions rem_scaled.
Print Assumptions rem_scaled_eq.
Print Assumptions term_shift.

From Stdlib Require Import Extraction.
Separate Extraction eps_br rem_bd transfer_bd_crl1p transfer_bd_strict.
