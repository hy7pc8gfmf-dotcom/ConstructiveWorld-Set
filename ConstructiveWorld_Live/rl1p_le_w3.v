(* ========================================================================= *)
(* rl1p_le_w3.v                                                              *)
(* Mission.  the dominance bridge between the two transfer-bound faces:      *)
(*           1/(64*(n+1)^2) <= eps_bd(n) = 121/(7680*n^2) for all n >= 1,    *)
(*           consuming the machine-certified eps_bd and eps_bd_eq of         *)
(*           pn_w3_delta strictly read-only.                                 *)
(* Dependencies.  C0_SetOrderQ, pn0_carrier_toolbox, pn3_atan_series,        *)
(*           pn_w3_alpha, pn_w3_delta; Stdlib Bool PeanoNat NArith ZArith    *)
(*           QArith Lia.                                                     *)
(* References.  c1-transfer-refine.md sections 2.3, 2.4 and 3.1 (bridge L3). *)
(* Constructivity. zero assumption imports, Set-carried faces only, proof ends Defined. *)
(* Build.    coqc -native-compiler no -bytecode-compiler yes                 *)
(*           -q -Q <sandbox> "" rl1p_le_w3.v                                 *)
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
Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series pn3_bbp_formula pn_w3_alpha pn_w3_beta pn_w3_delta.
From Stdlib Require Import Bool PeanoNat Arith NArith ZArith QArith Lia.
Open Scope Q_scope.

Lemma frac_bridge_64 : forall n : nat,
  QeqS (Qinv (natQ 64) / natQ ((n+1) * (n+1)))
       (natQ 1 / natQ (64 * ((n+1) * (n+1)))).
Proof.
  intro n. apply qeqS_intro. unfold Qdiv.
  rewrite (qeqS_imp _ _ (tld_natq_mul 64 ((n+1) * (n+1)))).
  rewrite Qinv_mult_distr.
  assert (Ec1 : QeqS (natQ 1) 1) by (apply qeqS_intro; vm_compute; reflexivity).
  rewrite (qeqS_imp _ _ Ec1). ring.
Defined.

Lemma eps_bd_frac : forall n : nat,
  QeqS (eps_bd n) (natQ 121 / natQ (7680 * n * n)).
Proof.
  intro n. apply qeqS_intro.
  rewrite (qeqS_imp _ _ (eps_bd_eq n)).
  unfold Qdiv.
  rewrite (qeqS_imp _ _ (tld_natq_mul (7680 * n) n)).
  rewrite (qeqS_imp _ _ (tld_natq_mul 7680 n)).
  rewrite !Qinv_mult_distr.
  rewrite (qeqS_imp _ _ (tld_natq_mul n n)).
  rewrite Qinv_mult_distr.
  assert (E7680 : QeqS (Qinv (natQ 7680)) (1#7680))
    by (apply qeqS_intro; vm_compute; reflexivity).
  assert (E121n : QeqS (natQ 121) 121)
    by (apply qeqS_intro; vm_compute; reflexivity).
  assert (Ec121 : QeqS ((121#7680)) (121 * (1#7680)))
    by (apply qeqS_intro; vm_compute; reflexivity).
  rewrite (qeqS_imp _ _ E7680). rewrite (qeqS_imp _ _ E121n).
  rewrite (qeqS_imp _ _ Ec121). ring.
Defined.

Theorem rl1p_le_w3 : forall n : nat, (1 <= n)%nat ->
  QleS (Qinv (natQ 64) / natQ ((n+1)*(n+1))) (eps_bd n).
Proof.
  intro n. intro Hn.
  apply (qleS_transS _ (natQ 1 / natQ (64 * ((n+1) * (n+1))))).
  - apply qleS_intro. rewrite (qeqS_imp _ _ (frac_bridge_64 n)). apply Qle_refl.
  - apply qleS_intro. rewrite (qeqS_imp _ _ (eps_bd_frac n)).
    pose proof (tld_frac_leP 1 (64 * ((n+1) * (n+1))) 121 (7680 * n * n)) as HP.
    (* 7680 is past the abstract-large-number threshold: fold it to small   *)
    (* native literals before any nat-side reasoning (pn_w3_gamma idiom).   *)
    assert (E7680n : (7680 = 15 * 512)%nat) by (vm_compute; reflexivity).
    rewrite E7680n.
    assert (Hp1 : (1 <= 64 * ((n+1) * (n+1)))%nat).
    { apply tld_nat_pos_mul.
      - lia.
      - apply tld_nat_pos_mul; lia. }
    assert (Hp2 : (1 <= (15 * 512) * n * n)%nat).
    { apply (Nat.le_trans 1 ((15 * 512) * 1) ((15 * 512) * n * n)).
      - rewrite Nat.mul_1_r.
        assert (Hc : ((15 * 512) <> 0)%nat)
          by (intro Hcz; vm_compute in Hcz; discriminate Hcz).
        exact (proj1 (Nat.neq_0_lt_0 (15 * 512)) Hc).
      - apply Nat.mul_le_mono.
        + lia.
        + lia. }
    apply HP.
    + exact Hp1.
    + exact Hp2.
    + (* cross product: 1*(15*512)*n^2 <= 121*64*(n+1)^2; the difference      *)
    (* 64n^2+15488n+7744 is all-positive                                    *)
    apply (proj2 (Nat2Z.inj_le _ _)).
    repeat (rewrite Nat2Z.inj_mul || rewrite Nat2Z.inj_add).
    assert (Zk0 : (0 <= Z.of_nat n)%Z) by (apply Nat2Z.is_nonneg).
    assert (A2p : (0 <= Z.of_nat n * Z.of_nat n)%Z).
    { rewrite <- Nat2Z.inj_mul. apply Nat2Z.is_nonneg. }
    assert (HDiff : (121 * 64 * ((Z.of_nat n + 1) * (Z.of_nat n + 1))
                     - 1 * (15 * 512) * (Z.of_nat n * Z.of_nat n)
                     = 64 * (Z.of_nat n * Z.of_nat n) + 15488 * Z.of_nat n + 7744)%Z)
      by ring.
    lia.
Defined.

Print Assumptions rl1p_le_w3.
Print Assumptions frac_bridge_64.
Print Assumptions eps_bd_frac.

From Stdlib Require Import Extraction.
Separate Extraction rl1p_le_w3.
