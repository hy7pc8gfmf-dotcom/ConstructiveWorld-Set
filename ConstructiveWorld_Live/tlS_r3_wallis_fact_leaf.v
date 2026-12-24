(* Mission.  Prove the exact rational factorial identity relating the Wallis
     product W(m) to (2m)!, (2m+1)!, 2^(4m), and (m!)^4.
   Dependencies.  Stdlib (QArith, Qround, Qfield, ZArith, Lia, Lqa),
     cwb_cp89_lnkit, and tlS_r3_wallis_def.
   References.  J. Wallis (1656), Arithmetica Infinitorum; H. Robbins (1955),
     A remark on Stirling's formula, Amer. Math. Monthly 62(1):26-29.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" tlS_r3_wallis_fact_leaf.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.

Open Scope Q_scope.

Lemma tlR_wallis_fact : forall m : nat,
  QeqT (tlR_wallis m * (tlS_factN (2 * m) * tlS_factN (2 * m + 1)))
       (qpow_nat 2 (4 * m)
        * (tlS_factN m * tlS_factN m * tlS_factN m * tlS_factN m)).
Proof.
  intro m. induction m as [| k IH].
  - cbn [tlR_wallis tlS_factN qpow_nat Nat.mul Nat.add].
    apply qeq_imp_qeqT. reflexivity.
  - cbn [tlR_wallis].
    pose proof (qeqT_imp_qeq _ _ IH) as E0.
    pose proof (qeqT_imp_qeq _ _ (tlR_factN_succ k)) as H1f.
    assert (Hq : qpow_nat 2 (4 * S k) == 16 * qpow_nat 2 (4 * k)).
    { replace (4 * S k)%nat with (S (S (S (S (4 * k)))))%nat by lia.
      cbn [qpow_nat]. ring. }
    assert (H2a : tlS_factN (2 * S k)
                  == inject_Z (Z.of_nat (2 * k) + 2)
                     * inject_Z (Z.of_nat (2 * k) + 1) * tlS_factN (2 * k)).
    { replace (2 * S k)%nat with (S (S (2 * k)))%nat by lia.
      pose proof (tlR_factN_succ2 (2 * k)) as H.
      exact (qeqT_imp_qeq _ _ H). }
    assert (H2b : tlS_factN (2 * S k + 1)
                  == inject_Z (Z.of_nat (2 * k) + 3)
                     * inject_Z (Z.of_nat (2 * k) + 2) * tlS_factN (2 * k + 1)).
    { replace (2 * S k + 1)%nat with (S (S (2 * k + 1)))%nat by lia.
      pose proof (tlR_factN_succ2 (2 * k + 1)) as H.
      replace (Z.of_nat (2 * k + 1) + 2)%Z with (Z.of_nat (2 * k) + 3)%Z in H
        by (replace (2 * k + 1)%nat with (S (2 * k))%nat by lia; rewrite tlR_Znat_succ; lia).
      replace (Z.of_nat (2 * k + 1) + 1)%Z with (Z.of_nat (2 * k) + 2)%Z in H
        by (replace (2 * k + 1)%nat with (S (2 * k))%nat by lia; rewrite tlR_Znat_succ; lia).
      exact (qeqT_imp_qeq _ _ H). }
    apply qeq_imp_qeqT.
    assert (G : (tlR_wallis k * tlR_wterm k)
                * (tlS_factN (2 * S k) * tlS_factN (2 * S k + 1))
             == tlR_wallis k * (tlS_factN (2 * k) * tlS_factN (2 * k + 1))
                * (tlR_wterm k * inject_Z (Z.of_nat (2 * k) + 2)
                   * inject_Z (Z.of_nat (2 * k) + 1) * inject_Z (Z.of_nat (2 * k) + 3)
                   * inject_Z (Z.of_nat (2 * k) + 2))).
    { rewrite H2a. rewrite H2b. ring. }
    rewrite G. rewrite E0. rewrite Hq. rewrite H1f.
    (* normalize every inject_Z (Z.of_nat (2 * k) + c) to the 2 * Z.of_nat k + c
       form the Wt denominator shares, so field sees one shared atom set. *)
    replace (Z.of_nat (2 * k) + 1)%Z with (2 * Z.of_nat k + 1)%Z
      by (rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; ring).
    replace (Z.of_nat (2 * k) + 3)%Z with (2 * Z.of_nat k + 3)%Z
      by (rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; ring).
    replace (Z.of_nat (2 * k) + 2)%Z with (2 * (Z.of_nat k + 1))%Z
      by (rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; ring).
    repeat rewrite inject_Z_mult.
    cbn [Z.of_nat].
    unfold tlR_wterm.
    repeat rewrite inject_Z_mult.
    assert (Hinj2 : inject_Z 2 == (2 # 1)%Q) by (cbn [inject_Z]; reflexivity).
    assert (Hinj4 : inject_Z 4 == (4 # 1)%Q) by (cbn [inject_Z]; reflexivity).
    rewrite Hinj2. rewrite Hinj4.
    cbn [Z.of_nat].
    field.
    assert (Hk : (0 <= Z.of_nat k)%Z) by (apply Nat2Z.is_nonneg).
    split; intro Hc;
      (apply tlR_inject_Z_eq0 in Hc; lia).
Qed.
