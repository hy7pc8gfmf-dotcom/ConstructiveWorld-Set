(* Mission. cp89 supply face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.
Require Import cp89_lcm_kit_leaf_lcm.
Require Import cp89_lcm_kit_leaf_ln.
Require Import cp89_lcm_kit_leaf_qr.

Open Scope Q_scope.

Definition logp_split_Q (p : N) : Q :=
  QofNN (p - 2 ^ N.log2 p) (p + 2 ^ N.log2 p).

Lemma cp89_logp_split_nonneg : forall p : N, (2 <= p)%N ->
      QleT' 0 (logp_split_Q p).
Proof.
  intros p Hp2. destruct (N.log2_spec p) as [Hls Hlt]; [ lia | ].
  apply qleT_of. unfold logp_split_Q, Qle_bool.
  destruct ((p + 2 ^ N.log2 p)%N) eqn:E.
  - exfalso. lia.
  - unfold QofNN. cbn [Qnum Qden]. cbn [Z.mul].
    rewrite Z.mul_1_r, Z.leb_le. apply N2Z.is_nonneg.
Qed.

Lemma cp89_logp_split_lt1 : forall p : N, (2 <= p)%N ->
      QltT (logp_split_Q p) 1.
Proof.
  intros p Hp2. destruct (N.log2_spec p) as [Hls Hlt]; [ lia | ].
  assert (H2pos : (0 < 2 ^ N.log2 p)%N).
  { assert (Hnz : (2 ^ N.log2 p <> 0)%N) by (apply N.pow_nonzero; lia).
    lia. }
  apply qltT_of. unfold logp_split_Q, Qle_bool.
  destruct ((p + 2 ^ N.log2 p)%N) eqn:E.
  - exfalso. lia.
  - assert (Hzd : Z.pos p0 = Z.of_N ((p + 2 ^ N.log2 p)%N)).
    { rewrite E. reflexivity. }
    cbn [Qnum Qden]. cbn [Z.mul].
    destruct (Z.leb (1 * Z.pos p0) (Z.of_N (p - 2 ^ N.log2 p) * 1)) eqn:E2.
    + exfalso. apply Z.leb_le in E2.
      rewrite !Z.mul_1_r, !Z.mul_1_l in E2.
      rewrite Hzd in E2.
      apply N2Z.inj_le in E2. lia.
    + cbn [Qnum Qden]. cbn [Z.mul]. exact E2.
Qed.

Definition logp_ub (p : N) : Q :=
  Qmake (Z.of_N (N.log2 p)) 1 * ln2_hi
  + 2 * atanhQ_sum 8 (logp_split_Q p)
  + 2 * atanhQ_tail 8 (logp_split_Q p).

Definition logp_lb (p : N) : Q :=
  Qmake (Z.of_N (N.log2 p)) 1 * ln2_lo
  + 2 * atanhQ_sum 8 (logp_split_Q p).

Lemma cp89_logp_lb_le_ub : forall p : N, (2 <= p)%N ->
      QleT' (logp_lb p) (logp_ub p).
Proof.
  intros p Hp2.
  assert (Hs0 : (0 <= logp_split_Q p)%Q)
    by (apply qleT_imp_le, cp89_logp_split_nonneg; exact Hp2).
  assert (Hs1 : (logp_split_Q p < 1)%Q)
    by (apply qltT_imp_lt, cp89_logp_split_lt1; exact Hp2).
  assert (Htail : (0 <= atanhQ_tail 8 (logp_split_Q p))%Q)
    by (apply cp89_atanhQ_tail_pos; assumption).
  assert (Hlo : (0 <= ln2_lo)%Q).
  { unfold ln2_lo, ln2_S40, Qle. cbn [Qnum Qden]. simpl mult. lia. }
  assert (Hk : (0 <= Qmake (Z.of_N (N.log2 p)) 1)%Q).
  { unfold Qle. cbn [Qnum Qden]. cbn [Z.mul]. lia. }
  assert (Hw : (ln2_lo <= ln2_hi)%Q)
    by (apply (Qlt_le_weak ln2_lo ln2_hi), qltT_imp_lt, ln2_width).
  assert (Hklo : (Qmake (Z.of_N (N.log2 p)) 1 * ln2_lo
                  <= Qmake (Z.of_N (N.log2 p)) 1 * ln2_hi)%Q)
    by (apply (Qmult_le_compat_nonneg (Qmake (Z.of_N (N.log2 p)) 1)
                (Qmake (Z.of_N (N.log2 p)) 1) ln2_lo ln2_hi);
        split; lra).
  apply le_imp_qleT. unfold logp_ub, logp_lb. lra.
Qed.
