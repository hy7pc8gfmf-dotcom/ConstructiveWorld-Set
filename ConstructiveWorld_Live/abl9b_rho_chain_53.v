(* ========================================================================= *)
(* Module   : abl9b_rho_chain_53                                            *)
(* Mission. scaled interior-point chain: with k_m := m/(m+1) and inner      *)
(*  boundary rho_m := 1 - 1/(2*(m+1)), the scaled pair (x_m, h_m) :=        *)
(*  k_m * (x, h) is certified on three fronts: the rho-generic              *)
(*  phi-chain step bound abl9b_phistep_rho (rho/rw fully universal;         *)
(*  remainder Qinv(1-rho)*s^2), scaled-domain certificates (path points     *)
(*  <= k_m <= rho_m via abl9_conv_bnd_pt, slots Hu/Huh, the |h|<1/4 witness *)
(*  transport, D_m > 0), and the clamp-3/4 weight representative abl9b_wc34 *)
(*  (global |w_n~| <= 3/4, 1-Lipschitz, tail real_eq).                      *)
(* Dependencies. S01 (Id/And/NatLe); S02 (Real, real_lt/real_eq, QleT',     *)
(*  QltT, QeqT bridges); S03 (q_pow, real_abs); S04-S10 (closure); S11      *)
(*  (arctan_partial, b3rr_C2, b3rr_core_r, b3_qmult_le_l, b5n_xinv_le,      *)
(*  b3r_one_proj, b3r_zero_proj); abl9b_skeleton_30 (abl9b_w_bounds);       *)
(*  abl_arctan_diff_19/20 (abl9_wsq_ring_id, abl9_QltT_transfer_l,          *)
(*  abl9_Qabs_wd, abl9_q_pos_sq); abl_arctan_diff_51/60; Stdlib QArith.     *)
(* References. abl9_slope_pt (abl_arctan_diff_60); abl9b_w_bounds           *)
(*  (abl9b_skeleton_30); Set carriers QleT'/QltT/QeqT, real_lt (S02).       *)
(* Constructivity. every statement face is Set-carried: Q-level predicates  *)
(*  use the decidable Id-bool forms QleT'/QltT/QeqT, Z-level identities use *)
(*  Id, conjunctions use the Set product And, real-level facts use the Set  *)
(*  carriers real_lt/real_eq, so no Set carrier embeds a Prop component;    *)
(*  zero axioms, zero admits, zero classical logic; Prop Q-order reasoning  *)
(*  stays inside proof bodies via the soundness bridges (QleT'_to_Qle,      *)
(*  QltT_to_Qlt, qeqT_imp_qeq) and returns via the construction bridges     *)
(*  (Qle_to_QleT', Qlt_to_QltT, qeq_imp_qeqT); all faces end in Defined     *)
(*  (transparent), no Qed appears since no pure-Prop bridge face remains.   *)
(* Build. rocq c -native-compiler no -q -Q <live root> ""; single shot with *)
(*  dependency .vo files preseeded in the same root.                        *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax.
From Stdlib Require Import ZArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import abl9b_skeleton_30.
Require Import abl_arctan_diff_19.
Require Import abl_arctan_diff_20.
Require Import abl_arctan_diff_51.
Require Import abl_arctan_diff_60.

(* ============================================================ *)
(* Section 0: Q-layer basics (monotonicity cores built here;      *)
(* additive redistribution via the Q module qualified names)      *)
(* ============================================================ *)

Lemma abl9b_zpos_succ : forall m : nat,
  Id (Z.pos (Pos.of_succ_nat m)) ((Z.of_nat m + 1)%Z).
Proof.
  intros m. destruct m as [| m'].
  - apply id_refl.
  - assert (Hs : Z.pos (Pos.of_succ_nat (Datatypes.S m'))
                 = (Z.of_nat (Datatypes.S m') + 1)%Z).
    { change (Z.pos (Pos.of_succ_nat (Datatypes.S m')))
        with (Z.of_nat (Datatypes.S (Datatypes.S m'))).
      rewrite Nat2Z.inj_succ. lia. }
    rewrite Hs. apply id_refl.
Defined.

Lemma abl9b_zpos_twice : forall m : nat,
  Id (Z.pos (2 * Pos.of_succ_nat m)) ((2 * Z.of_nat m + 2)%Z).
Proof.
  intros m. rewrite Pos2Z.inj_mul.
  assert (Hs : Z.pos (Pos.of_succ_nat m) = (Z.of_nat m + 1)%Z).
  { destruct m as [| m'].
    - reflexivity.
    - change (Z.pos (Pos.of_succ_nat (Datatypes.S m')))
        with (Z.of_nat (Datatypes.S (Datatypes.S m'))).
      rewrite Nat2Z.inj_succ. lia. }
  rewrite Hs.
  assert (E : (2 * (Z.of_nat m + 1))%Z = (2 * Z.of_nat m + 2)%Z) by ring.
  rewrite E. apply id_refl.
Defined.

Lemma abl9b_qmax_mono : forall a b c : Q, QleT' a b -> QleT' (Qmax a c) (Qmax b c).
Proof.
  intros a b c H.
  apply Qle_to_QleT'.
  destruct (Qlt_le_dec b c) as [Hbc | Hcb].
  - rewrite (Q.max_r b c (Qlt_le_weak b c Hbc)).
    destruct (Qlt_le_dec a c) as [Hac | Hca].
    + rewrite (Q.max_r a c (Qlt_le_weak a c Hac)). apply Qle_refl.
    + rewrite (Q.max_l a c Hca).
      exact (Qle_trans a b c (QleT'_to_Qle _ _ H) (Qlt_le_weak b c Hbc)).
  - rewrite (Q.max_l b c Hcb).
    destruct (Qlt_le_dec a c) as [Hac | Hca].
    + rewrite (Q.max_r a c (Qlt_le_weak a c Hac)).
      exact (QleT'_to_Qle _ _ (Qle_to_QleT' _ _ Hcb)).
    + rewrite (Q.max_l a c Hca). exact (QleT'_to_Qle _ _ H).
Defined.

Lemma abl9b_qmax_mono2 : forall a b c d : Q,
  QleT' a b -> QleT' c d -> QleT' (Qmax a c) (Qmax b d).
Proof.
  intros a b c d Hab Hcd.
  apply Qle_to_QleT'.
  apply (Qle_trans (Qmax a c) (Qmax b c) (Qmax b d)).
  - exact (QleT'_to_Qle _ _ (abl9b_qmax_mono a b c Hab)).
  - rewrite (Q.max_comm b d).
    apply (Qle_trans (Qmax b c) (Qmax c b) (Qmax d b)).
    + rewrite (Q.max_comm b c). apply Qle_refl.
    + exact (QleT'_to_Qle _ _ (abl9b_qmax_mono c d b Hcd)).
Defined.

Lemma abl9b_qmin_mono : forall a b c : Q, QleT' a b -> QleT' (Qmin a c) (Qmin b c).
Proof.
  intros a b c H.
  apply Qle_to_QleT'.
  destruct (Qlt_le_dec c b) as [Hcb | Hbc].
  - rewrite (Q.min_r b c (Qlt_le_weak c b Hcb)).
    destruct (Qlt_le_dec a c) as [Hac | Hca].
    + rewrite (Q.min_l a c (Qlt_le_weak a c Hac)).
      exact (Qlt_le_weak a c Hac).
    + rewrite (Q.min_r a c Hca). apply Qle_refl.
  - rewrite (Q.min_l b c Hbc).
    assert (Hac : Qle a c)
      by (apply (Qle_trans a b c); [exact (QleT'_to_Qle _ _ H) | exact Hbc]).
    rewrite (Q.min_l a c Hac). exact (QleT'_to_Qle _ _ H).
Defined.

Lemma abl9b_qmin_mono2 : forall a b c d : Q,
  QleT' a b -> QleT' c d -> QleT' (Qmin a c) (Qmin b d).
Proof.
  intros a b c d Hab Hcd.
  apply Qle_to_QleT'.
  apply (Qle_trans (Qmin a c) (Qmin b c) (Qmin b d)).
  - exact (QleT'_to_Qle _ _ (abl9b_qmin_mono a b c Hab)).
  - rewrite (Q.min_comm b d).
    apply (Qle_trans (Qmin b c) (Qmin c b) (Qmin d b)).
    + rewrite (Q.min_comm b c). apply Qle_refl.
    + exact (QleT'_to_Qle _ _ (abl9b_qmin_mono c d b Hcd)).
Defined.

Lemma abl9b_qminus_le : forall a b c d : Q,
  QleT' a b -> QleT' c d -> QleT' (a - d) (b - c).
Proof.
  intros a b c d Hab Hcd.
  apply Qle_to_QleT'.
  apply (Qle_trans (a - d) (a - c) (b - c)).
  - apply Qplus_le_compat;
      [apply Qle_refl | apply (Qopp_le_compat c d); exact (QleT'_to_Qle _ _ Hcd)].
  - apply Qplus_le_compat;
      [exact (QleT'_to_Qle _ _ Hab) | apply Qle_refl].
Defined.

Lemma abl9b_q_self_plus_le : forall a d : Q, QleT' 0 d -> QleT' a (a + d).
Proof.
  intros a d Hd.
  apply Qle_to_QleT'.
  apply (Qle_trans a (a + 0) (a + d)).
  - assert (E : a == a + 0) by ring. rewrite <- E. apply Qle_refl.
  - apply Qplus_le_compat; [apply Qle_refl | exact (QleT'_to_Qle _ _ Hd)].
Defined.

Lemma abl9b_q_abs_minus : forall a b : Q, QeqT (Qabs (a - b)) (Qabs (b - a)).
Proof.
  intros a b. apply qeq_imp_qeqT.
  assert (Hr : b - a == -(a - b)) by ring.
  rewrite Hr. rewrite Qabs_opp. reflexivity.
Defined.

Lemma abl9b_q_abs_sq : forall a : Q, QeqT (Qabs a * Qabs a) (a * a).
Proof.
  intros a. apply qeq_imp_qeqT.
  destruct (Qlt_le_dec a 0) as [Hn | Hp].
  - assert (Habs : Qabs a == - a).
    { apply Qabs_neg. apply Qlt_le_weak. exact Hn. }
    rewrite Habs. ring.
  - assert (Habs : Qabs a == a).
    { apply (Qabs_pos a). exact Hp. }
    rewrite Habs. reflexivity.
Defined.

(* ============================================================ *)
(* Section 1: scaling constants k_m := m/(m+1) and the inner      *)
(* boundary value rho_m := 1 - 1/(2*(m+1)); Q-order facts         *)
(* ============================================================ *)

Definition abl9b_ksc (m : nat) : Q := (Z.of_nat m) # (Pos.of_succ_nat m).

Definition abl9b_rhom (m : nat) : Q :=
  (2 * Z.of_nat m + 1)%Z # (2 * Pos.of_succ_nat m).

(* Projection disclosure faces: the Qnum/Qden direct transfer closes by    *)
(* conversion (no cbn: 2 * Z.of_nat m would unfold into a Z.match that     *)
(* blocks lia; order facts are proven by unfolding and computing the       *)
(* projections on the spot). *)
Lemma abl9b_ksc_parts : forall m : nat,
  And (Id (Qnum (abl9b_ksc m)) (Z.of_nat m))
      (Id (Qden (abl9b_ksc m)) (Pos.of_succ_nat m)).
Proof. intros m. split; apply id_refl. Defined.

Lemma abl9b_rhom_parts : forall m : nat,
  And (Id (Qnum (abl9b_rhom m)) (2 * Z.of_nat m + 1)%Z)
      (Id (Qden (abl9b_rhom m)) (2 * Pos.of_succ_nat m)%positive).
Proof. intros m. split; apply id_refl. Defined.

Lemma abl9b_q0_parts : And (Id (Qnum (0%Q)) 0%Z) (Id (Qden (0%Q)) 1%positive).
Proof. split; apply id_refl. Defined.

Lemma abl9b_q1_parts : And (Id (Qnum (1%Q)) 1%Z) (Id (Qden (1%Q)) 1%positive).
Proof. split; apply id_refl. Defined.

Lemma abl9b_ksc0 : forall m : nat, QleT' 0 (abl9b_ksc m).
Proof.
  intros m. apply Qle_to_QleT'.
  unfold Qle. unfold abl9b_ksc. cbn [Qnum Qden]. lia.
Defined.

Lemma abl9b_ksc1 : forall m : nat, QltT (abl9b_ksc m) 1.
Proof.
  intros m. apply Qlt_to_QltT.
  unfold Qlt. unfold abl9b_ksc. cbn [Qnum Qden].
  pose proof (abl9b_zpos_succ m) as Hz.
  remember (Z.of_nat m + 1)%Z as z eqn:Ez.
  destruct Hz. rewrite Ez. lia.
Defined.

Lemma abl9b_rhom0 : forall m : nat, QleT' 0 (abl9b_rhom m).
Proof.
  intros m. apply Qle_to_QleT'.
  unfold Qle. unfold abl9b_rhom. cbn [Qnum Qden]. lia.
Defined.

Lemma abl9b_rhom_lt1 : forall m : nat, QltT (abl9b_rhom m) 1.
Proof.
  intros m. apply Qlt_to_QltT.
  unfold Qlt. unfold abl9b_rhom. cbn [Qnum Qden].
  pose proof (abl9b_zpos_twice m) as Hz.
  remember (2 * Z.of_nat m + 2)%Z as z eqn:Ez.
  destruct Hz. rewrite Ez. lia.
Defined.

Lemma abl9b_ksc_le_rhom : forall m : nat, QleT' (abl9b_ksc m) (abl9b_rhom m).
Proof.
  intros m. apply Qle_to_QleT'.
  unfold Qle. unfold abl9b_ksc, abl9b_rhom. cbn [Qnum Qden].
  pose proof (abl9b_zpos_twice m) as Hz2.
  pose proof (abl9b_zpos_succ m) as Hz1.
  remember (2 * Z.of_nat m + 2)%Z as z2 eqn:Ez2.
  destruct Hz2.
  remember (Z.of_nat m + 1)%Z as z1 eqn:Ez1.
  destruct Hz1.
  rewrite Ez2, Ez1.
  assert (Hd : ((2 * Z.of_nat m + 1) * (Z.of_nat m + 1)
               - Z.of_nat m * (2 * Z.of_nat m + 2) = (Z.of_nat m + 1))%Z) by ring.
  lia.
Defined.

Lemma abl9b_ksc_sq_lt1 : forall m : nat, QltT (abl9b_ksc m * abl9b_ksc m) 1.
Proof.
  intros m.
  assert (H0 : Qle 0 (abl9b_ksc m)) by (apply QleT'_to_Qle; apply abl9b_ksc0).
  assert (H1 : Qlt (abl9b_ksc m) 1) by (apply QltT_to_Qlt; apply abl9b_ksc1).
  assert (Hk1 : Qle (abl9b_ksc m) 1) by (apply Qlt_le_weak; exact H1).
  apply Qlt_to_QltT.
  apply (Qle_lt_trans (abl9b_ksc m * abl9b_ksc m) (1 * abl9b_ksc m) 1).
  - exact (Qmult_le_compat_r (abl9b_ksc m) 1 (abl9b_ksc m) Hk1 H0).
  - assert (Heq2 : abl9b_ksc m == 1 * abl9b_ksc m) by ring.
    exact (QltT_to_Qlt _ _
             (abl9_Qlt_transfer_l (abl9b_ksc m) (1 * abl9b_ksc m) 1 Heq2 H1)).
Defined.

(* ============================================================ *)
(* Section 2: the w-side clamp-3/4 representative (3/4-radius      *)
(* variant of the skeleton clamp construction); two Q cores, two   *)
(* general-radius 1-Lipschitz faces, three Real-layer faces        *)
(* ============================================================ *)

Lemma abl9b_q_clamp34_bnd : forall a : Q,
  QleT' (Qabs (Qmin (Qmax a (-(3#4))) (3#4))) (3#4).
Proof.
  intros a.
  apply Qle_to_QleT'. apply Qabs_Qle_condition. split.
  - apply Q.min_glb.
    + apply Q.le_max_r.
    + unfold Qle. cbn. lia.
  - apply Q.le_min_r.
Defined.

Lemma abl9b_q_clamp34_id : forall a : Q,
  QleT' (-(3#4)) a -> QleT' a (3#4) ->
  QeqT (Qmin (Qmax a (-(3#4))) (3#4)) a.
Proof.
  intros a H1 H2.
  apply qeq_imp_qeqT.
  rewrite (Q.max_l a (-(3#4)) (QleT'_to_Qle _ _ H1)).
  apply Q.min_l. exact (QleT'_to_Qle _ _ H2).
Defined.

(* One-sided 1-Lipschitz bound: clamp(a) <= clamp(b) + |a - b|      *)
(* (general radius c >= 0). *)
Lemma abl9b_q_clamp_le_add : forall c a b : Q, QleT' 0 c ->
  QleT' (Qmin (Qmax a (-c)) c) (Qmin (Qmax b (-c)) c + Qabs (a - b)).
Proof.
  intros c a b Hc.
  assert (Hd0 : Qle 0 (Qabs (a - b))) by apply Qabs_nonneg.
  assert (Hub : QleT' a (b + Qabs (a - b))).
  { apply Qle_to_QleT'.
    apply (Qle_trans a (b + (a - b)) (b + Qabs (a - b))).
    - assert (E : a == b + (a - b)) by ring. rewrite <- E. apply Qle_refl.
    - apply Qplus_le_compat; [apply Qle_refl | exact (Qle_Qabs (a - b))]. }
  assert (Hnc : QleT' (-c) ((-c) + Qabs (a - b)))
    by (apply (abl9b_q_self_plus_le (-c) (Qabs (a - b)));
        apply Qle_to_QleT'; apply Qabs_nonneg).
  assert (Hmid : QleT' (Qmin (Qmax a (-c)) c)
                   (Qmin (Qmax (b + Qabs (a - b)) ((-c) + Qabs (a - b)))
                         (c + Qabs (a - b)))).
  { apply (abl9b_qmin_mono2
             (Qmax a (-c))
             (Qmax (b + Qabs (a - b)) ((-c) + Qabs (a - b)))
             c (c + Qabs (a - b))).
    - apply (abl9b_qmax_mono2 a (b + Qabs (a - b)) (-c) ((-c) + Qabs (a - b)));
        [exact Hub | exact Hnc].
    - apply (abl9b_q_self_plus_le c (Qabs (a - b)));
        apply Qle_to_QleT'; apply Qabs_nonneg. }
  apply Qle_to_QleT'.
  apply (Qle_trans (Qmin (Qmax a (-c)) c)
                   (Qmin (Qmax (b + Qabs (a - b)) ((-c) + Qabs (a - b)))
                         (c + Qabs (a - b)))
                   (Qmin (Qmax b (-c)) c + Qabs (a - b))).
  - exact (QleT'_to_Qle _ _ Hmid).
  - rewrite (Q.plus_max_distr_r b (-c) (Qabs (a - b))).
    rewrite (Q.plus_min_distr_r (Qmax b (-c)) c (Qabs (a - b))).
    apply Qle_refl.
Defined.

(* Main 1-Lipschitz face: |clamp(a) - clamp(b)| <= |a - b|          *)
(* (general radius c >= 0). *)
Lemma abl9b_q_clamp_lip : forall c a b : Q, QleT' 0 c ->
  QleT' (Qabs (Qmin (Qmax a (-c)) c - Qmin (Qmax b (-c)) c))
      (Qabs (a - b)).
Proof.
  intros c a b Hc.
  pose proof (abl9b_q_clamp_le_add c a b Hc) as H1.
  pose proof (abl9b_q_clamp_le_add c b a Hc) as H2.
  assert (Hd0 : Qle 0 (Qabs (a - b))) by apply Qabs_nonneg.
  apply Qle_to_QleT'. apply Qabs_Qle_condition. split.
  - (* -|a-b| <= clamp(a) - clamp(b): negate the symmetric form of H2 *)
    assert (Habsym : Qabs (b - a) == Qabs (a - b))
      by (apply qeqT_imp_qeq; apply abl9b_q_abs_minus).
    assert (H2' : Qle (Qmin (Qmax b (-c)) c - Qmin (Qmax a (-c)) c)
                      (Qabs (a - b))).
    { apply (Qle_trans
               (Qmin (Qmax b (-c)) c - Qmin (Qmax a (-c)) c)
               ((Qmin (Qmax a (-c)) c + Qabs (b - a)) - Qmin (Qmax a (-c)) c)
               (Qabs (a - b))).
      - exact (QleT'_to_Qle _ _
                 (abl9b_qminus_le (Qmin (Qmax b (-c)) c)
                                  (Qmin (Qmax a (-c)) c + Qabs (b - a))
                                  (Qmin (Qmax a (-c)) c) (Qmin (Qmax a (-c)) c)
                                  H2 (Qle_to_QleT' _ _ (Qle_refl _)))).
      - assert (E : (Qmin (Qmax a (-c)) c + Qabs (b - a))
                    - Qmin (Qmax a (-c)) c == Qabs (a - b)).
        { rewrite Habsym. ring. }
        rewrite E. apply Qle_refl. }
    apply (Qle_trans (-(Qabs (a - b)))
                     (-(Qmin (Qmax b (-c)) c - Qmin (Qmax a (-c)) c))
                     (Qmin (Qmax a (-c)) c - Qmin (Qmax b (-c)) c)).
    + apply (Qopp_le_compat (Qmin (Qmax b (-c)) c - Qmin (Qmax a (-c)) c)
                            (Qabs (a - b)) H2').
    + assert (E : -(Qmin (Qmax b (-c)) c - Qmin (Qmax a (-c)) c)
                  == Qmin (Qmax a (-c)) c - Qmin (Qmax b (-c)) c) by ring.
      rewrite E. apply Qle_refl.
  - (* clamp(a) - clamp(b) <= |a-b|: subtract clamp(b) on both sides of H1 *)
    apply (Qle_trans
             (Qmin (Qmax a (-c)) c - Qmin (Qmax b (-c)) c)
             ((Qmin (Qmax b (-c)) c + Qabs (a - b)) - Qmin (Qmax b (-c)) c)
             (Qabs (a - b))).
    + exact (QleT'_to_Qle _ _
               (abl9b_qminus_le (Qmin (Qmax a (-c)) c)
                                (Qmin (Qmax b (-c)) c + Qabs (a - b))
                                (Qmin (Qmax b (-c)) c) (Qmin (Qmax b (-c)) c)
                                H1 (Qle_to_QleT' _ _ (Qle_refl _)))).
    + assert (E : (Qmin (Qmax b (-c)) c + Qabs (a - b))
                  - Qmin (Qmax b (-c)) c == Qabs (a - b)) by ring.
      rewrite E. apply Qle_refl.
Defined.

(* Real layer: the clamp-3/4 representative definition (3/4-radius     *)
(* variant of the skeleton clamp). *)
Definition abl9b_wc34 (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))) : Real :=
  real_min (real_max (abl9b_w x h Hd) (real_const (-(3#4)))) (real_const (3#4)).

(* Global certificate: for every n, |w~_n| <= 3/4 (the boundary slot    *)
(* rho_w := 3/4 of the main step bound matches directly). *)
Lemma abl9b_w_clamp34_dom : forall (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  forall n : nat,
  QleT' (Qabs (projT1 (abl9b_wc34 x h Hd) n)) (3#4).
Proof.
  intros x h Hd n.
  assert (Hmin : projT1 (abl9b_wc34 x h Hd) n
                 == Qmin (Qmax (projT1 (abl9b_w x h Hd) n) (-(3#4))) (3#4)).
  { unfold abl9b_wc34.
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_min_proj (real_max (abl9b_w x h Hd) (real_const (-(3#4))))
                     (real_const (3#4)) n)).
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_max_proj (abl9b_w x h Hd) (real_const (-(3#4))) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (-(3#4)) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (3#4) n)).
    reflexivity. }
  apply Qle_to_QleT'.
  rewrite Hmin.
  exact (QleT'_to_Qle _ _
           (abl9b_q_clamp34_bnd (projT1 (abl9b_w x h Hd) n))).
Defined.

(* Pointwise in-domain identity: |w_n| <= 1/3 implies w~_n == w_n       *)
(* (the tail 1/3 < 3/4 matches directly). *)
Lemma abl9b_wc34_id_pt : forall (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
  (n : nat),
  QleT' (Qabs (projT1 (abl9b_w x h Hd) n)) (1#3) ->
  QeqT (projT1 (abl9b_wc34 x h Hd) n) (projT1 (abl9b_w x h Hd) n).
Proof.
  intros x h Hd n Hb.
  pose proof (QleT'_to_Qle _ _ Hb) as Hbp.
  apply Qabs_Qle_condition in Hbp. destruct Hbp as [Hlo Hhi].
  apply qeq_imp_qeqT.
  assert (Hp : projT1 (abl9b_wc34 x h Hd) n
               == Qmin (Qmax (projT1 (abl9b_w x h Hd) n) (-(3#4))) (3#4)).
  { unfold abl9b_wc34.
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_min_proj (real_max (abl9b_w x h Hd) (real_const (-(3#4))))
                     (real_const (3#4)) n)).
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_max_proj (abl9b_w x h Hd) (real_const (-(3#4))) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (-(3#4)) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (3#4) n)).
    reflexivity. }
  rewrite Hp.
  apply qeqT_imp_qeq.
  apply abl9b_q_clamp34_id.
  - apply Qle_to_QleT'.
    apply (Qle_trans (-(3#4)) (-(1#3)) (projT1 (abl9b_w x h Hd) n)).
    + unfold Qle. cbn. lia.
    + exact Hlo.
  - apply Qle_to_QleT'.
    apply (Qle_trans (projT1 (abl9b_w x h Hd) n) (1#3) (3#4)).
    + exact Hhi.
    + unfold Qle. cbn. lia.
Defined.

(* Tail identity face: the skeleton weight tail bound (|w_n| <= 1/3     *)
(* for n >= Nw) implies real_eq of the clamp representative and the     *)
(* weight. *)
Lemma abl9b_wc34_w_real_eq : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  real_eq (abl9b_wc34 x h Hd) (abl9b_w x h Hd).
Proof.
  intros x h Hx Hh4 Hd e He.
  destruct (abl9b_w_bounds x h Hx Hh4 Hd) as [Nw HNw].
  exists Nw. intros n Hn.
  destruct (HNw n Hn) as [Hb43 Hb13].
  assert (Hid : projT1 (abl9b_wc34 x h Hd) n == projT1 (abl9b_w x h Hd) n)
    by (apply qeqT_imp_qeq; apply (abl9b_wc34_id_pt x h Hd n); exact Hb13).
  apply (abl9_QltT_transfer_l 0%Q
           (Qabs (projT1 (abl9b_wc34 x h Hd) n - projT1 (abl9b_w x h Hd) n)) e).
  - assert (Hz : projT1 (abl9b_wc34 x h Hd) n - projT1 (abl9b_w x h Hd) n
                 == 0%Q)
      by (rewrite Hid; ring).
    rewrite Hz. reflexivity.
  - exact He.
Defined.

(* ============================================================ *)
(* Section 3: scaled-domain certificates; the scaled pair is       *)
(* (x_m, h_m) := k_m * (x, h) with k_m := m/(m+1).  The convexity  *)
(* core abl9_conv_bnd_pt gives path points <= k_m <= rho_m; the    *)
(* boundary-slot certificates Hu/Huh, the h-scaling transport of   *)
(* the |h| < 1/4 witness, and the scaled denominator positivity    *)
(* follow group by group.                                          *)
(* ============================================================ *)

Definition abl9b_xsc (m : nat) (x : Real) : Real :=
  real_mult (real_const (abl9b_ksc m)) x.

Definition abl9b_hsc (m : nat) (h : Real) : Real :=
  real_mult (real_const (abl9b_ksc m)) h.

Lemma abl9b_xsc_proj : forall (m : nat) (x : Real) (n : nat),
  QeqT (projT1 (abl9b_xsc m x) n) (abl9b_ksc m * projT1 x n).
Proof.
  intros m x n. apply qeq_imp_qeqT. unfold abl9b_xsc.
  setoid_rewrite (qeqT_imp_qeq _ _
    (real_mult_proj (real_const (abl9b_ksc m)) x n)).
  setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (abl9b_ksc m) n)).
  reflexivity.
Defined.

(* Q core: scaled path point |k*(x + kappa*t)| <= k (direct use of the  *)
(* convexity core plus |k| = k). *)
Lemma abl9b_sca_path_q : forall (m : nat) (x t k0 : Q),
  QleT' (Qabs x) 1 -> QleT' (Qabs (x + t)) 1 ->
  QleT' 0 k0 -> QleT' k0 1 ->
  QleT' (Qabs (abl9b_ksc m * (x + k0 * t))) (abl9b_ksc m).
Proof.
  intros m x t k0 Hx Hxt Hk0 Hk1.
  assert (Habsk : Qabs (abl9b_ksc m) == abl9b_ksc m)
    by (apply Qabs_pos; apply QleT'_to_Qle; apply abl9b_ksc0).
  apply Qle_to_QleT'.
  rewrite Qabs_Qmult. rewrite Habsk.
  apply (Qle_trans (abl9b_ksc m * Qabs (x + k0 * t))
                   (abl9b_ksc m * 1) (abl9b_ksc m)).
  - exact (QleT'_to_Qle _ _
             (b3_qmult_le_l (Qabs (x + k0 * t)) 1 (abl9b_ksc m)
                (QleT'_to_Qle _ _ (abl9b_ksc0 m))
                (QleT'_to_Qle _ _
                   (abl9_conv_bnd_pt x t k0 Hx Hxt Hk0 Hk1)))).
  - assert (E : abl9b_ksc m * 1 == abl9b_ksc m) by ring.
    rewrite E. apply Qle_refl.
Defined.

(* Real main face: scaled path points lie below rho_m pointwise (via    *)
(* the point-shaped transfer of the convexity core). *)
Lemma abl9b_sca_path_bnd : forall (m : nat) (x h t : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Ht : forall n : nat, And (QleT' 0 (projT1 t n)) (QleT' (projT1 t n) 1)),
  forall n : nat,
  QleT' (Qabs (projT1 (real_plus (abl9b_xsc m x)
                                    (real_mult t (abl9b_hsc m h))) n))
        (abl9b_rhom m).
Proof.
  intros m x h t Hx Hxh Ht n.
  destruct (Ht n) as [Ht0 Ht1].
  pose proof (abl9b_xsc_proj m x n) as Hpx.
  pose proof (abl9b_xsc_proj m h n) as Hph.
  assert (Hp : QeqT (projT1 (real_plus (abl9b_xsc m x)
                                       (real_mult t (abl9b_hsc m h))) n)
                   (abl9b_ksc m * (projT1 x n + projT1 t n * projT1 h n))).
  { apply qeq_imp_qeqT.
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_plus_proj (abl9b_xsc m x) (real_mult t (abl9b_hsc m h)) n)).
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_mult_proj t (abl9b_hsc m h) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ Hpx). setoid_rewrite (qeqT_imp_qeq _ _ Hph).
    ring. }
  assert (Hxh1 : QleT' (Qabs (projT1 x n + projT1 h n)) 1).
  { apply Qle_to_QleT'.
    pose proof (QleT'_to_Qle _ _ (Hxh n)) as Hh.
    setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)) in Hh.
    exact Hh. }
  apply (qleT'_trans _ (abl9b_ksc m) _).
  - apply Qle_to_QleT'. setoid_rewrite (qeqT_imp_qeq _ _ Hp).
    exact (QleT'_to_Qle _ _
             (abl9b_sca_path_q m (projT1 x n) (projT1 h n) (projT1 t n)
                (Hx n) Hxh1 Ht0 Ht1)).
  - exact (abl9b_ksc_le_rhom m).
Defined.

(* Boundary slot Hu (direct use): the scaled base point lies below      *)
(* rho_m pointwise. *)
Lemma abl9b_sca_Hu : forall (m : nat) (x : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall n : nat,
  QleT' (Qabs (projT1 (abl9b_xsc m x) n)) (abl9b_rhom m).
Proof.
  intros m x Hx n.
  pose proof (abl9b_xsc_proj m x n) as Hpx.
  apply (qleT'_trans _ (abl9b_ksc m) _).
  - apply Qle_to_QleT'. setoid_rewrite (qeqT_imp_qeq _ _ Hpx).
    rewrite Qabs_Qmult.
    assert (Habsk : Qabs (abl9b_ksc m) == abl9b_ksc m)
      by (apply Qabs_pos; apply QleT'_to_Qle; apply abl9b_ksc0).
    rewrite Habsk.
    apply (Qle_trans (abl9b_ksc m * Qabs (projT1 x n))
                     (abl9b_ksc m * 1) (abl9b_ksc m)).
    + exact (QleT'_to_Qle _ _
               (b3_qmult_le_l (Qabs (projT1 x n)) 1 (abl9b_ksc m)
                  (QleT'_to_Qle _ _ (abl9b_ksc0 m)) (QleT'_to_Qle _ _ (Hx n)))).
    + assert (E : abl9b_ksc m * 1 == abl9b_ksc m) by ring.
      rewrite E. apply Qle_refl.
  - exact (abl9b_ksc_le_rhom m).
Defined.

(* Boundary slot Huh (direct use): the scaled endpoint x_m + h_m lies   *)
(* below rho_m <= 1 pointwise. *)
Lemma abl9b_sca_Huh : forall (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  forall n : nat,
  QleT' (Qabs (projT1 (real_plus (abl9b_xsc m x) (abl9b_hsc m h)) n)) 1.
Proof.
  intros m x h Hx Hxh n.
  pose proof (abl9b_xsc_proj m x n) as Hpx.
  pose proof (abl9b_xsc_proj m h n) as Hph.
  assert (Hp : QeqT (projT1 (real_plus (abl9b_xsc m x) (abl9b_hsc m h)) n)
                   (abl9b_ksc m * (projT1 x n + projT1 h n))).
  { apply qeq_imp_qeqT.
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_plus_proj (abl9b_xsc m x) (abl9b_hsc m h) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ Hpx). setoid_rewrite (qeqT_imp_qeq _ _ Hph).
    ring. }
  assert (Habsk : Qabs (abl9b_ksc m) == abl9b_ksc m)
    by (apply Qabs_pos; apply QleT'_to_Qle; apply abl9b_ksc0).
  assert (Hxh1 : QleT' (Qabs (projT1 x n + projT1 h n)) 1).
  { apply Qle_to_QleT'.
    pose proof (QleT'_to_Qle _ _ (Hxh n)) as Hh.
    setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)) in Hh.
    exact Hh. }
  apply (qleT'_trans _ (abl9b_rhom m) _).
  - apply Qle_to_QleT'. setoid_rewrite (qeqT_imp_qeq _ _ Hp).
    rewrite Qabs_Qmult. rewrite Habsk.
    apply (Qle_trans (abl9b_ksc m * Qabs (projT1 x n + projT1 h n))
                     (abl9b_ksc m * 1) (abl9b_rhom m)).
    + exact (QleT'_to_Qle _ _
               (b3_qmult_le_l (Qabs (projT1 x n + projT1 h n)) 1 (abl9b_ksc m)
                  (QleT'_to_Qle _ _ (abl9b_ksc0 m)) (QleT'_to_Qle _ _ Hxh1))).
    + apply (Qle_trans (abl9b_ksc m * 1) (abl9b_ksc m) (abl9b_rhom m)).
      * assert (E : abl9b_ksc m * 1 == abl9b_ksc m) by ring.
        rewrite E. apply Qle_refl.
      * exact (QleT'_to_Qle _ _ (abl9b_ksc_le_rhom m)).
  - apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt. apply abl9b_rhom_lt1.
Defined.

(* h-scaling transport of the same witness: |h_n| < 1/4 eventually       *)
(* implies |k*h_n| < 1/4 eventually with the same witness. *)
Lemma abl9b_sca_Hh4 : forall (m : nat) (h : Real),
  real_lt (real_abs h) (real_const (1 # 4)) ->
  real_lt (real_abs (abl9b_hsc m h)) (real_const (1 # 4)).
Proof.
  intros m h Hh4.
  destruct Hh4 as [e0 [He0 [N0 HN0]]].
  assert (Habsk : Qabs (abl9b_ksc m) == abl9b_ksc m)
    by (apply Qabs_pos; apply QleT'_to_Qle; apply abl9b_ksc0).
  assert (Hle : forall n : nat,
           Qle (Qabs (projT1 (abl9b_hsc m h) n)) (Qabs (projT1 h n))).
  { intros n. rewrite (qeqT_imp_qeq _ _ (abl9b_xsc_proj m h n)).
    rewrite Qabs_Qmult. rewrite Habsk.
    apply (Qle_trans (abl9b_ksc m * Qabs (projT1 h n))
                     (1 * Qabs (projT1 h n)) (Qabs (projT1 h n))).
    - exact (Qmult_le_compat_r (abl9b_ksc m) 1 (Qabs (projT1 h n))
               (Qlt_le_weak (abl9b_ksc m) 1 (QltT_to_Qlt _ _ (abl9b_ksc1 m)))
               (Qabs_nonneg (projT1 h n))).
    - assert (E : 1 * Qabs (projT1 h n) == Qabs (projT1 h n)) by ring.
      rewrite E. apply Qle_refl. }
  exists e0. split.
  - exact He0.
  - exists N0. intros n Hn.
    assert (H0 : Qlt e0 (Qminus (1#4) (Qabs (projT1 h n)))).
    { apply QltT_to_Qlt.
      apply (qltT_eq_compat_r
               (Qminus (1#4) (Qabs (projT1 h n)))
               (Qminus (projT1 (real_const (1#4)) n)
                       (projT1 (real_abs h) n)) e0).
      - apply qeq_imp_qeqT.
        setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#4) n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)).
        reflexivity.
      - exact (HN0 n Hn). }
    apply Qlt_to_QltT.
    apply (Qlt_le_trans e0
             (Qminus (1#4) (Qabs (projT1 h n)))
             (Qminus (projT1 (real_const (1#4)) n)
                     (projT1 (real_abs (abl9b_hsc m h)) n))).
    + exact H0.
    + apply (Qle_trans (Qminus (1#4) (Qabs (projT1 h n)))
                       (Qminus (1#4) (Qabs (projT1 (abl9b_hsc m h) n)))
                       (Qminus (projT1 (real_const (1#4)) n)
                               (projT1 (real_abs (abl9b_hsc m h)) n))).
      * exact (QleT'_to_Qle _ _
                 (abl9b_qminus_le (1#4) (1#4)
                    (Qabs (projT1 (abl9b_hsc m h) n)) (Qabs (projT1 h n))
                    (Qle_to_QleT' _ _ (Qle_refl (1#4)))
                    (Qle_to_QleT' _ _ (Hle n)))).
      * assert (E : Qminus (1#4) (Qabs (projT1 (abl9b_hsc m h) n))
                    == Qminus (projT1 (real_const (1#4)) n)
                              (projT1 (real_abs (abl9b_hsc m h)) n)).
        { setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#4) n)).
          setoid_rewrite (qeqT_imp_qeq _ _ (real_abs_proj (abl9b_hsc m h) n)).
          reflexivity. }
        rewrite E. apply Qle_refl.
Defined.

(* Q core: the scaled denominator D = 1 + (k*x + k*h)*(k*x) >= 1 - k^2  *)
(* (chain (x+h)*x >= -|x+h|*|x| >= -1). *)
Lemma abl9b_D_sca_q : forall (m : nat) (x h : Q),
  QleT' (Qabs x) 1 -> QleT' (Qabs (x + h)) 1 ->
  QleT' (1 - abl9b_ksc m * abl9b_ksc m)
      (1 + (abl9b_ksc m * x + abl9b_ksc m * h) * (abl9b_ksc m * x)).
Proof.
  intros m x h Hx Hxh.
  pose proof (QleT'_to_Qle _ _ Hx) as Hx'.
  pose proof (QleT'_to_Qle _ _ Hxh) as Hxh'.
  assert (Hlo : Qle (-1) ((x + h) * x)).
  { apply (Qle_trans (-1) (-(Qabs ((x + h) * x))) ((x + h) * x)).
    - apply (Qopp_le_compat (Qabs ((x + h) * x)) 1).
      apply (Qle_trans (Qabs ((x + h) * x)) (Qabs (x + h) * Qabs x) 1).
      + rewrite Qabs_Qmult. apply Qle_refl.
      + apply (Qmult_le_compat_nonneg (Qabs (x + h)) 1 (Qabs x) 1).
        * split; [apply Qabs_nonneg | exact Hxh'].
        * split; [apply Qabs_nonneg | exact Hx'].
    - destruct (proj1 (Qabs_Qle_condition ((x + h) * x)
                         (Qabs ((x + h) * x)))
                  (Qle_refl (Qabs ((x + h) * x)))) as [Hl _].
      exact Hl. }
  pose proof (QleT'_to_Qle _ _
           (b3_qmult_le_l (-1) ((x + h) * x) (abl9b_ksc m)
              (QleT'_to_Qle _ _ (abl9b_ksc0 m)) Hlo)) as Hm1.
  pose proof (QleT'_to_Qle _ _
           (b3_qmult_le_l (abl9b_ksc m * -1)
              (abl9b_ksc m * ((x + h) * x)) (abl9b_ksc m)
              (QleT'_to_Qle _ _ (abl9b_ksc0 m)) Hm1)) as Hm2.
  assert (Hm3 : Qle (abl9b_ksc m * (abl9b_ksc m * -1))
                    ((abl9b_ksc m * x + abl9b_ksc m * h)
                     * (abl9b_ksc m * x))).
  { apply (Qle_trans (abl9b_ksc m * (abl9b_ksc m * -1))
                     (abl9b_ksc m * (abl9b_ksc m * ((x + h) * x)))
                     ((abl9b_ksc m * x + abl9b_ksc m * h)
                      * (abl9b_ksc m * x))).
    - exact Hm2.
    - assert (E : abl9b_ksc m * (abl9b_ksc m * ((x + h) * x))
                  == (abl9b_ksc m * x + abl9b_ksc m * h)
                     * (abl9b_ksc m * x)) by ring.
      rewrite E. apply Qle_refl. }
  apply Qle_to_QleT'.
  apply (Qle_trans (1 - abl9b_ksc m * abl9b_ksc m)
                   (1 + abl9b_ksc m * (abl9b_ksc m * -1))
                   (1 + (abl9b_ksc m * x + abl9b_ksc m * h)
                        * (abl9b_ksc m * x))).
  - assert (E : 1 - abl9b_ksc m * abl9b_ksc m
                == 1 + abl9b_ksc m * (abl9b_ksc m * -1)) by ring.
    rewrite E. apply Qle_refl.
  - apply Qplus_le_compat; [apply Qle_refl | exact Hm3].
Defined.

(* Real certificate: the scaled denominator D_m is positive with        *)
(* witness (1 - k^2)/2 and index N := 0 (pointwise lower bound         *)
(* 1 - k^2 > 0). *)
Lemma abl9b_sca_Hd : forall (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  real_lt real_zero (real_plus real_one
    (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
               (abl9b_xsc m x))).
Proof.
  intros m x h Hx Hxh.
  assert (Hklt : Qlt (abl9b_ksc m * abl9b_ksc m) 1)
    by (apply QltT_to_Qlt; apply abl9b_ksc_sq_lt1).
  assert (Hk1p : Qlt 0 (1 - abl9b_ksc m * abl9b_ksc m))
    by (apply (proj1 (Qlt_minus_iff (abl9b_ksc m * abl9b_ksc m) 1)); exact Hklt).
  exists (Qmult (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2)). split.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2)).
    + exact Hk1p.
    + apply Qinv_lt_0_compat. unfold Qlt. simpl. lia.
  - exists 0%nat. intros n Hn.
    assert (HD : projT1 (real_plus real_one
                  (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                             (abl9b_xsc m x))) n
                  - projT1 real_zero n
                  == 1 + (abl9b_ksc m * projT1 x n + abl9b_ksc m * projT1 h n)
                         * (abl9b_ksc m * projT1 x n)).
    { setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj real_one
           (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                      (abl9b_xsc m x)) n)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_mult_proj (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                        (abl9b_xsc m x) n)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj (abl9b_xsc m x) (abl9b_hsc m h) n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (abl9b_xsc_proj m x n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (abl9b_xsc_proj m h n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (b3r_zero_proj n)).
      ring. }
    assert (Hxh1 : QleT' (Qabs (projT1 x n + projT1 h n)) 1).
    { apply Qle_to_QleT'.
      pose proof (QleT'_to_Qle _ _ (Hxh n)) as Hhh.
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)) in Hhh.
      exact Hhh. }
    assert (Hpt : Qle (1 - abl9b_ksc m * abl9b_ksc m)
                      (1 + (abl9b_ksc m * projT1 x n + abl9b_ksc m * projT1 h n)
                           * (abl9b_ksc m * projT1 x n)))
      by (exact (QleT'_to_Qle _ _
               (abl9b_D_sca_q m (projT1 x n) (projT1 h n) (Hx n) Hxh1))).
    assert (Hhalf : Qlt (Qmult (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2))
                        (1 - abl9b_ksc m * abl9b_ksc m)).
    { assert (H2 : Qlt (Qinv 2) 1) by (unfold Qlt; simpl; lia).
      pose proof (Qmult_lt_compat_r (Qinv 2) 1
                    (1 - abl9b_ksc m * abl9b_ksc m) Hk1p H2) as Hc.
      assert (E : Qmult (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2)
                  == Qmult (Qinv 2) (1 - abl9b_ksc m * abl9b_ksc m)) by ring.
      rewrite E.
      apply (Qlt_le_trans (Qmult (Qinv 2) (1 - abl9b_ksc m * abl9b_ksc m))
                          (Qmult 1 (1 - abl9b_ksc m * abl9b_ksc m))
                          (1 - abl9b_ksc m * abl9b_ksc m)).
      - exact Hc.
      - assert (E2 : Qmult 1 (1 - abl9b_ksc m * abl9b_ksc m)
                     == 1 - abl9b_ksc m * abl9b_ksc m) by ring.
        rewrite E2. apply Qle_refl. }
    apply Qlt_to_QltT.
    apply (Qlt_le_trans (Qmult (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2))
                        (1 - abl9b_ksc m * abl9b_ksc m)
                        (projT1 (real_plus real_one
                           (real_mult (real_plus (abl9b_xsc m x)
                                                 (abl9b_hsc m h))
                                      (abl9b_xsc m x))) n
                         - projT1 real_zero n)).
    + exact Hhalf.
    + rewrite HD. exact Hpt.
Defined.

(* ============================================================ *)
(* Section 4: the phi-chain step engine, rho-generic               *)
(* (the generic implementation of the quantitative                 *)
(* telescope scheme)                                               *)
(* ============================================================ *)

(* Product lower-bound core: |a| <= r and |b| <= 1 imply -r <= a*b       *)
(* (the positivity basis for 1 + uv and 1 + (u+s)v). *)
Lemma abl9b_q_mul_low : forall r a b : Q,
  QleT' (Qabs a) r -> QleT' (Qabs b) 1 -> QleT' (- r) (a * b).
Proof.
  intros r a b Ha Hb.
  pose proof (QleT'_to_Qle _ _ Ha) as Ha'.
  pose proof (QleT'_to_Qle _ _ Hb) as Hb'.
  assert (Hab : Qle (Qabs (a * b)) r).
  { apply (Qle_trans (Qabs (a * b)) (r * 1) r).
    - rewrite Qabs_Qmult.
      apply (Qmult_le_compat_nonneg (Qabs a) r (Qabs b) 1).
      + split; [apply Qabs_nonneg | exact Ha'].
      + split; [apply Qabs_nonneg | exact Hb'].
    - assert (E : r * 1 == r) by ring. rewrite E. apply Qle_refl. }
  apply Qle_to_QleT'.
  apply (Qle_trans (- r) (-(Qabs (a * b))) (a * b)).
  - exact (Qopp_le_compat (Qabs (a * b)) r Hab).
  - destruct (proj1 (Qabs_Qle_condition (a * b) (Qabs (a * b)))
                (Qle_refl (Qabs (a * b)))) as [Hl _].
    exact Hl.
Defined.

(* Alignment face for dw * inv(1 + w^2) (the ring identity for w^2 and  *)
(* the division identity of the increment are merged by field; the four *)
(* nonzero side conditions are D1, D2, 1 + u^2, 1 + v^2). *)
Lemma abl9b_dwinv_align : forall u s v w dw : Q,
  QltT 0 (1 + (u + s) * v) -> QltT 0 (1 + u * v) ->
  QeqT w ((u - v) * Qinv (1 + u * v)) ->
  QeqT dw ((u + s - v) * Qinv (1 + (u + s) * v) - w) ->
  QeqT (dw * Qinv (1 + w * w))
       ((s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v)))
        * ((1 + u * v) * (1 + u * v)
           * Qinv ((1 + u * u) * (1 + v * v)))).
Proof.
  intros u s v w dw Hnz1T Hnz2T HweT HdweT.
  pose proof (QltT_to_Qlt _ _ Hnz1T) as Hlt1.
  pose proof (QltT_to_Qlt _ _ Hnz2T) as Hlt2.
  assert (Hnz1 : ~ (1 + (u + s) * v == 0)).
  { intro Hz. apply (Qlt_not_eq 0 (1 + (u + s) * v) Hlt1).
    apply Qeq_sym. exact Hz. }
  assert (Hnz2 : ~ (1 + u * v == 0)).
  { intro Hz. apply (Qlt_not_eq 0 (1 + u * v) Hlt2).
    apply Qeq_sym. exact Hz. }
  assert (Hpuu : Qlt 0 (1 + u * u)).
  { apply (Qlt_le_trans 0 1 (1 + u * u)).
    - unfold Qlt. simpl. lia.
    - apply (Qle_trans 1 (1 + 0) (1 + u * u)).
      + assert (E : (1 + 0)%Q == 1) by ring. rewrite E. apply Qle_refl.
      + apply Qplus_le_compat;
          [apply Qle_refl | exact (QleT'_to_Qle _ _ (Qsquare_nonneg u))]. }
  assert (Hpvv : Qlt 0 (1 + v * v)).
  { apply (Qlt_le_trans 0 1 (1 + v * v)).
    - unfold Qlt. simpl. lia.
    - apply (Qle_trans 1 (1 + 0) (1 + v * v)).
      + assert (E : (1 + 0)%Q == 1) by ring. rewrite E. apply Qle_refl.
      + apply Qplus_le_compat;
          [apply Qle_refl | exact (QleT'_to_Qle _ _ (Qsquare_nonneg v))]. }
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ HdweT). rewrite (qeqT_imp_qeq _ _ HweT).
  field.
  repeat split;
    try (intro Hz; apply (Qlt_not_eq 0 (1 + u * u) Hpuu);
         apply Qeq_sym; exact Hz);
    try (intro Hz; apply (Qlt_not_eq 0 (1 + v * v) Hpvv);
         apply Qeq_sym; exact Hz);
    try (intro Hz; apply (Qlt_not_eq 0 (1 + u * v) Hlt2);
         apply Qeq_sym; exact Hz);
    try (intro Hz; apply (Qlt_not_eq 0 (1 + (u + s) * v) Hlt1);
         apply Qeq_sym; exact Hz);
    try (intro Hz;
         rewrite (qeqT_imp_qeq _ _ (abl9_wsq_ring_id u v)) in Hz;
         destruct (Qmult_integral (1 + u * u) (1 + v * v) Hz) as [Hc | Hc];
         [ apply (Qlt_not_eq 0 (1 + u * u) Hpuu); apply Qeq_sym; exact Hc
         | apply (Qlt_not_eq 0 (1 + v * v) Hpvv); apply Qeq_sym; exact Hc ]).
Defined.

(* Remainder bound with rho genericity: |s^2 v inv(D1 A)| <=            *)
(* inv(1 - rho) * s^2 (the rho-generic replacement of the fixed         *)
(* (8/3)|s|^2; 1 + u^2 >= 1 and 1 + (u+s)v >= 1 - rho). *)
Lemma abl9b_rem_bnd : forall (rho u s v : Q),
  QleT' 0 rho -> QltT rho 1 ->
  QleT' (Qabs u) rho -> QleT' (Qabs (u + s)) rho -> QleT' (Qabs v) 1 ->
  QleT' (Qabs (s * s * v * Qinv ((1 + (u + s) * v) * (1 + u * u))))
      (Qinv (1 - rho) * (s * s)).
Proof.
  intros rho u s v Hr0 Hr1 Hu Hus Hv.
  pose proof (QleT'_to_Qle _ _ Hr0) as Hr0'.
  pose proof (QltT_to_Qlt _ _ Hr1) as Hr1'.
  pose proof (QleT'_to_Qle _ _ Hu) as Hu'.
  pose proof (QleT'_to_Qle _ _ Hus) as Hus'.
  pose proof (QleT'_to_Qle _ _ Hv) as Hv'.
  assert (H1mr : Qlt 0 (1 - rho))
    by (apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1').
  assert (Hmul1 := QleT'_to_Qle _ _ (abl9b_q_mul_low rho (u + s) v Hus Hv)).
  assert (Hmul2 := QleT'_to_Qle _ _ (abl9b_q_mul_low rho u v Hu Hv)).
  assert (Hd1 : Qle (1 - rho) (1 + (u + s) * v))
    by (apply Qplus_le_compat; [apply Qle_refl | exact Hmul1]).
  assert (Hd2 : Qle (1 - rho) (1 + u * v))
    by (apply Qplus_le_compat; [apply Qle_refl | exact Hmul2]).
  assert (HA : Qle 1 (1 + u * u)).
  { apply (Qle_trans 1 (1 + 0) (1 + u * u)).
    - assert (E : (1 + 0)%Q == 1) by ring. rewrite E. apply Qle_refl.
    - apply Qplus_le_compat;
        [apply Qle_refl | exact (QleT'_to_Qle _ _ (Qsquare_nonneg u))]. }
  assert (HposD : Qlt 0 ((1 + (u + s) * v) * (1 + u * u))).
  { apply (Qmult_lt_0_compat (1 + (u + s) * v) (1 + u * u)).
    - apply (Qlt_le_trans 0 (1 - rho) (1 + (u + s) * v));
        [exact H1mr | exact Hd1].
    - apply (Qlt_le_trans 0 1 (1 + u * u)).
      + unfold Qlt. simpl. lia.
      + exact HA. }
  assert (Hinvpos : Qabs (Qinv ((1 + (u + s) * v) * (1 + u * u)))
                    == Qinv ((1 + (u + s) * v) * (1 + u * u)))
    by (apply Qabs_pos; apply Qlt_le_weak;
        apply Qinv_lt_0_compat; exact HposD).
  assert (Habsform : Qabs (s * s * v * Qinv ((1 + (u + s) * v) * (1 + u * u)))
                     == Qabs s * Qabs s * Qabs v
                        * Qinv ((1 + (u + s) * v) * (1 + u * u))).
  { rewrite Qabs_Qmult. rewrite Hinvpos. rewrite !Qabs_Qmult. reflexivity. }
  assert (Habss : Qabs s * Qabs s == s * s)
    by (apply qeqT_imp_qeq; apply abl9b_q_abs_sq).
  assert (Hinvbnd : Qle (Qinv ((1 + (u + s) * v) * (1 + u * u)))
                        (Qinv (1 - rho))).
  { apply (Qle_trans (Qinv ((1 + (u + s) * v) * (1 + u * u)))
                     (1 * Qinv ((1 + (u + s) * v) * (1 + u * u)))
                     (Qinv (1 - rho))).
    - assert (E : Qinv ((1 + (u + s) * v) * (1 + u * u))
                  == 1 * Qinv ((1 + (u + s) * v) * (1 + u * u))) by ring.
      rewrite <- E. apply Qle_refl.
    - assert (Hpre3 : Qle (1 * (1 - rho)) ((1 + (u + s) * v) * (1 + u * u))).
      { apply (Qle_trans (1 * (1 - rho)) (1 + (u + s) * v)
                   ((1 + (u + s) * v) * (1 + u * u))).
        - apply (Qle_trans (1 * (1 - rho)) (1 - rho) (1 + (u + s) * v)).
          + assert (E : 1 * (1 - rho) == 1 - rho) by ring.
            rewrite E. apply Qle_refl.
          + exact Hd1.
        - assert (HD1pos : Qle 0 (1 + (u + s) * v))
            by (apply (Qle_trans 0 (1 - rho) (1 + (u + s) * v));
                [apply Qlt_le_weak; exact H1mr | exact Hd1]).
          apply (Qle_trans (1 + (u + s) * v) ((1 + (u + s) * v) * 1)
                           ((1 + (u + s) * v) * (1 + u * u))).
          + assert (E : 1 + (u + s) * v == (1 + (u + s) * v) * 1) by ring.
            rewrite <- E. apply Qle_refl.
          + exact (QleT'_to_Qle _ _
                     (b3_qmult_le_l 1 (1 + u * u) (1 + (u + s) * v)
                        HD1pos HA)). }
      exact (QleT'_to_Qle _ _
               (b5n_xinv_le 1 ((1 + (u + s) * v) * (1 + u * u)) (1 - rho)
                  HposD H1mr Hpre3)). }
  apply Qle_to_QleT'.
  rewrite Habsform.
  apply (Qle_trans (Qabs s * Qabs s * Qabs v
                    * Qinv ((1 + (u + s) * v) * (1 + u * u)))
                   (s * s * Qinv (1 - rho))
                   (Qinv (1 - rho) * (s * s))).
  - apply (Qmult_le_compat_nonneg (Qabs s * Qabs s * Qabs v) (s * s)
             (Qinv ((1 + (u + s) * v) * (1 + u * u))) (Qinv (1 - rho))).
    + split.
      * apply (Qmult_le_0_compat (Qabs s * Qabs s) (Qabs v)).
        -- apply (Qmult_le_0_compat (Qabs s) (Qabs s)); apply Qabs_nonneg.
        -- apply Qabs_nonneg.
      * apply (Qle_trans (Qabs s * Qabs s * Qabs v)
                         (Qabs s * Qabs s * 1) (s * s)).
        -- exact (QleT'_to_Qle _ _
                    (b3_qmult_le_l (Qabs v) 1 (Qabs s * Qabs s)
                       (Qmult_le_0_compat (Qabs s) (Qabs s)
                          (Qabs_nonneg s) (Qabs_nonneg s))
                       (QleT'_to_Qle _ _ Hv))).
        -- assert (E : Qabs s * Qabs s * 1 == s * s) by (rewrite Habss; ring).
           rewrite E. apply Qle_refl.
    + split.
      * apply Qlt_le_weak. apply Qinv_lt_0_compat. exact HposD.
      * exact Hinvbnd.
  - assert (E : s * s * Qinv (1 - rho) == Qinv (1 - rho) * (s * s)) by ring.
    rewrite E. apply Qle_refl.
Defined.

(* Additive re-association: a + (b + c) <= d1 + (d2 + d3) implies       *)
(* (a + b) + c <= d1 + d2 + d3. *)
Lemma abl9b_qplus_reassoc : forall a b c d1 d2 d3 : Q,
  QleT' (a + (b + c)) (d1 + (d2 + d3)) -> QleT' ((a + b) + c) (d1 + d2 + d3).
Proof.
  intros a b c d1 d2 d3 H.
  apply Qle_to_QleT'.
  apply (Qle_trans ((a + b) + c) (a + (b + c)) (d1 + d2 + d3)).
  - assert (E : (a + b) + c == a + (b + c)) by ring.
    rewrite E. apply Qle_refl.
  - apply (Qle_trans (a + (b + c)) (d1 + (d2 + d3)) (d1 + d2 + d3)).
    + exact (QleT'_to_Qle _ _ H).
    + assert (E : d1 + (d2 + d3) == d1 + d2 + d3) by ring.
      rewrite E. apply Qle_refl.
Defined.

(* Triangle helper: |A - B + R| <= |A| + |B| + |R| (two applications of *)
(* Qabs_triangle plus Qabs_opp adjustment). *)
Lemma abl9b_qabs3 : forall A B R : Q,
  QleT' (Qabs (A - B + R)) (Qabs A + Qabs B + Qabs R).
Proof.
  intros A B R.
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (A - B + R)) (Qabs (A - B) + Qabs R)
                   (Qabs A + Qabs B + Qabs R)).
  - apply Qabs_triangle.
  - apply Qplus_le_compat.
    + apply (Qle_trans (Qabs (A - B)) (Qabs A + Qabs (- B)) (Qabs A + Qabs B)).
      * exact (Qabs_triangle A (- B)).
      * apply Qplus_le_compat; [apply Qle_refl | ].
        assert (E : Qabs (- B) == Qabs B) by apply Qabs_opp.
        rewrite E. apply Qle_refl.
    + apply Qle_refl.
Defined.

(* ============================================================ *)
(* Main face: the point-shaped phi-chain step bound,                *)
(* rho-generic (the fully generic replacement of the                *)
(* two fixed inner boundaries rho := 1/2 and rw := 3/4):            *)
(*   u side: |u|, |u+s| <= rho < 1 and |s| <= (1-rho)/2              *)
(*   (b3rr_core_r consumed directly);                               *)
(*   w side: |w|, |w+dw| <= rw < 1 and |dw| <= (1-rw)/2 (same);     *)
(*   the slope-identity remainder R := s^2 v inv(D1 A) is joined    *)
(*   exactly by abl9b_dwinv_align plus abl9_slope_pt, and its       *)
(*   bound is inv(1-rho) * s^2 by abl9b_rem_bnd.  Downstream        *)
(*   instantiates rho := rho_m (the scaled inner boundary value)    *)
(*   and rw := 3/4 (the clamp-3/4 global certificate).              *)
(* ============================================================ *)
Lemma abl9b_phistep_rho :
  forall (rho rw u s v w dw : Q) (n : nat),
  QleT' 0 rho -> QltT rho 1 -> QleT' 0 rw -> QltT rw 1 ->
  QleT' (Qabs u) rho -> QleT' (Qabs (u + s)) rho ->
  QleT' (Qabs s) ((1#2) * (1 - rho)) ->
  QleT' (Qabs v) 1 ->
  QeqT w ((u - v) * Qinv (1 + u * v)) ->
  QeqT dw ((u + s - v) * Qinv (1 + (u + s) * v) - w) ->
  QleT' (Qabs w) rw -> QleT' (Qabs (w + dw)) rw ->
  QleT' (Qabs dw) ((1#2) * (1 - rw)) ->
  QleT' (Qabs (arctan_partial n (u + s) - arctan_partial n u
               - (arctan_partial n (w + dw) - arctan_partial n w)))
      (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
       + Qabs s * q_pow rho (2 * Datatypes.S n)
       + b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
       + Qabs dw * q_pow rw (2 * Datatypes.S n)
       + Qinv (1 - rho) * (s * s)).
Proof.
  intros rho rw u s v w dw n Hr0 Hr1 Hw0 Hw1 Hu Hus Hss Hv Hwe Hdwe Hwr Hwrp Hdwb.
  pose proof (QleT'_to_Qle _ _ Hr0) as Hr0'.
  pose proof (QltT_to_Qlt _ _ Hr1) as Hr1'.
  pose proof (QleT'_to_Qle _ _ Hw0) as Hw0'.
  pose proof (QltT_to_Qlt _ _ Hw1) as Hw1'.
  pose proof (QleT'_to_Qle _ _ Hu) as Hu'.
  pose proof (QleT'_to_Qle _ _ Hus) as Hus'.
  pose proof (QleT'_to_Qle _ _ Hss) as Hss'.
  pose proof (QleT'_to_Qle _ _ Hv) as Hv'.
  pose proof (QleT'_to_Qle _ _ Hwr) as Hwr'.
  pose proof (QleT'_to_Qle _ _ Hwrp) as Hwrp'.
  pose proof (QleT'_to_Qle _ _ Hdwb) as Hdwb'.
  assert (H1mr : Qlt 0 (1 - rho))
    by (apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1').
  assert (Hpos1 : Qlt 0 (1 + (u + s) * v)).
  { apply (Qlt_le_trans 0 (1 - rho) (1 + (u + s) * v)).
    - exact H1mr.
    - apply Qplus_le_compat;
        [apply Qle_refl |
         exact (QleT'_to_Qle _ _ (abl9b_q_mul_low rho (u + s) v Hus Hv))]. }
  assert (Hpos2 : Qlt 0 (1 + u * v)).
  { apply (Qlt_le_trans 0 (1 - rho) (1 + u * v)).
    - exact H1mr.
    - apply Qplus_le_compat;
        [apply Qle_refl |
         exact (QleT'_to_Qle _ _ (abl9b_q_mul_low rho u v Hu Hv))]. }
  assert (Hpos1T : QltT 0 (1 + (u + s) * v)) by (apply Qlt_to_QltT; exact Hpos1).
  assert (Hpos2T : QltT 0 (1 + u * v)) by (apply Qlt_to_QltT; exact Hpos2).
  pose proof (abl9_slope_pt u v s Hpos1T Hpos2T) as Hsp.
  pose proof (abl9b_dwinv_align u s v w dw Hpos1T Hpos2T Hwe Hdwe) as Halign.
  assert (Hsp2 : s * Qinv (1 + u * u) - dw * Qinv (1 + w * w)
                 == s * s * v * Qinv ((1 + (u + s) * v) * (1 + u * u))).
  { rewrite (qeqT_imp_qeq _ _ Halign).
    assert (E : s * Qinv (1 + u * u)
                - (s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v))
                   * ((1 + u * v) * (1 + u * v)
                      * Qinv ((1 + u * u) * (1 + v * v))))
                == s * Qinv (1 + u * u)
                + - (s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v))
                     * ((1 + u * v) * (1 + u * v)
                        * Qinv ((1 + u * u) * (1 + v * v))))) by ring.
    rewrite E. exact (qeqT_imp_qeq _ _ Hsp). }
  assert (Hdec : arctan_partial n (u + s) - arctan_partial n u
                 - (arctan_partial n (w + dw) - arctan_partial n w)
                 == (arctan_partial n (u + s) - arctan_partial n u
                     - s * Qinv (1 + u * u))
                    - (arctan_partial n (w + dw) - arctan_partial n w
                       - dw * Qinv (1 + w * w))
                    + (s * Qinv (1 + u * u) - dw * Qinv (1 + w * w)))
    by ring.
  assert (Htri : Qle (Qabs (arctan_partial n (u + s) - arctan_partial n u
                              - (arctan_partial n (w + dw)
                                 - arctan_partial n w)))
                     (Qabs (arctan_partial n (u + s) - arctan_partial n u
                            - s * Qinv (1 + u * u))
                      + Qabs (arctan_partial n (w + dw)
                              - arctan_partial n w
                              - dw * Qinv (1 + w * w))
                      + Qabs (s * s * v
                              * Qinv ((1 + (u + s) * v) * (1 + u * u))))).
  { rewrite Hdec. rewrite Hsp2.
    exact (QleT'_to_Qle _ _
             (abl9b_qabs3
                (arctan_partial n (u + s) - arctan_partial n u
                 - s * Qinv (1 + u * u))
                (arctan_partial n (w + dw) - arctan_partial n w
                 - dw * Qinv (1 + w * w))
                (s * s * v * Qinv ((1 + (u + s) * v) * (1 + u * u))))). }
  pose proof (QleT'_to_Qle _ _
           (b3rr_core_r n u s rho Hr0' Hr1' Hu' Hss')) as Hb1.
  pose proof (QleT'_to_Qle _ _
           (b3rr_core_r n w dw rw Hw0' Hw1' Hwr' Hdwb')) as Hb2.
  pose proof (QleT'_to_Qle _ _
           (abl9b_rem_bnd rho u s v Hr0 Hr1 Hu Hus Hv)) as Hrem.
  apply Qle_to_QleT'.
  apply (Qle_trans
           (Qabs (arctan_partial n (u + s) - arctan_partial n u
                  - (arctan_partial n (w + dw) - arctan_partial n w)))
           (Qabs (arctan_partial n (u + s) - arctan_partial n u
                  - s * Qinv (1 + u * u))
            + Qabs (arctan_partial n (w + dw) - arctan_partial n w
                    - dw * Qinv (1 + w * w))
            + Qabs (s * s * v
                    * Qinv ((1 + (u + s) * v) * (1 + u * u))))
           (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
            + Qabs s * q_pow rho (2 * Datatypes.S n)
            + b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
            + Qabs dw * q_pow rw (2 * Datatypes.S n)
            + Qinv (1 - rho) * (s * s))).
  - exact Htri.
  - apply (Qle_trans
             (Qabs (arctan_partial n (u + s) - arctan_partial n u
                    - s * Qinv (1 + u * u))
              + Qabs (arctan_partial n (w + dw) - arctan_partial n w
                      - dw * Qinv (1 + w * w))
              + Qabs (s * s * v
                      * Qinv ((1 + (u + s) * v) * (1 + u * u))))
             (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
              + Qabs s * q_pow rho (2 * Datatypes.S n)
              + (b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
                 + Qabs dw * q_pow rw (2 * Datatypes.S n)
                 + Qinv (1 - rho) * (s * s)))
             (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
              + Qabs s * q_pow rho (2 * Datatypes.S n)
              + b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
              + Qabs dw * q_pow rw (2 * Datatypes.S n)
              + Qinv (1 - rho) * (s * s))).
    + (* middle pair: right-associated middle sum <= right-associated tail *)
      assert (Hpair : Qabs (arctan_partial n (u + s) - arctan_partial n u
                            - s * Qinv (1 + u * u))
                      + (Qabs (arctan_partial n (w + dw)
                               - arctan_partial n w
                               - dw * Qinv (1 + w * w))
                        + Qabs (s * s * v
                                * Qinv ((1 + (u + s) * v) * (1 + u * u))))
                      <= b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
                         + Qabs s * q_pow rho (2 * Datatypes.S n)
                         + (b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
                            + Qabs dw * q_pow rw (2 * Datatypes.S n)
                            + Qinv (1 - rho) * (s * s))).
      { apply Qplus_le_compat.
        - exact Hb1.
        - apply Qplus_le_compat; [exact Hb2 | exact Hrem]. }
      apply (Qle_trans
               (Qabs (arctan_partial n (u + s) - arctan_partial n u
                      - s * Qinv (1 + u * u))
                + Qabs (arctan_partial n (w + dw) - arctan_partial n w
                        - dw * Qinv (1 + w * w))
                + Qabs (s * s * v
                        * Qinv ((1 + (u + s) * v) * (1 + u * u))))
               (Qabs (arctan_partial n (u + s) - arctan_partial n u
                      - s * Qinv (1 + u * u))
                + (Qabs (arctan_partial n (w + dw) - arctan_partial n w
                         - dw * Qinv (1 + w * w))
                  + Qabs (s * s * v
                          * Qinv ((1 + (u + s) * v) * (1 + u * u)))))
               (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
                + Qabs s * q_pow rho (2 * Datatypes.S n)
                + (b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
                   + Qabs dw * q_pow rw (2 * Datatypes.S n)
                   + Qinv (1 - rho) * (s * s)))).
      * assert (E : Qabs (arctan_partial n (u + s) - arctan_partial n u
                         - s * Qinv (1 + u * u))
                    + Qabs (arctan_partial n (w + dw) - arctan_partial n w
                            - dw * Qinv (1 + w * w))
                    + Qabs (s * s * v
                            * Qinv ((1 + (u + s) * v) * (1 + u * u)))
                    == Qabs (arctan_partial n (u + s) - arctan_partial n u
                             - s * Qinv (1 + u * u))
                    + (Qabs (arctan_partial n (w + dw)
                             - arctan_partial n w
                             - dw * Qinv (1 + w * w))
                      + Qabs (s * s * v
                              * Qinv ((1 + (u + s) * v) * (1 + u * u)))))
          by ring.
        rewrite E. apply Qle_refl.
      * exact Hpair.
    + assert (E : b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
                  + Qabs s * q_pow rho (2 * Datatypes.S n)
                  + (b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
                     + Qabs dw * q_pow rw (2 * Datatypes.S n)
                     + Qinv (1 - rho) * (s * s))
                  == b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
                  + Qabs s * q_pow rho (2 * Datatypes.S n)
                  + b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
                  + Qabs dw * q_pow rw (2 * Datatypes.S n)
                  + Qinv (1 - rho) * (s * s)) by ring.
      rewrite E. apply Qle_refl.
Defined.

(* ============================================================ *)
(* Final audit: assumption audit, one line per theorem face        *)
(* ============================================================ *)
Print Assumptions abl9b_zpos_succ.
Print Assumptions abl9b_zpos_twice.
Print Assumptions abl9b_qmax_mono.
Print Assumptions abl9b_qmax_mono2.
Print Assumptions abl9b_qmin_mono.
Print Assumptions abl9b_qmin_mono2.
Print Assumptions abl9b_qminus_le.
Print Assumptions abl9b_q_self_plus_le.
Print Assumptions abl9b_q_abs_minus.
Print Assumptions abl9b_q_abs_sq.
Print Assumptions abl9b_ksc_parts.
Print Assumptions abl9b_rhom_parts.
Print Assumptions abl9b_q0_parts.
Print Assumptions abl9b_q1_parts.
Print Assumptions abl9b_ksc0.
Print Assumptions abl9b_ksc1.
Print Assumptions abl9b_rhom0.
Print Assumptions abl9b_rhom_lt1.
Print Assumptions abl9b_ksc_le_rhom.
Print Assumptions abl9b_ksc_sq_lt1.
Print Assumptions abl9b_q_clamp34_bnd.
Print Assumptions abl9b_q_clamp34_id.
Print Assumptions abl9b_q_clamp_le_add.
Print Assumptions abl9b_q_clamp_lip.
Print Assumptions abl9b_w_clamp34_dom.
Print Assumptions abl9b_wc34_id_pt.
Print Assumptions abl9b_wc34_w_real_eq.
Print Assumptions abl9b_xsc_proj.
Print Assumptions abl9b_sca_path_q.
Print Assumptions abl9b_sca_path_bnd.
Print Assumptions abl9b_sca_Hu.
Print Assumptions abl9b_sca_Huh.
Print Assumptions abl9b_sca_Hh4.
Print Assumptions abl9b_D_sca_q.
Print Assumptions abl9b_sca_Hd.
Print Assumptions abl9b_q_mul_low.
Print Assumptions abl9b_dwinv_align.
Print Assumptions abl9b_rem_bnd.
Print Assumptions abl9b_qplus_reassoc.
Print Assumptions abl9b_qabs3.
Print Assumptions abl9b_phistep_rho.
