(* ========================================================================= *)
(* Module   : abl_arctan_diff_41                                            *)
(* Mission. Equal-step chain estimates over the one-step criterion          *)
(*    abl9_const_crit (abl_arctan_diff_20).  Part A: the rational step      *)
(*    index qs (qs 0 = 0, qs (S i) = qs i + 1 by definition) with positivity*)
(*    qs_pos, the Z-bridge qs_Z, positivity of (Z.of_nat N # 1), and the    *)
(*    budget pin eps/(2N) > 0.  Part B: the strictness pair 0 < |x| + 1 and *)
(*    |x| < |x| + 1, a per-step delta witness that always applies.  Part C: *)
(*    the iterate nodes abl9_walk, the telescoping combiners nchain_eq and  *)
(*    nchain_walk, and the chain criterion nchain_crit: a uniform one-step  *)
(*    increment estimate forces real_eq at the endpoints.  Part D: the h/z  *)
(*    subdivision pieces hN_step, hN_node, walk_hN, hN_node_top, hN_lt_delta.*)
(* Dependencies. S01_BaseRing (Id/NatLe/And/Not), S02_CauchyComplete (Real, *)
(*    real_eq/real_lt/real_le, QltT/QleT'/QeqT and the qeq bridges),        *)
(*    S03_QExp (real_abs, real_abs_proj), S07_RealSetoidExpLog              *)
(*    (RealSetoid.real_eq_plus_compat), abl_arctan_diff_20 (abl9_const_crit,*)
(*    abl9_QltT_transfer_r); Stdlib QArith/ZArith/Arith/Setoid/Morphisms/Lia.*)
(* References. abl_arctan_diff_19/20 of this development: the uniform       *)
(*    derivative estimate abl9_atan_deriv_uniform and the small-span        *)
(*    constant criterion abl9_const_crit, applied per chain step here.      *)
(* Constructivity. Statement faces are entirely Set-carried: the order and  *)
(*    equality predicates use the decidable QltT/QeqT/QleT' carriers, the   *)
(*    real faces use real_lt/real_le/real_eq (the landed S02 sigT forms on  *)
(*    QltT), index conditions use NatLe; no Prop statement survives on the  *)
(*    statement face and none enters a sigT position.  All items are        *)
(*    transparent (Defined); proof bodies use constructive Q arithmetic     *)
(*    (ring/field/lia); zero axioms, zero admits, no pins.                  *)
(* Build. rocq c -native-compiler no -q -Q ConstructiveWorld_Live ""        *)
(*    abl_arctan_diff_41.v with the development root as the sole -Q root.  *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import abl_arctan_diff_20.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
               Arith.Arith.
From Stdlib Require Import Setoid Morphisms Lia.

(* ============================================================ *)
(* Part A: Q-layer subdivision arithmetic.                          *)
(* ============================================================ *)

(* The equal-distance step-index sequence: qs i = i, with the successor    *)
(* step definitional so chain nodes never need a Z.of_nat rewrite.         *)
Fixpoint qs (i : nat) : Q :=
  match i with
  | O => 0
  | Datatypes.S j => qs j + (1 # 1)
  end.

Lemma abl9_qs_pos : forall K : nat, NatLe 1 K -> QltT 0 (qs K).
Proof.
  induction K as [| m IHm].
  - intros H. unfold NatLe in H. cbn [Nat.leb] in H. inversion H.
  - intros _. destruct m as [| j].
    + cbn [qs]. cbn [qs]. apply Qlt_to_QltT. unfold Qlt. simpl. lia.
    + cbn [qs].
      assert (Hltj : QltT 0 (qs (Datatypes.S j)))
        by (apply IHm; apply NatLe_lift; lia).
      apply Qlt_to_QltT.
      apply (Qlt_le_trans 0 (qs (Datatypes.S j)) (qs (Datatypes.S j) + (1 # 1))%Q).
      * apply QltT_to_Qlt. exact Hltj.
      * apply (Qle_trans (qs (Datatypes.S j)) (qs (Datatypes.S j) + 0)
                         (qs (Datatypes.S j) + (1 # 1))).
        -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
        -- apply Qplus_le_compat. apply Qle_refl. unfold Qle. simpl. lia.
Defined.

(* Z-bridge for taking indices from an assembly site. *)
Lemma abl9_qs_Z : forall n : nat, QeqT (qs n) (Z.of_nat n # 1)%Q.
Proof.
  induction n as [| m IHm].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [qs].
    apply (Qeq_trans _ ((Z.of_nat m # 1)%Q + (1 # 1))%Q).
    + setoid_rewrite (qeqT_imp_qeq _ _ IHm). reflexivity.
    + replace (Z.of_nat (Datatypes.S m)) with (Z.of_nat m + 1)%Z by lia.
      unfold Qeq. cbn [Qnum Qden Qplus Qmult]. lia.
Defined.

(* Positivity of the subdivision denominator N in Q form. *)
Lemma abl9_zN_pos : forall N : nat, NatLe 1 N -> QltT 0 (Z.of_nat N # 1)%Q.
Proof.
  intros N HN. apply NatLe_drop in HN.
  apply Qlt_to_QltT. unfold Qlt. simpl. lia.
Defined.

(* The eps/(2N) budget stays positive. *)
Lemma abl9_eps_2N_pos : forall (e : Q) (N : nat),
  QltT 0 e -> NatLe 1 N -> QltT 0 (e / (2 * (Z.of_nat N # 1))%Q).
Proof.
  intros e N He HN.
  apply Qlt_to_QltT. apply Qlt_shift_div_l.
  - apply Qmult_lt_0_compat.
    + unfold Qlt. simpl. lia.
    + apply QltT_to_Qlt. apply abl9_zN_pos. exact HN.
  - apply (Qle_lt_trans (0 * (2 * (Z.of_nat N # 1))%Q) 0 e).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    + apply QltT_to_Qlt. exact He.
Defined.

(* ============================================================ *)
(* Part B: real-layer subdivision strictness, the two |x| vs |x|+1      *)
(* facts that make |step| + 1 a per-step delta witness for free.        *)
(* ============================================================ *)

Lemma abl9_abs_plus_one_pos : forall x : Real,
  real_lt real_zero (real_plus (real_abs x) real_one).
Proof.
  intros x.
  exists (1 # 2)%Q. split.
  - apply Qlt_to_QltT. reflexivity.
  - exists 0%nat. intros n Hn.
    apply Qlt_to_QltT.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_abs x) real_one n)).
    rewrite (qeqT_imp_qeq _ _ (real_abs_proj x n)).
    cbn [projT1 real_one]. cbn [projT1 real_zero].
    apply (Qlt_le_trans (1 # 2)%Q 1 (Qabs (projT1 x n) + 1 - 0)%Q).
    + reflexivity.
    + apply (Qle_trans 1 (1 + Qabs (projT1 x n)) (Qabs (projT1 x n) + 1 - 0)%Q).
      * apply (Qle_trans 1 (1 + 0) (1 + Qabs (projT1 x n))).
        -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
        -- apply Qplus_le_compat. apply Qle_refl. apply Qabs_nonneg.
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

Lemma abl9_abs_lt_plus_one : forall x : Real,
  real_lt (real_abs x) (real_plus (real_abs x) real_one).
Proof.
  intros x.
  exists (1 # 2)%Q. split.
  - apply Qlt_to_QltT. reflexivity.
  - exists 0%nat. intros n Hn.
    apply Qlt_to_QltT.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_abs x) real_one n)).
    rewrite (qeqT_imp_qeq _ _ (real_abs_proj x n)).
    cbn [projT1 real_one]. cbn [projT1 real_zero].
    apply (Qlt_le_trans (1 # 2)%Q 1
             (Qabs (projT1 x n) + 1 - Qabs (projT1 x n))%Q).
    + reflexivity.
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

(* ============================================================ *)
(* Part C: chain composition (telescoping).                             *)
(* ============================================================ *)

(* Equal-step iterate nodes: t_0 := base, t_{S i} := t_i + step, defined  *)
(* by iterated addition so a one-step conclusion about phi (t_i + step)   *)
(* converts to phi (t_{S i}) by iota, with no well-definedness premise.   *)
Fixpoint abl9_walk (base step : Real) (i : nat) : Real :=
  match i with
  | O => base
  | Datatypes.S j => real_plus (abl9_walk base step j) step
  end.

(* Abstract telescoping combiner: per-step real_eq to endpoint real_eq. *)
Lemma abl9_nchain_eq : forall (phi : Real -> Real) (t : nat -> Real) (N : nat),
  (forall i : nat, NatLe (Datatypes.S i) N ->
     real_eq (phi (t (Datatypes.S i))) (phi (t i))) ->
  real_eq (phi (t N)) (phi (t 0%nat)).
Proof.
  intros phi t N Hstep.
  assert (Hmain : forall k : nat, NatLe k N -> real_eq (phi (t k)) (phi (t 0%nat))).
  { induction k as [| j IHj].
    - intros _. apply real_eq_refl.
    - intros Hj.
      apply (real_eq_trans (phi (t (Datatypes.S j))) (phi (t j)) (phi (t 0%nat))).
      + apply Hstep. exact Hj.
      + apply IHj. apply NatLe_drop in Hj. apply NatLe_lift. lia. }
  apply (Hmain N). apply NatLe_refl.
Defined.

(* The walk instance. *)
Lemma abl9_nchain_walk : forall (phi : Real -> Real) (base step : Real) (N : nat),
  (forall i : nat, NatLe (Datatypes.S i) N ->
     real_eq (phi (abl9_walk base step (Datatypes.S i)))
             (phi (abl9_walk base step i))) ->
  real_eq (phi (abl9_walk base step N)) (phi (abl9_walk base step 0%nat)).
Proof.
  intros phi base step N H.
  apply (abl9_nchain_eq phi (abl9_walk base step) N).
  exact H.
Defined.

(* Main criterion: a uniform one-step increment estimate along the nodes  *)
(* forces the endpoint real_eq.  Each step consumes abl9_const_crit with  *)
(* delta := |step| + 1 (always valid by Part B), so the chain itself      *)
(* closes on real_eq transitivity alone.                                  *)
Lemma abl9_nchain_crit : forall (phi : Real -> Real) (base step : Real) (N : nat),
  (forall i : nat, NatLe (Datatypes.S i) N ->
     forall (eps eps' : Real), real_lt real_zero eps -> real_lt real_zero eps' ->
       real_le (real_abs (real_plus (phi (abl9_walk base step (Datatypes.S i)))
                                    (real_opp (phi (abl9_walk base step i)))))
               (real_plus (real_mult eps (real_abs step)) eps')) ->
  real_eq (phi (abl9_walk base step N)) (phi (abl9_walk base step 0%nat)).
Proof.
  intros phi base step N H.
  apply abl9_nchain_walk. intros i Hi.
  apply (abl9_const_crit phi (abl9_walk base step i) step
           (real_plus (real_abs step) real_one)).
  - apply abl9_abs_plus_one_pos.
  - apply abl9_abs_lt_plus_one.
  - intros eps eps' Heps Heps'.
    exact (H i Hi eps eps' Heps Heps').
Defined.

(* ============================================================ *)
(* Part D: the h/z subdivision family (z supplied by the assembly site). *)
(* ============================================================ *)

(* The h/z step term: (1/z) * h. *)
Definition abl9_hN_step (h : Real) (z : Q) : Real :=
  real_mult (real_const ((1 # 1) / z)%Q) h.

(* The scaled node: base + (qs i / z) * h. *)
Definition abl9_hN_node (base h : Real) (z : Q) (i : nat) : Real :=
  real_plus base (real_mult (real_const ((qs i / z)%Q)) h).

(* Iterate form equals scaled form, pointwise field arithmetic. *)
Lemma abl9_walk_hN : forall (base h : Real) (z : Q), Not (QeqT z 0) ->
  forall i : nat,
  real_eq (abl9_walk base (abl9_hN_step h z) i) (abl9_hN_node base h z i).
Proof.
  intros base h z Hz i.
  assert (Hzq : ~ (z == 0)%Q).
  { intros H0. destruct (Hz (qeq_imp_qeqT z 0 H0)). }
  induction i as [| j IHj].
  - apply real_eq_of_zero_diff. intros n. apply qeq_imp_qeqT.
    cbn [abl9_walk abl9_hN_node].
    rewrite (qeqT_imp_qeq _ _
      (real_plus_proj base (real_mult (real_const ((qs 0 / z)%Q)) h) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const ((qs 0 / z)%Q)) h n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj ((qs 0 / z)%Q) n)).
    assert (H0 : (qs 0 / z)%Q == 0) by (cbn [qs]; unfold Qdiv; apply Qmult_0_l).
    setoid_rewrite H0.
    ring.
  - apply (real_eq_trans
             (abl9_walk base (abl9_hN_step h z) (Datatypes.S j))
             (real_plus (abl9_hN_node base h z j) (abl9_hN_step h z))
             (abl9_hN_node base h z (Datatypes.S j))).
    + apply (real_eq_trans
               (abl9_walk base (abl9_hN_step h z) (Datatypes.S j))
               (real_plus (abl9_walk base (abl9_hN_step h z) j) (abl9_hN_step h z))
               (real_plus (abl9_hN_node base h z j) (abl9_hN_step h z))).
      * apply real_eq_refl.
      * apply RealSetoid.real_eq_plus_compat.
        -- exact IHj.
        -- apply real_eq_refl.
    + apply real_eq_of_zero_diff. intros n. apply qeq_imp_qeqT.
      unfold abl9_hN_node, abl9_hN_step.
      rewrite (qeqT_imp_qeq _ _
        (real_plus_proj
          (real_plus base (real_mult (real_const ((qs j / z)%Q)) h))
          (real_mult (real_const (((1 # 1) / z)%Q)) h) n)).
      rewrite (qeqT_imp_qeq _ _
        (real_plus_proj base (real_mult (real_const ((qs j / z)%Q)) h) n)).
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const ((qs j / z)%Q)) h n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj ((qs j / z)%Q) n)).
      rewrite (qeqT_imp_qeq _ _
        (real_mult_proj (real_const (((1 # 1) / z)%Q)) h n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj (((1 # 1) / z)%Q) n)).
      rewrite (qeqT_imp_qeq _ _
        (real_plus_proj base
          (real_mult (real_const ((qs (Datatypes.S j) / z)%Q)) h) n)).
      rewrite (qeqT_imp_qeq _ _
        (real_mult_proj (real_const ((qs (Datatypes.S j) / z)%Q)) h n)).
      rewrite (qeqT_imp_qeq _ _
        (real_const_proj ((qs (Datatypes.S j) / z)%Q) n)).
      cbn [qs].
      field. exact Hzq.
Defined.

(* Endpoint normalization: node(base, h, qs K, K) == base + h (the        *)
(* z := qs K instance, since qs K / qs K == 1).                           *)
Lemma abl9_hN_node_top : forall (base h : Real) (K : nat), NatLe 1 K ->
  real_eq (abl9_hN_node base h (qs K) K) (real_plus base h).
Proof.
  intros base h K HK.
  assert (Hzq : ~ (qs K == 0)%Q).
  { intros H0.
    assert (Hlt : Qlt 0 (qs K)) by (apply QltT_to_Qlt; apply abl9_qs_pos; exact HK).
    assert (Hle : Qle (qs K) 0)
      by (apply QleT'_to_Qle; apply qeq_imp_qle; apply qeq_imp_qeqT; exact H0).
    exact (Qlt_not_le 0 (qs K) Hlt Hle). }
  apply real_eq_of_zero_diff. intros n. apply qeq_imp_qeqT.
  unfold abl9_hN_node.
  rewrite (qeqT_imp_qeq _ _
    (real_plus_proj base (real_mult (real_const ((qs K / qs K)%Q)) h) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const ((qs K / qs K)%Q)) h n)).
  rewrite (qeqT_imp_qeq _ _ (real_const_proj ((qs K / qs K)%Q) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj base h n)).
  assert (E : (qs K / qs K)%Q == 1) by (field; exact Hzq).
  setoid_rewrite E. ring.
Defined.

(* Subdivision span validity: |h| < z * delta gives |h/z| < delta. *)
Lemma abl9_hN_lt_delta : forall (h delta : Real) (z : Q), QltT 0 z ->
  real_lt (real_abs h) (real_mult (real_const z) delta) ->
  real_lt (real_abs (abl9_hN_step h z)) delta.
Proof.
  intros h delta z Hz Hlt.
  assert (Hz0 : ~ (z == 0)%Q).
  { intros H0.
    assert (Hltz : Qlt 0 z) by (apply QltT_to_Qlt; exact Hz).
    assert (Hle : Qle z 0)
      by (apply QleT'_to_Qle; apply qeq_imp_qle; apply qeq_imp_qeqT; exact H0).
    exact (Qlt_not_le 0 z Hltz Hle). }
  assert (HzN0 : Qlt 0 ((1 # 1) / z)%Q).
  { unfold Qdiv. apply Qmult_lt_0_compat.
    - unfold Qlt. simpl. lia.
    - apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact Hz. }
  destruct Hlt as [q [Hq0 [M HM]]].
  exists (q * ((1 # 1) / z))%Q. split.
  - apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    + apply QltT_to_Qlt. exact Hq0.
    + exact HzN0.
  - exists M. intros n Hn.
    apply Qlt_to_QltT.
    assert (HabsN : projT1 (real_abs (abl9_hN_step h z)) n
                    == ((1 # 1) / z)%Q * Qabs (projT1 h n)).
    { rewrite (qeqT_imp_qeq _ _ (real_abs_proj (abl9_hN_step h z) n)).
      unfold abl9_hN_step.
      rewrite (qeqT_imp_qeq _ _
        (real_mult_proj (real_const (((1 # 1) / z)%Q)) h n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj (((1 # 1) / z)%Q) n)).
      rewrite Qabs_Qmult.
      assert (E1 : Qabs (((1 # 1) / z)%Q) == ((1 # 1) / z)%Q)
        by (apply Qabs_pos; apply Qlt_le_weak; exact HzN0).
      rewrite E1. reflexivity. }
    assert (Hmp : projT1 (real_mult (real_const z) delta) n - projT1 (real_abs h) n
                  == z * projT1 delta n - Qabs (projT1 h n)).
    { rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const z) delta n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj z n)).
      rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)).
      reflexivity. }
    assert (HM' : QltT q (z * projT1 delta n - Qabs (projT1 h n))).
    { apply (abl9_QltT_transfer_r q
               (projT1 (real_mult (real_const z) delta) n - projT1 (real_abs h) n)).
      - exact Hmp.
      - exact (HM n Hn). }
    setoid_rewrite HabsN.
    apply (proj1 (Qmult_lt_r (q * ((1 # 1) / z))%Q
             (projT1 delta n - ((1 # 1) / z)%Q * Qabs (projT1 h n))
             z (QltT_to_Qlt 0 z Hz))).
    + assert (EA : (q * ((1 # 1) / z))%Q * z == q) by (field; exact Hz0).
      assert (EB : (projT1 delta n - ((1 # 1) / z)%Q * Qabs (projT1 h n)) * z
                   == z * projT1 delta n - Qabs (projT1 h n))
        by (field; exact Hz0).
      setoid_rewrite EA. setoid_rewrite EB.
      exact (QltT_to_Qlt q (z * projT1 delta n - Qabs (projT1 h n)) HM').
Defined.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per theorem of this piece.    *)
(* ============================================================ *)
Print Assumptions abl9_qs_pos.
Print Assumptions abl9_qs_Z.
Print Assumptions abl9_zN_pos.
Print Assumptions abl9_eps_2N_pos.
Print Assumptions abl9_abs_plus_one_pos.
Print Assumptions abl9_abs_lt_plus_one.
Print Assumptions abl9_nchain_eq.
Print Assumptions abl9_nchain_walk.
Print Assumptions abl9_nchain_crit.
Print Assumptions abl9_walk_hN.
Print Assumptions abl9_hN_node_top.
Print Assumptions abl9_hN_lt_delta.
