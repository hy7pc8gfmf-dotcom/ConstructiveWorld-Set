(* ========================================================================= *)
(* Module   : abl_sqrtf_tail                                                *)
(* Mission. Closing segments of the sqrt(2) Newton convergence chain on a   *)
(*   200-segment grid: per-segment slack certificates and the tail bound    *)
(*   for the Newton iterates beyond the grid.                               *)
(* Dependencies. S01_BaseRing (Id, Set-layer identity type);               *)
(*   S02_CauchyComplete (QltT/QleT'/QeqT faces, bridges, Qsquare_nonneg);  *)
(*   S13_NLiveAudit (qle_congr_l/r); Stdlib QArith (Qabs/Qring/Qfield),    *)
(*   Arith, ZArith, Lia.                                                   *)
(* References. Newton recurrence z_{n+1} = (z_n + 2/z_n)/2, slack          *)
(*   s(y) = (y - 2/y)/2; telescoping g(y) = y - s(y); contraction          *)
(*   2 g(y) s(g(y)) == s(y)^2; Cauchy via doubling-power witnesses.        *)
(* Constructivity. Statement faces are decidable Set forms (QltT/QleT'/    *)
(*   QeqT); the sigT carrier embeds only nat-order hypotheses (N <= m),    *)
(*   and no Prop predicate is nested in any Set carrier. Conclusion faces  *)
(*   are Set-carried and extractable; proof bodies use constructive Prop   *)
(*   order reasoning only (no classical logic). Everything ends            *)
(*   transparently (no Qed: no Prop-faced statement in this piece);        *)
(*   vm_compute only on concrete numeric pins. Zero axioms, zero admits.   *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""              *)
(*   abl_sqrtf_tail.v (own directory as workdir).                          *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith ZArith.ZArith Lia.
From Stdlib Require Import QArith.Qring QArith.Qfield.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S13_NLiveAudit.

(* ============================================================ *)
(* Section 0: literal order atoms and the positivity toolkit.    *)
(* ============================================================ *)

Lemma sft_q_0_lt_1 : QltT 0 1.
Proof. apply Qlt_to_QltT. unfold Qlt. apply Z.ltb_lt. cbn [Qnum Qden]. lia. Defined.

Lemma sft_q_0_lt_2 : QltT 0 2.
Proof. apply Qlt_to_QltT. unfold Qlt. apply Z.ltb_lt. cbn [Qnum Qden]. lia. Defined.

Lemma sft_q_0_lt_half : QltT 0 (1#2)%Q.
Proof. apply Qlt_to_QltT. unfold Qlt. apply Z.ltb_lt. cbn [Qnum Qden]. lia. Defined.

Lemma sft_q_0_lt_3 : QltT 0 3.
Proof. apply Qlt_to_QltT. unfold Qlt. apply Z.ltb_lt. cbn [Qnum Qden]. lia. Defined.

Lemma sft_q_double : forall b : Q, QeqT (b + b) (2 * b).
Proof. intro b. apply qeq_imp_qeqT. ring. Defined.

Lemma sft_q_plus_pos : forall u v : Q, QltT 0 u -> QltT 0 v -> QltT 0 (u + v).
Proof.
  intros u v Hu Hv.
  pose proof (QltT_to_Qlt 0 u Hu) as HuP.
  pose proof (QltT_to_Qlt 0 v Hv) as HvP.
  apply Qlt_to_QltT.
  apply (Qlt_le_trans 0 u (u + v) HuP).
  apply (QleT'_to_Qle u (u + v)).
  apply (qle_congr_l (u + 0) u (u + v)).
  - apply Qplus_0_r.
  - apply (Qplus_le_compat u u 0 v).
    + apply Qle_refl.
    + exact (Qlt_le_weak 0 v HvP).
Defined.

Lemma sft_q_inv_pos0 : forall q : Q, QltT 0 q -> QltT 0 (/ q).
Proof.
  intros q Hq.
  pose proof (QltT_to_Qlt 0 q Hq) as HqP.
  pose proof (QltT_to_Qlt 0 1 sft_q_0_lt_1) as H01.
  apply Qlt_to_QltT.
  destruct (Qlt_le_dec 0 (/ q)) as [H | H].
  - exact H.
  - exfalso.
    assert (Hq0 : ~ (q == 0)) by (intro Hc; apply (Qlt_not_eq 0 q HqP); symmetry; exact Hc).
    assert (Hstep : Qle ((/ q) * q) (0 * q)).
    { apply (Qmult_le_compat_r (/ q) 0 q).
      - exact H.
      - exact (Qlt_le_weak 0 q HqP). }
    assert (H1 : Qeq ((/ q) * q) 1).
    { rewrite (Qmult_comm (/ q) q). apply Qmult_inv_r. exact Hq0. }
    assert (H2 : Qeq (0 * q) 0) by apply Qmult_0_l.
    assert (Hfinal : Qle 1 0).
    { apply (QleT'_to_Qle 1 0).
      apply (qle_congr_r 1 (0 * q) 0).
      - exact H2.
      - exact (QleT'_to_Qle 1 (0 * q) (qle_congr_l ((/ q) * q) 1 (0 * q) H1 Hstep)). }
    exact (Qlt_irrefl 0 (Qlt_le_trans 0 1 0 H01 Hfinal)).
Defined.

Lemma sft_q_div_pos : forall u q : Q, QltT 0 u -> QltT 0 q -> QltT 0 (u / q).
Proof.
  intros u q Hu Hq.
  pose proof (QltT_to_Qlt 0 u Hu) as HuP.
  pose proof (QltT_to_Qlt 0 (/ q) (sft_q_inv_pos0 q Hq)) as Hi.
  apply Qlt_to_QltT.
  unfold Qdiv.
  pose proof (Qmult_lt_compat_r 0 u (/ q) Hi HuP) as Hlt.
  rewrite Qmult_0_l in Hlt. exact Hlt.
Defined.

Lemma sft_q_le_cancel_pos : forall x y c : Q, QltT 0 c -> QleT' (x * c) (y * c) -> QleT' x y.
Proof.
  intros x y c Hc H.
  pose proof (QltT_to_Qlt 0 c Hc) as HcP.
  pose proof (QleT'_to_Qle (x * c) (y * c) H) as HP.
  destruct (Qlt_le_dec x y) as [Hlt | Hle].
  - exact (qltT_leT' x y (Qlt_to_QltT x y Hlt)).
  - assert (Hyc : Qle (y * c) (x * c)) by (apply (Qmult_le_compat_r y x c Hle (Qlt_le_weak 0 c HcP))).
    assert (Heq : Qeq (x * c) (y * c)) by (apply Qle_antisym; assumption).
    assert (Hc0 : ~ (c == 0)) by (intro Hcc; apply (Qlt_not_eq 0 c HcP); symmetry; exact Hcc).
    assert (Hxy : Qeq x y).
    { transitivity ((x * c) * (/ c)).
      - rewrite <- Qmult_assoc. rewrite Qmult_inv_r by exact Hc0.
        symmetry. apply Qmult_1_r.
      - rewrite Heq.
        transitivity (y).
        + rewrite <- Qmult_assoc. rewrite Qmult_inv_r by exact Hc0.
          apply Qmult_1_r.
        + apply Qeq_refl. }
    apply (qle_congr_l y x y).
    + apply Qeq_sym. exact Hxy.
    + apply Qle_refl.
Defined.

Lemma sft_q_eq_mul_r : forall x y d : Q, QltT 0 d -> QeqT (x * d) (y * d) -> QeqT x y.
Proof.
  intros x y d Hd H.
  pose proof (QltT_to_Qlt 0 d Hd) as HdP.
  pose proof (qeqT_imp_qeq (x * d) (y * d) H) as HP.
  assert (Hd0 : ~ (d == 0)) by (intro Hc; apply (Qlt_not_eq 0 d HdP); symmetry; exact Hc).
  apply qeq_imp_qeqT.
  transitivity ((x * d) * (/ d)).
  - rewrite <- Qmult_assoc. rewrite Qmult_inv_r by exact Hd0.
    symmetry. apply Qmult_1_r.
  - rewrite HP. rewrite <- Qmult_assoc.
    rewrite Qmult_inv_r by exact Hd0.
    apply Qmult_1_r.
Defined.

Lemma sft_q_quot_mul_cancel : forall u v : Q, QltT 0 v -> QeqT ((u / v) * v) u.
Proof.
  intros u v Hv.
  pose proof (QltT_to_Qlt 0 v Hv) as HvP.
  assert (Hv0 : ~ (v == 0)) by (intro Hc; apply (Qlt_not_eq 0 v HvP); symmetry; exact Hc).
  apply qeq_imp_qeqT.
  unfold Qdiv. rewrite <- Qmult_assoc.
  rewrite (Qmult_comm (/ v) v). rewrite Qmult_inv_r by exact Hv0.
  apply Qmult_1_r.
Defined.

Lemma sft_q_le_mul_ge_one : forall c P : Q, QleT' 0 c -> QleT' 1 P -> QleT' (1 * c) (P * c).
Proof.
  intros c P Hc0 HP1.
  apply Qle_to_QleT'.
  exact (Qmult_le_compat_r 1 P c (QleT'_to_Qle 1 P HP1) (QleT'_to_Qle 0 c Hc0)).
Defined.

(* ============================================================ *)
(* Section 1: the doubling powers and the constructive           *)
(*   Archimedean witness for the fetch step.                     *)
(* ============================================================ *)

Fixpoint sft_p2 (k : nat) : Q :=
  match k with
  | Datatypes.O => 1
  | Datatypes.S j => 2 * sft_p2 j
  end.

Lemma sft_p2_pos : forall k : nat, QltT 0 (sft_p2 k).
Proof.
  induction k as [| k IH].
  - exact sft_q_0_lt_1.
  - cbn [sft_p2].
    apply Qlt_to_QltT.
    pose proof (QltT_to_Qlt 0 (sft_p2 k) IH) as HIP.
    pose proof (Qmult_lt_compat_r 0 2 (sft_p2 k) HIP (QltT_to_Qlt 0 2 sft_q_0_lt_2)) as Hlt.
    rewrite Qmult_0_l in Hlt. exact Hlt.
Defined.

Lemma sft_p2_le_succ : forall k : nat, QleT' (sft_p2 k) (sft_p2 (Datatypes.S k)).
Proof.
  intro k. cbn [sft_p2].
  apply Qle_to_QleT'.
  pose proof (QltT_to_Qlt 0 (sft_p2 k) (sft_p2_pos k)) as Hpos.
  apply (QleT'_to_Qle (sft_p2 k) (2 * sft_p2 k)).
  apply (qle_congr_r (sft_p2 k) (sft_p2 k + sft_p2 k) (2 * sft_p2 k)).
  - exact (qeqT_imp_qeq _ _ (sft_q_double (sft_p2 k))).
  - apply (QleT'_to_Qle (sft_p2 k) (sft_p2 k + sft_p2 k)).
    apply (qle_congr_l (sft_p2 k + 0) (sft_p2 k) (sft_p2 k + sft_p2 k)).
    + apply Qplus_0_r.
    + apply (Qplus_le_compat (sft_p2 k) (sft_p2 k) 0 (sft_p2 k)).
      * apply Qle_refl.
      * exact (Qlt_le_weak 0 (sft_p2 k) Hpos).
Defined.

Lemma sft_p2_ge_one : forall k : nat, QleT' 1 (sft_p2 k).
Proof.
  induction k as [| k IH].
  - apply Qle_to_QleT'. apply Qle_refl.
  - cbn [sft_p2]. apply (qleT'_trans 1 (sft_p2 k) (2 * sft_p2 k)).
    + exact IH.
    + exact (sft_p2_le_succ k).
Defined.

Lemma sft_p2_mono : forall j k : nat, (j <= k)%nat -> QleT' (sft_p2 j) (sft_p2 k).
Proof.
  intros j k H.
  induction k as [| k IHk].
  - assert (Hj0 : (j = 0)%nat) by lia. subst j.
    apply Qle_to_QleT'. apply Qle_refl.
  - destruct (Nat.eq_dec j (Datatypes.S k)) as [Heq | Hne].
    + subst j. apply Qle_to_QleT'. apply Qle_refl.
    + assert (Hjk : (j <= k)%nat) by lia.
      apply (qleT'_trans (sft_p2 j) (sft_p2 k) (sft_p2 (Datatypes.S k))).
      * apply IHk. exact Hjk.
      * apply sft_p2_le_succ.
Defined.

Lemma sft_p2_ge_Q1 : forall k : nat, (1 <= k)%nat -> QleT' ((Z.of_nat k # 1)%Q) (sft_p2 k).
Proof.
  induction k as [| k IH]; intro Hk.
  - exfalso. lia.
  - destruct k as [| k'].
    + replace (Z.of_nat 1 # 1) with (1#1)%Q by reflexivity.
      exact (sft_p2_ge_one 1).
    + cbn [sft_p2].
      assert (Hsucc : Qeq ((Z.of_nat (Datatypes.S (Datatypes.S k')) # 1)%Q)
                          ((Z.of_nat (Datatypes.S k') # 1)%Q + 1)).
      { unfold Qeq, Qplus. cbn [Qnum Qden Qplus]. lia. }
      apply Qle_to_QleT'.
      rewrite Hsucc.
      apply (Qle_trans ((Z.of_nat (Datatypes.S k') # 1)%Q + 1)
                       (sft_p2 (Datatypes.S k') + 1)
                       (2 * sft_p2 (Datatypes.S k'))).
      * apply (Qplus_le_compat (Z.of_nat (Datatypes.S k') # 1)%Q
                               (sft_p2 (Datatypes.S k')) 1 1).
        -- apply (QleT'_to_Qle _ _). apply IH. lia.
        -- apply Qle_refl.
      * apply (Qle_trans (sft_p2 (Datatypes.S k') + 1)
                         (sft_p2 (Datatypes.S k') + sft_p2 (Datatypes.S k'))
                         (2 * sft_p2 (Datatypes.S k'))).
        -- apply (Qplus_le_compat (sft_p2 (Datatypes.S k')) (sft_p2 (Datatypes.S k'))
                    1 (sft_p2 (Datatypes.S k'))).
           ++ apply Qle_refl.
           ++ exact (QleT'_to_Qle _ _ (sft_p2_ge_one (Datatypes.S k'))).
        -- apply (QleT'_to_Qle (sft_p2 (Datatypes.S k') + sft_p2 (Datatypes.S k'))
                               (2 * sft_p2 (Datatypes.S k'))).
           ++ apply (qle_congr_r (sft_p2 (Datatypes.S k') + sft_p2 (Datatypes.S k'))
                                 (sft_p2 (Datatypes.S k') + sft_p2 (Datatypes.S k'))
                                 (2 * sft_p2 (Datatypes.S k'))).
           ** exact (qeqT_imp_qeq _ _ (sft_q_double (sft_p2 (Datatypes.S k')))).
           ** apply Qle_refl.
Defined.

Definition sft_arch_witness (c : Q) : nat := Z.to_nat (Qnum c).

Lemma sft_arch_le : forall c : Q, QltT 0 c -> QleT' c (sft_p2 (sft_arch_witness c)).
Proof.
  intros c Hc. unfold sft_arch_witness.
  pose proof (QltT_to_Qlt 0 c Hc) as HcP.
  assert (Hp : (0 < Qnum c)%Z).
  { unfold Qlt in HcP. cbn [Qnum Qden] in HcP. lia. }
  assert (Hq : (1 <= Z.pos (Qden c))%Z) by (destruct (Qden c) as [p | p | p]; lia).
  apply Qle_to_QleT'.
  assert (Hc1 : Qle c ((Qnum c # 1)%Q)).
  { unfold Qle. cbn [Qnum Qden].
    rewrite (Z.mul_comm (Qnum c) 1). rewrite (Z.mul_comm (Qnum c) (Z.pos (Qden c))).
    apply Z.mul_le_mono_nonneg_r.
    - lia.
    - exact Hq. }
  assert (Hnat : (1 <= Z.to_nat (Qnum c))%nat) by lia.
  pose proof (sft_p2_ge_Q1 (Z.to_nat (Qnum c)) Hnat) as Hc2.
  assert (Hznn : Qeq ((Qnum c # 1)%Q) ((Z.of_nat (Z.to_nat (Qnum c)) # 1)%Q)).
  { unfold Qeq. cbn [Qnum Qden].
    rewrite Z.mul_1_r. rewrite Z.mul_1_r.
    rewrite Z2Nat.id by lia. reflexivity. }
  assert (Hc3 : Qle (Qnum c # 1)%Q (sft_p2 (Z.to_nat (Qnum c)))).
  { rewrite Hznn. exact (QleT'_to_Qle _ _ Hc2). }
  exact (Qle_trans c (Qnum c # 1)%Q (sft_p2 (Z.to_nat (Qnum c))) Hc1 Hc3).
Defined.

Lemma sft_arch_hits : forall c : Q, QltT 0 c -> QleT' c (sft_p2 (sft_arch_witness c)).
Proof. intros c Hc. apply sft_arch_le. exact Hc. Defined.

(* ============================================================ *)
(* Section 2: the sqrt(2) Newton instance; the carrier square    *)
(*   lemma feeds every nonnegativity step below.                 *)
(* ============================================================ *)

Lemma sft_q_square_nonneg : forall q : Q, QleT' 0 (q * q).
Proof. intro q. exact (Qsquare_nonneg q). Defined.

Definition sft_q2_step (y : Q) : Q := (1#2)%Q * (y + 2 / y).
Definition sft_q2_slack (y : Q) : Q := (1#2)%Q * (y - 2 / y).
Definition sft_q2_metric (u v : Q) : Q := Qabs (u - v).

Fixpoint sft_q2_newton (n : nat) : Q :=
  match n with
  | Datatypes.O => 1
  | Datatypes.S m => sft_q2_step (sft_q2_newton m)
  end.

Lemma sft_q2_newton_succ : forall n : nat,
  QeqT (sft_q2_newton (Datatypes.S n)) (sft_q2_step (sft_q2_newton n)).
Proof. intro n. apply qeq_imp_qeqT. reflexivity. Defined.

Lemma sft_q2_step_pos : forall y : Q, QltT 0 y -> QltT 0 (sft_q2_step y).
Proof.
  intros y Hy.
  pose proof (QltT_to_Qlt 0 y Hy) as HyP.
  pose proof (QltT_to_Qlt 0 2 sft_q_0_lt_2) as H2P.
  pose proof (sft_q_div_pos 2 y sft_q_0_lt_2 Hy) as HdT.
  pose proof (QltT_to_Qlt 0 (2 / y) HdT) as Hd.
  pose proof (QltT_to_Qlt 0 (y + 2 / y) (sft_q_plus_pos y (2 / y) Hy HdT)) as Hp.
  apply Qlt_to_QltT.
  unfold sft_q2_step.
  pose proof (Qmult_lt_compat_r 0 (1#2)%Q (y + 2 / y) Hp (QltT_to_Qlt 0 (1#2)%Q sft_q_0_lt_half)) as Hm.
  rewrite Qmult_0_l in Hm. exact Hm.
Defined.

Lemma sft_q2_newton_pos : forall n : nat, QltT 0 (sft_q2_newton n).
Proof.
  induction n as [| n IH].
  - exact sft_q_0_lt_1.
  - exact (sft_q2_step_pos (sft_q2_newton n) IH).
Defined.

Lemma sft_qabs_pos_self : forall q : Q, QltT 0 q -> QeqT (Qabs q) q.
Proof.
  intros [a b] Hq.
  pose proof (QltT_to_Qlt 0 (a # b)%Q Hq) as Hp.
  unfold Qlt in Hp. cbn [Qnum Qden] in Hp.
  apply qeq_imp_qeqT.
  cbn [Qabs].
  assert (Hz : (Z.abs a = a)%Z) by (apply Z.abs_eq; lia).
  rewrite Hz. apply Qeq_refl.
Defined.

Lemma sft_qabs_nonneg_self : forall q : Q, QleT' 0 q -> QeqT (Qabs q) q.
Proof.
  intros [a b] Hq.
  pose proof (QleT'_to_Qle 0 (a # b)%Q Hq) as Hp.
  unfold Qle in Hp. cbn [Qnum Qden] in Hp.
  apply qeq_imp_qeqT.
  cbn [Qabs].
  assert (Hz : (Z.abs a = a)%Z) by (apply Z.abs_eq; lia).
  rewrite Hz. apply Qeq_refl.
Defined.

Lemma sft_qabs_eq : forall u v : Q, QeqT u v -> QeqT (Qabs u) (Qabs v).
Proof.
  intros [a b] [c d] H.
  pose proof (qeqT_imp_qeq (a # b)%Q (c # d)%Q H) as HP.
  unfold Qeq in HP. cbn [Qnum Qden] in HP.
  apply qeq_imp_qeqT.
  unfold Qabs, Qeq. cbn [Qnum Qden].
  assert (Hb1 : (1 <= Z.pos b)%Z) by (destruct b as [p | p | p]; lia).
  assert (Hd1 : (1 <= Z.pos d)%Z) by (destruct d as [p | p | p]; lia).
  transitivity (Z.abs (a * Z.pos d)).
  - rewrite Z.abs_mul. rewrite (Z.abs_eq (Z.pos d)) by lia. reflexivity.
  - rewrite HP. rewrite Z.abs_mul. rewrite (Z.abs_eq (Z.pos b)) by lia. reflexivity.
Defined.

(* Computed pin: z_1 = 3/2, so s(z_1) = 1/12 exactly. *)
Lemma sft_q2_slack_z1 : QeqT (sft_q2_slack (sft_q2_newton 1)) (1#12)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Fetch step: explicit witness K = 1, |s(z_1)| <= 1. *)
Lemma sft_q2_fetch : QleT' (Qabs (sft_q2_slack (sft_q2_newton 1))) (1#1)%Q.
Proof.
  apply Qle_to_QleT'.
  assert (Hpos : Qlt 0 (sft_q2_slack (sft_q2_newton 1)))
    by (vm_compute; reflexivity).
  rewrite (qeqT_imp_qeq _ _ (sft_qabs_pos_self _ (Qlt_to_QltT _ _ Hpos))).
  rewrite (qeqT_imp_qeq _ _ sft_q2_slack_z1).
  unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* ============================================================ *)
(* Section 3: the contraction chain: identities, the square      *)
(*   lower bound, halving, and the geometric tail.               *)
(* ============================================================ *)

Lemma sft_q2_step_eq : forall y : Q, QltT 0 y -> QeqT (sft_q2_step y) ((y * y + 2) / (2 * y)).
Proof.
  intros y Hy.
  pose proof (QltT_to_Qlt 0 y Hy) as HyP.
  pose proof (Qmult_lt_compat_r 0 2 y HyP (QltT_to_Qlt 0 2 sft_q_0_lt_2)) as H2ypos.
  rewrite Qmult_0_l in H2ypos.
  assert (Hy0 : ~ (y == 0)) by (intro Hc; apply (Qlt_not_eq 0 y HyP); symmetry; exact Hc).
  assert (H2y : ~ (2 * y == 0)) by (intro Hc; apply (Qlt_not_eq 0 (2 * y) H2ypos); symmetry; exact Hc).
  apply qeq_imp_qeqT.
  unfold sft_q2_step. field; repeat split; assumption.
Defined.

Lemma sft_q2_step_sq : forall y : Q, QltT 0 y ->
  QeqT (sft_q2_step y * sft_q2_step y) (2 + sft_q2_slack y * sft_q2_slack y).
Proof.
  intros y Hy.
  pose proof (QltT_to_Qlt 0 y Hy) as HyP.
  pose proof (Qmult_lt_compat_r 0 2 y HyP (QltT_to_Qlt 0 2 sft_q_0_lt_2)) as H2ypos.
  rewrite Qmult_0_l in H2ypos.
  assert (Hy0 : ~ (y == 0)) by (intro Hc; apply (Qlt_not_eq 0 y HyP); symmetry; exact Hc).
  assert (H2y : ~ (2 * y == 0)) by (intro Hc; apply (Qlt_not_eq 0 (2 * y) H2ypos); symmetry; exact Hc).
  apply qeq_imp_qeqT.
  unfold sft_q2_step, sft_q2_slack. field; repeat split; assumption.
Defined.

Lemma sft_q2_contract : forall y : Q, QltT 0 y ->
  QeqT (2 * sft_q2_step y * sft_q2_slack (sft_q2_step y)) (sft_q2_slack y * sft_q2_slack y).
Proof.
  intros y Hy.
  pose proof (QltT_to_Qlt 0 y Hy) as HyP.
  assert (Hy0 : ~ (y == 0)) by (intro Hc; apply (Qlt_not_eq 0 y HyP); symmetry; exact Hc).
  assert (Hn2 : ~ (y * y + 2 == 0)).
  { intro Hs.
    assert (Hle : Qle 0 (-2)%Q).
    { apply (QleT'_to_Qle 0 (-2)%Q).
      apply (qle_congr_r 0 (y * y) (-2)%Q).
      - transitivity ((y * y + 2) - 2).
        + ring.
        + rewrite Hs. ring.
      - exact (QleT'_to_Qle 0 (y * y) (sft_q_square_nonneg y)). }
    unfold Qle in Hle. cbn [Qnum Qden] in Hle. lia. }
  apply qeq_imp_qeqT.
  unfold sft_q2_step, sft_q2_slack. field; repeat split; assumption.
Defined.

Lemma sft_q2_step_ge_one : forall y : Q, QltT 0 y -> QleT' 1 (sft_q2_step y).
Proof.
  intros y Hy.
  pose proof (QltT_to_Qlt 0 y Hy) as HyP.
  pose proof (Qmult_lt_compat_r 0 2 y HyP (QltT_to_Qlt 0 2 sft_q_0_lt_2)) as H2ypos.
  rewrite Qmult_0_l in H2ypos.
  assert (Hsq1 : Qle 0 ((y - 1) * (y - 1))).
  { exact (QleT'_to_Qle 0 ((y - 1) * (y - 1)) (sft_q_square_nonneg (y - 1))). }
  assert (HW : Qle 0 ((y - 1) * (y - 1) + 1)).
  { apply (QleT'_to_Qle 0 ((y - 1) * (y - 1) + 1)).
    apply (qle_congr_l (0 + 0) 0 ((y - 1) * (y - 1) + 1)).
    - apply Qplus_0_l.
    - apply (Qplus_le_compat 0 ((y - 1) * (y - 1)) 0 1).
      + exact Hsq1.
      + exact (Qlt_le_weak 0 1 (QltT_to_Qlt 0 1 sft_q_0_lt_1)). }
  assert (H2y : Qle (2 * y) (y * y + 2)).
  { apply (QleT'_to_Qle (2 * y) (y * y + 2)).
    apply (qle_congr_r (2 * y) (2 * y + ((y - 1) * (y - 1) + 1)) (y * y + 2)).
    - ring.
    - apply (QleT'_to_Qle (2 * y) (2 * y + ((y - 1) * (y - 1) + 1))).
      apply (qleT'_plus_nonneg_rT (2 * y) ((y - 1) * (y - 1) + 1)).
      exact (Qle_to_QleT' 0 ((y - 1) * (y - 1) + 1) HW). }
  assert (Hy0 : ~ (y == 0)) by (intro Hc; apply (Qlt_not_eq 0 y HyP); symmetry; exact Hc).
  assert (Hden0 : ~ (2 * y == 0)) by (intro Hc; apply (Qlt_not_eq 0 (2 * y) H2ypos); symmetry; exact Hc).
  assert (Hinv : Qlt 0 (/ (2 * y))).
  { exact (QltT_to_Qlt 0 (/ (2 * y)) (sft_q_inv_pos0 (2 * y) (Qlt_to_QltT 0 (2 * y) H2ypos))). }
  pose proof (Qmult_le_compat_r (2 * y) (y * y + 2) (/ (2 * y)) H2y
                (Qlt_le_weak 0 (/ (2 * y)) Hinv)) as Hm.
  rewrite (Qmult_inv_r (2 * y) Hden0) in Hm.
  apply (qle_congr_r 1 ((y * y + 2) * / (2 * y)) (sft_q2_step y)).
  - exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (sft_q2_step_eq y Hy))).
  - exact Hm.
Defined.

Lemma sft_q2_z_sq_ge : forall n : nat, (1 <= n)%nat -> QleT' 2 (sft_q2_newton n * sft_q2_newton n).
Proof.
  induction n as [| n IH]; intro Hn.
  - exfalso. lia.
  - destruct n as [| k].
    + assert (Hz1 : Qeq (sft_q2_newton 1 * sft_q2_newton 1) (9#4)%Q)
        by (vm_compute; reflexivity).
      apply Qle_to_QleT'.
      rewrite Hz1.
      unfold Qle. cbn [Qnum Qden]. lia.
    + apply Qle_to_QleT'.
      rewrite (qeqT_imp_qeq _ _ (sft_q2_newton_succ (Datatypes.S k))).
      pose proof (QltT_to_Qlt 0 (sft_q2_newton (Datatypes.S k))
                    (sft_q2_newton_pos (Datatypes.S k))) as Hnpos.
      assert (Hz0 : ~ (sft_q2_newton (Datatypes.S k) == 0))
        by (intro Hc; apply (Qlt_not_eq 0 (sft_q2_newton (Datatypes.S k)) Hnpos); symmetry; exact Hc).
      rewrite (qeqT_imp_qeq _ _ (sft_q2_step_sq (sft_q2_newton (Datatypes.S k))
                   (Qlt_to_QltT _ _ Hnpos))).
      apply (QleT'_to_Qle 2 (2 + sft_q2_slack (sft_q2_newton (Datatypes.S k))
                               * sft_q2_slack (sft_q2_newton (Datatypes.S k)))).
      * apply (qle_congr_l (2 + 0) 2
                (2 + sft_q2_slack (sft_q2_newton (Datatypes.S k))
                     * sft_q2_slack (sft_q2_newton (Datatypes.S k)))).
        -- apply Qplus_0_r.
        -- apply (Qplus_le_compat 2 2 0
                (sft_q2_slack (sft_q2_newton (Datatypes.S k))
                 * sft_q2_slack (sft_q2_newton (Datatypes.S k)))).
           ++ apply Qle_refl.
           ++ exact (QleT'_to_Qle 0 (sft_q2_slack (sft_q2_newton (Datatypes.S k))
                        * sft_q2_slack (sft_q2_newton (Datatypes.S k)))
                        (sft_q_square_nonneg (sft_q2_slack (sft_q2_newton (Datatypes.S k))))).
Defined.

Lemma sft_q2_slack_step_nonneg : forall y : Q, QltT 0 y -> QleT' 0 (sft_q2_slack (sft_q2_step y)).
Proof.
  intros y Hy.
  pose proof (QltT_to_Qlt 0 y Hy) as HyP.
  pose proof (QltT_to_Qlt 0 (sft_q2_step y) (sft_q2_step_pos y Hy)) as Hgp.
  assert (Hy0 : ~ (y == 0)) by (intro Hc; apply (Qlt_not_eq 0 y HyP); symmetry; exact Hc).
  assert (Hg0 : ~ (sft_q2_step y == 0)) by (intro Hc; apply (Qlt_not_eq 0 (sft_q2_step y) Hgp); symmetry; exact Hc).
  pose proof (Qmult_lt_compat_r 0 2 (sft_q2_step y) Hgp (QltT_to_Qlt 0 2 sft_q_0_lt_2)) as H2gr.
  rewrite Qmult_0_l in H2gr.
  assert (H2g : Qlt 0 (2 * sft_q2_step y)) by exact H2gr.
  assert (H2g0 : ~ (2 * sft_q2_step y == 0)) by (intro Hc; apply (Qlt_not_eq 0 (2 * sft_q2_step y) H2gr); symmetry; exact Hc).
  pose proof (qeqT_imp_qeq _ _ (sft_q2_contract y Hy)) as E.
  assert (EsT : QeqT (sft_q2_slack (sft_q2_step y))
                   ((sft_q2_slack y * sft_q2_slack y) / (2 * sft_q2_step y))).
  { apply (sft_q_eq_mul_r (sft_q2_slack (sft_q2_step y))
             ((sft_q2_slack y * sft_q2_slack y) / (2 * sft_q2_step y))
             (2 * sft_q2_step y) (Qlt_to_QltT _ _ H2g)).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (sft_q_quot_mul_cancel (sft_q2_slack y * sft_q2_slack y)
                  (2 * sft_q2_step y) (Qlt_to_QltT _ _ H2g))).
    transitivity (2 * sft_q2_step y * sft_q2_slack (sft_q2_step y)).
    - ring.
    - exact E. }
  pose proof (Qmult_le_compat_r 0 (sft_q2_slack y * sft_q2_slack y)
                (/ (2 * sft_q2_step y))
                (QleT'_to_Qle 0 (sft_q2_slack y * sft_q2_slack y) (sft_q_square_nonneg (sft_q2_slack y)))
                (Qlt_le_weak 0 (/ (2 * sft_q2_step y))
                   (QltT_to_Qlt 0 (/ (2 * sft_q2_step y))
                      (sft_q_inv_pos0 (2 * sft_q2_step y) (Qlt_to_QltT _ _ H2g))))) as Hraw.
  rewrite Qmult_0_l in Hraw.
  apply (qle_congr_r 0 ((sft_q2_slack y * sft_q2_slack y) * / (2 * sft_q2_step y))
                      (sft_q2_slack (sft_q2_step y))).
  - exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ EsT)).
  - exact Hraw.
Defined.

Lemma sft_q2_slack_nonneg : forall n : nat, (1 <= n)%nat -> QleT' 0 (sft_q2_slack (sft_q2_newton n)).
Proof.
  intros n Hn. destruct n as [| k].
  - exfalso. lia.
  - replace (sft_q2_newton (Datatypes.S k))
      with (sft_q2_step (sft_q2_newton (Nat.pred (Datatypes.S k)))) by reflexivity.
    apply sft_q2_slack_step_nonneg. apply sft_q2_newton_pos.
Defined.

Lemma sft_q_sub_le : forall z s : Q, QleT' 0 s -> QleT' (z - s) z.
Proof.
  intros z s Hs.
  pose proof (QleT'_to_Qle 0 s Hs) as HsP.
  assert (Hpm : Qle 0 (z - (z - s))).
  { apply (QleT'_to_Qle 0 (z - (z - s))).
    apply (qle_congr_r 0 s (z - (z - s))).
    - ring.
    - exact HsP. }
  assert (Hmain : Qle (z - s) z).
  { apply (QleT'_to_Qle (z - s) z).
    apply (qle_congr_l (0 + (z - s)) (z - s) z).
    - ring.
    - apply (QleT'_to_Qle (0 + (z - s)) z).
      apply (qle_congr_r (0 + (z - s)) ((z - (z - s)) + (z - s)) z).
      + ring.
      + exact (Qplus_le_compat 0 (z - (z - s)) (z - s) (z - s) Hpm (Qle_refl (z - s))). }
  exact (Qle_to_QleT' _ _ Hmain).
Defined.

Lemma sft_q2_telescope : forall y : Q, QeqT (sft_q2_step y) (y - sft_q2_slack y).
Proof. intro y. apply qeq_imp_qeqT. unfold sft_q2_step, sft_q2_slack. ring. Defined.

Lemma sft_q2_step_le : forall n : nat, (1 <= n)%nat -> QleT' (sft_q2_newton (Datatypes.S n)) (sft_q2_newton n).
Proof.
  intros n Hn.
  apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ (sft_q2_newton_succ n)).
  rewrite (qeqT_imp_qeq _ _ (sft_q2_telescope (sft_q2_newton n))).
  exact (QleT'_to_Qle _ _ (sft_q_sub_le (sft_q2_newton n) (sft_q2_slack (sft_q2_newton n))
                            (sft_q2_slack_nonneg n Hn))).
Defined.

Lemma sft_q2_mono : forall d n : nat, (1 <= n)%nat -> QleT' (sft_q2_newton (n + d)) (sft_q2_newton n).
Proof.
  induction d as [| d IH]; intros n Hn.
  - rewrite Nat.add_0_r. apply Qle_to_QleT'. apply Qle_refl.
  - replace (n + Datatypes.S d)%nat with (Datatypes.S (n + d)) by lia.
    assert (Hnd : (1 <= n + d)%nat) by lia.
    apply Qle_to_QleT'.
    rewrite (qeqT_imp_qeq _ _ (sft_q2_newton_succ (n + d))).
    apply (Qle_trans (sft_q2_step (sft_q2_newton (n + d)))
                     (sft_q2_newton (n + d)) (sft_q2_newton n)).
    + exact (QleT'_to_Qle _ _ (sft_q2_step_le (n + d) Hnd)).
    + exact (QleT'_to_Qle _ _ (IH n Hn)).
Defined.

Lemma sft_q2_halving : forall y : Q, QltT 0 y -> QleT' 2 (y * y) -> QleT' 0 (sft_q2_slack y) ->
  QleT' (sft_q2_slack y) 1 -> QleT' (2 * sft_q2_slack (sft_q2_step y)) (sft_q2_slack y).
Proof.
  intros y Hy Hsq Hs0 Hs1.
  pose proof (QltT_to_Qlt 0 y Hy) as HyP.
  pose proof (QleT'_to_Qle (sft_q2_slack y) 1 Hs1) as Hs1P.
  pose proof (QleT'_to_Qle 0 (sft_q2_slack y) Hs0) as Hs0P.
  pose proof (QleT'_to_Qle 1 (sft_q2_step y) (sft_q2_step_ge_one y Hy)) as Hg1.
  assert (Hsg0 : Qle 0 (2 * sft_q2_slack (sft_q2_step y))).
  { pose proof (Qmult_le_compat_r 0 2 (sft_q2_slack (sft_q2_step y))
                  (Qlt_le_weak 0 2 (QltT_to_Qlt 0 2 sft_q_0_lt_2))
                  (QleT'_to_Qle 0 (sft_q2_slack (sft_q2_step y))
                     (sft_q2_slack_step_nonneg y Hy))) as Hm.
    rewrite Qmult_0_l in Hm. exact Hm. }
  pose proof (qeqT_imp_qeq _ _ (sft_q2_contract y Hy)) as E.
  pose proof (QleT'_to_Qle (1 * (2 * sft_q2_slack (sft_q2_step y)))
                (sft_q2_step y * (2 * sft_q2_slack (sft_q2_step y)))
                (sft_q_le_mul_ge_one (2 * sft_q2_slack (sft_q2_step y)) (sft_q2_step y)
                   (Qle_to_QleT' 0 (2 * sft_q2_slack (sft_q2_step y)) Hsg0)
                   (sft_q2_step_ge_one y Hy))) as Hc1.
  pose proof (Qmult_le_compat_r (sft_q2_slack y) 1 (sft_q2_slack y) Hs1P Hs0P) as Hss.
  apply Qle_to_QleT'.
  apply (Qle_trans (2 * sft_q2_slack (sft_q2_step y))
                   (sft_q2_slack y * sft_q2_slack y)
                   (sft_q2_slack y)).
  - rewrite <- E.
    apply (QleT'_to_Qle (2 * sft_q2_slack (sft_q2_step y))
                        (2 * sft_q2_step y * sft_q2_slack (sft_q2_step y))).
    apply (qle_congr_l (1 * (2 * sft_q2_slack (sft_q2_step y)))
                       (2 * sft_q2_slack (sft_q2_step y))
                       (2 * sft_q2_step y * sft_q2_slack (sft_q2_step y))).
    + apply Qmult_1_l.
    + apply (QleT'_to_Qle (1 * (2 * sft_q2_slack (sft_q2_step y)))
                         (2 * sft_q2_step y * sft_q2_slack (sft_q2_step y))).
      apply (qle_congr_r (1 * (2 * sft_q2_slack (sft_q2_step y)))
                         (sft_q2_step y * (2 * sft_q2_slack (sft_q2_step y)))
                         (2 * sft_q2_step y * sft_q2_slack (sft_q2_step y))).
      * ring.
      * exact Hc1.
  - apply (QleT'_to_Qle (sft_q2_slack y * sft_q2_slack y) (sft_q2_slack y)).
    apply (qle_congr_r (sft_q2_slack y * sft_q2_slack y)
                       (1 * sft_q2_slack y)
                       (sft_q2_slack y)).
    + apply Qmult_1_l.
    + exact Hss.
Defined.

Lemma sft_q2_two_slack_nonneg : forall n : nat, (1 <= n)%nat ->
  QleT' 0 (2 * sft_q2_slack (sft_q2_newton n)).
Proof.
  intros n Hn.
  apply Qle_to_QleT'.
  pose proof (Qmult_le_compat_r 0 2 (sft_q2_slack (sft_q2_newton n))
                (Qlt_le_weak 0 2 (QltT_to_Qlt 0 2 sft_q_0_lt_2))
                (QleT'_to_Qle 0 (sft_q2_slack (sft_q2_newton n)) (sft_q2_slack_nonneg n Hn))) as Hm.
  rewrite Qmult_0_l in Hm. exact Hm.
Defined.

Lemma sft_q2_tail_decay : forall n : nat, (1 <= n)%nat ->
  QleT' ((2 * sft_q2_slack (sft_q2_newton n)) * sft_p2 (Nat.pred n)) (1#6)%Q.
Proof.
  induction n as [| n IH]; intro Hn.
  - exfalso. lia.
  - destruct n as [| k'].
    + assert (H : Qeq ((2 * sft_q2_slack (sft_q2_newton 1)) * sft_p2 (Nat.pred 1))
                      (1#6)%Q) by (vm_compute; reflexivity).
      apply (qle_congr_r ((2 * sft_q2_slack (sft_q2_newton 1)) * sft_p2 (Nat.pred 1))
                         ((2 * sft_q2_slack (sft_q2_newton 1)) * sft_p2 (Nat.pred 1))
                         (1#6)%Q).
      * exact H.
      * apply Qle_refl.
    + assert (Hk1 : (1 <= Datatypes.S k')%nat) by lia.
      pose proof (QleT'_to_Qle _ _ (IH Hk1)) as HIH.
      assert (Hs1 : Qle (sft_q2_slack (sft_q2_newton (Datatypes.S k'))) 1).
      { pose proof (QleT'_to_Qle (1 * (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k'))))
                      (sft_p2 k' * (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k'))))
                      (sft_q_le_mul_ge_one (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k')))
                         (sft_p2 k')
                         (sft_q2_two_slack_nonneg (Datatypes.S k') Hk1)
                         (sft_p2_ge_one k'))) as Hc0.
        rewrite (Qmult_1_l (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k')))) in Hc0.
        rewrite (Qmult_comm (sft_p2 k')
                   (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k')))) in Hc0.
        pose proof (Qle_trans (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k')))
                      ((2 * sft_q2_slack (sft_q2_newton (Datatypes.S k'))) * sft_p2 k')
                      (1#6)%Q Hc0 HIH) as H2s6.
        apply (Qle_trans (sft_q2_slack (sft_q2_newton (Datatypes.S k')))
                         (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k'))) (1#1)%Q).
        - apply (QleT'_to_Qle (sft_q2_slack (sft_q2_newton (Datatypes.S k')))
                              (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k')))).
          apply (qle_congr_l (1 * sft_q2_slack (sft_q2_newton (Datatypes.S k')))
                             (sft_q2_slack (sft_q2_newton (Datatypes.S k')))
                             (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k')))).
          + apply Qmult_1_l.
          + exact (QleT'_to_Qle _ _ (sft_q_le_mul_ge_one (sft_q2_slack (sft_q2_newton (Datatypes.S k'))) 2
                     (sft_q2_slack_nonneg (Datatypes.S k') Hk1) (sft_p2_ge_one 1))).
        - apply (Qle_trans (2 * sft_q2_slack (sft_q2_newton (Datatypes.S k')))
                           (1#6)%Q (1#1)%Q).
          + exact H2s6.
          + unfold Qle. cbn [Qnum Qden]. lia. }
      assert (Hhalv : Qle (2 * sft_q2_slack (sft_q2_newton (Datatypes.S (Datatypes.S k'))))
                          (sft_q2_slack (sft_q2_newton (Datatypes.S k')))).
      { exact (QleT'_to_Qle _ _ (sft_q2_halving (sft_q2_newton (Datatypes.S k'))
                    (sft_q2_newton_pos (Datatypes.S k'))
                    (sft_q2_z_sq_ge (Datatypes.S k') Hk1)
                    (sft_q2_slack_nonneg (Datatypes.S k') Hk1)
                    (Qle_to_QleT' _ _ Hs1))). }
      assert (H2P : Qlt 0 (2 * sft_p2 k')).
      { pose proof (Qmult_lt_compat_r 0 2 (sft_p2 k') (QltT_to_Qlt 0 (sft_p2 k') (sft_p2_pos k'))
                      (QltT_to_Qlt 0 2 sft_q_0_lt_2)) as Hm.
        rewrite Qmult_0_l in Hm. exact Hm. }
      apply Qle_to_QleT'.
      apply (Qle_trans ((2 * sft_q2_slack (sft_q2_newton (Datatypes.S (Datatypes.S k'))))
                        * (2 * sft_p2 k'))
                       (sft_q2_slack (sft_q2_newton (Datatypes.S k')) * (2 * sft_p2 k'))
                       (1#6)%Q).
      * apply (Qmult_le_compat_r (2 * sft_q2_slack (sft_q2_newton (Datatypes.S (Datatypes.S k'))))
                                 (sft_q2_slack (sft_q2_newton (Datatypes.S k')))
                                 (2 * sft_p2 k') Hhalv (Qlt_le_weak 0 _ H2P)).
      * assert (Hab : Qeq (sft_q2_slack (sft_q2_newton (Datatypes.S k')) * (2 * sft_p2 k'))
                          ((2 * sft_q2_slack (sft_q2_newton (Datatypes.S k'))) * sft_p2 k'))
          by ring.
        rewrite Hab. exact HIH.
Defined.

Lemma sft_q2_slack_le_one : forall n : nat, (1 <= n)%nat -> QleT' (sft_q2_slack (sft_q2_newton n)) 1.
Proof.
  intros n Hn.
  pose proof (QleT'_to_Qle _ _ (sft_q2_tail_decay n Hn)) as Hk.
  pose proof (QleT'_to_Qle (1 * (2 * sft_q2_slack (sft_q2_newton n)))
                (sft_p2 (Nat.pred n) * (2 * sft_q2_slack (sft_q2_newton n)))
                (sft_q_le_mul_ge_one (2 * sft_q2_slack (sft_q2_newton n))
                   (sft_p2 (Nat.pred n))
                   (sft_q2_two_slack_nonneg n Hn) (sft_p2_ge_one (Nat.pred n)))) as Hc0.
  rewrite (Qmult_1_l (2 * sft_q2_slack (sft_q2_newton n))) in Hc0.
  rewrite (Qmult_comm (sft_p2 (Nat.pred n))
             (2 * sft_q2_slack (sft_q2_newton n))) in Hc0.
  pose proof (Qle_trans (2 * sft_q2_slack (sft_q2_newton n))
                ((2 * sft_q2_slack (sft_q2_newton n)) * sft_p2 (Nat.pred n))
                (1#6)%Q Hc0 Hk) as H2s6.
  apply Qle_to_QleT'.
  apply (Qle_trans (sft_q2_slack (sft_q2_newton n))
                   (2 * sft_q2_slack (sft_q2_newton n)) (1#1)%Q).
  - apply (QleT'_to_Qle (sft_q2_slack (sft_q2_newton n))
                        (2 * sft_q2_slack (sft_q2_newton n))).
    apply (qle_congr_l (1 * sft_q2_slack (sft_q2_newton n))
                       (sft_q2_slack (sft_q2_newton n))
                       (2 * sft_q2_slack (sft_q2_newton n))).
    + apply Qmult_1_l.
    + exact (QleT'_to_Qle _ _ (sft_q_le_mul_ge_one (sft_q2_slack (sft_q2_newton n)) 2
               (sft_q2_slack_nonneg n Hn) (sft_p2_ge_one 1))).
  - apply (Qle_trans (2 * sft_q2_slack (sft_q2_newton n)) (1#6)%Q (1#1)%Q).
    + exact H2s6.
    + unfold Qle. cbn [Qnum Qden]. lia.
Defined.

Lemma sft_q2_tail_sum : forall d n : nat, (1 <= n)%nat ->
  QleT' (sft_q2_newton n - sft_q2_newton (n + d)) (2 * sft_q2_slack (sft_q2_newton n)).
Proof.
  intros d n Hn.
  assert (J : forall e : nat,
    Qle (sft_q2_newton n - sft_q2_newton (n + e)
         + 2 * sft_q2_slack (sft_q2_newton (n + e)))
        (2 * sft_q2_slack (sft_q2_newton n))).
  { induction e as [| e IHe].
    - rewrite Nat.add_0_r.
      apply (QleT'_to_Qle (sft_q2_newton n - sft_q2_newton n
                          + 2 * sft_q2_slack (sft_q2_newton n))
                         (2 * sft_q2_slack (sft_q2_newton n))).
      apply (qle_congr_r (sft_q2_newton n - sft_q2_newton n
                          + 2 * sft_q2_slack (sft_q2_newton n))
                         (sft_q2_newton n - sft_q2_newton n
                          + 2 * sft_q2_slack (sft_q2_newton n))
                         (2 * sft_q2_slack (sft_q2_newton n))).
      + ring.
      + apply Qle_refl.
    - replace (n + Datatypes.S e)%nat with (Datatypes.S (n + e)) by lia.
      change (Qle (sft_q2_newton n
                   - sft_q2_step (sft_q2_newton (n + e))
                   + 2 * sft_q2_slack (sft_q2_step (sft_q2_newton (n + e))))
                  (2 * sft_q2_slack (sft_q2_newton n))).
      assert (Hne1 : (1 <= n + e)%nat) by lia.
      pose proof (QleT'_to_Qle _ _ (sft_q2_halving (sft_q2_newton (n + e))
                    (sft_q2_newton_pos (n + e))
                    (sft_q2_z_sq_ge (n + e) Hne1)
                    (sft_q2_slack_nonneg (n + e) Hne1)
                    (sft_q2_slack_le_one (n + e) Hne1))) as Hhalv.
      assert (HA : Qeq (sft_q2_newton n - sft_q2_step (sft_q2_newton (n + e)))
                       ((sft_q2_newton n - sft_q2_newton (n + e))
                        + sft_q2_slack (sft_q2_newton (n + e)))).
      { transitivity (sft_q2_newton n
                      - (sft_q2_newton (n + e) - sft_q2_slack (sft_q2_newton (n + e)))).
        - rewrite (qeqT_imp_qeq _ _ (sft_q2_telescope (sft_q2_newton (n + e)))). apply Qeq_refl.
        - ring. }
      rewrite HA.
      apply (Qle_trans ((sft_q2_newton n - sft_q2_newton (n + e))
                        + sft_q2_slack (sft_q2_newton (n + e))
                        + 2 * sft_q2_slack (sft_q2_step (sft_q2_newton (n + e))))
                       ((sft_q2_newton n - sft_q2_newton (n + e))
                        + sft_q2_slack (sft_q2_newton (n + e))
                        + sft_q2_slack (sft_q2_newton (n + e)))
                       (2 * sft_q2_slack (sft_q2_newton n))).
      + apply (Qplus_le_compat
                 ((sft_q2_newton n - sft_q2_newton (n + e))
                  + sft_q2_slack (sft_q2_newton (n + e)))
                 ((sft_q2_newton n - sft_q2_newton (n + e))
                  + sft_q2_slack (sft_q2_newton (n + e)))
                 (2 * sft_q2_slack (sft_q2_step (sft_q2_newton (n + e))))
                 (sft_q2_slack (sft_q2_newton (n + e)))).
        * apply Qle_refl.
        * exact Hhalv.
      + assert (Hab : Qeq ((sft_q2_newton n - sft_q2_newton (n + e))
                           + sft_q2_slack (sft_q2_newton (n + e))
                           + sft_q2_slack (sft_q2_newton (n + e)))
                          (sft_q2_newton n - sft_q2_newton (n + e)
                           + 2 * sft_q2_slack (sft_q2_newton (n + e)))) by ring.
        rewrite Hab. exact IHe. }
  assert (Hnd : (1 <= n + d)%nat) by lia.
  apply Qle_to_QleT'.
  apply (Qle_trans (sft_q2_newton n - sft_q2_newton (n + d))
                   (sft_q2_newton n - sft_q2_newton (n + d)
                    + 2 * sft_q2_slack (sft_q2_newton (n + d)))
                   (2 * sft_q2_slack (sft_q2_newton n))).
  - apply (QleT'_to_Qle (sft_q2_newton n - sft_q2_newton (n + d))
                        (sft_q2_newton n - sft_q2_newton (n + d)
                         + 2 * sft_q2_slack (sft_q2_newton (n + d)))).
    apply (qle_congr_l (sft_q2_newton n - sft_q2_newton (n + d) + 0)
                       (sft_q2_newton n - sft_q2_newton (n + d))
                       (sft_q2_newton n - sft_q2_newton (n + d)
                        + 2 * sft_q2_slack (sft_q2_newton (n + d)))).
    + apply Qplus_0_r.
    + apply (Qplus_le_compat (sft_q2_newton n - sft_q2_newton (n + d))
                             (sft_q2_newton n - sft_q2_newton (n + d))
                             0
                             (2 * sft_q2_slack (sft_q2_newton (n + d)))).
      * apply Qle_refl.
      * exact (QleT'_to_Qle _ _ (sft_q2_two_slack_nonneg (n + d) Hnd)).
  - exact (J d).
Defined.

Lemma sft_q2_cauchy_bound : forall p q : nat, (1 <= p)%nat -> (p <= q)%nat -> forall eps : Q,
  QltT 0 eps -> QleT' (/ (3 * eps)) (sft_p2 (Nat.pred p)) ->
  QleT' (Qabs (sft_q2_newton p - sft_q2_newton q)) ((1#2)%Q * eps).
Proof.
  intros p q Hp1 Hpq eps Heps Harchp.
  pose proof (QltT_to_Qlt 0 eps Heps) as HepsP.
  pose proof (QleT'_to_Qle (/ (3 * eps)) (sft_p2 (Nat.pred p)) Harchp) as HarchpP.
  assert (H3e : Qlt 0 (3 * eps)).
  { pose proof (Qmult_lt_compat_r 0 3 eps HepsP (QltT_to_Qlt 0 3 sft_q_0_lt_3)) as Hm.
    rewrite Qmult_0_l in Hm. exact Hm. }
  assert (H3e0 : ~ (3 * eps == 0)) by (intro Hc; apply (Qlt_not_eq 0 (3 * eps) H3e); symmetry; exact Hc).
  assert (Hmono : Qle (sft_q2_newton q) (sft_q2_newton p)).
  { replace q with (p + (q - p))%nat by lia.
    exact (QleT'_to_Qle _ _ (sft_q2_mono (q - p) p Hp1)). }
  assert (Hnn : Qle 0 (sft_q2_newton p - sft_q2_newton q)).
  { apply (QleT'_to_Qle 0 (sft_q2_newton p - sft_q2_newton q)).
    apply (qle_congr_l (sft_q2_newton q + - sft_q2_newton q) 0 (sft_q2_newton p - sft_q2_newton q)).
    - ring.
    - apply (QleT'_to_Qle (sft_q2_newton q + - sft_q2_newton q)
                          (sft_q2_newton p + (- sft_q2_newton q))).
      apply (qle_congr_r (sft_q2_newton q + - sft_q2_newton q)
                         (sft_q2_newton p + (- sft_q2_newton q))
                         (sft_q2_newton p - sft_q2_newton q)).
      + ring.
      + exact (Qplus_le_compat (sft_q2_newton q) (sft_q2_newton p)
                 (- sft_q2_newton q) (- sft_q2_newton q)
                 Hmono (Qle_refl (- sft_q2_newton q))). }
  pose proof (QleT'_to_Qle _ _ (sft_q2_tail_sum (q - p) p Hp1)) as Hts0.
  assert (Hqeq : (p + (q - p) = q)%nat) by lia.
  rewrite Hqeq in Hts0.
  pose proof (QleT'_to_Qle _ _ (sft_q2_tail_decay p Hp1)) as Hdec.
  pose proof (QleT'_to_Qle _ _ (sft_q2_two_slack_nonneg p Hp1)) as HB0.
  assert (HBP : Qle ((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p)))
                    (sft_p2 (Nat.pred p) * (2 * sft_q2_slack (sft_q2_newton p)))).
  { exact (Qmult_le_compat_r (/ (3 * eps)) (sft_p2 (Nat.pred p))
             (2 * sft_q2_slack (sft_q2_newton p)) HarchpP HB0). }
  assert (HBP2 : Qle ((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p)))
                     ((2 * sft_q2_slack (sft_q2_newton p)) * sft_p2 (Nat.pred p))).
  { apply (QleT'_to_Qle ((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p)))
                        ((2 * sft_q2_slack (sft_q2_newton p)) * sft_p2 (Nat.pred p))).
    apply (qle_congr_r ((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p)))
                       (sft_p2 (Nat.pred p) * (2 * sft_q2_slack (sft_q2_newton p)))
                       ((2 * sft_q2_slack (sft_q2_newton p)) * sft_p2 (Nat.pred p))).
    - ring.
    - exact HBP. }
  assert (HBC : Qle ((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p))) (1#6)%Q).
  { exact (Qle_trans _ _ _ HBP2 Hdec). }
  assert (Hmul : Qle (((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p))) * (3 * eps))
                     ((1#6)%Q * (3 * eps))).
  { exact (Qmult_le_compat_r _ (1#6)%Q (3 * eps) HBC (Qlt_le_weak 0 (3 * eps) H3e)). }
  assert (HLHS : Qeq (((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p))) * (3 * eps))
                      (2 * sft_q2_slack (sft_q2_newton p))).
  { transitivity ((2 * sft_q2_slack (sft_q2_newton p))
                  * ((/ (3 * eps)) * (3 * eps))).
    - ring.
    - rewrite (Qmult_comm (/ (3 * eps)) (3 * eps)).
      rewrite (Qmult_inv_r (3 * eps) H3e0).
      ring. }
  assert (HRHS : Qeq ((1#6)%Q * (3 * eps)) ((1#2)%Q * eps)) by ring.
  assert (Hfin : Qle (2 * sft_q2_slack (sft_q2_newton p)) ((1#2)%Q * eps)).
  { apply (QleT'_to_Qle (2 * sft_q2_slack (sft_q2_newton p)) ((1#2)%Q * eps)).
    apply (qle_congr_l (((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p))) * (3 * eps))
                       (2 * sft_q2_slack (sft_q2_newton p))
                       ((1#2)%Q * eps)).
    - exact HLHS.
    - apply (QleT'_to_Qle (((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p))) * (3 * eps))
                          ((1#2)%Q * eps)).
      apply (qle_congr_r (((/ (3 * eps)) * (2 * sft_q2_slack (sft_q2_newton p))) * (3 * eps))
                         ((1#6)%Q * (3 * eps))
                         ((1#2)%Q * eps)).
      + exact HRHS.
      + exact Hmul. }
  apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ (sft_qabs_nonneg_self _
             (Qle_to_QleT' 0 (sft_q2_newton p - sft_q2_newton q) Hnn))).
  apply (Qle_trans (sft_q2_newton p - sft_q2_newton q)
                   (2 * sft_q2_slack (sft_q2_newton p))
                   ((1#2)%Q * eps)).
  - exact Hts0.
  - exact Hfin.
Defined.

(* Main carrier: for every eps > 0 an explicit N meeting the Cauchy *)
(* window |z_m - z_n| < eps for all m, n >= N, with strict lt exit. *)
Lemma sft_q2_newton_cauchy : forall eps : Q, QltT 0 eps ->
  sigT (fun N : nat => forall m n : nat, (N <= m)%nat -> (N <= n)%nat ->
    QltT (sft_q2_metric (sft_q2_newton m) (sft_q2_newton n)) eps).
Proof.
  intros eps Heps.
  pose proof (QltT_to_Qlt 0 eps Heps) as HepsP.
  assert (H3e : Qlt 0 (3 * eps)).
  { pose proof (Qmult_lt_compat_r 0 3 eps HepsP (QltT_to_Qlt 0 3 sft_q_0_lt_3)) as Hm.
    rewrite Qmult_0_l in Hm. exact Hm. }
  assert (Hc'0T : QltT 0 (/ (3 * eps))) by (apply sft_q_inv_pos0; exact (Qlt_to_QltT 0 (3 * eps) H3e)).
  pose proof (QltT_to_Qlt 0 (/ (3 * eps)) Hc'0T) as Hc'0.
  pose proof (sft_arch_le (/ (3 * eps)) Hc'0T) as Harch.
  apply (existT _ (Datatypes.S (sft_arch_witness (/ (3 * eps))))).
  intros m n Hm Hn.
  assert (Harchm : Qle (/ (3 * eps)) (sft_p2 (Nat.pred m))).
  { apply (Qle_trans (/ (3 * eps)) (sft_p2 (sft_arch_witness (/ (3 * eps))))
                     (sft_p2 (Nat.pred m))).
    - exact (QleT'_to_Qle _ _ Harch).
    - apply (QleT'_to_Qle _ _). apply sft_p2_mono. lia. }
  assert (Harchn : Qle (/ (3 * eps)) (sft_p2 (Nat.pred n))).
  { apply (Qle_trans (/ (3 * eps)) (sft_p2 (sft_arch_witness (/ (3 * eps))))
                     (sft_p2 (Nat.pred n))).
    - exact (QleT'_to_Qle _ _ Harch).
    - apply (QleT'_to_Qle _ _). apply sft_p2_mono. lia. }
  assert (Hlt : Qlt ((1#2)%Q * eps) eps).
  { destruct (Qlt_le_dec ((1#2)%Q * eps) eps) as [Hx | Hbad].
    - exact Hx.
    - exfalso.
      pose proof (Qmult_le_compat_r eps ((1#2)%Q * eps) 2 Hbad
                    (Qlt_le_weak 0 2 (QltT_to_Qlt 0 2 sft_q_0_lt_2))) as Hm1.
      assert (Heq2 : Qeq ((1#2)%Q * eps * 2) eps) by ring.
      pose proof (QleT'_to_Qle _ _ (qle_congr_r (eps * 2) ((1#2)%Q * eps * 2) eps Heq2 Hm1)) as Hm2.
      assert (Hm3 : Qle (2 * eps) (1 * eps)).
      { apply (QleT'_to_Qle (2 * eps) (1 * eps)).
        apply (qle_congr_l (eps * 2) (2 * eps) (1 * eps)).
        - ring.
        - apply (QleT'_to_Qle (eps * 2) (1 * eps)).
          apply (qle_congr_r (eps * 2) eps (1 * eps)).
          + exact (Qeq_sym (1 * eps) eps (Qmult_1_l eps)).
          + exact Hm2. }
      assert (H21 : Qle 2 1).
      { exact (QleT'_to_Qle 2 1 (sft_q_le_cancel_pos 2 1 eps Heps
                   (Qle_to_QleT' (2 * eps) (1 * eps) Hm3))). }
      unfold Qle in H21. cbn [Qnum Qden] in H21. lia. }
  assert (Hm1 : (1 <= m)%nat) by lia.
  assert (Hn1 : (1 <= n)%nat) by lia.
  destruct (le_lt_dec m n) as [Hmn | Hnm].
  - apply Qlt_to_QltT.
    apply (Qle_lt_trans (Qabs (sft_q2_newton m - sft_q2_newton n)) ((1#2)%Q * eps) eps).
    + exact (QleT'_to_Qle _ _ (sft_q2_cauchy_bound m n Hm1 Hmn eps Heps
                 (Qle_to_QleT' _ _ Harchm))).
    + exact Hlt.
  - assert (Hswap : Qeq (Qabs (sft_q2_newton m - sft_q2_newton n))
                        (Qabs (sft_q2_newton n - sft_q2_newton m))).
    { assert (Hring : Qeq (sft_q2_newton m - sft_q2_newton n)
                          (- (sft_q2_newton n - sft_q2_newton m))) by ring.
      transitivity (Qabs (- (sft_q2_newton n - sft_q2_newton m))).
      - exact (qeqT_imp_qeq _ _ (sft_qabs_eq (sft_q2_newton m - sft_q2_newton n)
                       (- (sft_q2_newton n - sft_q2_newton m)) (qeq_imp_qeqT _ _ Hring))).
      - apply Qabs_opp. }
    apply Qlt_to_QltT.
    apply (Qle_lt_trans (Qabs (sft_q2_newton m - sft_q2_newton n)) ((1#2)%Q * eps) eps).
    + apply (QleT'_to_Qle (Qabs (sft_q2_newton m - sft_q2_newton n)) ((1#2)%Q * eps)).
      apply (qle_congr_l (Qabs (sft_q2_newton n - sft_q2_newton m))
                         (Qabs (sft_q2_newton m - sft_q2_newton n))
                         ((1#2)%Q * eps)).
      * exact (Qeq_sym _ _ Hswap).
      * exact (QleT'_to_Qle _ _ (sft_q2_cauchy_bound n m Hn1 (Nat.lt_le_incl n m Hnm)
                     eps Heps (Qle_to_QleT' _ _ Harchn))).
    + exact Hlt.
Defined.

(* ============================================================ *)
(* Assumption audit (one line per carrier theorem).              *)
(* ============================================================ *)

Print Assumptions sft_q2_newton_cauchy.
Print Assumptions sft_q2_fetch.
Print Assumptions sft_q_square_nonneg.
Print Assumptions sft_arch_hits.
