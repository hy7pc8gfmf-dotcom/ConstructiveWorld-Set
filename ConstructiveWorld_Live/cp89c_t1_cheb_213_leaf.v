(* Mission. cp89 supply face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith List PeanoNat Lia Lqa.
Require Import Corelib.Classes.RelationClasses.
Require Import cwb_cp89_lnkit.
Require Import tlT_theorem2.
Require Import cp89c_t1_data_leaf.
Require Import cp89c_t1_lam_leaf.
Require Import cp89c_t1_psi_brackets_leaf.
Require Import tlC_corollary1.
Require Import leaf_constants.

Local Open Scope Q_scope.

(* ==================== the summation laws ==================== *)

(* scalar pull-out over a depth-aligned sum *)
Lemma cp89c_t1_sumf_scal :
  forall (A : Set) (s : Q) (f : A -> Q) (l : list A),
    QeqT (tlT_sumf (fun a => s * f a) l) (s * tlT_sumf f l).
Proof.
  intros A s f l. induction l as [| a l IH].
  - apply qeq_imp_qeqT. unfold Qeq. cbn [tlT_sumf]. rewrite Qmult_0_r. reflexivity.
  - cbn [tlT_sumf]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Qed.

(* the constant-bound pair terms, as opaque atoms: the lra closure of *)
(* the face reads them as single variables; opacity keeps the        *)
(* preprocessing from delta-walking the product structure (the same  *)
(* device as the S6 upper leaf's Opaque events_scaled)               *)
Definition cp89c_t1_P1 : Q :=
  (tlC_sa1 * tlT_L_plus cp89c_t1_D - cp89c_t1_W1 * tlC_sa1)%Q.
Definition cp89c_t1_P2 : Q :=
  (tlC_sb1 * tlT_L_minus cp89c_t1_D + cp89c_t1_W1 * tlC_sb1
   - (tlC_sc1 * tlT_L_plus cp89c_t1_D - cp89c_t1_W1 * tlC_sc1))%Q.

(* the three machine pins: each scaled depth-aligned sum reduces to the *)
(* corresponding constant-bound pair term *)
Lemma cp89c_t1_sa1_m :
    QeqT (tlT_sumf (fun a => (tlT_L_plus cp89c_t1_D - cp89c_t1_W1) / tlT_q a)
                    cp89c_t1_Aup)
         cp89c_t1_P1.
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_sb1_m :
    QeqT (tlT_sumf (fun p => (tlT_L_minus cp89c_t1_D + cp89c_t1_W1)
                               / tlT_q (fst p)) cp89c_t1_I)
         (tlC_sb1 * tlT_L_minus cp89c_t1_D + cp89c_t1_W1 * tlC_sb1).
Proof. vm_compute. apply id_refl.
Qed.

Lemma cp89c_t1_sc1_m :
    QeqT (tlT_sumf (fun p => (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                               / tlT_q (snd p)) cp89c_t1_I)
         (tlC_sc1 * tlT_L_plus cp89c_t1_D - cp89c_t1_W1 * tlC_sc1).
Proof. vm_compute. apply id_refl.
Qed.

(* monotonicity of a depth-aligned sum under pointwise domination *)
Lemma cp89c_t1_sumf_le :
  forall (A : Set) (f g : A -> Q) (l : list A),
    (forall a : A, tlT_InT a l -> QleT' (f a) (g a)) ->
    QleT' (tlT_sumf f l) (tlT_sumf g l).
Proof.
  intros A f g l. induction l as [| a l IH]; intro H.
  - apply le_imp_qleT. apply Qle_refl.
  - cbn [tlT_sumf]. apply le_imp_qleT.
    assert (H1 : (f a <= g a)%Q)
      by (apply qleT_imp_le; apply H; apply tlT_InT_head).
    assert (H2 : (tlT_sumf f l <= tlT_sumf g l)%Q)
      by (apply qleT_imp_le; apply IH; intros b Hb; apply H;
          apply tlT_InT_tail; exact Hb).
    lra.
Qed.

(* ==================== the uniform pointwise bounds ==================== *)

Lemma cp89c_t1_term_ge : forall (K : nat) (a : nat) (x : Q),
    QleT' ((tlT_L_plus cp89c_t1_D - cp89c_t1_W1) / tlT_q a)
          (tlT_term cp89c_t1_hi K x a).
Proof.
  intros K a x. unfold tlT_term.
  apply tlT_div_mono_l. apply cp89c_t1_hi_lower.
Qed.

Lemma cp89c_t1_pair_le : forall (K : nat) (p : nat * nat) (x : Q),
    QleT' (tlT_pair_term cp89c_t1_lo cp89c_t1_hi K x p)
          ((tlT_L_minus cp89c_t1_D + cp89c_t1_W1) / tlT_q (fst p)
           - (tlT_L_plus cp89c_t1_D - cp89c_t1_W1) / tlT_q (snd p)).
Proof.
  intros K p x. unfold tlT_pair_term, tlT_term. apply le_imp_qleT.
  pose proof (qleT_imp_le
    (cp89c_t1_lo K (x / tlT_q (fst p)) / tlT_q (fst p))
    ((tlT_L_minus cp89c_t1_D + cp89c_t1_W1) / tlT_q (fst p))
    (tlT_div_mono_l (cp89c_t1_lo K (x / tlT_q (fst p)))
      (tlT_L_minus cp89c_t1_D + cp89c_t1_W1) (fst p)
      (cp89c_t1_lo_upper K (x / tlT_q (fst p))))) as H1.
  pose proof (qleT_imp_le
    ((tlT_L_plus cp89c_t1_D - cp89c_t1_W1) / tlT_q (snd p))
    (cp89c_t1_hi K (x / tlT_q (snd p)) / tlT_q (snd p))
    (tlT_div_mono_l _ _ (snd p)
      (cp89c_t1_hi_lower K (x / tlT_q (snd p))))) as H2.
  lra.
Qed.

(* ==================== the nat-to-tlC reciprocal sum pins ==================== *)

Lemma cp89c_t1_sa1_q :
    QeqT (tlT_sumf (fun a : nat => / tlT_q a) cp89c_t1_Aup) tlC_sa1.
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_sb1_q :
    QeqT (tlT_sumf (fun p : nat * nat => / tlT_q (fst p)) cp89c_t1_I) tlC_sb1.
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_sc1_q :
    QeqT (tlT_sumf (fun p : nat * nat => / tlT_q (snd p)) cp89c_t1_I) tlC_sc1.
Proof. vm_compute. apply id_refl. Qed.

(* ==================== the (2.13) width budget pin ==================== *)

Definition cp89c_t1_C1 : Q :=
  (tlC_sa1 * tlT_L_plus cp89c_t1_D
   - (tlC_sb1 * tlT_L_minus cp89c_t1_D - tlC_sc1 * tlT_L_plus cp89c_t1_D))%Q.

Lemma cp89c_t1_p213 :
    QleT' (cp89c_t1_W1 * (1 + tlC_sa1 + tlC_sb1 + tlC_sc1)
           + cp89c_t1_G * cp89c_t1_W0)
          (cp89_data_omega_plus + cp89c_t1_C1 - tlT_L_minus cp89c_t1_D).
Proof. vm_compute. apply id_refl. Qed.

(* the split of C1 into the collapsed pair atoms plus the width strip *)
Lemma cp89c_t1_C1_split :
    QeqT cp89c_t1_C1
         (cp89c_t1_P1 - cp89c_t1_P2
          + cp89c_t1_W1 * (tlC_sa1 + tlC_sb1 + tlC_sc1)).
Proof. vm_compute. apply id_refl. Qed.

(* freeze the pair-term atoms for the lra closure *)
Opaque cp89c_t1_P1 cp89c_t1_P2.

(* ==================== the (2.13) face ==================== *)

Lemma cp89c_t1_hyp_213 :
    tlT_hyp_213 cp89c_t1_lo cp89c_t1_hi cp89c_t1_slo cp89c_t1_shi
      cp89c_t1_N cp89c_t1_Aup cp89c_t1_I.
Proof.
  unfold tlT_hyp_213. intros K x Hx. unfold tlT_Tplus.
  set (X := tlT_sumf (fun a => tlT_term cp89c_t1_hi K x a) cp89c_t1_Aup).
  set (Y := tlT_sumf (fun p => tlT_pair_term cp89c_t1_lo cp89c_t1_hi K x p)
              cp89c_t1_I).
  unfold cp89c_t1_lo, cp89c_t1_shi, cp89c_t1_Nq.
  cbv beta.
  assert (Hb : Qle_bool (tlT_q cp89c_t1_N) x = true)
    by exact (id_eq_true _ Hx).
  rewrite Hb.
  cbv [cp89c_t1_h cp89c_t1_W1 cp89c_t1_W0 cp89c_t1_G].
  apply le_imp_qleT.
  (* the Aup sum dominates the constant-bound Aup sum *)
  assert (HX : (cp89c_t1_P1 <= X)%Q).
  {
    assert (H1 : QleT' (tlT_sumf (fun a => (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                                            / tlT_q a) cp89c_t1_Aup)
                       (tlT_sumf (fun a => tlT_term cp89c_t1_hi K x a)
                          cp89c_t1_Aup))
      by (apply cp89c_t1_sumf_le; intros a Hmem; apply cp89c_t1_term_ge).
    apply qleT_imp_le in H1.
    pose proof cp89c_t1_sa1_m as H2m. apply qeqT_imp_qeq in H2m.
    rewrite H2m in H1. fold X in H1. exact H1. }
  (* the I pair sum is dominated by the constant-bound I pair sum *)
  assert (HY : (Y <= cp89c_t1_P2)%Q).
  {
    assert (H1 : QleT' (tlT_sumf (fun p => tlT_pair_term cp89c_t1_lo cp89c_t1_hi K x p)
                          cp89c_t1_I)
                       (tlT_sumf (fun p => (tlT_L_minus cp89c_t1_D + cp89c_t1_W1)
                                             / tlT_q (fst p)
                                           - (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                                             / tlT_q (snd p)) cp89c_t1_I))
      by (apply cp89c_t1_sumf_le; intros p Hmem; apply cp89c_t1_pair_le).
    assert (H2 : QeqT (tlT_sumf (fun p => (tlT_L_minus cp89c_t1_D + cp89c_t1_W1)
                                             / tlT_q (fst p)
                                           - (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                                             / tlT_q (snd p)) cp89c_t1_I)
                      (tlT_sumf (fun p => (tlT_L_minus cp89c_t1_D + cp89c_t1_W1)
                                            / tlT_q (fst p)) cp89c_t1_I
                       - tlT_sumf (fun p => (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                                             / tlT_q (snd p)) cp89c_t1_I))
      by apply tlT_sumf_minus_pair.
    apply qleT_imp_le in H1. apply qeqT_imp_qeq in H2.
    rewrite H2 in H1.
    pose proof cp89c_t1_sb1_m as H3m. apply qeqT_imp_qeq in H3m.
    rewrite H3m in H1.
    pose proof cp89c_t1_sc1_m as H4m. apply qeqT_imp_qeq in H4m.
    rewrite H4m in H1. fold Y in H1. exact H1. }
  (* the two-step closure through the constant intermediate *)
  clearbody X.
  clearbody Y.
  pose proof (qleT_imp_le _ _ cp89c_t1_p213) as Hpin.
  pose proof cp89c_t1_C1_split as Hcs. apply qeqT_imp_qeq in Hcs.
  rewrite Hcs in Hpin.
  cbv [cp89c_t1_W1 cp89c_t1_G cp89c_t1_W0] in Hpin.
  pose proof (qleT_imp_le _ _ (cp89c_t1_p2inv_le_1 K)) as Hp1.
  pose proof (qleT_imp_le 0 (cp89c_t1_p2inv K) (cp89c_t1_p2inv_nonneg K)) as Hp0.
  cbv [cp89c_t1_G cp89c_t1_W0].
  assert (HM : (tlT_L_minus cp89c_t1_D
                + ((1 # 25) - (1 # 25) * cp89c_t1_p2inv K)
                <= cp89_data_omega_plus - (21 # 10) * (1 # 512) * cp89c_t1_p2inv K
                   + cp89c_t1_P1 - cp89c_t1_P2)%Q)
    by lra.
  apply (Qle_trans _ _ _ HM).
  Show.
  lra.
Qed.

(* ==================== closure audit ==================== *)

Print Assumptions cp89c_t1_sumf_scal.
Print Assumptions cp89c_t1_sa1_m.
Print Assumptions cp89c_t1_p213.
Print Assumptions cp89c_t1_sb1_m.
Print Assumptions cp89c_t1_sc1_m.
Print Assumptions cp89c_t1_sumf_le.
Print Assumptions cp89c_t1_term_ge.
Print Assumptions cp89c_t1_pair_le.
Print Assumptions cp89c_t1_sa1_q.
Print Assumptions cp89c_t1_sb1_q.
Print Assumptions cp89c_t1_sc1_q.
Print Assumptions cp89c_t1_p213.
Print Assumptions cp89c_t1_hyp_213.
