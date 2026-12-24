(* Mission. cp89 supply face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith List PeanoNat Lia Lqa.
Require Import cwb_cp89_lnkit.
Require Import tlT_theorem2.
Require Import cp89c_t1_data_leaf.
Require Import cp89c_t1_lam_leaf.
Require Import cp89c_t1_psi_brackets_leaf.
Require Import tlC_corollary1.
Require Import leaf_constants.

Local Open Scope Q_scope.

(* ==================== the summation law ==================== *)

(* monotonicity of a depth-aligned sum under pointwise domination *)
Lemma cp89c_t1s_sumf_le :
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

Lemma cp89c_t1s_term_ge : forall (K : nat) (a : nat) (x : Q),
    QleT' ((tlT_L_plus cp89c_t1_D - cp89c_t1_W1) / tlT_q a)
          (tlT_term cp89c_t1_hi K x a).
Proof.
  intros K a x. unfold tlT_term.
  apply tlT_div_mono_l. apply cp89c_t1_hi_lower.
Qed.

Lemma cp89c_t1s_pair_le : forall (K : nat) (p : nat * nat) (x : Q),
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

(* ==================== the collapsed pair-term atoms ==================== *)

(* the Alo upper-sum bound atom and the J pair-sum bound atom *)
Definition cp89c_t1_P3 : Q :=
  (tlC_sa2 * tlT_L_plus cp89c_t1_D - cp89c_t1_W1 * tlC_sa2)%Q.
Definition cp89c_t1_P4 : Q :=
  (tlC_sb2 * tlT_L_minus cp89c_t1_D + cp89c_t1_W1 * tlC_sb2
   - (tlC_sc2 * tlT_L_plus cp89c_t1_D - cp89c_t1_W1 * tlC_sc2))%Q.

(* ==================== the nat-to-tlC reciprocal sum pins ==================== *)

Lemma cp89c_t1_sa2_m :
    QeqT (tlT_sumf (fun a => (tlT_L_plus cp89c_t1_D - cp89c_t1_W1) / tlT_q a)
                    cp89c_t1_Alo)
         cp89c_t1_P3.
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_sb2_m :
    QeqT (tlT_sumf (fun p => (tlT_L_minus cp89c_t1_D + cp89c_t1_W1)
                               / tlT_q (fst p)) cp89c_t1_J)
         (tlC_sb2 * tlT_L_minus cp89c_t1_D + cp89c_t1_W1 * tlC_sb2).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_sc2_m :
    QeqT (tlT_sumf (fun p => (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                               / tlT_q (snd p)) cp89c_t1_J)
         (tlC_sc2 * tlT_L_plus cp89c_t1_D - cp89c_t1_W1 * tlC_sc2).
Proof. vm_compute. apply id_refl. Qed.

(* ==================== the (2.14) width budget pin ==================== *)

Definition cp89c_t1_C2 : Q :=
  (- (tlC_sa2 * tlT_L_plus cp89c_t1_D)
   + (tlC_sb2 * tlT_L_minus cp89c_t1_D
      - tlC_sc2 * tlT_L_plus cp89c_t1_D))%Q.

Lemma cp89c_t1_p214 :
    QleT' (cp89c_t1_W1 * (1 + tlC_sa2 + tlC_sb2 + tlC_sc2))
          (tlT_L_plus cp89c_t1_D - cp89_data_omega_minus - cp89c_t1_C2).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_C2_split :
    QeqT cp89c_t1_C2
         (- cp89c_t1_P3 + cp89c_t1_P4
          - cp89c_t1_W1 * (tlC_sa2 + tlC_sb2 + tlC_sc2)).
Proof. vm_compute. apply id_refl. Qed.

(* freeze the pair-term atoms for the lra closure *)
Opaque cp89c_t1_P3 cp89c_t1_P4.

(* ==================== the (2.14) face ==================== *)

Lemma cp89c_t1_hyp_214 :
    tlT_hyp_214 cp89c_t1_lo cp89c_t1_hi cp89c_t1_slo cp89c_t1_shi
      cp89c_t1_N cp89c_t1_Alo cp89c_t1_J.
Proof.
  unfold tlT_hyp_214. intros K x Hx. unfold tlT_Tminus.
  set (T := - tlT_sumf (fun a => tlT_term cp89c_t1_hi K x a) cp89c_t1_Alo
            + tlT_sumf (fun p => tlT_pair_term cp89c_t1_lo cp89c_t1_hi K x p)
                  cp89c_t1_J).
  unfold cp89c_t1_slo, cp89c_t1_hi, cp89c_t1_Nq.
  cbv beta.
  assert (Hb : Qle_bool (tlT_q cp89c_t1_N) x = true)
    by exact (id_eq_true _ Hx).
  rewrite Hb.
  cbv [cp89c_t1_h cp89c_t1_W1 cp89c_t1_W0 cp89c_t1_G].
  apply le_imp_qleT.
  (* the Alo sum dominates the constant-bound Alo sum *)
  assert (HA : (cp89c_t1_P3
                <= tlT_sumf (fun a => tlT_term cp89c_t1_hi K x a)
                     cp89c_t1_Alo)%Q).
  {
    assert (H1 : QleT' (tlT_sumf (fun a => (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                                            / tlT_q a) cp89c_t1_Alo)
                       (tlT_sumf (fun a => tlT_term cp89c_t1_hi K x a)
                          cp89c_t1_Alo))
      by (apply cp89c_t1s_sumf_le; intros a Hmem; apply cp89c_t1s_term_ge).
    apply qleT_imp_le in H1.
    pose proof cp89c_t1_sa2_m as H2m. apply qeqT_imp_qeq in H2m.
    rewrite H2m in H1. exact H1. }
  (* the J pair sum is dominated by the constant-bound J pair sum *)
  assert (HJ : (tlT_sumf (fun p => tlT_pair_term cp89c_t1_lo cp89c_t1_hi K x p)
                    cp89c_t1_J
                <= cp89c_t1_P4)%Q).
  {
    assert (H1 : QleT' (tlT_sumf (fun p => tlT_pair_term cp89c_t1_lo cp89c_t1_hi K x p)
                          cp89c_t1_J)
                       (tlT_sumf (fun p => (tlT_L_minus cp89c_t1_D + cp89c_t1_W1)
                                             / tlT_q (fst p)
                                           - (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                                             / tlT_q (snd p)) cp89c_t1_J))
      by (apply cp89c_t1s_sumf_le; intros p Hmem; apply cp89c_t1s_pair_le).
    assert (H2 : QeqT (tlT_sumf (fun p => (tlT_L_minus cp89c_t1_D + cp89c_t1_W1)
                                             / tlT_q (fst p)
                                           - (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                                             / tlT_q (snd p)) cp89c_t1_J)
                      (tlT_sumf (fun p => (tlT_L_minus cp89c_t1_D + cp89c_t1_W1)
                                            / tlT_q (fst p)) cp89c_t1_J
                       - tlT_sumf (fun p => (tlT_L_plus cp89c_t1_D - cp89c_t1_W1)
                                             / tlT_q (snd p)) cp89c_t1_J))
      by apply tlT_sumf_minus_pair.
    apply qleT_imp_le in H1. apply qeqT_imp_qeq in H2.
    rewrite H2 in H1.
    pose proof cp89c_t1_sb2_m as H3m. apply qeqT_imp_qeq in H3m.
    rewrite H3m in H1.
    pose proof cp89c_t1_sc2_m as H4m. apply qeqT_imp_qeq in H4m.
    rewrite H4m in H1. exact H1. }
  (* the one-step closure: the width pin plus the two sum bounds *)
  pose proof (qleT_imp_le _ _ cp89c_t1_p214) as Hpin.
  pose proof cp89c_t1_C2_split as Hcs. apply qeqT_imp_qeq in Hcs.
  rewrite Hcs in Hpin.
  cbv [cp89c_t1_W1 cp89c_t1_G cp89c_t1_W0] in Hpin.
  pose proof (qleT_imp_le _ _ (cp89c_t1_p2inv_le_1 K)) as Hp1.
  pose proof (qleT_imp_le 0 (cp89c_t1_p2inv K) (cp89c_t1_p2inv_nonneg K)) as Hp0.
  cbv [cp89c_t1_G cp89c_t1_W0].
  assert (HT : (- tlT_sumf (fun a => tlT_term cp89c_t1_hi K x a) cp89c_t1_Alo
                + tlT_sumf (fun p => tlT_pair_term cp89c_t1_lo cp89c_t1_hi K x p)
                      cp89c_t1_J
                <= - cp89c_t1_P3 + cp89c_t1_P4)%Q) by lra.
  fold T in HT. clearbody T.
  lra.
Qed.

(* ==================== closure audit ==================== *)

Print Assumptions cp89c_t1s_sumf_le.
Print Assumptions cp89c_t1s_term_ge.
Print Assumptions cp89c_t1s_pair_le.
Print Assumptions cp89c_t1_sa2_m.
Print Assumptions cp89c_t1_sb2_m.
Print Assumptions cp89c_t1_sc2_m.
Print Assumptions cp89c_t1_p214.
Print Assumptions cp89c_t1_C2_split.
Print Assumptions cp89c_t1_hyp_214.
