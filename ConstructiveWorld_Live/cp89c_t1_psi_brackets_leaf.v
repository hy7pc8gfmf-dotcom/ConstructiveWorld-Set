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
Require Import leaf_constants.

Local Open Scope Q_scope.

(* ==================== the depth kit ==================== *)

(* the halving sequence 1, 1/2, 1/4, ... *)
Fixpoint cp89c_t1_p2inv (K : nat) : Q :=
  match K with
  | O => 1
  | S K1 => (1 # 2) * cp89c_t1_p2inv K1
  end.

(* the saturation width of the psi bracket pair, the sigma-window *)
(* half-width and the room factor: W1 = 1/25, W0 = 1/512, G = 21/10 *)
Definition cp89c_t1_W1 : Q := (1 # 25)%Q.
Definition cp89c_t1_W0 : Q := (1 # 512)%Q.
Definition cp89c_t1_G : Q := (21 # 10)%Q.

(* the approach width of the psi bracket pair at depth K *)
Definition cp89c_t1_h (K : nat) : Q :=
  cp89c_t1_W1 - cp89c_t1_W1 * cp89c_t1_p2inv K.

(* the deep-range branch threshold: the frozen record threshold *)
Definition cp89c_t1_Nq : Q := tlT_q cp89c_t1_N.

(* ==================== the four families ==================== *)

(* the upper psi bracket: the contraction above N, the certified    *)
(* replay constant on the finite segment                            *)
Definition cp89c_t1_hi (K : nat) (y : Q) : Q :=
  if Qle_bool cp89c_t1_Nq y
  then tlT_L_plus cp89c_t1_D - cp89c_t1_h K
  else Lplus_cert.

(* the lower psi bracket *)
Definition cp89c_t1_lo (K : nat) (y : Q) : Q :=
  if Qle_bool cp89c_t1_Nq y
  then tlT_L_minus cp89c_t1_D + cp89c_t1_h K
  else Lminus_cert.

(* the upper sigma bracket: the certified window constant with the  *)
(* shrinking room                                                   *)
Definition cp89c_t1_shi (K : nat) (y : Q) : Q :=
  cp89_data_omega_plus - cp89c_t1_G * cp89c_t1_W0 * cp89c_t1_p2inv K.

(* the lower sigma bracket *)
Definition cp89c_t1_slo (K : nat) (y : Q) : Q :=
  cp89_data_omega_minus + cp89c_t1_G * cp89c_t1_W0 * cp89c_t1_p2inv K.

(* ==================== the kit faces ==================== *)

Lemma cp89c_t1_p2inv_nonneg : forall K : nat, QleT' 0 (cp89c_t1_p2inv K).
Proof.
  induction K as [|K IH].
  - vm_compute. apply id_refl.
  - cbn [cp89c_t1_p2inv]. apply le_imp_qleT.
    apply qleT_imp_le in IH. lra.
Qed.

Lemma cp89c_t1_p2inv_le_1 : forall K : nat, QleT' (cp89c_t1_p2inv K) 1.
Proof.
  induction K as [|K IH].
  - vm_compute. apply id_refl.
  - cbn [cp89c_t1_p2inv]. apply le_imp_qleT.
    apply qleT_imp_le in IH. lra.
Qed.

Lemma cp89c_t1_p2inv_mono : forall K K' : nat, (K <= K')%nat ->
    QleT' (cp89c_t1_p2inv K') (cp89c_t1_p2inv K).
Proof.
  intros K K'. revert K.
  induction K' as [|K' IH]; intros K Hle.
  - assert (HK : K = 0%nat) by lia. rewrite HK.
    apply qleT_of. apply (proj2 (Qle_bool_iff _ _)). apply Qle_refl.
  - destruct (Nat.eq_dec K (S K')) as [Heq | Hne].
    + rewrite Heq. apply qleT_of. apply (proj2 (Qle_bool_iff _ _)). apply Qle_refl.
    + assert (HKle : (K <= K')%nat) by lia.
      cbn [cp89c_t1_p2inv]. apply le_imp_qleT.
      pose proof (IH K HKle) as Hx. apply qleT_imp_le in Hx.
      pose proof (cp89c_t1_p2inv_nonneg K') as Hy. apply qleT_imp_le in Hy.
      lra.
Qed.

Lemma cp89c_t1_p2inv_five : QleT' (cp89c_t1_p2inv 5) (1 # 32)%Q.
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_h_le : forall K : nat, QleT' (cp89c_t1_h K) cp89c_t1_W1.
Proof.
  intro K. unfold cp89c_t1_h. cbv [cp89c_t1_W1]. apply le_imp_qleT.
  pose proof (qleT_imp_le 0 (cp89c_t1_p2inv K) (cp89c_t1_p2inv_nonneg K)). lra.
Qed.

Lemma cp89c_t1_h_nonneg : forall K : nat, QleT' 0 (cp89c_t1_h K).
Proof.
  intro K. unfold cp89c_t1_h. cbv [cp89c_t1_W1]. apply le_imp_qleT.
  pose proof (qleT_imp_le (cp89c_t1_p2inv K) 1 (cp89c_t1_p2inv_le_1 K)). lra.
Qed.

(* ==================== the window crossing pin ==================== *)

(* the saturation width 2 W1 = 2/25 exceeds the constant gap: at    *)
(* depth 5 the pair has crossed, so the sigma window closes         *)
Lemma cp89c_t1_gap_pin :
    QltT (tlT_L_plus cp89c_t1_D - tlT_L_minus cp89c_t1_D)
         ((2 # 25) * (31 # 32))%Q.
Proof. vm_compute. apply id_refl. Qed.

(* ==================== the uniform bounds ==================== *)

Lemma cp89c_t1_hi_lower : forall (K : nat) (z : Q),
    QleT' (tlT_L_plus cp89c_t1_D - cp89c_t1_W1) (cp89c_t1_hi K z).
Proof.
  intros K z. unfold cp89c_t1_hi. destruct (Qle_bool cp89c_t1_Nq z).
  - apply le_imp_qleT.
    pose proof (qleT_imp_le (cp89c_t1_h K) cp89c_t1_W1 (cp89c_t1_h_le K)). lra.
  - apply le_imp_qleT. cbv [cp89c_t1_W1].
    pose proof (qleT_imp_le (tlT_L_plus cp89c_t1_D) Lplus_cert
                 (cp89c_t1_LplusD_le_cert)). lra.
Qed.

Lemma cp89c_t1_lo_upper : forall (K : nat) (z : Q),
    QleT' (cp89c_t1_lo K z) (tlT_L_minus cp89c_t1_D + cp89c_t1_W1).
Proof.
  intros K z. unfold cp89c_t1_lo. destruct (Qle_bool cp89c_t1_Nq z).
  - apply le_imp_qleT.
    pose proof (qleT_imp_le (cp89c_t1_h K) cp89c_t1_W1 (cp89c_t1_h_le K)). lra.
  - apply le_imp_qleT. cbv [cp89c_t1_W1].
    pose proof (qleT_imp_le Lminus_cert (tlT_L_minus cp89c_t1_D)
                 (cp89c_t1_Lminus_le_LminusD)). lra.
Qed.

(* ==================== the monotonicity instances ==================== *)

Lemma cp89c_t1_mono_hi : tlT_mono_hi cp89c_t1_hi.
Proof.
  intros K K' y HK. unfold tlT_mono_hi in *. unfold cp89c_t1_hi.
  assert (HKle : (K <= K')%nat)
    by (apply Nat.leb_le; exact (id_eq_true _ HK)).
  pose proof (qleT_imp_le (cp89c_t1_p2inv K') (cp89c_t1_p2inv K)
               (cp89c_t1_p2inv_mono K K' HKle)) as Hmono.
  destruct (Qle_bool cp89c_t1_Nq y).
  - apply le_imp_qleT. cbv [cp89c_t1_h cp89c_t1_W1]. lra.
  - apply qleT_of. apply (proj2 (Qle_bool_iff _ _)). apply Qle_refl.
Qed.

Lemma cp89c_t1_mono_lo : tlT_mono_lo cp89c_t1_lo.
Proof.
  intros K K' y HK. unfold tlT_mono_lo in *. unfold cp89c_t1_lo.
  assert (HKle : (K <= K')%nat)
    by (apply Nat.leb_le; exact (id_eq_true _ HK)).
  pose proof (qleT_imp_le (cp89c_t1_p2inv K') (cp89c_t1_p2inv K)
               (cp89c_t1_p2inv_mono K K' HKle)) as Hmono.
  destruct (Qle_bool cp89c_t1_Nq y).
  - apply le_imp_qleT. cbv [cp89c_t1_h cp89c_t1_W1]. lra.
  - apply qleT_of. apply (proj2 (Qle_bool_iff _ _)). apply Qle_refl.
Qed.

(* ==================== the sigma window instance ==================== *)

Lemma cp89c_t1_hyp_window :
    tlT_hyp_window cp89c_t1_lo cp89c_t1_hi cp89c_t1_slo cp89c_t1_shi
      cp89_data_omega_plus cp89_data_omega_minus cp89c_t1_N.
Proof.
  unfold tlT_hyp_window. intros x Hx. exists 5%nat. intros K HK.
  assert (HKle : (5 <= K)%nat) by (apply Nat.leb_le; exact (id_eq_true _ HK)).
  pose proof (qleT_imp_le (cp89c_t1_p2inv K) (1 # 32)%Q
               (cp89c_t1_p2inv_mono 5 K HKle)) as Hp5.
  pose proof (qltT_imp_lt _ _ cp89c_t1_gap_pin) as Hgap.
  unfold cp89c_t1_hi, cp89c_t1_lo, cp89c_t1_shi, cp89c_t1_slo, cp89c_t1_Nq.
  cbv beta.
  rewrite (id_eq_true _ Hx).
  cbv [cp89c_t1_h cp89c_t1_W1 cp89c_t1_W0 cp89c_t1_G].
  split; apply qlt_imp_qltT; lra.
Qed.

(* ==================== closure audit ==================== *)

Print Assumptions cp89c_t1_p2inv_nonneg.
Print Assumptions cp89c_t1_p2inv_le_1.
Print Assumptions cp89c_t1_p2inv_mono.
Print Assumptions cp89c_t1_p2inv_five.
Print Assumptions cp89c_t1_h_le.
Print Assumptions cp89c_t1_h_nonneg.
Print Assumptions cp89c_t1_gap_pin.
Print Assumptions cp89c_t1_hi_lower.
Print Assumptions cp89c_t1_lo_upper.
Print Assumptions cp89c_t1_mono_hi.
Print Assumptions cp89c_t1_mono_lo.
Print Assumptions cp89c_t1_hyp_window.
