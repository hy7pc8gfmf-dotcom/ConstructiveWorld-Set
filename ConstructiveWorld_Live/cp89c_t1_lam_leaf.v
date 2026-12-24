(* Mission. cp89 supply face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith List.
Require Import cwb_cp89_lnkit.
Require Import tlT_theorem2.
Require Import cp89c_t1_data_leaf.
Require Import tlC_corollary1.
Require Import leaf_constants.

Local Open Scope Q_scope.

(* ==================== the lambda-order face ==================== *)

(* tlT_hyp_lam asks: for p <= q < N, lam+ does not increase and lam-  *)
(* does not decrease.  On the constant pair both components hold at   *)
(* equality, independent of p and q: the two booleans are closed.     *)
Lemma cp89c_t1_hyp_lam :
  tlT_hyp_lam (tlT_N cp89c_t1_D)
    cp89c_t1_lam_minus cp89c_t1_lam_plus.
Proof.
  intros p q Hpq Hq. split; apply id_refl.
Qed.

(* ==================== the self-justified pair identity ==================== *)

(* the six sums of (2.17)/(2.18) as the tlC instance reads them; the  *)
(* nat-side conversion of the data agrees with them by computation    *)
Definition cp89c_t1_sa1 : Q := tlC_sa1.
Definition cp89c_t1_sb1 : Q := tlC_sb1.
Definition cp89c_t1_sc1 : Q := tlC_sc1.
Definition cp89c_t1_sa2 : Q := tlC_sa2.
Definition cp89c_t1_sb2 : Q := tlC_sb2.
Definition cp89c_t1_sc2 : Q := tlC_sc2.

Lemma cp89c_t1_L_plus_fixed :
  QeqT (tlT_L_plus cp89c_t1_D)
       (tlC_fixed_plus cp89_data_omega_plus
         cp89c_t1_sa1 cp89c_t1_sb1 cp89c_t1_sc1
         Lplus_cert Lminus_cert).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_L_minus_fixed :
  QeqT (tlT_L_minus cp89c_t1_D)
       (tlC_fixed_minus cp89_data_omega_minus
         cp89c_t1_sa2 cp89c_t1_sb2 cp89c_t1_sc2
         Lplus_cert Lminus_cert).
Proof. vm_compute. apply id_refl. Qed.

(* ==================== the certified window of the data constants ==================== *)

Lemma cp89c_t1_Lp_le_LplusD : QleT' tlC_Lp (tlT_L_plus cp89c_t1_D).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_LplusD_le_cert : QleT' (tlT_L_plus cp89c_t1_D) Lplus_cert.
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_Lminus_le_LminusD : QleT' Lminus_cert (tlT_L_minus cp89c_t1_D).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_LminusD_le_Lm : QleT' (tlT_L_minus cp89c_t1_D) tlC_Lm.
Proof. vm_compute. apply id_refl. Qed.

(* ==================== the (2.41) endpoints on the data constants ==================== *)

Lemma cp89c_t1_c41l_lt_LminusD : QltT' cp89_data_c41l (tlT_L_minus cp89c_t1_D).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_LplusD_lt_c41u : QltT' (tlT_L_plus cp89c_t1_D) cp89_data_c41u.
Proof. vm_compute. apply id_refl. Qed.

(* ==================== closure audit ==================== *)

Print Assumptions cp89c_t1_hyp_lam.
Print Assumptions cp89c_t1_L_plus_fixed.
Print Assumptions cp89c_t1_L_minus_fixed.
Print Assumptions cp89c_t1_Lp_le_LplusD.
Print Assumptions cp89c_t1_LplusD_le_cert.
Print Assumptions cp89c_t1_Lminus_le_LminusD.
Print Assumptions cp89c_t1_LminusD_le_Lm.
Print Assumptions cp89c_t1_c41l_lt_LminusD.
Print Assumptions cp89c_t1_LplusD_lt_c41u.
