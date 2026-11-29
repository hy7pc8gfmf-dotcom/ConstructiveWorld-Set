(* ========================================================================= *)
(* Module   : abl_dtr_core2                                                 *)
(* Mission. Premise-discharge layer over the cyclic-rotation theory of      *)
(*   DTPT_Rotation: for every premise slot of the host argument registry      *)
(*   route (canonical-form sortedness of P0, cons-shape nonemptiness, the   *)
(*   nat self-length guard, bool-reflection pins on concrete witness        *)
(*   lists, the cross-phase lower bound on the witness list) or a           *)
(*   premise-free specialization of the host conclusion at a canonical or   *)
(*   witness instance.  The landed Set-world host states the three former   *)
(*   Prop-faced slots (exact-rotation disjunction, phase-detector           *)
(*   reflection, strict-upgrade conjunction) on Set carriers, so all three  *)
(*   are discharged here too: 12 routes + 28 specializations + 3            *)
(*   completion discharges, every statement closed and premise-free.        *)
(* Dependencies. DTPT_Entropy, DTPT_Rotation (data/theorem faces);          *)
(*   S01_BaseRing, S02_CauchyComplete (Id/NatLe/InT/QeqT/QleT'/QltT);       *)
(*   Stdlib QArith/List/Arith/Lia.                                          *)
(* References. DTPT_Rotation.v (consumed theorem faces);                    *)
(*   NsepBudgetVerify.v (header and audit-tail format); S01_BaseRing.v,     *)
(*   LW0LeibWindow.v (decidable-carrier bridge style).                      *)
(* Constructivity. Every statement face is Set-carried (QleT'/QeqT/QltT     *)
(*   bool reflection, Id, NatLe, NeT, InT, Set-level And/Or); zero axioms,  *)
(*   zero premises, nothing admitted, no classical logic.  The only Prop    *)
(*   inside a Set carrier is the cons-constructor Forall bound of the       *)
(*   landed DTPT_Entropy inductive SortedQ : list Q -> Set (mirrored        *)
(*   existing library form, declared here); this layer adds none.           *)
(*   Prop-faced host bridges are consumed in proof bodies only; all         *)
(*   closures are Defined; vm_compute is confined to concrete pins.         *)
(* Build. rocq c -native-compiler no -q -Q <Set Live world root> ""         *)
(*   abl_dtr_core2.v (this directory as workdir).                           *)
(* ========================================================================= *)
From Stdlib Require Import List.
From Stdlib Require Import Arith Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
From Stdlib Require Import QArith.QArith QArith.Qabs.
Require Import DTPT.
Require DTPT_Entropy.
Import DTPT_Entropy.
Import DTPT_Entropy.DTPT_Entropy.
Require DTPT_Rotation.
Import DTPT_Rotation.
Import DTPT_Rotation.DTPT_Rotation.
Import ListNotations.
Open Scope Q_scope.

(* ============================================================ *)
(* Section 1: production routes (12)                                             *)
(* ============================================================ *)

(* The canonical form of P0 is sorted. *)
Theorem dtr_c2_sorted_P0 : forall l : list Q, SortedQ (P0 l).
Proof. intro l. exact (xq_P0_sorted l). Defined.

(* The cons shape of P0 is nonempty, as a Set-level nonemptiness carrier. *)
Theorem dtr_c2_P0_cons_ne : forall (x : Q) (xs : list Q), NeT (P0 (x :: xs)).
Proof.
  intros x xs.
  assert (Hne : P0 (x :: xs) <> []) by exact (xq_P0_cons_ne x xs).
  destruct (P0 (x :: xs)) as [| a rest].
  - contradiction.
  - exact tt.
Defined.

(* The self-length nat guard. *)
Theorem dtr_c2_nat_le_len_id : forall l : list Q, NatLe (length l) (length l).
Proof. intro l. exact (natle_reflT (length l)). Defined.

(* P0 acts as the identity on the witness list [0; 1; 2]. *)
Theorem dtr_c2_P0_wit_012_id : Id (P0 [0; 1; 2]) [0; 1; 2].
Proof. apply eq_imp_id. reflexivity. Defined.

(* The witness list [0; 0; 2] is sorted. *)
Theorem dtr_c2_sorted_wit_002 : SortedQ [0; 0; 2].
Proof. exact sorted_wit_002. Defined.

(* P0 acts as the identity on the witness list [0; 0; 2]. *)
Theorem dtr_c2_P0_wit_002_id : Id (P0 [0; 0; 2]) [0; 0; 2].
Proof. apply eq_imp_id. reflexivity. Defined.

(* The phase detector fires on [0; 1; 2] rotated by one. *)
Theorem dtr_c2_phase_dev_wit_true : Id (phase_dev [0; 1; 2] 1) true.
Proof. vm_compute. exact id_refl. Defined.

(* On the witness list, the true-phase entropy is bounded by the P0-phase
   entropy (Pinf is the identity on a witness list). *)
Theorem dtr_c2_Hadj_pinf_le_P0_wit : forall s : nat,
  QleT' (H_adj (Pinf [0; 1; 2] s)) (H_adj (P0 [0; 1; 2])).
Proof.
  intros s.
  rewrite (id_eq _ _ (Pinf_true_id [0; 1; 2] s)).
  rewrite (id_eq _ _ (dtr_c2_P0_wit_012_id)).
  exact (QleT'_refl (H_adj [0; 1; 2])).
Defined.

(* The Q-order pin 0 <= 1 as a bool-reflection carrier. *)
Theorem dtr_c2_QleT_0_1 : QleT' 0 1.
Proof. vm_compute. exact id_refl. Defined.

(* The endpoint bounds of the unit interval as a Set pair. *)
Theorem dtr_c2_QleT_01_bounds : And (QleT' 0 0) (QleT' 0 1).
Proof. exact (QleT'_refl 0, dtr_c2_QleT_0_1). Defined.

(* Canonical nonnegative rationals: 0 <= Z.of_nat n # 1. *)
Theorem dtr_c2_QleT_0_of_nat : forall n : nat, QleT' 0 ((Z.of_nat n # 1)%Q).
Proof.
  intro n. apply Qle_to_QleT'. unfold Qle. simpl. lia.
Defined.

(* On the witness list [0; 0; 2] the two phases carry equal entropy. *)
Theorem dtr_c2_Hadj_phase_eq_wit : forall s : nat,
  QeqT (H_adj (P0 [0; 0; 2])) (H_adj (Pinf [0; 0; 2] s)).
Proof.
  intros s.
  rewrite (id_eq _ _ (dtr_c2_P0_wit_002_id)).
  rewrite (id_eq _ _ (Pinf_true_id [0; 0; 2] s)).
  apply qeq_imp_qeqT. apply Qeq_refl.
Defined.

(* On the witness list the entropy judge compares in reverse: 3 > 2. *)
Theorem dtr_c2_Qle_bool_Hadj_wit_false :
  Id (Qle_bool (H_adj (rotc 1 [0; 1; 2])) (H_adj (P0 [0; 1; 2]))) false.
Proof. vm_compute. exact id_refl. Defined.

(* ============================================================ *)
(* Section 2: premise-free specializations (28)                                  *)
(* Each item applies a host theorem with every argument given                    *)
(* explicitly, the premise slots fed by the Section 1 routes.                    *)
(* ============================================================ *)

Theorem dtr_c2_H_adj_rotc_ub3_P0cons :
  forall (k : nat) (x : Q) (l : list Q),
    QleT' (H_adj (rotc k (P0 (x :: l))))
          (3 * (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros k x l.
  exact (H_adj_rotc_ub3 k (P0 (x :: l)) (dtr_c2_sorted_P0 (x :: l))
                        (dtr_c2_P0_cons_ne x l)).
Defined.

Theorem dtr_c2_Hsup_cyc_ub_P0cons :
  forall (n : nat) (x : Q) (l : list Q),
    QleT' (Hsup_cyc (P0 (x :: l)) n)
          (3 * (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros n x l.
  exact (Hsup_cyc_ub (P0 (x :: l)) n (dtr_c2_sorted_P0 (x :: l))
                     (dtr_c2_P0_cons_ne x l)).
Defined.

Theorem dtr_c2_hs_skipn_app_le_len :
  forall (b c : list Q), Id (skipn (length b) (b ++ c)) (skipn (length b) b ++ c).
Proof.
  intros b c. exact (hs_skipn_app_le b (length b) c (dtr_c2_nat_le_len_id b)).
Defined.

Theorem dtr_c2_hs_firstn_app_le_len :
  forall (b c : list Q), Id (firstn (length b) (b ++ c)) (firstn (length b) b).
Proof.
  intros b c. exact (hs_firstn_app_le b (length b) c (dtr_c2_nat_le_len_id b)).
Defined.

Theorem dtr_c2_hs_skipn_app_r_len :
  forall (a c : list Q), Id (skipn (length a) (a ++ c)) (skipn (length a - length a) c).
Proof.
  intros a c. exact (hs_skipn_app_r a (length a) c (natle_reflT (length a))).
Defined.

Theorem dtr_c2_rotc_add_local_wit :
  Id (rotc 1 (rotc 1 [0; 1; 2])) (rotc 2 [0; 1; 2]).
Proof.
  assert (Hg : NatLe (1 + 1) (length [0; 1; 2]))
    by (apply NatLe_lift; simpl; lia).
  pose proof (id_eq _ _ (rotc_add_local 1 1 [0; 1; 2] Hg)) as E.
  apply eq_imp_id. exact E.
Defined.

Theorem dtr_c2_qmax2_le_refl : forall x : Q, QleT' (qmax2 x x) x.
Proof. intro x. exact (qmax2_le x x (QleT'_refl x)). Defined.

Theorem dtr_c2_Hsup_cyc_mono_from_0 :
  forall (l : list Q) (b : nat), QleT' (Hsup_cyc l 0) (Hsup_cyc l b).
Proof.
  intros l b. exact (Hsup_cyc_mono_from l 0 b (NatLe_lift 0 b (Nat.le_0_l b))).
Defined.

Theorem dtr_c2_Hsup_cyc_step_frozen_len :
  forall l : list Q, QeqT (Hsup_cyc l (S (length l))) (Hsup_cyc l (length l)).
Proof.
  intro l. exact (Hsup_cyc_step_frozen l (length l) (dtr_c2_nat_le_len_id l)).
Defined.

Theorem dtr_c2_Hsup_cyc_stable_wit :
  QeqT (Hsup_cyc [0; 1; 2] 7) (Hsup_cyc [0; 1; 2] (length [0; 1; 2])).
Proof.
  assert (Hg : NatLe (length [0; 1; 2]) 7) by (apply NatLe_lift; simpl; lia).
  exact (Hsup_cyc_stable [0; 1; 2] 7 Hg).
Defined.

Theorem dtr_c2_rs_le_double_nat : forall n : nat,
  QleT' ((Z.of_nat n # 1)%Q) (2 * (Z.of_nat n # 1)%Q).
Proof.
  intro n. exact (rs_le_double (Z.of_nat n # 1)%Q (dtr_c2_QleT_0_of_nat n)).
Defined.

Theorem dtr_c2_rotc_periodic_len :
  forall l : list Q, Id (rotc (length l + length l) l) (rotc (length l) l).
Proof.
  intro l. exact (rotc_periodic l (length l) (dtr_c2_nat_le_len_id l)).
Defined.

Theorem dtr_c2_rs_lastq_cons_ne_cons :
  forall (x y : Q) (ys : list Q), Id (lastq (x :: y :: ys)) (lastq (y :: ys)).
Proof.
  intros x y ys. exact (rs_lastq_cons_ne x (y :: ys) tt).
Defined.

Theorem dtr_c2_rs_lastq_firstn_hd_skipn_cons2 :
  forall (x y : Q) (l : list Q),
    Id (lastq (firstn 2 (x :: y :: l))) (hd 0 (skipn 1 (x :: y :: l))).
Proof.
  intros x y l.
  assert (Hg : NatLe (S 1) (length (x :: y :: l)))
    by (apply NatLe_lift; simpl; lia).
  exact (rs_lastq_firstn_hd_skipn (x :: y :: l) 1 Hg).
Defined.

Theorem dtr_c2_rs_skipn_S_incl_cons2 :
  forall (x y : Q) (l : list Q), InT y (skipn 0 (x :: y :: l)).
Proof.
  intros x y l.
  assert (Hin : InT y (skipn 1 (x :: y :: l))) by (simpl; apply InT_here).
  exact (rs_skipn_S_incl (x :: y :: l) 0 y Hin).
Defined.

Theorem dtr_c2_rs_seam_order_wit :
  QleT' (lastq (firstn 1 [0; 0; 2])) (hd 0 (skipn 1 [0; 0; 2])).
Proof.
  assert (Hlen : NatLe (S 1) (length [0; 0; 2]))
    by (apply NatLe_lift; simpl; lia).
  exact (rs_seam_order [0; 0; 2] 1 dtr_c2_sorted_wit_002 (natle_reflT 1) Hlen).
Defined.

Theorem dtr_c2_rotc_class_sharp_ub_P0cons :
  forall (k : nat) (x : Q) (l : list Q),
    QleT' (H_adj (rotc k (P0 (x :: l))))
          (2 * (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros k x l.
  exact (rotc_class_sharp_ub (P0 (x :: l)) k (dtr_c2_sorted_P0 (x :: l))).
Defined.

(* The P0 phase minimizes the adjusted entropy; in the landed host the
   bound is unconditional, so no permutation carrier is needed. *)
Theorem dtr_c2_phcyc_min_refl :
  forall l : list Q, QleT' (H_adj (P0 l)) (H_adj l).
Proof.
  intro l.
  assert (H : QleT' (H_adj (P0 l)) (H_adj (rotc 0 l)))
    by exact (rotc_P0_min l 0).
  rewrite (id_eq _ _ (rotc_0 l)) in H. exact H.
Defined.

Theorem dtr_c2_phase_dev_le_wit :
  QleT' (H_adj (P0 [0; 1; 2])) (H_adj (rotc 1 [0; 1; 2])).
Proof.
  exact (phase_dev_le [0; 1; 2] 1 dtr_c2_phase_dev_wit_true).
Defined.

Theorem dtr_c2_phcyc_qle_false_lt_wit : QltT 0 1.
Proof.
  assert (E : Id (Qle_bool 1 0) false) by (vm_compute; exact id_refl).
  exact (phcyc_qle_false_ltT 0 1 E).
Defined.

Theorem dtr_c2_phase_dev_stable_wit :
  QeqT (H_adj (rotc 0 [0; 1; 2])) (H_adj (P0 [0; 1; 2])).
Proof.
  assert (E : Id (phase_dev [0; 1; 2] 0) false)
    by (vm_compute; exact id_refl).
  exact (phase_dev_stable [0; 1; 2] 0 E).
Defined.

Theorem dtr_c2_phase_dev_0_of_sorted_wit :
  Id (phase_dev [0; 1; 2] 0) false.
Proof.
  exact (phase_dev_0_of_sorted [0; 1; 2] dtr_c2_P0_wit_012_id).
Defined.

Theorem dtr_c2_H_lam_anti_mono_01 :
  forall (l : list Q) (s : nat), QleT' (H_lam l s 1) (H_lam l s 0).
Proof.
  intros l s. exact (H_lam_anti_mono l s 0 1 dtr_c2_QleT_0_1).
Defined.

Theorem dtr_c2_H_lam_mono_diff_wit :
  forall s : nat, QleT' (H_lam [0; 1; 2] s 0) (H_lam [0; 1; 2] s 1).
Proof.
  intros s.
  exact (H_lam_mono_diff [0; 1; 2] s 0 1 (dtr_c2_Hadj_pinf_le_P0_wit s)
                         dtr_c2_QleT_0_1).
Defined.

Theorem dtr_c2_H_lam_const_when_eq_wit :
  forall (s : nat) (lam : Q), QeqT (H_lam [0; 0; 2] s lam) (H_adj (P0 [0; 0; 2])).
Proof.
  intros s lam.
  exact (H_lam_const_when_eq [0; 0; 2] s lam (dtr_c2_Hadj_phase_eq_wit s)).
Defined.

Theorem dtr_c2_lam_opt_min_0 : forall h0 h1 : Q,
  QleT' (lam_opt h0 h1 * h0 + (1 - lam_opt h0 h1) * h1)
        (0 * h0 + (1 - 0) * h1).
Proof.
  intros h0 h1.
  exact (lam_opt_min h0 h1 0 (QleT'_refl 0, dtr_c2_QleT_0_1)).
Defined.

Theorem dtr_c2_H_lam_lam_opt_min_0 :
  forall (l : list Q) (s : nat),
    QleT' (H_lam l s (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s))))
          (H_lam l s 0).
Proof.
  intros l s.
  exact (H_lam_lam_opt_min l s 0 (QleT'_refl 0, dtr_c2_QleT_0_1)).
Defined.

Theorem dtr_c2_lam_opt_min_align_0 :
  forall (l : list Q) (s : nat),
    QleT' (H_lam l s (align_lambda (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s)))))
          (H_lam l s 0).
Proof.
  intros l s.
  exact (lam_opt_min_align l s 0 (QleT'_refl 0, dtr_c2_QleT_0_1)).
Defined.

(* ============================================================ *)
(* Section 3: completion discharges (3)                                          *)
(* The landed host carries these three conclusion faces on Set                   *)
(* carriers, so the corresponding slots discharge in place too.                  *)
(* ============================================================ *)

Theorem dtr_c2_H_adj_rotc_sorted_exact_P0cons :
  forall (k : nat) (x : Q) (l : list Q),
    Or (QeqT (H_adj (rotc k (P0 (x :: l))))
             ((lastq (P0 (x :: l)) - hd 0 (skipn k (P0 (x :: l))))
              + (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))
              + (lastq (firstn k (P0 (x :: l))) - hd 0 (P0 (x :: l)))))
       (QeqT (H_adj (rotc k (P0 (x :: l))))
             (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros k x l.
  exact (H_adj_rotc_sorted_exact k (P0 (x :: l)) (dtr_c2_sorted_P0 (x :: l))).
Defined.

Theorem dtr_c2_phase_dev_rec_ne_wit :
  Id (Qeq_bool (H_adj (P0 [0; 1; 2])) (H_adj (rotc 1 [0; 1; 2]))) false.
Proof.
  exact (phase_dev_rec_ne [0; 1; 2] 1 dtr_c2_phase_dev_wit_true).
Defined.

Theorem dtr_c2_phase_dev_strict_wit :
  And (Id (phase_dev [0; 1; 2] 1) true)
      (QltT (H_adj (P0 [0; 1; 2])) (H_adj (rotc 1 [0; 1; 2]))).
Proof.
  exact (phase_dev_strict_of_num [0; 1; 2] 1 dtr_c2_Qle_bool_Hadj_wit_false).
Defined.

(* ============================================================ *)
(* Section 4: assumption audit (one line per theorem, 43 total)                  *)
(* ============================================================ *)

Print Assumptions dtr_c2_sorted_P0.
Print Assumptions dtr_c2_P0_cons_ne.
Print Assumptions dtr_c2_nat_le_len_id.
Print Assumptions dtr_c2_P0_wit_012_id.
Print Assumptions dtr_c2_sorted_wit_002.
Print Assumptions dtr_c2_P0_wit_002_id.
Print Assumptions dtr_c2_phase_dev_wit_true.
Print Assumptions dtr_c2_Hadj_pinf_le_P0_wit.
Print Assumptions dtr_c2_QleT_0_1.
Print Assumptions dtr_c2_QleT_01_bounds.
Print Assumptions dtr_c2_QleT_0_of_nat.
Print Assumptions dtr_c2_Hadj_phase_eq_wit.
Print Assumptions dtr_c2_Qle_bool_Hadj_wit_false.
Print Assumptions dtr_c2_H_adj_rotc_ub3_P0cons.
Print Assumptions dtr_c2_Hsup_cyc_ub_P0cons.
Print Assumptions dtr_c2_hs_skipn_app_le_len.
Print Assumptions dtr_c2_hs_firstn_app_le_len.
Print Assumptions dtr_c2_hs_skipn_app_r_len.
Print Assumptions dtr_c2_rotc_add_local_wit.
Print Assumptions dtr_c2_qmax2_le_refl.
Print Assumptions dtr_c2_Hsup_cyc_mono_from_0.
Print Assumptions dtr_c2_Hsup_cyc_step_frozen_len.
Print Assumptions dtr_c2_Hsup_cyc_stable_wit.
Print Assumptions dtr_c2_rs_le_double_nat.
Print Assumptions dtr_c2_rotc_periodic_len.
Print Assumptions dtr_c2_rs_lastq_cons_ne_cons.
Print Assumptions dtr_c2_rs_lastq_firstn_hd_skipn_cons2.
Print Assumptions dtr_c2_rs_skipn_S_incl_cons2.
Print Assumptions dtr_c2_rs_seam_order_wit.
Print Assumptions dtr_c2_rotc_class_sharp_ub_P0cons.
Print Assumptions dtr_c2_phcyc_min_refl.
Print Assumptions dtr_c2_phase_dev_le_wit.
Print Assumptions dtr_c2_phcyc_qle_false_lt_wit.
Print Assumptions dtr_c2_phase_dev_stable_wit.
Print Assumptions dtr_c2_phase_dev_0_of_sorted_wit.
Print Assumptions dtr_c2_H_lam_anti_mono_01.
Print Assumptions dtr_c2_H_lam_mono_diff_wit.
Print Assumptions dtr_c2_H_lam_const_when_eq_wit.
Print Assumptions dtr_c2_lam_opt_min_0.
Print Assumptions dtr_c2_H_lam_lam_opt_min_0.
Print Assumptions dtr_c2_lam_opt_min_align_0.
Print Assumptions dtr_c2_H_adj_rotc_sorted_exact_P0cons.
Print Assumptions dtr_c2_phase_dev_rec_ne_wit.
Print Assumptions dtr_c2_phase_dev_strict_wit.
