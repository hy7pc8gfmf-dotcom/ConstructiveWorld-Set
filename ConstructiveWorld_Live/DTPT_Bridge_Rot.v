(* ========================================================================= *)
(* Module   : DTPT_Bridge_Rot                                               *)
(* Mission.  Computable bridges over the true-rotation family of the Q-list *)
(*            entropy development: two-way dispatch [rdec], deviation-      *)
(*            detector dichotomy [phase_dev_dec], a sorted-list no-deviation*)
(*            face at the frozen index, dispatch [phase_classify_ne_PMid_   *)
(*            dec] (tag never the middle), exact-spread certificate         *)
(*            [H_adj_Pmid_sorted_spread], freeze/half-twist anchors, cross- *)
(*            family agreement of [H_lam_cyc]/[H_lam_pmid] under sorting,   *)
(*            one bundled record, three extraction units, closed-context    *)
(*            audit.                                                        *)
(* Dependencies. S01_BaseRing (Id/NatLe/And), S02_CauchyComplete (QeqT/     *)
(*            QleT'), DTPT_Entropy (P0/Pinf/H_adj/SortedQ, xq toolbox),     *)
(*            DTPT_Rotation (rotc/Pmid/phase tag/lambda families); Stdlib   *)
(*            QArith/List/Extraction.                                       *)
(* References. DTPT_Rotation.v :465/:1213/:1945/:2070/:2209 (consumed       *)
(*            faces); DTPT_Entropy.v :675/:738 (sorted faces);              *)
(*            DTPT_Bridge_Dig.v (the decision-sum precedent).               *)
(* Constructivity. Every statement face is Set-carried: Id-of-bool equality, *)
(*            the QeqT/QleT' faces, sigT records, and the informative       *)
(*            two-way dispatch sum [rdec]; zero Prop sits in any carrier,   *)
(*            no Qlt-in-sigT mirror; Prop-side reasoning stays inside       *)
(*            proof bodies; all proofs close Defined (no pure-Prop          *)
(*            statement, hence no Qed); vm_compute confined to concrete     *)
(*            numeric pins; zero axioms, zero admits, no classical logic.   *)
(* Build.     rocq c -native-compiler no -q -Q <Set Live world root> ""     *)
(*            DTPT_Bridge_Rot.v (this directory as workdir).                *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import List.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import DTPT_Entropy.
Import DTPT_Entropy.
Import DTPT_Entropy.DTPT_Entropy.
Require Import DTPT_Rotation.
Import DTPT_Rotation.
Import DTPT_Rotation.DTPT_Rotation.
Import ListNotations.
Open Scope Q_scope.

(* ==================== Section 0: the dispatch sum ==================== *)

(* Informative two-way sum: both branches carry Set certificates. This is   *)
(* the informative counterpart of stdlib sumbool, whose branches are        *)
(* Prop-limited and cannot carry Set-layer evidence; same shape as the      *)
(* library decision-sum precedent.                                          *)
Inductive rdec (A B : Type) : Type :=
| rdec_l (a : A)
| rdec_r (b : B).

(* ==================== Section 1: the deviation detector ==================== *)

(* Computable dichotomy for the boolean deviation detector: either the      *)
(* detector value is true or it is false, each branch carried as a Set      *)
(* identity certificate.                                                    *)
Theorem phase_dev_dec : forall (l : list Q) (k : nat),
  rdec (Id (phase_dev l k) true) (Id (phase_dev l k) false).
Proof.
  intros l k. destruct (phase_dev l k).
  - left. exact id_refl.
  - right. exact id_refl.
Defined.

(* Sorting guarantees no deviation at the frozen index: the identity face   *)
(* computed from the detector definition, the rotation freeze law, and the  *)
(* sorted-face identity of the ordered copy.                                *)
Theorem phase_dev_0_sorted_face : forall l : list Q,
  SortedQ l -> Id (phase_dev l 0%nat) false.
Proof.
  intros l HS. unfold phase_dev.
  rewrite (id_eq _ _ (rotc_0 l)).
  rewrite (id_eq _ _ (xq_sortQ_P0_id l HS)).
  rewrite (id_eq _ _
    (Qeqb_true_of (H_adj l) (H_adj l) (Qeq_refl (H_adj l)))).
  apply eq_imp_id. reflexivity.
Defined.

(* ==================== Section 2: the phase tag dispatch ==================== *)

(* Two-way dispatch showing the phase tag is never the middle tag: the      *)
(* classification decision tree returns the first-phase tag or the third,   *)
(* each branch carried as a Set identity certificate.                       *)
Theorem phase_classify_ne_PMid_dec : forall (l : list Q) (s : nat),
  rdec (Id (phase_classify l s) PhP0) (Id (phase_classify l s) PhPinf).
Proof.
  intros l s. unfold phase_classify. cbv zeta.
  destruct (Qeq_bool (H_adj (P0 l)) (H_adj (Pmid l s 0%nat))) eqn:E1.
  - left. exact id_refl.
  - destruct (Qeq_bool (H_adj (Pmid l s 0%nat)) (H_adj (Pinf l s)))
      eqn:E2.
    + right. exact id_refl.
    + assert (Hid : H_adj (Pmid l s 0%nat) == H_adj (Pinf l s))
        by reflexivity.
      rewrite Hid in E2. rewrite Qeq_bool_refl in E2. discriminate E2.
Defined.

(* ==================== Section 3: the exact spread certificate ==================== *)

(* Under sorting, the middle-phase adjacent-difference entropy equals the   *)
(* spread (last minus first) exactly: the collapsed middle-phase identity   *)
(* and the telescoping face of the sorted entropy, composed.                *)
Theorem H_adj_Pmid_sorted_spread : forall (l : list Q) (s : nat) (k : nat),
  SortedQ l -> QeqT (H_adj (Pmid l s k)) (lastq l - hd 0 l).
Proof.
  intros l s k HS. apply qeq_imp_qeqT.
  transitivity (H_adj l).
  - apply qeqT_imp_qeq. exact (H_adj_Pmid_sorted_exact l s k HS).
  - apply qeqT_imp_qeq. exact (xq_telescope l HS).
Defined.

(* ==================== Section 4: the spectrum freeze anchor ==================== *)

(* Computed anchor for the spectrum bound at an out-of-range index: on the  *)
(* three-element ascending witness list, index 7 freezes back to index 0,   *)
(* with the range certificate and the list identity both computed.          *)
Theorem rotc_spectrum_pin :
  sigT (fun k' : nat =>
        And (NatLe k' (length [0; 1; 2] - 1))
            (Id (rotc 7 [0; 1; 2]) (rotc k' [0; 1; 2]))).
Proof.
  apply (existT _ 0%nat). split.
  - vm_compute. exact id_refl.
  - vm_compute. exact id_refl.
Defined.

(* ==================== Section 5: the lambda family ==================== *)

(* Computed anchor for the lambda interpolation at the half twist: on the   *)
(* witness list, the interpolated entropy of the one-step rotation equals   *)
(* 5/2 (ordered entropy 2, rotated entropy 3, weight 1/2).                  *)
Theorem H_lam_cyc_wit_halftwist :
  QeqT (H_lam_cyc [0; 1; 2] 1%nat (1#2)%Q) (5#2)%Q.
Proof. vm_compute. exact id_refl. Defined.

(* Cross-family agreement: at the frozen index the cyclic interpolation     *)
(* coincides with the middle-phase interpolation exactly when the list is   *)
(* sorted (the middle phase collapses to the list, the frozen rotation to   *)
(* the rotation-free face).                                                 *)
Theorem H_lam_cyc_pmid_sorted_agree :
  forall (l : list Q) (s : nat) (k : nat) (lam : Q),
  SortedQ l -> QeqT (H_lam_cyc l 0%nat lam) (H_lam_pmid l s k lam).
Proof.
  intros l s k lam HS. apply qeq_imp_qeqT.
  unfold H_lam_cyc, H_lam_pmid.
  rewrite (id_eq _ _ (rotc_0 l)).
  rewrite (id_eq _ _ (Pmid_sorted_collapse l s k HS)).
  apply Qeq_refl.
Defined.

(* ==================== Section 6: the bundled record and extraction ==================== *)

(* One bundled informative record on the witness list: the detector fires   *)
(* at the one-step rotation, and the half-twist interpolation value 5/2 is  *)
(* carried as a QeqT certificate.                                           *)
Theorem rot_bundle_halftwist :
  sigT (fun l : list Q =>
        And (Id (phase_dev l 1%nat) true)
            (QeqT (H_lam_cyc l 1%nat (1#2)%Q) (5#2)%Q)).
Proof.
  apply (existT _ [0; 1; 2]). split.
  - vm_compute. exact id_refl.
  - vm_compute. exact id_refl.
Defined.

(* Extraction units: the two dispatch theorems and the bundled record,      *)
(* each to its own artifact; the acceptance metric is a magic-free output.  *)
Set Extraction Output Directory ".".
Extraction "dtpt_rot_phase_dev_dec.ml" phase_dev_dec.
Extraction "dtpt_rot_classify_dec.ml" phase_classify_ne_PMid_dec.
Extraction "dtpt_rot_bundle.ml" rot_bundle_halftwist.

(* ==================== Section 7: the closed-context audit ==================== *)

Print Assumptions phase_dev_dec.
Print Assumptions phase_dev_0_sorted_face.
Print Assumptions phase_classify_ne_PMid_dec.
Print Assumptions H_adj_Pmid_sorted_spread.
Print Assumptions rotc_spectrum_pin.
Print Assumptions H_lam_cyc_wit_halftwist.
Print Assumptions H_lam_cyc_pmid_sorted_agree.
Print Assumptions rot_bundle_halftwist.
