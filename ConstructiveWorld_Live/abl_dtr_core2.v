(* ConstructiveWorld-Set -- DTPT_Rotation supply lemmas, volume 2. *)
(**
   abl_dtr_core2: premise-free instances for parameters 37-72 of DTPT_Rotation.
   Mission.  Discharges parameter positions 37-72 of the host ledger
     (:586-:1711) as 39 statements under the [dtr_c2_] name map: 12
     premise producers and 27 premise-free specializations feeding
     them into the landed host theorems.  Two positions have no Set
     carrier here and are registered, not supplied: the
     permutation-class minimality instance (host :1304) and its
     reflexivity premise (stdlib [Permutation] is a [Prop]).
   Dependencies.  Stdlib QArith/Qabs, List, Arith, Permutation, Lia,
     Extraction; carriers [S01_BaseRing]/[S02_CauchyComplete]; host
     chain [DTPT]/[DTPT_Entropy]/[DTPT_Rotation] in the host's order.
   References.  ConstructiveWorld-Main abl_dtr_core2.v (roster recast
     with every predicate on a Set carrier); volume 1
     abl_dtr_core1.v (per-volume convention).
   Constructivity.  Statements carried by [Set]; zero [Prop]
     statement faces; constructive proofs, transparent ([Defined]);
     [Print Assumptions] reads [Closed] on all 39; extraction keeps
     [Obj.magic] at 0.
   Build.  Rocq 9.3.0 [coqc -bytecode-compiler yes -q -Q . ""
     abl_dtr_core2.v] exits 0; artifact starts [436f7121 000160bc]. *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import List.
From Stdlib Require Import Arith.
From Stdlib Require Import Permutation.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import DTPT.
Require Import DTPT_Entropy.
Require Import DTPT_Rotation.
Import DTPT_Entropy.
Import DTPT_Entropy.DTPT_Entropy.
Import DTPT_Rotation.DTPT_Rotation.
Import ListNotations.
Open Scope Q_scope.

(* ============================================================ *)
(*  Section 1.  Premise producers.  Each statement gives the      *)
(*  concrete carrier instance that the specializations in         *)
(*  Section 2 consume; the statement faces follow the host        *)
(*  signatures verbatim ([SortedQ]/[NeT]/[NatLe]/[Id]/[QleT']/     *)
(*  [QeqT]/[And]/[QltT] carriers).                                *)
(* ============================================================ *)

(* Sortedness of the canonical form [P0], forwarded from the landed
   host producer [xq_P0_sorted]. *)
Theorem dtr_c2_sorted_P0 : forall l : list Q, SortedQ (P0 l).
Proof.
  intro l. exact (xq_P0_sorted l).
Defined.

(* Nonemptiness of a cons-shaped canonical form, carried by [NeT]:
   the host fixpoint [skipn_neT] at shift zero yields [NeT (skipn 0 m)],
   and [skipn 0 m] is [m] by the fixpoint's first branch, so the
   statement is a host call at shift zero with a length carrier
   premise. *)
Theorem dtr_c2_P0_cons_ne : forall (x : Q) (xs : list Q), NeT (P0 (x :: xs)).
Proof.
  intros x xs.
  assert (Hg : NatLe 1 (length (P0 (x :: xs))))
    by (simpl; apply NatLe_lift;
        destruct (P0 xs) as [| a rest];
        [ cbn [insert_q length]; lia
        | cbn [insert_q]; destruct (QArith_base.Qle_bool x a);
          cbn [length]; lia ]).
  exact (skipn_neT 0 (P0 (x :: xs)) Hg).
Defined.

(* Reflexivity instance of the boolean length carrier [NatLe]. *)
Theorem dtr_c2_nat_le_len_id : forall l : list Q, NatLe (length l) (length l).
Proof.
  intro l. exact (natle_reflT (length l)).
Defined.

(* The witness list [0; 0; 2] is sorted, forwarded from the host
   witness [sorted_wit_002]. *)
Theorem dtr_c2_sorted_wit_002 : SortedQ [0; 0; 2].
Proof.
  exact sorted_wit_002.
Defined.

(* Phase-deviation witness: one rotation of [0; 1; 2] changes the
   adjacency sum, decided by computation on closed data. *)
Theorem dtr_c2_phase_dev_wit_true : Id (phase_dev [0; 1; 2] 1) true.
Proof.
  vm_compute. exact id_refl.
Defined.

(* On the witness list, the phase-inverse entropy does not exceed
   the canonical entropy: [Pinf_true_id] transports [Pinf] back to
   the input list and the remaining bound is reflexivity of [QleT']. *)
Theorem dtr_c2_Hadj_pinf_le_P0_wit : forall s : nat,
  QleT' (H_adj (Pinf [0; 1; 2] s)) (H_adj (P0 [0; 1; 2])).
Proof.
  intros s.
  destruct (id_sym (Pinf_true_id [0; 1; 2] s)).
  vm_compute. exact id_refl.
Defined.

(* The Q-order instance [0 <= 1], decided by computation. *)
Theorem dtr_c2_Qle_0_1 : QleT' 0 1.
Proof.
  vm_compute. exact id_refl.
Defined.

(* The interval instance [0 <= 0] and [0 <= 1] as a conjunction
   carrier. *)
Theorem dtr_c2_Qle_01_bounds : And (QleT' 0 0) (QleT' 0 1).
Proof.
  split.
  - vm_compute. exact id_refl.
  - vm_compute. exact id_refl.
Defined.

(* The canonical rational [(Z.of_nat n) # 1] is nonnegative: the
   numerator is a natural image and the denominator is one. *)
Theorem dtr_c2_Qle_0_of_nat_pos : forall n : nat, QleT' 0 ((Z.of_nat n) # 1).
Proof.
  intro n. apply Qle_to_QleT'. unfold Qle. simpl. lia.
Defined.

(* The canonical form of [0; 1; 2] is the list itself, decided by
   computation. *)
Theorem dtr_c2_P0_wit_012_eq : Id (P0 [0; 1; 2]) [0; 1; 2].
Proof.
  vm_compute. exact id_refl.
Defined.

(* On [0; 0; 2] the canonical entropy coincides with the
   phase-inverse entropy for every shift: [Pinf_true_id] transports
   the phase-inverse list to the input list and the entropies
   compute to one value. *)
Theorem dtr_c2_Hadj_phase_eq_wit : forall s : nat,
  QeqT (H_adj (P0 [0; 0; 2])) (H_adj (Pinf [0; 0; 2] s)).
Proof.
  intros s.
  destruct (id_sym (Pinf_true_id [0; 0; 2] s)).
  vm_compute. exact id_refl.
Defined.

(* The order decider flags [H_adj (rotc 1 [0; 1; 2])] above
   [H_adj (P0 [0; 1; 2])] on the witness list, decided by
   computation. *)
Theorem dtr_c2_Qle_bool_Hadj_wit_false :
  Id (Qle_bool (H_adj (rotc 1 [0; 1; 2])) (H_adj (P0 [0; 1; 2]))) false.
Proof.
  vm_compute. exact id_refl.
Defined.

(* ============================================================ *)
(*  Section 2.  Premise-free specializations.  Each statement     *)
(*  instantiates one landed host theorem with producer instances  *)
(*  from Section 1 (or an inline carrier witness where the        *)
(*  instantiation is at a closed point).                          *)
(* ============================================================ *)

(* Three-spread upper bound on the canonical form, instances of
   [H_adj_rotc_ub3] with the sorted and nonempty producers. *)
Theorem dtr_c2_H_adj_rotc_ub3_P0cons :
  forall (k : nat) (x : Q) (l : list Q),
    QleT' (H_adj (rotc k (P0 (x :: l))))
          (3 * (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros k x l.
  exact (H_adj_rotc_ub3 k (P0 (x :: l)) (dtr_c2_sorted_P0 (x :: l))
                         (dtr_c2_P0_cons_ne x l)).
Defined.

(* Three-spread upper bound for the cyclic supremum on the canonical
   form, instances of [Hsup_cyc_ub] with the same two producers. *)
Theorem dtr_c2_Hsup_cyc_ub_P0cons :
  forall (n : nat) (x : Q) (l : list Q),
    QleT' (Hsup_cyc (P0 (x :: l)) n)
          (3 * (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros n x l.
  exact (Hsup_cyc_ub (P0 (x :: l)) n (dtr_c2_sorted_P0 (x :: l))
                     (dtr_c2_P0_cons_ne x l)).
Defined.

(* Segmentation law at the length point, instances of
   [hs_skipn_app_le] with the reflexive length carrier. *)
Theorem dtr_c2_hs_skipn_app_le_len :
  forall (b c : list Q),
    Id (skipn (length b) (b ++ c)) (skipn (length b) b ++ c).
Proof.
  intros b c. exact (hs_skipn_app_le b (length b) c (dtr_c2_nat_le_len_id b)).
Defined.

(* Segmentation law at the length point, instances of
   [hs_firstn_app_le]. *)
Theorem dtr_c2_hs_firstn_app_le_len :
  forall (b c : list Q),
    Id (firstn (length b) (b ++ c)) (firstn (length b) b).
Proof.
  intros b c. exact (hs_firstn_app_le b (length b) c (dtr_c2_nat_le_len_id b)).
Defined.

(* Cross-segment law at the length point, instances of
   [hs_skipn_app_r]. *)
Theorem dtr_c2_hs_skipn_app_r_len :
  forall (a c : list Q),
    Id (skipn (length a) (a ++ c)) (skipn (length a - length a) c).
Proof.
  intros a c. exact (hs_skipn_app_r a (length a) c (dtr_c2_nat_le_len_id a)).
Defined.

(* Bounded addition law on the witness list, instances of
   [rotc_add_local] with an inline carrier witness. *)
Theorem dtr_c2_rotc_add_local_wit :
  Id (rotc 1 (rotc 1 [0; 1; 2])) (rotc 2 [0; 1; 2]).
Proof.
  assert (Hg : NatLe (1 + 1) (length [0; 1; 2])) by (vm_compute; exact id_refl).
  exact (rotc_add_local 1 1 [0; 1; 2] Hg).
Defined.

(* Idempotence of [qmax2], instances of [qmax2_le] with reflexivity
   of the order carrier. *)
Theorem dtr_c2_qmax2_le_refl : forall x : Q, QleT' (qmax2 x x) x.
Proof.
  intro x. apply qmax2_le. apply Qle_to_QleT'. apply Qle_refl.
Defined.

(* Zero-based monotonicity of the cyclic supremum, instances of
   [Hsup_cyc_mono_from] with the zero lower carrier. *)
Theorem dtr_c2_Hsup_cyc_mono_from_0 :
  forall (l : list Q) (b : nat), QleT' (Hsup_cyc l 0) (Hsup_cyc l b).
Proof.
  intros l b.
  assert (H0 : NatLe 0 b) by (apply NatLe_lift; apply Nat.le_0_l).
  exact (Hsup_cyc_mono_from l 0 b H0).
Defined.

(* Freeze boundary at one step past the length, instances of
   [Hsup_cyc_step_frozen] at the length point. *)
Theorem dtr_c2_Hsup_cyc_step_frozen_len :
  forall l : list Q, QeqT (Hsup_cyc l (S (length l))) (Hsup_cyc l (length l)).
Proof.
  intro l. exact (Hsup_cyc_step_frozen l (length l) (natle_reflT (length l))).
Defined.

(* Freeze theorem on the witness list at shift 7, instances of
   [Hsup_cyc_stable] with an inline carrier witness. *)
Theorem dtr_c2_Hsup_cyc_stable_wit :
  QeqT (Hsup_cyc [0; 1; 2] 7) (Hsup_cyc [0; 1; 2] (length [0; 1; 2])).
Proof.
  assert (Hg : NatLe (length [0; 1; 2]) 7) by (vm_compute; exact id_refl).
  exact (Hsup_cyc_stable [0; 1; 2] 7 Hg).
Defined.

(* Double self-bound of the canonical positive family, instances of
   [rs_le_double] with the nonnegativity producer. *)
Theorem dtr_c2_rs_le_double_nat : forall n : nat,
  QleT' ((Z.of_nat n) # 1) (2 * (Z.of_nat n) # 1).
Proof.
  intro n. exact (rs_le_double (Z.of_nat n # 1) (dtr_c2_Qle_0_of_nat_pos n)).
Defined.

(* Whole-cycle freeze of the rotation at the length point,
   instances of [rotc_periodic]. *)
Theorem dtr_c2_rotc_periodic_len :
  forall l : list Q, Id (rotc (length l + length l) l) (rotc (length l) l).
Proof.
  intro l. exact (rotc_periodic l (length l) (natle_reflT (length l))).
Defined.

(* Last-element shift over a double cons, instances of
   [rs_lastq_cons_ne] with the unit witness of the nonempty
   carrier. *)
Theorem dtr_c2_rs_lastq_cons_ne_cons :
  forall (x y : Q) (ys : list Q), Id (lastq (x :: y :: ys)) (lastq (y :: ys)).
Proof.
  intros x y ys.
  assert (Hg : NatLe 1 (length (y :: ys)))
    by (apply NatLe_lift; cbn [length]; lia).
  exact (rs_lastq_cons_ne x (y :: ys) (skipn_neT 0 (y :: ys) Hg)).
Defined.

(* Rotation-point equality over a double cons, instances of
   [rs_lastq_firstn_hd_skipn] at shift one. *)
Theorem dtr_c2_rs_lastq_firstn_hd_skipn_cons2 :
  forall (x y : Q) (l : list Q),
    Id (lastq (firstn 2 (x :: y :: l))) (hd 0 (skipn 1 (x :: y :: l))).
Proof.
  intros x y l.
  assert (Hg : NatLe (S 1) (length (x :: y :: l)))
    by (apply NatLe_lift; simpl; lia).
  exact (rs_lastq_firstn_hd_skipn (x :: y :: l) 1 Hg).
Defined.

(* Adjacent-segment membership, instances of [rs_skipn_S_incl] at
   shift zero. *)
Theorem dtr_c2_rs_skipn_S_incl_cons2 :
  forall (x y : Q) (l : list Q), InT y (skipn 0 (x :: y :: l)).
Proof.
  intros x y l.
  assert (Hin : InT y (skipn 1 (x :: y :: l))) by (simpl; apply InT_here).
  exact (rs_skipn_S_incl (x :: y :: l) 0 y Hin).
Defined.

(* Seam order on the witness list, instances of [rs_seam_order] with
   the sorted producer and inline carrier witnesses. *)
Theorem dtr_c2_rs_seam_order_wit :
  QleT' (lastq (firstn 1 [0; 0; 2])) (hd 0 (skipn 1 [0; 0; 2])).
Proof.
  assert (Hg : NatLe (S 1) (length [0; 0; 2])) by (vm_compute; exact id_refl).
  exact (rs_seam_order [0; 0; 2] 1 dtr_c2_sorted_wit_002 (natle_reflT 1) Hg).
Defined.

(* Two-spread upper bound on the canonical form, instances of
   [rotc_class_sharp_ub] with the sorted producer. *)
Theorem dtr_c2_rotc_class_sharp_ub_P0cons :
  forall (k : nat) (x : Q) (l : list Q),
    QleT' (H_adj (rotc k (P0 (x :: l))))
          (2 * (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros k x l.
  exact (rotc_class_sharp_ub (P0 (x :: l)) k (dtr_c2_sorted_P0 (x :: l))).
Defined.

(* Deviation-order face on the witness list, instances of
   [phase_dev_le] with the deviation producer. *)
Theorem dtr_c2_phase_dev_le_wit :
  QleT' (H_adj (P0 [0; 1; 2])) (H_adj (rotc 1 [0; 1; 2])).
Proof.
  exact (phase_dev_le [0; 1; 2] 1 dtr_c2_phase_dev_wit_true).
Defined.

(* Strict upgrade on the point pair [0, 1], instances of
   [phcyc_qle_false_ltT] with a computed decider witness. *)
Theorem dtr_c2_phcyc_qle_false_lt_wit : QltT 0 1.
Proof.
  assert (E : Id (Qle_bool 1 0) false) by (vm_compute; exact id_refl).
  exact (phcyc_qle_false_ltT 0 1 E).
Defined.

(* Phase stability on the witness list at shift zero, instances of
   [phase_dev_stable]. *)
Theorem dtr_c2_phase_dev_stable_wit :
  QeqT (H_adj (rotc 0 [0; 1; 2])) (H_adj (P0 [0; 1; 2])).
Proof.
  assert (E : Id (phase_dev [0; 1; 2] 0) false) by (vm_compute; exact id_refl).
  exact (phase_dev_stable [0; 1; 2] 0 E).
Defined.

(* Zero-shift deviation face on the witness list, instances of
   [phase_dev_0_of_sorted] with the canonical-form producer. *)
Theorem dtr_c2_phase_dev_0_of_sorted_wit : Id (phase_dev [0; 1; 2] 0) false.
Proof.
  exact (phase_dev_0_of_sorted [0; 1; 2] dtr_c2_P0_wit_012_eq).
Defined.

(* Antitone endpoint instance of [H_lam_anti_mono] between
   [lam := 0] and [lam := 1]. *)
Theorem dtr_c2_H_lam_anti_mono_01 :
  forall (l : list Q) (s : nat), QleT' (H_lam l s 1) (H_lam l s 0).
Proof.
  intros l s. exact (H_lam_anti_mono l s 0 1 dtr_c2_Qle_0_1).
Defined.

(* Monotone direction on the witness list, instances of
   [H_lam_mono_diff] with the entropy producer and the order
   instance. *)
Theorem dtr_c2_H_lam_mono_diff_wit :
  forall s : nat, QleT' (H_lam [0; 1; 2] s 0) (H_lam [0; 1; 2] s 1).
Proof.
  intros s.
  exact (H_lam_mono_diff [0; 1; 2] s 0 1 (dtr_c2_Hadj_pinf_le_P0_wit s)
                         dtr_c2_Qle_0_1).
Defined.

(* Zero-slope constancy on [0; 0; 2], instances of
   [H_lam_const_when_eq] with the phase-coincidence producer. *)
Theorem dtr_c2_H_lam_const_when_eq_wit :
  forall (s : nat) (lam : Q),
    QeqT (H_lam [0; 0; 2] s lam) (H_adj (P0 [0; 0; 2])).
Proof.
  intros s lam.
  exact (H_lam_const_when_eq [0; 0; 2] s lam (dtr_c2_Hadj_phase_eq_wit s)).
Defined.

(* Selector value at the zero endpoint, instances of [lam_opt_min]
   with the interval producer. *)
Theorem dtr_c2_lam_opt_min_0 : forall h0 h1 : Q,
  QleT' (lam_opt h0 h1 * h0 + (1 - lam_opt h0 h1) * h1)
        (0 * h0 + (1 - 0) * h1).
Proof.
  intros h0 h1. exact (lam_opt_min h0 h1 0 dtr_c2_Qle_01_bounds).
Defined.

(* Selector value at the zero endpoint under [H_lam], instances of
   [H_lam_lam_opt_min] with the interval producer. *)
Theorem dtr_c2_H_lam_lam_opt_min_0 :
  forall (l : list Q) (s : nat),
    QleT' (H_lam l s (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s))))
          (H_lam l s 0).
Proof.
  intros l s. exact (H_lam_lam_opt_min l s 0 dtr_c2_Qle_01_bounds).
Defined.

(* Selector value at the zero endpoint after alignment, instances of
   [lam_opt_min_align] with the interval producer. *)
Theorem dtr_c2_lam_opt_min_align_0 :
  forall (l : list Q) (s : nat),
    QleT' (H_lam l s (align_lambda (lam_opt (H_adj (P0 l))
                                             (H_adj (Pinf l s)))))
          (H_lam l s 0).
Proof.
  intros l s. exact (lam_opt_min_align l s 0 dtr_c2_Qle_01_bounds).
Defined.

(* ============================================================ *)
(*  Section 3.  Registered-only positions.  Two positions of the  *)
(*  volume range carry no Set carrier anywhere in this            *)
(*  development and are recorded here rather than supplied:       *)
(*  (1) the permutation-class minimality instance (host :1304),   *)
(*     whose statement quantifies over the stdlib permutation     *)
(*     carrier, a [Prop]-valued inductive family;                 *)
(*  (2) the reflexive permutation premise of that instance,       *)
(*     which shares the same carrier limitation.                  *)
(*  A forward supply would restate both on a Set carrier and is   *)
(*  left to a later volume once a permutation carrier exists in   *)
(*  the tree.                                                     *)
(* ============================================================ *)

(* ============================================================ *)
(*  Section 4.  Assumption audit.  Each of the 39 supplied        *)
(*  statements reports [Closed under the global context].         *)
(* ============================================================ *)

Print Assumptions dtr_c2_sorted_P0.
Print Assumptions dtr_c2_P0_cons_ne.
Print Assumptions dtr_c2_nat_le_len_id.
Print Assumptions dtr_c2_sorted_wit_002.
Print Assumptions dtr_c2_phase_dev_wit_true.
Print Assumptions dtr_c2_Hadj_pinf_le_P0_wit.
Print Assumptions dtr_c2_Qle_0_1.
Print Assumptions dtr_c2_Qle_01_bounds.
Print Assumptions dtr_c2_Qle_0_of_nat_pos.
Print Assumptions dtr_c2_P0_wit_012_eq.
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

(* ============================================================ *)
(*  Section 5.  Extraction audit.  One Separate Extraction covers *)
(*  the 39 supplied statements; the expected [Obj.magic] count of *)
(*  the extracted output is 0.                                    *)
(* ============================================================ *)

Separate Extraction dtr_c2_sorted_P0 dtr_c2_P0_cons_ne dtr_c2_nat_le_len_id
  dtr_c2_sorted_wit_002 dtr_c2_phase_dev_wit_true
  dtr_c2_Hadj_pinf_le_P0_wit dtr_c2_Qle_0_1 dtr_c2_Qle_01_bounds
  dtr_c2_Qle_0_of_nat_pos dtr_c2_P0_wit_012_eq dtr_c2_Hadj_phase_eq_wit
  dtr_c2_Qle_bool_Hadj_wit_false dtr_c2_H_adj_rotc_ub3_P0cons
  dtr_c2_Hsup_cyc_ub_P0cons dtr_c2_hs_skipn_app_le_len
  dtr_c2_hs_firstn_app_le_len dtr_c2_hs_skipn_app_r_len
  dtr_c2_rotc_add_local_wit dtr_c2_qmax2_le_refl
  dtr_c2_Hsup_cyc_mono_from_0 dtr_c2_Hsup_cyc_step_frozen_len
  dtr_c2_Hsup_cyc_stable_wit dtr_c2_rs_le_double_nat
  dtr_c2_rotc_periodic_len dtr_c2_rs_lastq_cons_ne_cons
  dtr_c2_rs_lastq_firstn_hd_skipn_cons2 dtr_c2_rs_skipn_S_incl_cons2
  dtr_c2_rs_seam_order_wit dtr_c2_rotc_class_sharp_ub_P0cons
  dtr_c2_phase_dev_le_wit dtr_c2_phcyc_qle_false_lt_wit
  dtr_c2_phase_dev_stable_wit dtr_c2_phase_dev_0_of_sorted_wit
  dtr_c2_H_lam_anti_mono_01 dtr_c2_H_lam_mono_diff_wit
  dtr_c2_H_lam_const_when_eq_wit dtr_c2_lam_opt_min_0
  dtr_c2_H_lam_lam_opt_min_0 dtr_c2_lam_opt_min_align_0.
