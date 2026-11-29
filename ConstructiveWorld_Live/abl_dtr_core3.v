(* ========================================================================= *)
(* Mission.  Thirty-two supply theorems closing the premise inventory of    *)
(*   the true-rotation family over rational lists, all on decidable Set     *)
(*   carriers: monotonicity, argmin optimality, seam and decomposition      *)
(*   identities and bounds for the interpolated entropies ([H_lam_cyc],     *)
(*   [H_lam_pmid], [H_lam], [H_lam_gen], [H_adj], [Pmid], [Hsup],           *)
(*   [Hsup_cyc], [lam_opt], [lam_opt_cyc]), with conjunction conclusions    *)
(*   split single-direction, plus ten premise-free canonical instances      *)
(*   (numeric pins, a two-element table, [P0]-images, reflexivity); the     *)
(*   [Pinf]-supremum bound rests on [Hsup_oldface_const] and a derived      *)
(*   twin of the adjacent-difference bound with an [InT]-carried premise.   *)
(* Dependencies.  Stdlib QArith/Qabs/List/Arith/Lia/Permutation;            *)
(*   S01_BaseRing, S02_CauchyComplete ([Id]/[InT]/[NatLe]/[QeqT]/[QleT']    *)
(*   bridges); DTPT_Entropy (data face), DTPT_Rotation (forwarded theory).  *)
(* References.  DTPT_Rotation.v (statement faces carried over; its note     *)
(*   before the disposal-map section asks for the [InT]-carried twin);      *)
(*   NsepBudgetVerify.v (audit-tail format); S01_BaseRing.v,                *)
(*   LW0LeibWindow.v (decidable-carrier bridge style).                      *)
(* Constructivity.  Every statement face is Set-carried ([QeqT], [QleT'],   *)
(*   [NatLe], [NeT], [InT], [SortedQ], [Id], [And]); no Prop statement.     *)
(*   Proof bodies may carry constructive Prop-side derivations (the twin    *)
(*   steps through the [Qle] face and the triangle inequality, closing      *)
(*   length arithmetic on the Z face with [lia]).  [SortedQ] is the         *)
(*   landed inductive whose constructors carry a Prop-side [Forall] bound:  *)
(*   the landed existing form, mirrored and declared here.  All closures    *)
(*   are [Defined]; no [Qed]; [vm_compute] touches only concrete numeric    *)
(*   pins; one [Print Assumptions] audit line per theorem.                  *)
(* Build.  rocq c -native-compiler no -q -Q <Set Live world root> ""        *)
(*   abl_dtr_core3.v (this directory as workdir).                           *)
(* ========================================================================= *)
From Stdlib Require Import List.
From Stdlib Require Import Arith Lia.
From Stdlib Require Import Permutation.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
From Stdlib Require Import QArith.QArith QArith.Qabs.
Require Import DTPT.
Require Import DTPT_Entropy.
Import DTPT_Entropy.
Import DTPT_Entropy.DTPT_Entropy.
Require Import DTPT_Rotation.
Import DTPT_Rotation.DTPT_Rotation.
Import ListNotations.
Open Scope Q_scope.

(* ============================================================ *)
(* Forwarded faces of the rotation family                        *)
(* ============================================================ *)

Theorem dtr_c3_align_lambda_range : forall lam : Q,
  And (QleT' 0 lam) (QleT' lam 1) ->
  And (QleT' 0 (align_lambda lam)) (QleT' (align_lambda lam) 1).
Proof.
  intros lam Hr. exact (align_lambda_range lam Hr).
Defined.

Theorem dtr_c3_H_lam_cyc_mono_inc :
  forall (l : list Q) (k : nat) (lam1 lam2 : Q),
  QleT' (H_adj (rotc k l)) (H_adj (P0 l)) ->
  And (QleT' 0 lam1) (QleT' lam1 1) ->
  And (QleT' 0 lam2) (QleT' lam2 1) ->
  QleT' lam1 lam2 ->
  QleT' (H_lam_cyc l k lam1) (H_lam_cyc l k lam2).
Proof.
  intros l k lam1 lam2 Hrot H01a H01b Hlam.
  exact (H_lam_cyc_mono_inc l k lam1 lam2 Hrot H01a H01b Hlam).
Defined.

Theorem dtr_c3_H_lam_cyc_mono_dec :
  forall (l : list Q) (k : nat) (lam1 lam2 : Q),
  QleT' (H_adj (P0 l)) (H_adj (rotc k l)) ->
  And (QleT' 0 lam1) (QleT' lam1 1) ->
  And (QleT' 0 lam2) (QleT' lam2 1) ->
  QleT' lam1 lam2 ->
  QleT' (H_lam_cyc l k lam2) (H_lam_cyc l k lam1).
Proof.
  intros l k lam1 lam2 Hrot H01a H01b Hlam.
  exact (H_lam_cyc_mono_dec l k lam1 lam2 Hrot H01a H01b Hlam).
Defined.

Theorem dtr_c3_H_lam_cyc_lam_opt_cyc_min :
  forall (l : list Q) (k : nat) (lam : Q),
  And (QleT' 0 lam) (QleT' lam 1) ->
  QleT' (H_lam_cyc l k (lam_opt_cyc (H_adj (P0 l)) (H_adj (rotc k l))))
        (H_lam_cyc l k lam).
Proof.
  intros l k lam H01.
  exact (H_lam_cyc_lam_opt_cyc_min l k lam H01).
Defined.

Theorem dtr_c3_H_adj_app : forall (l1 l2 : list Q),
  NeT l1 -> NeT l2 ->
  QeqT (H_adj (l1 ++ l2))
       (H_adj l1 + Qabs (lastq l1 - hd 0 l2) + H_adj l2).
Proof.
  intros l1 l2 H1 H2. exact (H_adj_app l1 l2 H1 H2).
Defined.

Theorem dtr_c3_H_adj_Pmid_seam : forall (l : list Q) (s : nat) (k : nat),
  NatLe 1 k -> NatLe (S k) (length l) ->
  QeqT (H_adj (Pmid l s k))
       (H_adj (firstn k (P0 l)) + H_adj (skipn k l)
        + Qabs (hd 0 (skipn k l) - lastq (firstn k (P0 l)))).
Proof.
  intros l s k Hk Hlt. exact (H_adj_Pmid_seam l s k Hk Hlt).
Defined.

Theorem dtr_c3_H_adj_Pmid_decomp : forall (l : list Q) (s : nat) (k : nat),
  NatLe 1 k -> NatLe (S k) (length l) ->
  QeqT (H_adj (Pmid l s k))
       (H_adj (firstn k (P0 l))
        + Qabs (lastq (firstn k (P0 l)) - hd 0 (skipn k l))
        + H_adj (skipn k l)).
Proof.
  intros l s k Hk Hlt. exact (H_adj_Pmid_decomp l s k Hk Hlt).
Defined.

Theorem dtr_c3_sorted_abs_le_spread :
  forall (l : list Q) (z w : Q),
  SortedQ l -> InT z l -> InT w l ->
  QleT' (Qabs (z - w)) (lastq l - hd 0 l).
Proof.
  intros l z w HS Hz Hw.
  exact (sorted_abs_le_spread l z w HS Hz Hw).
Defined.

Theorem dtr_c3_Pmid_sorted_collapse :
  forall (l : list Q) (s : nat) (k : nat),
  SortedQ l -> Id (Pmid l s k) l.
Proof.
  intros l s k HS. exact (Pmid_sorted_collapse l s k HS).
Defined.

Theorem dtr_c3_H_adj_Pmid_sorted_exact :
  forall (l : list Q) (s : nat) (k : nat),
  SortedQ l -> QeqT (H_adj (Pmid l s k)) (H_adj l).
Proof.
  intros l s k HS. exact (H_adj_Pmid_sorted_exact l s k HS).
Defined.

Theorem dtr_c3_H_adj_Pmid_sorted_ub2 :
  forall (l : list Q) (s : nat) (k : nat),
  SortedQ l ->
  QleT' (H_adj (Pmid l s k)) (2 * (lastq (P0 l) - hd 0 (P0 l))).
Proof.
  intros l s k HS. exact (H_adj_Pmid_sorted_ub2 l s k HS).
Defined.

Theorem dtr_c3_H_adj_Pmid_ub_gen : forall (l : list Q) (s : nat) (k : nat),
  NatLe 1 k -> NatLe (S k) (length l) ->
  QleT' (H_adj (Pmid l s k))
        (2 * (lastq (P0 l) - hd 0 (P0 l)) + H_adj (skipn k l)).
Proof.
  intros l s k Hk Hlt. exact (H_adj_Pmid_ub_gen l s k Hk Hlt).
Defined.

Theorem dtr_c3_H_adj_Pmid_endpoints_sorted_lo :
  forall (l : list Q) (s : nat),
  SortedQ l -> QeqT (H_adj (Pmid l s 0%nat)) (lastq l - hd 0 l).
Proof.
  intros l s HS. exact (fst (H_adj_Pmid_endpoints_sorted l s HS)).
Defined.

Theorem dtr_c3_H_adj_Pmid_endpoints_sorted_hi :
  forall (l : list Q) (s : nat),
  SortedQ l -> QeqT (H_adj (Pmid l s (length l))) (lastq l - hd 0 l).
Proof.
  intros l s HS. exact (snd (H_adj_Pmid_endpoints_sorted l s HS)).
Defined.

Theorem dtr_c3_H_lam_pmid_sorted_consistency :
  forall (l : list Q) (s : nat) (k : nat) (lam : Q),
  SortedQ l -> QeqT (H_lam_pmid l s k lam) (H_lam l s lam).
Proof.
  intros l s k lam HS.
  exact (H_lam_pmid_sorted_consistency l s k lam HS).
Defined.

Theorem dtr_c3_H_lam_pmid_sorted_lam1 :
  forall (l : list Q) (s : nat) (k : nat),
  SortedQ l -> QeqT (H_lam_pmid l s k 1) (H_adj l).
Proof.
  intros l s k HS. exact (H_lam_pmid_sorted_lam1 l s k HS).
Defined.

Theorem dtr_c3_H_lam_pmid_sorted_lam0 :
  forall (l : list Q) (s : nat) (k : nat),
  SortedQ l -> QeqT (H_lam_pmid l s k 0) (H_adj l).
Proof.
  intros l s k HS. exact (H_lam_pmid_sorted_lam0 l s k HS).
Defined.

Theorem dtr_c3_deprecated_consumers_map_P0_absorbs_Pmid :
  forall (l : list Q) (s : nat) (k : nat),
  SortedQ l -> Id (P0 (Pmid l s k)) (P0 l).
Proof.
  intros l s k HS.
  exact (deprecated_consumers_map_P0_absorbs_Pmid l s k HS).
Defined.

(* The legacy boundedness face splits into two single-direction parts.
   The [Pinf]-family part reduces to [H_adj l] by [Hsup_oldface_const],
   so it needs the adjacent-difference bound with an [InT]-carried
   membership premise; the cyclic part is forwarded from [Hsup_cyc_ub]. *)

(* Congruence of the pointwise [QeqT] face under right multiplication and
   right addition, and its transitivity; used for the Z-level length
   shifts of the length-bound twin. *)
Lemma dtr_c3_qeqT_mul_r : forall a b c : Q, QeqT a b -> QeqT (a * c) (b * c).
Proof.
  intros a b c Hab. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ Hab). apply Qeq_refl.
Defined.

Lemma dtr_c3_qeqT_add_r : forall a b c : Q, QeqT a b -> QeqT (a + c) (b + c).
Proof.
  intros a b c Hab. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ Hab). apply Qeq_refl.
Defined.

Lemma dtr_c3_qeqT_add_l : forall c a b : Q, QeqT a b -> QeqT (c + a) (c + b).
Proof.
  intros c a b Hab. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ Hab). apply Qeq_refl.
Defined.

Lemma dtr_c3_qeqT_trans : forall a b c : Q, QeqT a b -> QeqT b c -> QeqT a c.
Proof.
  intros a b c Hab Hbc. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ Hab). exact (qeqT_imp_qeq _ _ Hbc).
Defined.

Lemma dtr_c3_H_adj_bound_InT :
  forall (m : list Q) (B : Q),
  (forall x : Q, InT x m -> QleT' (Qabs x) B) ->
  QleT' (H_adj m) ((Z.of_nat (length m) # 1)%Q * B * 2).
Proof.
  induction m as [| x xs IH]; intros B HB.
  - apply Qle_to_QleT'. unfold H_adj. cbn [sum_adjdiff].
    unfold Qle. cbn. lia.
  - destruct xs as [| y ys].
    + change (H_adj [x]) with 0%Q.
      assert (HB0 : QleT' 0 B).
      { exact (qleT_trans 0 (Qabs x) B (abs_nonneg x)
                 (HB x (InT_here x (@nil Q)))). }
      assert (E2 : QeqT (2 * B) ((Z.of_nat (length [x]) # 1)%Q * B * 2)).
      { apply qeq_imp_qeqT. cbn [length Z.of_nat]. ring. }
      exact (qleT_arg_eq 0 (2 * B) _ E2
               (qleT_trans 0 B (2 * B) HB0 (rs_le_double B HB0))).
    + change (H_adj (x :: y :: ys))
        with ((Qabs (y - x) + H_adj (y :: ys))%Q).
      assert (Hy : QleT' (Qabs y) B) by exact (HB y (InT_next y x (y :: ys) (InT_here y ys))).
      assert (Hx : QleT' (Qabs x) B) by exact (HB x (InT_here x (y :: ys))).
      assert (G5 : QleT' (Qabs (y - x)) ((B + B)%Q)).
      { pose proof (Qabs_triangle y (- x)) as T.
        assert (E : QeqT (Qabs (y - x)) (Qabs (y + - x))).
        { apply xq_abs_eq. ring. }
        assert (A2 : QeqT (Qabs (- x)) (Qabs x)) by exact (xq_abs_opp x).
        assert (G2 : QleT' (Qabs y + Qabs (- x)) (Qabs y + Qabs x)%Q).
        { apply qadd_le.
          - apply Qle_refl.
          - apply QleT'_to_Qle. apply qleT_of_qeqT. exact A2. }
        exact (qleT_trans _ _ _
                 (qleT_trans _ _ _
                    (qleT_arg_eq_l _ _ _ E (Qle_to_QleT' _ _ T))
                    G2)
                 (qadd_le _ _ _ _ (QleT'_to_Qle _ _ Hy)
                    (QleT'_to_Qle _ _ Hx))). }
      assert (HB2 : forall z : Q, InT z (y :: ys) -> QleT' (Qabs z) B).
      { intros z Hz. apply HB. exact (InT_next z x (y :: ys) Hz). }
      pose proof (IH B HB2) as IH2.
      assert (G6 : QleT' ((Qabs (y - x) + H_adj (y :: ys))%Q)
                       (((B + B)%Q
                         + ((Z.of_nat (length (y :: ys)) # 1)%Q * B * 2))%Q)).
      { apply qadd_le; [ exact (QleT'_to_Qle _ _ G5)
                       | exact (QleT'_to_Qle _ _ IH2) ]. }
      assert (E3 : QeqT ((Z.of_nat (length (x :: y :: ys)) # 1)%Q * B * 2)
                         (((B + B)%Q
                           + ((Z.of_nat (length (y :: ys)) # 1)%Q * B * 2))%Q)).
      { cbn [length].
        set (Za := (Z.of_nat (S (length ys)))%Z).
        set (Zb := (Z.of_nat (S (S (length ys))))%Z).
        assert (N2 : QeqT ((Zb # 1)%Q) (((Za # 1)%Q + 1)%Q)).
        { apply qeq_imp_qeqT. unfold Qeq, Za, Zb. cbn [Qnum Qden Qplus]. lia. }
        assert (N3 : QeqT ((1#1)%Q * B * 2) ((B + B)%Q)).
        { apply qeq_imp_qeqT. ring. }
        assert (A1 : QeqT ((Zb # 1)%Q * B) (((Za # 1)%Q + 1)%Q * B)).
        { exact (dtr_c3_qeqT_mul_r _ _ B N2). }
        assert (A2 : QeqT ((Zb # 1)%Q * B * 2)
                           (((Za # 1)%Q + 1)%Q * B * 2)).
        { exact (dtr_c3_qeqT_mul_r _ _ 2%Q A1). }
        assert (B1 : QeqT (((Za # 1)%Q + 1)%Q * B * 2)
                           (((Za # 1)%Q * B + (1#1)%Q * B) * 2)).
        { exact (dtr_c3_qeqT_mul_r _ _ 2%Q
                   (qeq_imp_qeqT _ _
                      (Qmult_plus_distr_l (Za # 1)%Q 1%Q B))). }
        assert (C1 : QeqT (((Za # 1)%Q * B + (1#1)%Q * B) * 2)
                           ((Za # 1)%Q * B * 2 + (1#1)%Q * B * 2)).
        { exact (qeq_imp_qeqT _ _
                   (Qmult_plus_distr_l ((Za # 1)%Q * B) ((1#1)%Q * B) 2%Q)). }
        assert (D1 : QeqT ((Za # 1)%Q * B * 2 + (1#1)%Q * B * 2)
                           ((Za # 1)%Q * B * 2 + (B + B)%Q)).
        { exact (dtr_c3_qeqT_add_l ((Za # 1)%Q * B * 2) ((1#1)%Q * B * 2)
                   ((B + B)%Q) N3). }
        assert (E4 : QeqT ((Za # 1)%Q * B * 2 + (B + B)%Q)
                           ((B + B)%Q + (Za # 1)%Q * B * 2)).
        { exact (qeq_imp_qeqT _ _ (Qplus_comm ((Za # 1)%Q * B * 2) (B + B)%Q)). }
        exact (dtr_c3_qeqT_trans _ _ _
                 (dtr_c3_qeqT_trans _ _ _ A2
                    (dtr_c3_qeqT_trans _ _ _ B1
                       (dtr_c3_qeqT_trans _ _ _ C1 D1)))
                 E4). }
      exact (qleT_arg_eq _ _ _ (qeqT_sym _ _ E3) G6).
Defined.

Theorem dtr_c3_deprecated_consumers_map_Hsup_bounded_old :
  forall (l : list Q) (n : nat) (B : Q),
  (forall x : Q, InT x l -> QleT' (Qabs x) B) -> SortedQ l -> NeT l ->
  QleT' (Hsup l n) ((Z.of_nat (length l) # 1)%Q * B * 2).
Proof.
  intros l n B HB HS Hne.
  rewrite (id_eq _ _ (Hsup_oldface_const l n)).
  exact (dtr_c3_H_adj_bound_InT l B HB).
Defined.

Theorem dtr_c3_deprecated_consumers_map_Hsup_bounded_cyc :
  forall (l : list Q) (n : nat) (B : Q),
  (forall x : Q, InT x l -> QleT' (Qabs x) B) -> SortedQ l -> NeT l ->
  QleT' (Hsup_cyc l n) (3 * (lastq l - hd 0 l)).
Proof.
  intros l n B HB HS Hne. exact (Hsup_cyc_ub l n HS Hne).
Defined.

Theorem dtr_c3_H_lam_anti_mono_real :
  forall (l : list Q) (s : nat) (lam1 lam2 : Q),
  QleT' lam1 lam2 -> QleT' (H_lam l s lam2) (H_lam l s lam1).
Proof.
  intros l s lam1 lam2 Hlam.
  exact (H_lam_anti_mono_real l s lam1 lam2 Hlam).
Defined.

Theorem dtr_c3_H_lam_gen_opt : forall (l l2 : list Q) (lam : Q),
  And (QleT' 0 lam) (QleT' lam 1) ->
  QleT' (H_lam_gen l l2 (lam_opt (H_adj (P0 l)) (H_adj l2)))
        (H_lam_gen l l2 lam).
Proof.
  intros l l2 lam H01. exact (H_lam_gen_opt l l2 lam H01).
Defined.

(* ============================================================ *)
(* Premise-free canonical instances                              *)
(* ============================================================ *)

Theorem dtr_c3_align_lambda_range_half :
  And (QleT' 0 (align_lambda (1#2))) (QleT' (align_lambda (1#2)) 1).
Proof.
  apply (align_lambda_range (1#2)).
  split; vm_compute; exact id_refl.
Defined.

Theorem dtr_c3_H_lam_cyc_lam_opt_cyc_min_zero :
  forall (l : list Q) (k : nat),
  QleT' (H_lam_cyc l k (lam_opt_cyc (H_adj (P0 l)) (H_adj (rotc k l))))
        (H_lam_cyc l k 0).
Proof.
  intros l k. apply (H_lam_cyc_lam_opt_cyc_min l k 0).
  split; vm_compute; exact id_refl.
Defined.

Theorem dtr_c3_H_adj_app_pair : forall (a b : Q),
  QeqT (H_adj [a; b]) (H_adj [a] + Qabs (a - b) + H_adj [b]).
Proof.
  intros a b. apply (H_adj_app [a] [b]).
  - exact tt.
  - exact tt.
Defined.

Theorem dtr_c3_Pmid_P0_collapse : forall (l : list Q) (s : nat) (k : nat),
  Id (Pmid (P0 l) s k) (P0 l).
Proof.
  intros l s k.
  exact (Pmid_sorted_collapse (P0 l) s k (xq_P0_sorted l)).
Defined.

Theorem dtr_c3_H_adj_Pmid_P0_exact : forall (l : list Q) (s : nat) (k : nat),
  QeqT (H_adj (Pmid (P0 l) s k)) (H_adj (P0 l)).
Proof.
  intros l s k.
  exact (H_adj_Pmid_sorted_exact (P0 l) s k (xq_P0_sorted l)).
Defined.

Theorem dtr_c3_H_lam_pmid_P0_consistency :
  forall (l : list Q) (s : nat) (k : nat) (lam : Q),
  QeqT (H_lam_pmid (P0 l) s k lam) (H_lam (P0 l) s lam).
Proof.
  intros l s k lam.
  exact (H_lam_pmid_sorted_consistency (P0 l) s k lam (xq_P0_sorted l)).
Defined.

Theorem dtr_c3_deprecated_P0_absorbs_P0 :
  forall (l : list Q) (s : nat) (k : nat),
  Id (P0 (Pmid (P0 l) s k)) (P0 (P0 l)).
Proof.
  intros l s k.
  exact (deprecated_consumers_map_P0_absorbs_Pmid (P0 l) s k
           (xq_P0_sorted l)).
Defined.

Theorem dtr_c3_H_lam_anti_mono_real_refl :
  forall (l : list Q) (s : nat) (lam : Q),
  QleT' (H_lam l s lam) (H_lam l s lam).
Proof.
  intros l s lam.
  exact (H_lam_anti_mono_real l s lam lam (QleT'_refl lam)).
Defined.

Theorem dtr_c3_H_lam_anti_mono_real_half :
  forall (l : list Q) (s : nat),
  QleT' (H_lam l s 1) (H_lam l s (1#2)).
Proof.
  intros l s. apply (H_lam_anti_mono_real l s (1#2) 1).
  vm_compute. exact id_refl.
Defined.

Theorem dtr_c3_H_lam_gen_opt_zero : forall (l l2 : list Q),
  QleT' (H_lam_gen l l2 (lam_opt (H_adj (P0 l)) (H_adj l2)))
        (H_lam_gen l l2 0).
Proof.
  intros l l2. apply (H_lam_gen_opt l l2 0).
  split; vm_compute; exact id_refl.
Defined.

(* ============================================================ *)
(* Assumption audit: one line per statement                      *)
(* ============================================================ *)

Print Assumptions dtr_c3_qeqT_mul_r.
Print Assumptions dtr_c3_qeqT_add_r.
Print Assumptions dtr_c3_qeqT_add_l.
Print Assumptions dtr_c3_qeqT_trans.
Print Assumptions dtr_c3_align_lambda_range.
Print Assumptions dtr_c3_H_lam_cyc_mono_inc.
Print Assumptions dtr_c3_H_lam_cyc_mono_dec.
Print Assumptions dtr_c3_H_lam_cyc_lam_opt_cyc_min.
Print Assumptions dtr_c3_H_adj_app.
Print Assumptions dtr_c3_H_adj_Pmid_seam.
Print Assumptions dtr_c3_H_adj_Pmid_decomp.
Print Assumptions dtr_c3_sorted_abs_le_spread.
Print Assumptions dtr_c3_Pmid_sorted_collapse.
Print Assumptions dtr_c3_H_adj_Pmid_sorted_exact.
Print Assumptions dtr_c3_H_adj_Pmid_sorted_ub2.
Print Assumptions dtr_c3_H_adj_Pmid_ub_gen.
Print Assumptions dtr_c3_H_adj_Pmid_endpoints_sorted_lo.
Print Assumptions dtr_c3_H_adj_Pmid_endpoints_sorted_hi.
Print Assumptions dtr_c3_H_lam_pmid_sorted_consistency.
Print Assumptions dtr_c3_H_lam_pmid_sorted_lam1.
Print Assumptions dtr_c3_H_lam_pmid_sorted_lam0.
Print Assumptions dtr_c3_deprecated_consumers_map_P0_absorbs_Pmid.
Print Assumptions dtr_c3_H_adj_bound_InT.
Print Assumptions dtr_c3_deprecated_consumers_map_Hsup_bounded_old.
Print Assumptions dtr_c3_deprecated_consumers_map_Hsup_bounded_cyc.
Print Assumptions dtr_c3_H_lam_anti_mono_real.
Print Assumptions dtr_c3_H_lam_gen_opt.
Print Assumptions dtr_c3_align_lambda_range_half.
Print Assumptions dtr_c3_H_lam_cyc_lam_opt_cyc_min_zero.
Print Assumptions dtr_c3_H_adj_app_pair.
Print Assumptions dtr_c3_Pmid_P0_collapse.
Print Assumptions dtr_c3_H_adj_Pmid_P0_exact.
Print Assumptions dtr_c3_H_lam_pmid_P0_consistency.
Print Assumptions dtr_c3_deprecated_P0_absorbs_P0.
Print Assumptions dtr_c3_H_lam_anti_mono_real_refl.
Print Assumptions dtr_c3_H_lam_anti_mono_real_half.
Print Assumptions dtr_c3_H_lam_gen_opt_zero.
