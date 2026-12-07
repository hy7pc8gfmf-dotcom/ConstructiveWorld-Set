(* ========================================================================= *)
(* Module   : Arch_PA_03                                                    *)
(* Mission. Six proposition families on Set carriers: DTPT identity-rotation*)
(*           disposal certificates (Id witnesses, QeqT/QleT' faces, the     *)
(*           nine-component coverage certificate); weighted absolute sums   *)
(*           on the Bishop reals; the temperature-weighted softmax family;  *)
(*           the two-sided entropy-gain / KL band family; the explicit      *)
(*           rational two-sided interval family for e (QltT'/QleT'          *)
(*           carriers, computable Cauchy modulus); and the geometric        *)
(*           policy-iteration family (backward-KL contraction, bound).      *)
(* Dependencies. S01..S15, UpRealLeB, UpReqAlgebra, UpReqDist,              *)
(*           UpReqAttnGibbs, UpReqTempDefs, UpReqEntropyDeficitTemp,        *)
(*           SecondLawQuantified, DTPT, DTPT_Entropy, DTPT_Rotation of the  *)
(*           Set Live world; Stdlib List/Arith/Lia/QArith/ZArith/Bool/      *)
(*           Setoid/Morphisms.                                              *)
(* References. NsepBudgetVerify.v (header and audit-tail format); S01/S02   *)
(*           (Id/QltT/QleT'/NatLe carriers); DTPT_Rotation.v disposal map;  *)
(*           UpReqAttnGibbs.v; S15_TailFEPUp.v policy-iteration machinery.  *)
(* Constructivity. Every face is Set-carried (real_lt/le/eq/le_b Set-       *)
(*           valued; Q orders QltT/QleT', Q equalities QeqT, membership     *)
(*           Qmem, nonemptiness NatLe 1 (length l) (Nat.leb certificate);   *)
(*           nat order NatLe;                                               *)
(*           sigT bodies carry Id/QeqT only).  Prop stays in proof bodies;  *)
(*           the single Qed closure is the pure Prop bridge slc_cons_neq_nil*)
(*           (Set witness to the landed list-positivity premise), opaque;   *)
(*           every other closure is Defined; zero axioms, zero admits.      *)
(*           Migration r349: nonemptiness carrier NeT (Empty_set | unit)    *)
(*           replaced by NatLe 1 (length l), a decidable Set Nat.leb cert.  *)
(*           Cure (December 2026, cure seat A, ag_softmax_temp family): the    *)
(*           three temperature-softmax faces tsi_temp_weighted_normalized / *)
(*           tsi_temp_weighted_mix_normalized / tsi_temp_weighted_relative  *)
(*           are re-derived on the concrete Real carrier from transparent   *)
(*           global algebra faces (S02/S03/S07/S10/S12, UpReqAlgebra,       *)
(*           UpReqDist); the polymorphic UpReqAttnGibbs section consumers   *)
(*           left their extraction closure, and both extracted faces carry  *)
(*           zero Obj.magic with the softmax/temperature computation        *)
(*           symbols intact.                                                *)
(* Build. rocq c -native-compiler no -q -Q <Set Live world root> ""        *)
(*           Arch_PA_03.v (this directory as workdir).                      *)
(* ========================================================================= *)
From Stdlib Require Import List.
From Stdlib Require Import Arith Lia.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround QArith.Qring.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Arith.Arith Bool.Bool.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import QArith.Qminmax.
Require Import DTPT.
Require Import DTPT_Rotation.
Require Import DTPT_Entropy.
Import DTPT_Entropy.DTPT_Entropy.
Import DTPT_Rotation.DTPT_Rotation.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpRealLeB.
Require Import UpReqAlgebra.
Require Import UpReqDist.
Require Import UpReqAttnGibbs.
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import SecondLawQuantified.
Import ListNotations.
Open Scope Q_scope.
Import Datatypes.

(* ================= Section 1: identity-rotation disposal certificates ================= *)

(* The identity equation of the prefix rotation, carried by Id: the         *)
(* informative equation itself carries what a Prop dichotomy carried.       *)
Theorem rotc_supersedes_rot_id_set : forall (n : nat) (l : list Q),
  Id (DTPT_Entropy.rot n l) l.
Proof.
  intros n l. exact (rotc_supersedes_rot_id n l).
Defined.

(* Witness form: the reconstructed list enters the certificate as the       *)
(* witness value, the equation is carried by Id.                            *)
Theorem rotc_supersedes_rot_wit_set : forall (n : nat) (l : list Q),
  {w : list Q & Id (DTPT_Entropy.rot n l) w}.
Proof.
  intros n l. apply (existT _ l). exact (rotc_supersedes_rot_id n l).
Defined.

(* Entropy face of the predicate-transfer statement: rotation leaves the    *)
(* adjacent-difference entropy unchanged, carried by QeqT.                  *)
Theorem llm_rot_id_superseded_set : forall (n : nat) (l : list Q),
  QeqT (H_adj (DTPT_Entropy.rot n l)) (H_adj l).
Proof.
  intros n l. exact (fst (rot_H_adj_face_covered n l)).
Defined.

(* Legacy monotone face of the prefix supremum, QleT'-carried.              *)
Theorem deprecated_Hsup_mono_set : forall (l : list Q) (n : nat),
  QleT' (Hsup l n) (Hsup l (S n)).
Proof.
  intros l n. exact (fst (deprecated_consumers_map_Hsup_mono l n)).
Defined.

(* Cross-phase lower bound: the P0 entropy is below the true-rotation       *)
(* family at every index, one QleT' face per phase operator.                *)
Theorem deprecated_H_adj_cross_phase_lb_set :
  forall (l : list Q) (s k : nat),
  (QleT' (H_adj (P0 l)) (H_adj (Pinf l s)) *
   (QleT' (H_adj (P0 l)) (H_adj (rotc k l)) *
   QleT' (H_adj (P0 l)) (H_adj (Pinf_c l s))))%type.
Proof.
  intros l s k. exact (deprecated_consumers_map_H_adj_cross_phase_lb l s k).
Defined.

(* Phase detector pair: detector value as Id witness, the selected zero     *)
(* branch as a QleT' certificate on the true-rotation face.                 *)
Theorem deprecated_u12_phase_side_set : forall (l : list Q) (s : nat),
  ({v : nat & Id (phase_side l s) v} *
   QleT' (H_adj (P0 l)) (H_adj (rotc s l)))%type.
Proof.
  intros l s. split.
  - apply (existT _ 0%nat).
    exact (fst (deprecated_consumers_map_u12_phase_side_always_zero l s)).
  - exact (rotc_P0_min l s).
Defined.

(* Middle-phase pair: content equation plus entropy equality, both on       *)
(* Set carriers.                                                            *)
Theorem dep_map_llm_Pmid_zero_set : forall (l : list Q) (s : nat),
  ({w : list Q & Id (Pmid l s 0%nat) w} *
   QeqT (H_adj (Pmid l s 0%nat)) (H_adj l))%type.
Proof.
  intros l s. split.
  - apply (existT _ l).
    exact (fst (deprecated_consumers_map_llm_Pmid_zero l s)).
  - exact (snd (deprecated_consumers_map_llm_Pmid_zero l s)).
Defined.

(* Legacy length bound lifted to the Qmem guard: the bound law is applied   *)
(* through the constant-value identity of the prefix supremum, the          *)
(* membership premise is discharged pointwise from the Qmem guard.          *)
Theorem qle_Hsup_len_ub :
  forall (l : list Q) (n : nat) (B : Q),
  (forall x : Q, DTPT_Entropy.Qmem x l -> QleT' (Qabs x) B) ->
  QleT' (Hsup l n) (((Z.of_nat (length l) # 1)%Q * B * 2)%Q).
Proof.
  intros l n B HG. apply Qle_to_QleT'.
  rewrite (id_eq _ _ (Hsup_oldface_const l n)).
  apply (DTPT.DTPT.H_adj_bound l B).
  intros x Hx. apply QleT'_to_Qle. apply HG.
  apply xq_In_Qmem. exact Hx.
Defined.

(* ---------- cyclic-spread helpers (locally proved, extraction-clean) ----- *)

Lemma cyc_InT_lastq : forall (xs : list Q) (x : Q), InT (lastq (x :: xs)) (x :: xs).
Proof.
  induction xs as [| y ys IH]; intro x.
  - exact (InT_here x []).
  - exact (InT_next (lastq (y :: ys)) x (y :: ys) (IH y)).
Defined.

Lemma cyc_InT_firstn_subset : forall (k : nat) (l : list Q) (z : Q),
  InT z (firstn k l) -> InT z l.
Proof.
  intros k. induction k as [| k IH]; intros l z H.
  - simpl in H. inversion H.
  - destruct l as [| x xs].
    + simpl in H. inversion H.
    + simpl (firstn (Datatypes.S k) (x :: xs)).
      inversion H; subst.
      * exact (InT_here _ xs).
      * exact (InT_next z x xs (IH xs z H1)).
Defined.

Lemma cyc_InT_skipn_subset : forall (k : nat) (l : list Q) (z : Q),
  InT z (skipn k l) -> InT z l.
Proof.
  intros k. induction k as [| k IH]; intros l z H.
  - exact H.
  - destruct l as [| x xs].
    + simpl in H. inversion H.
    + exact (InT_next z x xs (IH xs z H)).
Defined.

Lemma cyc_nonempty_skipn : forall (k : nat) (l : list Q),
  (k < length l)%nat -> NatLe 1 (length (skipn k l)).
Proof.
  intros k. induction k as [| k IH]; intros l Hkl.
  - destruct l as [| x xs].
    + simpl in Hkl. assert (Hc : False) by lia. destruct Hc.
    + cbn [skipn length]. apply NatLe_lift. lia.
  - destruct l as [| x xs].
    + simpl in Hkl. assert (Hc : False) by lia. destruct Hc.
    + simpl in Hkl. apply IH. lia.
Defined.

Lemma cyc_InT_hd_skipn : forall (k : nat) (l : list Q),
  (0 < k)%nat -> (k < length l)%nat -> InT (hd 0 (skipn k l)) l.
Proof.
  intros k l H0k Hkl.
  destruct (skipn k l) as [| c cs] eqn:F.
  - pose proof (length_skipn k l) as Hsl. rewrite F in Hsl. simpl in Hsl.
    pose proof (firstn_length k l) as Hfl. simpl in Hfl. simpl in Hkl.
    lia.
  - rewrite <- F. apply (cyc_InT_skipn_subset k l (hd 0 (skipn k l))).
    rewrite F. exact (InT_here c cs).
Defined.

Lemma cyc_InT_lastq_skipn : forall (k : nat) (l : list Q),
  (0 < k)%nat -> (k < length l)%nat -> InT (lastq (skipn k l)) l.
Proof.
  intros k l H0k Hkl.
  destruct (skipn k l) as [| c cs] eqn:F.
  - pose proof (length_skipn k l) as Hsl. rewrite F in Hsl. simpl in Hsl.
    pose proof (firstn_length k l) as Hfl. simpl in Hfl. simpl in Hkl.
    lia.
  - rewrite <- F. apply (cyc_InT_skipn_subset k l (lastq (skipn k l))).
    rewrite F. exact (cyc_InT_lastq cs c).
Defined.

Lemma cyc_InT_lastq_firstn : forall (k : nat) (l : list Q),
  (0 < k)%nat -> (k <= length l)%nat -> InT (lastq (firstn k l)) l.
Proof.
  intros k l H0k Hkl.
  destruct (firstn k l) as [| w ws] eqn:F.
  - pose proof (firstn_length k l) as Hfl. rewrite F in Hfl. simpl in Hfl.
    lia.
  - rewrite <- F. apply (cyc_InT_firstn_subset k l (lastq (firstn k l))).
    rewrite F. exact (cyc_InT_lastq ws w).
Defined.

Lemma cyc_qeq_le : forall x y : Q, (x == y)%Q -> (x <= y)%Q.
Proof.
  intros x y H. unfold Qeq in H. unfold Qle. lia.
Qed.

Lemma cyc_le3 : forall s : Q, QleT' 0 s -> QleT' s ((3 * s)%Q).
Proof.
  intros s H0s.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ H0s) as Hq.
  assert (Hmid : Qle s (s + s)%Q).
  { apply (Qle_trans _ (0 + s)%Q).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - exact (Qplus_le_compat 0 s s s Hq (Qle_refl s)). }
  apply (Qle_trans _ (s + s)%Q).
  - exact Hmid.
  - apply (Qle_trans _ (s + (s + s))%Q).
    + exact (Qplus_le_compat s s s (s + s) (Qle_refl s) Hmid).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

Lemma cyc_qleT_left : forall a b c : Q, QeqT a b -> QleT' b c -> QleT' a c.
Proof.
  intros a b c Hab Hbc.
  apply Qle_to_QleT'.
  apply (Qle_trans a b c).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
    exact (qeqT_imp_qeq _ _ Hab).
  - exact (QleT'_to_Qle _ _ Hbc).
Defined.

(* The per-rotation three-spread bound, re-proved from the seam law with    *)
(* locally built membership and nonemptiness witnesses.                     *)
Lemma cyc_rotc_ub3 : forall (k : nat) (l : list Q),
  SortedQ l -> NatLe 1 (length l) ->
  QleT' (H_adj (rotc k l)) ((3 * (lastq l - hd 0 l))%Q).
Proof.
  intros k l HS Hne.
  destruct l as [| x xs].
  - cbn [length] in Hne. inversion Hne.
  - assert (Hsp : QleT' 0 ((lastq (x :: xs) - hd 0 (x :: xs))%Q)).
    { apply (fst (Qle_0_sub' (hd 0 (x :: xs)) (lastq (x :: xs)))).
      exact (xq_hd_le_lastq (x :: xs) HS). }
    assert (Hle3 : QleT' ((lastq (x :: xs) - hd 0 (x :: xs))%Q)
                     ((3 * (lastq (x :: xs) - hd 0 (x :: xs)))%Q)).
    { exact (cyc_le3 _ Hsp). }
    destruct (cyc_nat_cases (length (x :: xs)) k) as [Hge | Hgt].
    + exact (cyc_qleT_left _ _ _ (H_adj_rotc_exact_ge k (x :: xs) HS Hge) Hle3).
    + destruct k as [| k'].
      * exact (cyc_qleT_left _ _ _ (H_adj_rotc_exact_0 (x :: xs) HS) Hle3).
      * pose proof (NatLe_drop (S (Datatypes.S k')) (length (x :: xs)) Hgt) as Hlen.
        simpl in Hlen.
        assert (Hlt : (Datatypes.S k' < length (x :: xs))%nat) by (simpl; lia).
        assert (Hkle : (Datatypes.S k' <= length (x :: xs))%nat) by (simpl; lia).
        assert (H0k : (0 < Datatypes.S k')%nat) by lia.
        assert (H1 : NatLe 1 (Datatypes.S k')) by (apply NatLe_lift; lia).
        assert (Hnes : NatLe 1
                       (length (skipn (Datatypes.S k') (x :: xs)))).
        { apply cyc_nonempty_skipn. lia. }
        assert (Hnef : NatLe 1
                       (length (firstn (Datatypes.S k') (x :: xs)))).
        { cbn [firstn]. apply NatLe_lift; simpl; lia. }
        assert (Hmid : QeqT (H_adj (rotc (Datatypes.S k') (x :: xs)))
                         (((lastq (x :: xs) - hd 0 (skipn (Datatypes.S k') (x :: xs))) +
                           (lastq (firstn (Datatypes.S k') (x :: xs)) - hd 0 (x :: xs)) +
                           (lastq (x :: xs) - hd 0 (x :: xs)))%Q)).
        { apply qeq_imp_qeqT.
          assert (HE : H_adj (rotc (Datatypes.S k') (x :: xs)) ==
                       H_adj (skipn (Datatypes.S k') (x :: xs) ++
                              firstn (Datatypes.S k') (x :: xs))) by reflexivity.
          rewrite HE.
          rewrite (qeqT_imp_qeq _ _ (H_adj_app_seam (skipn (Datatypes.S k') (x :: xs))
                                       (firstn (Datatypes.S k') (x :: xs))
                                       (skipn_neT (Datatypes.S k') (x :: xs) Hgt)
                                       (firstn_neT (Datatypes.S k') (x :: xs) H1
                                         (NatLe_lift (Datatypes.S k')
                                            (length (x :: xs)) Hkle)))).
          rewrite (qeqT_imp_qeq _ _ (xq_telescope (skipn (Datatypes.S k') (x :: xs))
                                       (skipn_SortedQ (x :: xs) (Datatypes.S k') HS))).
          rewrite (qeqT_imp_qeq _ _ (xq_telescope (firstn (Datatypes.S k') (x :: xs))
                                       (firstn_SortedQ (x :: xs) (Datatypes.S k') HS))).
          rewrite (id_eq _ _ (lastq_skipn_kept (x :: xs) (Datatypes.S k') Hgt)).
          rewrite (id_eq _ _ (hd_firstn_kept (Datatypes.S k') (x :: xs) H1)).
          assert (Hab : Qabs (hd 0 (x :: xs) - lastq (x :: xs)) ==
                        (lastq (x :: xs) - hd 0 (x :: xs))%Q).
          { rewrite (qeqT_imp_qeq _ _ (xq_abs_sub_comm (hd 0 (x :: xs)) (lastq (x :: xs)))).
            apply qeqT_imp_qeq. apply xq_abs_id.
            apply QleT'_to_Qle.
            apply (fst (Qle_0_sub' (hd 0 (x :: xs)) (lastq (x :: xs)))).
            exact (xq_hd_le_lastq (x :: xs) HS). }
          rewrite Hab.
          apply Qeq_refl. }
        assert (Ht1 : ((lastq (x::xs) - hd 0 (skipn (Datatypes.S k') (x::xs))) <= (lastq (x::xs) - hd 0 (x::xs)))%Q).
        { exact (QleT'_to_Qle _ _ (sorted_sub_le_spread (x :: xs) (lastq (x :: xs)) (hd 0 (skipn (Datatypes.S k') (x::xs))) HS (cyc_InT_lastq xs x) (cyc_InT_hd_skipn (Datatypes.S k') (x::xs) H0k Hlt))). }
        assert (Ht3 : ((lastq (firstn (Datatypes.S k') (x::xs)) - hd 0 (x::xs)) <= (lastq (x::xs) - hd 0 (x::xs)))%Q).
        { exact (QleT'_to_Qle _ _ (sorted_sub_le_spread (x :: xs) (lastq (firstn (Datatypes.S k') (x::xs))) (hd 0 (x::xs)) HS (cyc_InT_lastq_firstn (Datatypes.S k') (x::xs) H0k Hkle) (InT_here x xs))). }
        assert (Hr2 : ((((lastq (x::xs) - hd 0 (x::xs)) + (lastq (x::xs) - hd 0 (x::xs))) + (lastq (x::xs) - hd 0 (x::xs))) == (3 * (lastq (x::xs) - hd 0 (x::xs))))%Q) by ring.
        assert (Hbnd : QleT' (((lastq (x::xs) - hd 0 (skipn (Datatypes.S k') (x::xs))) + (lastq (firstn (Datatypes.S k') (x::xs)) - hd 0 (x::xs))) + (lastq (x::xs) - hd 0 (x::xs))) (3 * (lastq (x::xs) - hd 0 (x::xs)))).
        { apply Qle_to_QleT'.
          apply (Qle_trans (((lastq (x::xs) - hd 0 (skipn (Datatypes.S k') (x::xs))) + (lastq (firstn (Datatypes.S k') (x::xs)) - hd 0 (x::xs))) + (lastq (x::xs) - hd 0 (x::xs))) (((lastq (x::xs) - hd 0 (x::xs)) + (lastq (x::xs) - hd 0 (x::xs))) + (lastq (x::xs) - hd 0 (x::xs))) (3 * (lastq (x::xs) - hd 0 (x::xs)))).
          - exact (Qplus_le_compat ((lastq (x::xs) - hd 0 (skipn (Datatypes.S k') (x::xs))) + (lastq (firstn (Datatypes.S k') (x::xs)) - hd 0 (x::xs))) ((lastq (x::xs) - hd 0 (x::xs)) + (lastq (x::xs) - hd 0 (x::xs))) (lastq (x::xs) - hd 0 (x::xs)) (lastq (x::xs) - hd 0 (x::xs)) (Qplus_le_compat (lastq (x::xs) - hd 0 (skipn (Datatypes.S k') (x::xs))) (lastq (x::xs) - hd 0 (x::xs)) (lastq (firstn (Datatypes.S k') (x::xs)) - hd 0 (x::xs)) (lastq (x::xs) - hd 0 (x::xs)) Ht1 Ht3) (Qle_refl (lastq (x::xs) - hd 0 (x::xs)))).
          - apply cyc_qeq_le.
            exact Hr2.
        }
        exact (cyc_qleT_left _ _ _ Hmid Hbnd).

Defined.


Lemma cyc_Hsup_ub : forall (l : list Q) (n : nat),
  SortedQ l -> NatLe 1 (length l) ->
  QleT' (Hsup_cyc l n) ((3 * (lastq l - hd 0 l))%Q).
Proof.
  intros l n HS Hne.
  assert (Hsp : QleT' 0 ((lastq l - hd 0 l)%Q)).
  { apply (fst (Qle_0_sub' (hd 0 l) (lastq l))). exact (xq_hd_le_lastq l HS). }
  assert (Hle3 : QleT' ((lastq l - hd 0 l)%Q) ((3 * (lastq l - hd 0 l))%Q)).
  { exact (cyc_le3 _ Hsp). }
  induction n as [| n IH].
  - cbn [Hsup_cyc]. rewrite (id_eq _ _ (rotc_0 l)). exact (cyc_qleT_left _ _ _ (xq_telescope l HS) Hle3).
  - cbn [Hsup_cyc].
    change (QleT'
      (if Qle_bool (Hsup_cyc l n) (H_adj (rotc (S n) l))
       then (H_adj (rotc (S n) l)) else (Hsup_cyc l n))
      ((3 * (lastq l - hd 0 l))%Q)).
    destruct (Qle_bool (Hsup_cyc l n) (H_adj (rotc (S n) l))).
    + exact (cyc_rotc_ub3 (S n) l HS Hne).
    + exact IH.
Defined.

(* Three-spread cyclic bound under the sorted and nonemptiness carriers.    *)
Theorem qle_Hsup_cyc_spread :
  forall (l : list Q) (n : nat),
  SortedQ l -> NatLe 1 (length l) ->
  QleT' (Hsup_cyc l n) ((3 * (lastq l - hd 0 l))%Q).
Proof.
  intros l n HS Hne. exact (cyc_Hsup_ub l n HS Hne).
Defined.

(* Nine informative components covering every consumer of the deprecated    *)
(* identity cluster: the two phase-equation witnesses, the middle-phase     *)
(* entropy pair, the absorption witness, the two supremum order faces and   *)
(* the spread bound, the cross-phase lower-bound triple, and the phase      *)
(* detector pair.                                                           *)
Theorem deprecated_cluster_fully_covered :
  forall (l : list Q) (s k n : nat) (B : Q),
  (forall x : Q, DTPT_Entropy.Qmem x l -> QleT' (Qabs x) B) -> SortedQ l ->
  NatLe 1 (length l) ->
  ({w : list Q & Id (Pinf l s) w} *
  {w : list Q & Id (Pinf_c l s) w} *
  ({w : list Q & Id (Pmid l s 0%nat) w} *
   QeqT (H_adj (Pmid l s 0%nat)) (H_adj l)) *
  {w : list Q & Id (P0 (Pmid l s k)) w} *
  QleT' (Hsup l n) (Hsup l (S n)) *
  QleT' (Hsup l n) (((Z.of_nat (length l) # 1)%Q * B * 2)%Q) *
  QleT' (Hsup_cyc l n) ((3 * (lastq l - hd 0 l))%Q) *
  (QleT' (H_adj (P0 l)) (H_adj (Pinf l s)) *
  (QleT' (H_adj (P0 l)) (H_adj (rotc k l)) *
  QleT' (H_adj (P0 l)) (H_adj (Pinf_c l s)))) *
  ({v : nat & Id (phase_side l s) v} *
   QleT' (H_adj (P0 l)) (H_adj (rotc s l))))%type.
Proof.
  intros l s k n B HG HS Hne.
  refine ((existT _ l (fst (deprecated_consumers_map_Pinf_eq_l l s)),
  existT _ (rotc (S s) l)
    (fst (snd (deprecated_consumers_map_Pinf_eq_l l s))),
  dep_map_llm_Pmid_zero_set l s,
  existT _ (P0 l)
    (deprecated_consumers_map_P0_absorbs_Pmid l s k HS),
  deprecated_Hsup_mono_set l n,
  qle_Hsup_len_ub l n B HG,
  qle_Hsup_cyc_spread l n HS Hne,
  deprecated_H_adj_cross_phase_lb_set l s k,
  deprecated_u12_phase_side_set l s)%type).
Defined.

(* Anti-monotonicity of the lambda interpolation in the weight: QleT'       *)
(* premise, QleT' conclusion.                                               *)
Theorem H_lam_anti_mono_real_set :
  forall (l : list Q) (s : nat) (lam1 lam2 : Q),
  QleT' lam1 lam2 -> QleT' (H_lam l s lam2) (H_lam l s lam1).
Proof.
  intros l s lam1 lam2 Hlam.
  exact (H_lam_anti_mono_real l s lam1 lam2 Hlam).
Defined.

(* The cross-phase selector is constant at one: the landed equation         *)
(* rewritten through, then carried as a QeqT certificate.                   *)

Theorem lam_opt_cross_phase_real_set : forall (l : list Q) (s : nat),
  QeqT (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s))) 1%Q.
Proof.
  intros l s.
  rewrite (id_eq _ _ (lam_opt_cross_phase_real l s)).
  apply qeq_imp_qeqT. apply Qeq_refl.
Defined.

(* Witness form of the selector output: the value one enters the            *)
(* certificate, the equation rides on QeqT.                                 *)
Theorem lam_opt_cross_phase_wit_set : forall (l : list Q) (s : nat),
  {v : Q & QeqT (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s))) v}.
Proof.
  intros l s. apply (existT _ 1%Q).
  exact (lam_opt_cross_phase_real_set l s).
Defined.

(* ================= Section 2: weighted absolute-sum family on the Bishop reals ================= *)

(* Positive remainder right-absorption: le a b with 0 < c gives             *)
(* le a (b + c).  The strict branch chains two strict steps, the equality   *)
(* branch transports and joins the same chain.                              *)
Lemma uabS4_le_add_r : forall a b c : Real,
  real_le a b -> real_lt real_zero c -> real_le a (real_plus b c).
Proof.
  intros a b c Hab Hc.
  apply (RealSetoid.real_lt_le_iff_req a (real_plus b c)). apply inl.
  destruct Hab as [Hab | Hab].
  - apply (real_lt_trans a b (real_plus b c)).
    + exact Hab.
    + apply (RealSetoid.real_lt_id_l b (real_plus b real_zero) (real_plus b c)).
      * apply real_eq_sym. apply real_plus_zero.
      * apply (real_lt_plus_translate b real_zero c). exact Hc.
  - apply (RealSetoid.real_lt_id_l a b (real_plus b c)).
    + exact Hab.
    + apply (RealSetoid.real_lt_id_l b (real_plus b real_zero) (real_plus b c)).
      * apply real_eq_sym. apply real_plus_zero.
      * apply (real_lt_plus_translate b real_zero c). exact Hc.
Defined.

(* Two-point difference triangle in eps form:                               *)
(* |a - c| <= (|a - b| + |b - c|) + eps.  The chain identity                 *)
(* (a - b) + (b - c) == a - c is a five-step ring choreography transported  *)
(* term by term, then abs compatibility hands over to the two-point core.   *)
Lemma uabS4_abs_diff_triangle_le_eps : forall a b c e : Real,
  real_lt real_zero e ->
  real_le (real_abs (real_plus a (real_opp c)))
          (real_plus (real_plus (real_abs (real_plus a (real_opp b)))
                                (real_abs (real_plus b (real_opp c)))) e).
Proof.
  intros a b c e He.
  assert (Hdiff : real_eq (real_plus (real_plus a (real_opp b))
                                     (real_plus b (real_opp c)))
                          (real_plus a (real_opp c))).
  { eapply real_eq_trans.
    - apply real_eq_sym. apply real_plus_assoc.
    - apply (RealSetoid.real_eq_plus_compat a
               (real_plus (real_opp b) (real_plus b (real_opp c))) a
               (real_opp c)).
      + apply real_eq_refl.
      + eapply real_eq_trans.
        * apply real_plus_assoc.
        * eapply real_eq_trans.
          -- apply (RealSetoid.real_eq_plus_compat (real_plus (real_opp b) b)
                          (real_opp c) real_zero (real_opp c)).
             ++ apply (real_eq_trans _ _ _ (real_plus_comm (real_opp b) b)).
                apply real_plus_opp.
             ++ apply real_eq_refl.
          -- apply (real_eq_trans _ _ _ (real_plus_comm real_zero (real_opp c))).
             apply real_plus_zero. }
  apply (RealSetoid.real_le_id_l _ _ _
           (RealSetoid.real_eq_abs_compat _ _
              (real_eq_sym (real_plus (real_plus a (real_opp b))
                                      (real_plus b (real_opp c)))
                           (real_plus a (real_opp c)) Hdiff))).
  exact (real_abs_triangle_le_eps (real_plus a (real_opp b))
                                  (real_plus b (real_opp c)) e He).
Defined.

(* Two-point difference triangle, Bishop le_b form (the strongest shape):   *)
(* |a - c| <=_b |a - b| + |b - c|, completed from the eps form.              *)
Theorem uabS4_abs_diff_triangle_le_B : forall a b c : Real,
  real_le_b (real_abs (real_plus a (real_opp c)))
            (real_plus (real_abs (real_plus a (real_opp b)))
                       (real_abs (real_plus b (real_opp c)))).
Proof.
  intros a b c.
  apply real_le_closure_b_one.
  intros e He.
  exact (uabS4_abs_diff_triangle_le_eps a b c e He).
Defined.

(* Two-point world (S := bool) instance of the Bishop-form sum bound: the   *)
(* minimal non-trivial world for the abs-sum problem.                       *)
Theorem uabS4_abs_sum_le_B_pair : forall f : bool -> Real,
  real_le_b (real_abs (real_plus (f true) (f false)))
            (real_plus (real_abs (f true)) (real_abs (f false))).
Proof.
  intros f.
  exact (real_abs_triangle_le_B (f true) (f false)).
Defined.

(* Weight function: W(nil) = 1, W(w :: rest) = W(rest) + 1 (a tail weight   *)
(* of one per cons step).  The error budget spends exactly one whole unit   *)
(* of e per step and hands the remaining tail to W(rest) * e.               *)
Fixpoint uabS4_wlen (X : Type) (l : list X) : Real :=
  match l with
  | nil => real_one
  | w :: rest => real_plus (uabS4_wlen X rest) real_one
  end.

(* Positivity certificate for the weight: 0 < W(l) by induction.            *)
Lemma uabS4_wlen_pos : forall (X : Type) (l : list X),
  real_lt real_zero (uabS4_wlen X l).
Proof.
  intros X l. induction l as [| w rest IH].
  - exact real_lt_zero_one.
  - apply (real_lt_trans real_zero (uabS4_wlen X rest)
             (real_plus (uabS4_wlen X rest) real_one)).
    + exact IH.
    + apply real_lt_plus_r_zero. exact real_lt_zero_one.
Defined.

(* Cons step of the weighted induction: the two-point triangle spends one   *)
(* unit of e at the head, the tail remainder rides the cons-step bound, and *)
(* the totals re-associate to (W(rest) + 1) * e.                            *)
Lemma uabS4_cons_glue : forall a s t w e : Real,
  real_lt real_zero e ->
  real_le (real_abs (real_plus a s))
          (real_plus (real_plus (real_abs a) (real_abs s)) e) ->
  real_le (real_abs s) (real_plus t (real_mult w e)) ->
  real_le (real_abs (real_plus a s))
          (real_plus (real_plus (real_abs a) t)
                     (real_mult (real_plus w real_one) e)).
Proof.
  intros a s t w e He Hpair Hih.
  assert (Hmid : real_le (real_plus (real_abs a) (real_abs s))
                         (real_plus (real_abs a) (real_plus t (real_mult w e)))).
  { apply (real_le_plus_compat (real_abs a) (real_abs a)
             (real_abs s) (real_plus t (real_mult w e))).
    - exact (RealSetoid.real_eq_le _ _ (real_eq_refl (real_abs a))).
    - exact Hih. }
  assert (Hstep : real_le (real_plus (real_plus (real_abs a) (real_abs s)) e)
                          (real_plus (real_plus (real_abs a)
                                     (real_plus t (real_mult w e))) e)).
  { apply (real_le_plus_compat _ _ e e).
    - exact Hmid.
    - exact (RealSetoid.real_eq_le _ _ (real_eq_refl e)). }
  assert (Hchain : real_le (real_abs (real_plus a s))
                           (real_plus (real_plus (real_abs a)
                                      (real_plus t (real_mult w e))) e)).
  { apply (real_le_trans _ _ _ Hpair Hstep). }
  apply (RealSetoid.real_le_id_r (real_abs (real_plus a s))
           (real_plus (real_plus (real_abs a) (real_plus t (real_mult w e))) e)
           (real_plus (real_plus (real_abs a) t)
                      (real_mult (real_plus w real_one) e))).
  - eapply real_eq_trans.
    + apply real_eq_sym. apply real_plus_assoc.
    + eapply real_eq_trans.
      * apply (RealSetoid.real_eq_plus_compat (real_abs a)
                   (real_plus (real_plus t (real_mult w e)) e) (real_abs a)
                   (real_plus t (real_plus (real_mult w e) e))).
        -- apply real_eq_refl.
        -- apply real_eq_sym. apply real_plus_assoc.
      * eapply real_eq_trans.
        -- apply real_plus_assoc.
        -- apply (RealSetoid.real_eq_plus_compat (real_plus (real_abs a) t)
                        (real_plus (real_mult w e) e)
                        (real_plus (real_abs a) t)
                        (real_mult (real_plus w real_one) e)).
           ++ apply real_eq_refl.
           ++ apply real_eq_sym.
              apply (real_eq_trans _ _ _
                       (real_mult_comm (real_plus w real_one) e)).
              apply (real_eq_trans _ _ _ (real_distrib e w real_one)).
              apply (RealSetoid.real_eq_plus_compat (real_mult e w)
                          (real_mult e real_one) (real_mult w e) e).
              ** apply real_mult_comm.
              ** apply real_mult_one.
  - exact Hchain.
Defined.

(* Weighted induction body (eps form): |sum_l f| <= sum_l |f| + W(l) * e.   *)
(* The nil case spends 1 * e via right-absorption; the cons case applies    *)
(* the two-point triangle with a whole unit of e and glues the tail.        *)
Lemma uabS4_abs_list_sum_le_wt : forall (X : Type) (f : X -> Real) (l : list X)
                                        (e : Real),
  real_lt real_zero e ->
  real_le (real_abs (real_list_sum X f l))
          (real_plus (real_list_sum X (fun x => real_abs (f x)) l)
                     (real_mult (uabS4_wlen X l) e)).
Proof.
  intros X f l. induction l as [| w rest IH]; intro e; intro He.
  - apply (uabS4_le_add_r (real_abs (real_list_sum X f nil)) real_zero
             (real_mult (uabS4_wlen X nil) e)).
    + apply (RealSetoid.real_le_id_l (real_abs real_zero) real_zero real_zero).
      * exact real_abs_zero_req.
      * exact (RealSetoid.real_eq_le real_zero real_zero (real_eq_refl real_zero)).
    + apply (RealSetoid.real_lt_id_r real_zero e (real_mult real_one e)).
      * apply real_eq_sym.
        apply (real_eq_trans _ _ _ (real_mult_comm real_one e)).
        apply real_mult_one.
      * exact He.
  - apply (uabS4_cons_glue (f w) (real_list_sum X f rest)
             (real_list_sum X (fun x => real_abs (f x)) rest)
             (uabS4_wlen X rest) e He).
    + exact (real_abs_triangle_le_eps (f w) (real_list_sum X f rest) e He).
    + exact (IH e He).
Defined.

(* Bishop le_b closure of the weighted bound: |sum_l f| <=_b sum_l |f|.     *)
(* The completion consumes the weight W(l) as the explicit positivity       *)
(* certificate D.                                                           *)
Theorem uabS4_abs_list_sum_le_B : forall (X : Type) (f : X -> Real) (l : list X),
  real_le_b (real_abs (real_list_sum X f l))
            (real_list_sum X (fun x => real_abs (f x)) l).
Proof.
  intros X f l.
  apply (real_le_closure_b _ _ (uabS4_wlen X l) (uabS4_wlen_pos X l)).
  intros e He.
  exact (uabS4_abs_list_sum_le_wt X f l e He).
Defined.

(* Per-eps corollary of the Bishop form: |sum_l f| <= sum_l |f| + eps.      *)
Theorem uabS4_abs_list_sum_le_eps : forall (X : Type) (f : X -> Real) (l : list X)
                                           (e : Real),
  real_lt real_zero e ->
  real_le (real_abs (real_list_sum X f l))
          (real_plus (real_list_sum X (fun x => real_abs (f x)) l) e).
Proof.
  intros X f l e He.
  apply (RealSetoid.real_lt_le_iff_req _ _).
  apply inl.
  exact (uabS4_abs_list_sum_le_B X f l e He).
Defined.

(* Margin ratio 2 cannot coexist: 0 < e with Y + 2e < X and X <= Y + e      *)
(* is contradictory.  Both branches of le drive Y + 2e < Y + e, while the   *)
(* strict translation gives Y + e < Y + 2e; irreflexivity closes.  At       *)
(* margin exactly e (ratio 1) the two faces can coexist, so the ratio is    *)
(* the boundary.                                                            *)
Theorem uabS4_lt_double_margin_le_half_contr : forall X Y e : Real,
  real_lt real_zero e ->
  real_lt (real_plus Y (real_plus e e)) X ->
  real_le X (real_plus Y e) ->
  Empty_set.
Proof.
  intros X Y e He Hfar Hle.
  assert (Hboom : real_lt (real_plus Y (real_plus e e))
                          (real_plus Y e) -> Empty_set).
  { intro Hbad.
    assert (Hfwd : real_lt (real_plus Y e) (real_plus Y (real_plus e e))).
    { apply (real_lt_plus_translate Y e (real_plus e e)).
      apply (RealSetoid.real_lt_id_l e (real_plus e real_zero) (real_plus e e)).
      - apply real_eq_sym. apply real_plus_zero.
      - apply (real_lt_plus_translate e real_zero e). exact He. }
    exact (real_lt_irrefl _ (real_lt_trans _ _ _ Hbad Hfwd)). }
  unfold real_le in Hle. destruct Hle as [Hlt | Heq].
  - exact (Hboom (real_lt_trans _ _ _ Hfar Hlt)).
  - apply Hboom.
    exact (RealSetoid.real_lt_id_r (real_plus Y (real_plus e e)) X
             (real_plus Y e) Heq Hfar).
Defined.

(* Difference-shaped instance of the ratio-2 contradiction: the strict      *)
(* overshoot (|a-b| + |b-c|) + 2e < |a-c| against the two-point eps         *)
(* triangle is contradictory.                                               *)
Theorem uabS4_diff_double_kill : forall a b c e : Real,
  real_lt real_zero e ->
  real_lt (real_plus (real_plus (real_abs (real_plus a (real_opp b)))
                                  (real_abs (real_plus b (real_opp c))))
                     (real_plus e e))
          (real_abs (real_plus a (real_opp c))) ->
  Empty_set.
Proof.
  intros a b c e He Hfar.
  apply (uabS4_lt_double_margin_le_half_contr
           (real_abs (real_plus a (real_opp c)))
           (real_plus (real_abs (real_plus a (real_opp b)))
                      (real_abs (real_plus b (real_opp c)))) e He Hfar).
  exact (uabS4_abs_diff_triangle_le_eps a b c e He).
Defined.

Import RealInterfaceEnhancedMod.

(* ================= Section 3: temperature-weighted softmax family ================= *)

(* Eps-stretch step of the assembly bridge: le a (a + eps) whenever 0 < eps *)
(* (an order translation plus a + 0 == a).                                  *)
Lemma tsi_le_plus_eps_r : forall a eps : Real,
  real_lt real_zero eps -> real_le a (real_plus a eps).
Proof.
  intros a eps Heps.
  exact (RealSetoid.real_le_id_l a (real_plus a real_zero) (real_plus a eps)
           (real_eq_sym (real_plus a real_zero) a (real_plus_zero a))
           (real_le_plus_compat a a real_zero eps
              (real_le_refl a)
              (RealSetoid.real_lt_le_iff_req real_zero eps (inl Heps)))).
Defined.

(* The setoid assembly of the carrier: the landed global instance is        *)
(* re-anchored as a transparent alias so extraction consumes it directly.   *)
Definition tsi_rie_setoid : RealInterfaceEnhancedSetoid := RealEnhancedReal.

Section TsiMains.

Variable Token : Set.
Variable neg_log_prob : list Token -> Token -> Real.
Variable temperature : Real.
Variable temperature_pos : real_lt real_zero temperature.
Variable sumf : (Token -> Real) -> Real.
Variable Hsum_ext :
  forall f g : Token -> Real,
    (forall w : Token, real_eq (f w) (g w)) -> real_eq (sumf f) (sumf g).
Variable Hsum_linear :
  forall (a : Real) (f : Token -> Real),
    real_eq (sumf (fun w : Token => real_mult a (f w))) (real_mult a (sumf f)).
Variable Hsum_add :
  forall f g : Token -> Real,
    real_eq (sumf (fun w : Token => real_plus (f w) (g w)))
            (real_plus (sumf f) (sumf g)).
Variable Hsum_pos :
  forall f : Token -> Real,
    (forall w : Token, real_lt real_zero (f w)) -> real_lt real_zero (sumf f).

(* The receptor softmax is definitionally the normalized Boltzmann weight:  *)
(* exp(-logit / T) times the inverse of the partition sum.  Both sides      *)
(* agree by the reflexive face of the carrier equality.                     *)
Theorem tsi_twp_is_boltzmann_weight :
  forall (prefix : list Token) (w : Token),
    real_eq (reqd_softmax_temp_param Token sumf Hsum_pos temperature temperature_pos
           (fun w0 : Token => neg_log_prob prefix w0) w)
        (real_mult (real_exp_neg (real_mult (inv_pos temperature temperature_pos)
                             (neg_log_prob prefix w)))
              (real_inv_pos (sumf (fun w0 : Token =>
                                real_exp_neg (real_mult (inv_pos temperature temperature_pos)
                                              (neg_log_prob prefix w0))))
                       (Hsum_pos (fun w0 : Token =>
                                    real_exp_neg (real_mult (inv_pos temperature temperature_pos)
                                                  (neg_log_prob prefix w0)))
                                 (fun w0 : Token =>
                                    real_exp_neg_pos (real_mult (inv_pos temperature temperature_pos)
                                                      (neg_log_prob prefix w0)))))).
Proof.
  intros prefix w.
  unfold reqd_softmax_temp_param.
  exact (real_eq_refl _).
Defined.

(* Normalization: the temperature-weighted distribution sums to one.        *)
Theorem tsi_temp_weighted_normalized :
  forall prefix : list Token,
    real_eq (sumf (fun w : Token =>
           reqd_softmax_temp_param Token sumf Hsum_pos temperature temperature_pos
             (fun w0 : Token => neg_log_prob prefix w0) w)) one.
Proof.
  intro prefix.
  unfold reqd_softmax_temp_param.
  pose (Pw := (fun w0 : Token =>
          real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                  (neg_log_prob prefix w0)))).
  pose (Wp := (Hsum_pos Pw (fun w0 : Token =>
                       real_exp_neg_pos (real_mult (real_inv_pos temperature temperature_pos)
                                                   (neg_log_prob prefix w0))))).
  pose (IV := (real_inv_pos (sumf Pw) Wp)).
  apply (real_eq_trans
           _ (sumf (fun w : Token =>
                 real_mult IV (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                       (neg_log_prob prefix w))))) _).
  - apply (Hsum_ext
             (fun w : Token =>
                real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                   (neg_log_prob prefix w))) IV)
             (fun w : Token =>
                real_mult IV (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                      (neg_log_prob prefix w))))).
    intro w.
    exact (real_mult_comm (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                    (neg_log_prob prefix w))) IV).
  - apply (real_eq_trans _ (real_mult IV (sumf Pw)) _).
    + exact (Hsum_linear IV Pw).
    + exact (real_eq_trans _ _ _
              (real_mult_comm IV (sumf Pw))
              (real_inv_pos_correct (sumf Pw) Wp)).
Defined.

(* Mixture normalization: a convex combination of two temperature-weighted  *)
(* distributions at complementary weights still sums to one.                *)
Theorem tsi_temp_weighted_mix_normalized :
  forall (p q : list Token) (alpha : Real),
    real_lt real_zero alpha -> real_lt real_zero (real_minus_r real_one alpha) ->
    real_eq (sumf (fun w : Token =>
           real_plus (real_mult alpha
                      (reqd_softmax_temp_param Token sumf Hsum_pos temperature temperature_pos
                         (fun w0 : Token => neg_log_prob p w0) w))
                (real_mult (real_minus_r real_one alpha)
                      (reqd_softmax_temp_param Token sumf Hsum_pos temperature temperature_pos
                         (fun w0 : Token => neg_log_prob q w0) w)))) one.
Proof.
  intros p q alpha Halpha Halpha1.
  pose (Sp := (fun w0 : Token =>
          reqd_softmax_temp_param Token sumf Hsum_pos temperature temperature_pos
            (fun w1 : Token => neg_log_prob p w1) w0)).
  pose (Sq := (fun w0 : Token =>
          reqd_softmax_temp_param Token sumf Hsum_pos temperature temperature_pos
            (fun w1 : Token => neg_log_prob q w1) w0)).
  assert (Hp : real_eq (sumf Sp) real_one)
    by exact (tsi_temp_weighted_normalized p).
  assert (Hq : real_eq (sumf Sq) real_one)
    by exact (tsi_temp_weighted_normalized q).
  apply (real_eq_trans
           _ (real_plus (sumf (fun w0 : Token => real_mult alpha (Sp w0)))
                        (sumf (fun w0 : Token =>
                                 real_mult (real_minus_r real_one alpha) (Sq w0)))) _).
  - exact (Hsum_add (fun w0 : Token => real_mult alpha (Sp w0))
                    (fun w0 : Token =>
                       real_mult (real_minus_r real_one alpha) (Sq w0))).
  - apply (real_eq_trans
             _ (real_plus (real_mult alpha (sumf Sp))
                          (real_mult (real_minus_r real_one alpha) (sumf Sq))) _).
    + exact (RealSetoid.real_eq_plus_compat
               (sumf (fun w0 : Token => real_mult alpha (Sp w0)))
               (sumf (fun w0 : Token =>
                        real_mult (real_minus_r real_one alpha) (Sq w0)))
               (real_mult alpha (sumf Sp))
               (real_mult (real_minus_r real_one alpha) (sumf Sq))
               (Hsum_linear alpha Sp)
               (Hsum_linear (real_minus_r real_one alpha) Sq)).
    + apply (real_eq_trans
               _ (real_plus (real_mult alpha real_one)
                            (real_mult (real_minus_r real_one alpha) real_one)) _).
      * exact (RealSetoid.real_eq_plus_compat
                 (real_mult alpha (sumf Sp))
                 (real_mult (real_minus_r real_one alpha) (sumf Sq))
                 (real_mult alpha real_one)
                 (real_mult (real_minus_r real_one alpha) real_one)
                 (RealSetoid.real_eq_mult_compat alpha (sumf Sp) alpha real_one
                                      (real_eq_refl alpha) Hp)
                 (RealSetoid.real_eq_mult_compat (real_minus_r real_one alpha)
                                      (sumf Sq)
                                      (real_minus_r real_one alpha) real_one
                                      (real_eq_refl (real_minus_r real_one alpha)) Hq)).
      * apply (real_eq_trans _ (real_plus alpha (real_minus_r real_one alpha)) _).
        -- exact (RealSetoid.real_eq_plus_compat
                    (real_mult alpha real_one)
                    (real_mult (real_minus_r real_one alpha) real_one)
                    alpha
                    (real_minus_r real_one alpha)
                    (real_mult_one alpha)
                    (real_mult_one (real_minus_r real_one alpha))).
        -- exact (req_minus_plus_cancel alpha real_one).
Defined.

(* Temperature scale duality: the softmax at temperature c equals the       *)
(* softmax of the 1/c-scaled logits, carried on the scaled family.          *)
Theorem tsi_temp_scale_duality :
  forall (c : Real) (Hc : real_lt real_zero c) (prefix : list Token) (w : Token),
    real_eq (reqd_softmax_temp_param Token sumf Hsum_pos c Hc
           (fun w1 : Token => neg_log_prob prefix w1) w)
        (reqd_softmax_scaled Token sumf Hsum_pos (real_inv_pos c Hc)
           (fun w1 : Token => neg_log_prob prefix w1) w).
Proof.
  intros c Hc prefix w.
  unfold reqd_softmax_temp_param, reqd_softmax_scaled.
  apply real_eq_refl.
Defined.

(* Relative form: the ratio of two softmax values is exp(-(logit w -        *)
(* logit w') / T), with the exponential factor carried on exp_neg.          *)
Theorem tsi_temp_weighted_relative :
  forall (prefix : list Token) (w w' : Token),
    real_eq (reqd_softmax_temp_param Token sumf Hsum_pos temperature temperature_pos
           (fun w1 : Token => neg_log_prob prefix w1) w)
        (real_mult (reqd_softmax_temp_param Token sumf Hsum_pos temperature temperature_pos
                 (fun w1 : Token => neg_log_prob prefix w1) w')
              (real_exp_neg (real_mult (inv_pos temperature temperature_pos)
                             (real_minus_r (neg_log_prob prefix w)
                                        (neg_log_prob prefix w'))))).
Proof.
  intros prefix w w'.
  assert (Hzs : real_eq (neg_log_prob prefix w)
                        (real_plus (neg_log_prob prefix w')
                                   (real_minus_r (neg_log_prob prefix w)
                                                 (neg_log_prob prefix w')))).
  { exact (real_eq_sym
             (real_plus (neg_log_prob prefix w')
                        (real_minus_r (neg_log_prob prefix w)
                                      (neg_log_prob prefix w')))
             (neg_log_prob prefix w)
             (req_minus_plus_cancel (neg_log_prob prefix w')
                                    (neg_log_prob prefix w))). }
  assert (Hinner : real_eq (real_mult (real_inv_pos temperature temperature_pos) (neg_log_prob prefix w))
                         (real_plus (real_mult (real_inv_pos temperature temperature_pos) (neg_log_prob prefix w'))
                                    (real_mult (real_inv_pos temperature temperature_pos)
                                               (real_minus_r (neg_log_prob prefix w) (neg_log_prob prefix w'))))).
  { exact (real_eq_trans
             (real_mult (real_inv_pos temperature temperature_pos) (neg_log_prob prefix w))
             (real_mult (real_inv_pos temperature temperature_pos)
                        (real_plus (neg_log_prob prefix w')
                                   (real_minus_r (neg_log_prob prefix w) (neg_log_prob prefix w'))))
             (real_plus (real_mult (real_inv_pos temperature temperature_pos) (neg_log_prob prefix w'))
                        (real_mult (real_inv_pos temperature temperature_pos)
                                   (real_minus_r (neg_log_prob prefix w) (neg_log_prob prefix w'))))
             (RealSetoid.real_eq_mult_compat (real_inv_pos temperature temperature_pos)
                                  (neg_log_prob prefix w)
                                  (real_inv_pos temperature temperature_pos)
                                  (real_plus (neg_log_prob prefix w')
                                             (real_minus_r (neg_log_prob prefix w) (neg_log_prob prefix w')))
                                  (real_eq_refl (real_inv_pos temperature temperature_pos))
                                  Hzs)
             (real_distrib (real_inv_pos temperature temperature_pos)
                           (neg_log_prob prefix w')
                           (real_minus_r (neg_log_prob prefix w) (neg_log_prob prefix w')))). }
  assert (Hf : real_eq (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                (neg_log_prob prefix w)))
                       (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                           (neg_log_prob prefix w')))
                                  (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                           (real_minus_r (neg_log_prob prefix w)
                                                                         (neg_log_prob prefix w')))))).
  { exact (real_eq_trans _ _ _
             (exp_neg_req_compat_setoid
                (real_mult (real_inv_pos temperature temperature_pos) (neg_log_prob prefix w))
                (real_plus (real_mult (real_inv_pos temperature temperature_pos) (neg_log_prob prefix w'))
                           (real_mult (real_inv_pos temperature temperature_pos)
                                      (real_minus_r (neg_log_prob prefix w) (neg_log_prob prefix w'))))
                Hinner)
             (real_exp_neg_plus (real_mult (real_inv_pos temperature temperature_pos) (neg_log_prob prefix w'))
                                (real_mult (real_inv_pos temperature temperature_pos)
                                           (real_minus_r (neg_log_prob prefix w) (neg_log_prob prefix w'))))). }
  unfold reqd_softmax_temp_param.
  pose (Pw := (fun w0 : Token =>
          real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                  (neg_log_prob prefix w0)))).
  pose (Wp := (Hsum_pos Pw (fun w0 : Token =>
                       real_exp_neg_pos (real_mult (real_inv_pos temperature temperature_pos)
                                                   (neg_log_prob prefix w0))))).
  pose (IV := (real_inv_pos (sumf Pw) Wp)).
  assert (Has : real_eq (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                            (neg_log_prob prefix w))) IV)
                        (real_mult IV
                                   (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                       (neg_log_prob prefix w')))
                                              (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                       (real_minus_r (neg_log_prob prefix w)
                                                                                     (neg_log_prob prefix w'))))))).
  { exact (real_eq_trans
             (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                 (neg_log_prob prefix w))) IV)
             (real_mult IV (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                    (neg_log_prob prefix w))))
             (real_mult IV
                        (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                            (neg_log_prob prefix w')))
                                   (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                            (real_minus_r (neg_log_prob prefix w)
                                                                          (neg_log_prob prefix w'))))))
             (real_mult_comm (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                      (neg_log_prob prefix w))) IV)
             (RealSetoid.real_eq_mult_compat IV
                                  (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                           (neg_log_prob prefix w)))
                                  IV
                                  (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                      (neg_log_prob prefix w')))
                                             (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                      (real_minus_r (neg_log_prob prefix w)
                                                                                    (neg_log_prob prefix w')))))
                                  (real_eq_refl IV)
                                  Hf)). }
  assert (Har : real_eq (real_mult IV
                                   (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                       (neg_log_prob prefix w')))
                                              (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                       (real_minus_r (neg_log_prob prefix w)
                                                                                     (neg_log_prob prefix w'))))))
                        (real_mult (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                       (neg_log_prob prefix w'))) IV)
                                   (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                            (real_minus_r (neg_log_prob prefix w)
                                                                          (neg_log_prob prefix w')))))).
  { exact (real_eq_trans
             (real_mult IV
                        (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                            (neg_log_prob prefix w')))
                                   (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                            (real_minus_r (neg_log_prob prefix w)
                                                                          (neg_log_prob prefix w'))))))
             (real_mult (real_mult IV (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                               (neg_log_prob prefix w'))))
                        (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                 (real_minus_r (neg_log_prob prefix w)
                                                               (neg_log_prob prefix w')))))
             (real_mult (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                            (neg_log_prob prefix w'))) IV)
                        (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                 (real_minus_r (neg_log_prob prefix w)
                                                               (neg_log_prob prefix w')))))
             (real_mult_assoc IV (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                          (neg_log_prob prefix w')))
                              (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                       (real_minus_r (neg_log_prob prefix w)
                                                                     (neg_log_prob prefix w')))))
             (RealSetoid.real_eq_mult_compat (real_mult IV (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                         (neg_log_prob prefix w'))))
                                  (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                           (real_minus_r (neg_log_prob prefix w)
                                                                         (neg_log_prob prefix w'))))
                                  (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                      (neg_log_prob prefix w'))) IV)
                                  (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                           (real_minus_r (neg_log_prob prefix w)
                                                                         (neg_log_prob prefix w'))))
                                  (real_mult_comm IV (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                              (neg_log_prob prefix w'))))
                                  (real_eq_refl (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                                         (real_minus_r (neg_log_prob prefix w)
                                                                                       (neg_log_prob prefix w'))))))). }
  apply (real_eq_trans
           _ (real_mult IV
                        (real_mult (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                            (neg_log_prob prefix w')))
                                   (real_exp_neg (real_mult (real_inv_pos temperature temperature_pos)
                                                            (real_minus_r (neg_log_prob prefix w)
                                                                          (neg_log_prob prefix w')))))) _).
  - exact Has.
  - exact Har.
Defined.

End TsiMains.

(* ================= Section 4: two-sided entropy-gain / KL band family ================= *)

(* Set-layer band pair: both quantitative sides carried as one inductive    *)
(* with no Prop component.                                                  *)
Inductive slc_band (A B : Set) : Set :=
| slc_band_intro : A -> B -> slc_band A B.

(* Ring choreography on the reals: (a - b) + b == a,                        *)
(* (a + b) + (-b) == a, and (x + y) + (-z) == (x + (-z)) + y.               *)
Lemma slc_minus_r_plus_cancel :
  forall a b : Real,
    real_eq (real_plus (real_minus_r a b) b) a.
Proof.
  intros a b.
  exact (real_eq_trans
          (real_plus (real_minus_r a b) b)
          (real_plus a (real_plus (real_opp b) b))
          a
          (real_eq_sym (real_plus a (real_plus (real_opp b) b))
                       (real_plus (real_plus a (real_opp b)) b)
                       (real_plus_assoc a (real_opp b) b))
          (real_eq_trans
             (real_plus a (real_plus (real_opp b) b))
             (real_plus a (real_plus b (real_opp b)))
             a
             (RealSetoid.real_eq_plus_compat_adapt a a
                (real_plus (real_opp b) b) (real_plus b (real_opp b))
                (real_eq_refl a) (real_plus_comm (real_opp b) b))
             (real_eq_trans
                (real_plus a (real_plus b (real_opp b)))
                (real_plus a real_zero)
                a
                (RealSetoid.real_eq_plus_compat_adapt a a
                   (real_plus b (real_opp b)) real_zero
                   (real_eq_refl a) (real_plus_opp b))
                (real_plus_zero a)))).
Defined.

Lemma slc_plus_r_assoc_cancel :
  forall a b : Real,
    real_eq (real_plus (real_plus a b) (real_opp b)) a.
Proof.
  intros a b.
  exact (real_eq_trans
          (real_plus (real_plus a b) (real_opp b))
          (real_plus a (real_plus b (real_opp b)))
          a
          (real_eq_sym (real_plus a (real_plus b (real_opp b)))
                       (real_plus (real_plus a b) (real_opp b))
                       (real_plus_assoc a b (real_opp b)))
          (real_eq_trans
             (real_plus a (real_plus b (real_opp b)))
             (real_plus a real_zero)
             a
             (RealSetoid.real_eq_plus_compat_adapt a a
                (real_plus b (real_opp b)) real_zero
                (real_eq_refl a) (real_plus_opp b))
             (real_plus_zero a))).
Defined.

Lemma slc_plus_comm_r_shift :
  forall x y z : Real,
    real_eq (real_plus (real_plus x y) (real_opp z))
            (real_plus (real_plus x (real_opp z)) y).
Proof.
  intros x y z.
  exact (real_eq_trans
          (real_plus (real_plus x y) (real_opp z))
          (real_plus x (real_plus y (real_opp z)))
          (real_plus (real_plus x (real_opp z)) y)
          (real_eq_sym (real_plus x (real_plus y (real_opp z)))
                       (real_plus (real_plus x y) (real_opp z))
                       (real_plus_assoc x y (real_opp z)))
          (real_eq_trans
             (real_plus x (real_plus y (real_opp z)))
             (real_plus x (real_plus (real_opp z) y))
             (real_plus (real_plus x (real_opp z)) y)
             (RealSetoid.real_eq_plus_compat_adapt x x
                (real_plus y (real_opp z)) (real_plus (real_opp z) y)
                (real_eq_refl x) (real_plus_comm y (real_opp z)))
             (real_plus_assoc x (real_opp z) y))).
Defined.

(* The arbitrary finite sum machine (an honest interface slot, discharged   *)
(* at End): every face below is quantified over these slots.                *)
Section SlcSecondLawConsume.

Variable S : Type.
Variable sumf : (S -> Real) -> Real.
Variable sumpos :
  forall (f : S -> Real),
    (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (sumf f).
Variable sumext : forall (f g : S -> Real),
  (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g).
Variable sumlinear : forall (a : Real) (f : S -> Real),
  real_eq (sumf (fun s : S => real_mult a (f s))) (real_mult a (sumf f)).
Variable sumadd : forall (f g : S -> Real),
  real_eq (sumf (fun s : S => real_plus (f s) (g s)))
          (real_plus (sumf f) (sumf g)).
Variable T : Real.
Variable T_pos : real_lt real_zero T.
Variable energy : S -> Real.

(* Side 1 of the band: KL <= gain + eps, from the landed minus-form floor   *)
(* KL - gain <= eps via the cancellation choreography.                      *)
Lemma slc_kl_le_gain_plus_leg :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      real_le (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
              (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  pose proof (slq_entropy_gain_kl_lower S sumf sumpos sumext sumlinear sumadd
                T T_pos energy p Hp Hnp Henergy eps Heps) as Hlow.
  exact (RealSetoid.real_le_id_r
           (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
           (real_plus eps (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
           (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps)
           (real_plus_comm eps (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
           (RealSetoid.real_le_id_l
              (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
              (real_plus (real_minus_r (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                                       (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
                         (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
              (real_plus eps (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
              (real_eq_sym
                 (real_plus (real_minus_r (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                                          (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
                            (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
                 (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                 (slc_minus_r_plus_cancel
                    (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                    (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)))
              (real_le_plus_compat
                 (real_minus_r (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                               (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
                 eps
                 (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                 (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                 Hlow
                 (real_le_refl (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))))).
Defined.

(* Side 2 of the band: gain <= KL + eps (complementary direction).          *)
Lemma slc_gain_le_kl_plus_leg :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      real_le (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
              (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  pose proof (slq_entropy_gain_kl_upper S sumf sumpos sumext sumlinear sumadd
                T T_pos energy p Hp Hnp Henergy eps Heps) as Hup.
  exact (RealSetoid.real_le_id_r
           (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
           (real_plus eps (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
           (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps)
           (real_plus_comm eps (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
           (RealSetoid.real_le_id_l
              (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
              (real_plus (real_minus_r (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                                       (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
                         (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
              (real_plus eps (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
              (real_eq_sym
                 (real_plus (real_minus_r (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                                          (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
                            (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
                 (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                 (slc_minus_r_plus_cancel
                    (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                    (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)))
              (real_le_plus_compat
                 (real_minus_r (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                               (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
                 eps
                 (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                 (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                 Hup
                 (real_le_refl (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))))).
Defined.

(* Two-sided quantitative band: KL <= gain + eps and gain <= KL + eps,      *)
(* assembled as one Set-carried band pair.                                  *)
Theorem slc_gain_kl_two_sided_eps :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      slc_band
        (real_le (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                 (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps))
        (real_le (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                 (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps)).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  exact (slc_band_intro
          (real_le (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                   (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps))
          (real_le (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                   (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps))
          (slc_kl_le_gain_plus_leg p Hp Hnp Henergy eps Heps)
          (slc_gain_le_kl_plus_leg p Hp Hnp Henergy eps Heps)).
Defined.

(* Lower floor of the gain: gain >= KL - eps, from the same landed          *)
(* minus-form bound transported through the cancellation choreography.      *)
Theorem slc_gain_ge_kl_minus_eps :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      real_le (real_minus_r (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps)
              (slq_entropy_gain S sumf sumpos T T_pos energy p Hp).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  exact (RealSetoid.real_le_id_r
           (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) (real_opp eps))
           (real_plus (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps)
                      (real_opp eps))
           (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
           (slc_plus_r_assoc_cancel (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps)
           (real_le_plus_compat
              (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
              (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps)
              (real_opp eps)
              (real_opp eps)
              (slc_kl_le_gain_plus_leg p Hp Hnp Henergy eps Heps)
              (real_le_refl (real_opp eps)))).
Defined.

(* Type-general Set identity carrier: [Id] is Set-indexed, so the cons      *)
(* witness over a Type-typed state world rides this twin.                   *)
Inductive cw_id {A : Type} (x : A) : A -> Set :=
| cw_id_refl : cw_id x x.

(* Cons-witness to list nonemptiness: the single Prop proof bridge of this  *)
(* piece (declared in the header Constructivity field); its statement       *)
(* consumes the Set-carried witness and produces the premise shape that the *)
(* landed list-sum positivity law requires.                                *)
Lemma slc_cons_neq_nil :
  forall (X : Type) (l : list X),
    {w : X * list X & cw_id l (fst w :: snd w)} -> l <> nil.
Proof.
  intros X l Hcons Heq.
  destruct Hcons as [[x tl] Hid].
  rewrite Heq in Hid.
  inversion Hid.
Qed.

End SlcSecondLawConsume.

(* Equilibrium self-KL identity: at p := the Boltzmann distribution the     *)
(* entropy deficit identity reads S[p_T] - S[p_T] == KL(p_T||p_T), so the   *)
(* equilibrium KL vanishes exactly.  Nonemptiness rides the cons-witness    *)
(* sigT; the Prop bridge is consumed only inside this proof body.           *)
Theorem slc_kl_boltz_self_zero :
  forall (X : Type) (l : list X)
         (Hcons : {w : X * list X & cw_id l (fst w :: snd w)})
         (T : Real) (Ht : real_lt real_zero T) (energy : X -> Real),
    real_eq real_zero
      (slq_kl_cur_boltz X (fun g : X -> Real => real_list_sum X g l)
         (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
            real_list_sum_pos X f l Hf (slc_cons_neq_nil X l Hcons))
         T Ht energy
         (real_boltzmann_dist_temp X (fun g : X -> Real => real_list_sum X g l)
            (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
               real_list_sum_pos X f l Hf (slc_cons_neq_nil X l Hcons))
            T Ht energy)
         (real_boltzmann_dist_temp_pos X (fun g : X -> Real => real_list_sum X g l)
            (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
               real_list_sum_pos X f l Hf (slc_cons_neq_nil X l Hcons))
            T Ht energy)).
Proof.
  intros X l Hcons T Ht energy.
  set (Hnn := slc_cons_neq_nil X l Hcons).
  set (SF := fun g : X -> Real => real_list_sum X g l).
  set (SP := fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
               real_list_sum_pos X f l Hf Hnn).
  set (B := real_boltzmann_dist_temp X SF SP T Ht energy).
  set (Bp := real_boltzmann_dist_temp_pos X SF SP T Ht energy).
  set (SD := real_entropy_dist X SF B Bp).
  pose proof (real_entropy_deficit_kl_temp X SF SP
                (fun f0 g0 : X -> Real => real_list_sum_ext X f0 g0 l)
                (fun (a0 : Real) (f0 : X -> Real) => real_list_sum_linear X a0 f0 l)
                (fun f0 g0 : X -> Real => real_list_sum_add X f0 g0 l)
                T Ht energy B Bp
                (real_boltzmann_dist_temp_normalized X SF SP
                   (fun f0 g0 : X -> Real => real_list_sum_ext X f0 g0 l)
                   (fun (a0 : Real) (f0 : X -> Real) => real_list_sum_linear X a0 f0 l)
                   T Ht energy)
                (real_eq_refl (real_energy_exp_temp X SF SP T Ht energy))) as Hdef.
  unfold real_minus_r in Hdef.
  exact (real_eq_sym
           (real_KL_temp X SF SP T Ht energy B Bp) real_zero
           (real_eq_trans
              (real_KL_temp X SF SP T Ht energy B Bp)
              (real_plus SD (real_opp SD))
              real_zero
              (real_eq_sym (real_plus SD (real_opp SD))
                           (real_KL_temp X SF SP T Ht energy B Bp)
                           Hdef)
              (real_plus_opp SD))).
Defined.

(* Second-law floor: S[p] <= S[p_T] + eps joined with the deficit identity  *)
(* gives -eps <= KL(p||p_T); the re-association chain rides the             *)
(* cancellation choreography and the landed eps-form second law.            *)
Theorem slc_second_law_kl_floor_eps_list :
  forall (X : Type) (l : list X)
         (Hcons : {w : X * list X & cw_id l (fst w :: snd w)})
         (T : Real) (Ht : real_lt real_zero T) (energy : X -> Real)
         (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s))
         (Hnp : real_eq (real_list_sum X p l) real_one)
         (Henergy : real_eq
                      (real_list_sum X (fun s : X => real_mult (p s) (energy s)) l)
                      (real_energy_exp_temp X (fun g : X -> Real => real_list_sum X g l)
                         (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
                            real_list_sum_pos X f l Hf (slc_cons_neq_nil X l Hcons))
                         T Ht energy))
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le (real_opp eps)
            (slq_kl_cur_boltz X (fun g : X -> Real => real_list_sum X g l)
               (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
                  real_list_sum_pos X f l Hf (slc_cons_neq_nil X l Hcons))
               T Ht energy p Hp).
Proof.
  intros X l Hcons T Ht energy p Hp Hnp Henergy eps Heps.
  set (Hnil := slc_cons_neq_nil X l Hcons).
  pose proof (slq_second_law_eps_list X l Hnil T Ht energy p Hp Hnp Henergy eps Heps) as Hsl.
  pose proof (real_entropy_deficit_kl_temp X
                (fun g : X -> Real => real_list_sum X g l)
                (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
                   real_list_sum_pos X f l Hf Hnil)
                (fun f0 g0 : X -> Real => real_list_sum_ext X f0 g0 l)
                (fun (a0 : Real) (f0 : X -> Real) => real_list_sum_linear X a0 f0 l)
                (fun f0 g0 : X -> Real => real_list_sum_add X f0 g0 l)
                T Ht energy p Hp Hnp Henergy) as Hdef.
  set (SF := fun g : X -> Real => real_list_sum X g l) in *.
  set (SP := fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
               real_list_sum_pos X f l Hf Hnil) in *.
  set (Sp := real_entropy_dist X SF p Hp) in *.
  set (Sb := real_entropy_dist X SF
               (real_boltzmann_dist_temp X SF SP T Ht energy)
               (real_boltzmann_dist_temp_pos X SF SP T Ht energy)) in *.
  set (K := real_KL_temp X SF SP T Ht energy p Hp) in *.
  pose proof (RealSetoid.real_le_id_l real_zero
                (real_plus Sp (real_opp Sp))
                (real_plus (real_plus Sb eps) (real_opp Sp))
                (real_eq_sym (real_plus Sp (real_opp Sp)) real_zero
                             (real_plus_opp Sp))
                (real_le_plus_compat Sp (real_plus Sb eps)
                 (real_opp Sp) (real_opp Sp)
                 Hsl (real_le_refl (real_opp Sp)))) as Hstep1.
  pose proof (RealSetoid.real_le_id_r real_zero
                (real_plus (real_plus Sb eps) (real_opp Sp))
                (real_plus (real_plus Sb (real_opp Sp)) eps)
                (slc_plus_comm_r_shift Sb eps Sp)
                Hstep1) as Hstep2.
  pose proof (RealSetoid.real_le_id_r real_zero
                (real_plus (real_minus_r Sb Sp) eps)
                (real_plus K eps)
                (RealSetoid.real_eq_plus_compat_adapt (real_minus_r Sb Sp) K eps eps
                   Hdef (real_eq_refl eps))
                Hstep2) as Hstep3.
  pose proof (real_le_plus_compat real_zero (real_plus K eps)
                 (real_opp eps) (real_opp eps)
                 Hstep3 (real_le_refl (real_opp eps))) as Hstep4.
  exact (RealSetoid.real_le_id_r (real_opp eps)
           (real_plus (real_plus K eps) (real_opp eps))
           K
           (slc_plus_r_assoc_cancel K eps)
           (RealSetoid.real_le_id_l (real_opp eps)
              (real_plus real_zero (real_opp eps))
              (real_plus (real_plus K eps) (real_opp eps))
              (real_eq_sym (real_plus real_zero (real_opp eps)) (real_opp eps)
                 (real_eq_trans (real_plus real_zero (real_opp eps))
                                (real_plus (real_opp eps) real_zero)
                                (real_opp eps)
                                (real_plus_comm real_zero (real_opp eps))
                                (real_plus_zero (real_opp eps))))
              Hstep4)).
Defined.

(* ================= Section 5: explicit rational interval family for e ================= *)

(* Decidable exit carrier for the strict Q order: reflection of Qlt_bool.   *)
Definition QltT' (x y : Q) : Set := Id (Qlt_bool x y) true.

Lemma QltT'_to_Qlt : forall x y : Q, QltT' x y -> Qlt x y.
Proof. intros x y H. exact (QltT_to_Qlt x y H). Defined.

Lemma Qlt_to_QltT' : forall x y : Q, Qlt x y -> QltT' x y.
Proof. intros x y H. exact (Qlt_to_QltT x y H). Defined.

Lemma qleT'_weaken : forall a b c : Q, Qle a b -> b == c -> QleT' a c.
Proof.
  intros a b c H Hbc.
  apply Qle_to_QleT'.
  apply (Qle_trans a b c H).
  apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
  exact Hbc.
Qed.

(* Qeq transport on the left: x == y and y < z give x < z.                  *)
Lemma eoe_lt_eq_l : forall x y z : Q, QeqT x y -> QltT y z -> QltT x z.
Proof.
  intros x y z Hxy Hyz.
  apply Qlt_to_QltT.
  apply (Qle_lt_trans x y z).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact (qeqT_imp_qeq _ _ Hxy).
  - exact (QltT_to_Qlt _ _ Hyz).
Defined.

(* Qeq transport on the right: x < y and y == z give x < z.                 *)
Lemma eoe_lt_eq_r : forall x y z : Q, QltT x y -> QeqT y z -> QltT x z.
Proof.
  intros x y z Hxy Hyz.
  apply Qlt_to_QltT.
  apply (Qlt_le_trans x y z).
  - exact (QltT_to_Qlt _ _ Hxy).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact (qeqT_imp_qeq _ _ Hyz).
Defined.

(* Left multiplication is monotone on the decidable order.                  *)
Lemma eoe_mult_le_l : forall u v w : Q, QleT' v w -> QleT' 0 u -> QleT' (u * v) (u * w).
Proof.
  intros u v w Hvw Hu.
  apply Qle_to_QleT'.
  apply (Qle_trans _ (v * u)).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
  - apply (Qle_trans _ (w * u)).
    + apply Qmult_le_compat_r.
      * exact (QleT'_to_Qle _ _ Hvw).
      * exact (QleT'_to_Qle _ _ Hu).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

(* Reciprocal order reversal: 0 < x, 0 < y, y <= x give /x <= /y.           *)
Lemma eoe_qinv_le : forall x y : Q, QltT 0 x -> QltT 0 y -> QleT' y x -> QleT' (/ x) (/ y).
Proof.
  intros x y Hx Hy Hyx.
  apply Qle_to_QleT'.
  destruct (Qle_lt_or_eq y x (QleT'_to_Qle _ _ Hyx)) as [Hlt | Heq].
  - apply Qlt_le_weak.
    apply (proj1 (Qinv_lt_contravar y x (QltT_to_Qlt _ _ Hy) (QltT_to_Qlt _ _ Hx))).
    exact Hlt.
  - rewrite Heq. apply Qle_refl.
Defined.

(* Division monotonicity (weak): same numerator, positive denominators,     *)
(* larger denominator gives the smaller quotient.                           *)
Lemma eoe_div_le : forall a y z : Q,
  QltT 0 a -> QltT 0 y -> QltT 0 z -> QleT' z y -> QleT' (a / y) (a / z).
Proof.
  intros a y z Ha Hy Hz Hzy.
  assert (Hinv : QleT' (/ y) (/ z)) by (apply (eoe_qinv_le y z); assumption).
  apply Qle_to_QleT'.
  apply (Qle_trans _ (/ y * a)).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. unfold Qdiv. ring.
  - apply (Qle_trans _ (/ z * a)).
    + apply Qmult_le_compat_r.
      * exact (QleT'_to_Qle _ _ Hinv).
      * apply (Qlt_le_weak 0 a). exact (QltT_to_Qlt _ _ Ha).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. unfold Qdiv. ring.
Defined.

(* Division monotonicity (strict).                                          *)
Lemma eoe_div_lt : forall a y z : Q,
  QltT 0 a -> QltT 0 y -> QltT 0 z -> QltT z y -> QltT (a / y) (a / z).
Proof.
  intros a y z Ha Hy Hz Hzy.
  assert (Hinv : QltT (/ y) (/ z)).
  { apply Qlt_to_QltT.
    apply (proj1 (Qinv_lt_contravar z y (QltT_to_Qlt _ _ Hz) (QltT_to_Qlt _ _ Hy))).
    exact (QltT_to_Qlt _ _ Hzy). }
  apply (eoe_lt_eq_l _ (/ y * a)).
  - apply qeq_imp_qeqT. unfold Qdiv. ring.
  - apply (eoe_lt_eq_r _ (/ z * a)).
    + apply Qlt_to_QltT.
      apply (Qmult_lt_compat_r (/ y) (/ z) a).
      * exact (QltT_to_Qlt _ _ Ha).
      * exact (QltT_to_Qlt _ _ Hinv).
    + apply qeq_imp_qeqT. unfold Qdiv. ring.
Defined.

(* Small Qle bridges used by the factorial chain, all term-side.            *)
Lemma eoe_zsucc_ge_one : forall k : nat, Qle (1%Q) ((Z.of_nat (Datatypes.S k) # 1)).
Proof. intro k. unfold Qle. simpl. lia. Qed.

Lemma eoe_zsucc_pos : forall k : nat, Qle (0%Q) ((Z.of_nat (Datatypes.S k) # 1)).
Proof. intro k. unfold Qle. simpl. lia. Qed.

Lemma eoe_qlt_to_qle0 : forall x : Q, QltT 0 x -> QleT' 0 x.
Proof.
  intros x H.
  apply Qle_to_QleT'.
  apply (Qlt_le_weak 0 x).
  exact (QltT_to_Qlt _ _ H).
Defined.

(* Factorial order structure: 1 <= k!, k <= k!, and monotonicity in the     *)
(* decidable nat order, all carried on QleT'.                               *)
Lemma eoe_fact_ge_one : forall k : nat, QleT' (1%Q) (q_fact k).
Proof.
  induction k as [| k IH].
  - apply Qle_to_QleT'. unfold Qle. simpl. lia.
  - apply (qleT'_trans 1%Q (q_fact k)).
    + exact IH.
    + apply (qleT'_trans (q_fact k) (q_fact k * 1%Q)).
      * apply qeq_imp_qle. apply qeq_imp_qeqT. symmetry. apply Qmult_1_r.
      * apply (qleT'_trans (q_fact k * 1%Q)
                 (q_fact k * (Z.of_nat (Datatypes.S k) # 1))).
        -- exact (eoe_mult_le_l (q_fact k) 1%Q (Z.of_nat (Datatypes.S k) # 1)
                    (Qle_to_QleT' 1%Q (Z.of_nat (Datatypes.S k) # 1)
                       (eoe_zsucc_ge_one k))
                    (eoe_qlt_to_qle0 (q_fact k) (q_fact_pos k))).
        -- exact (qeq_imp_qle _ _
                    (qeq_imp_qeqT _ _
                       (Qmult_comm (q_fact k) (Z.of_nat (Datatypes.S k) # 1)))).
Defined.

Lemma eoe_fact_ge_self : forall k : nat, QleT' (Z.of_nat k # 1) (q_fact k).
Proof.
  intro k. destruct k as [| j].
  - apply Qle_to_QleT'. unfold Qle. simpl. lia.
  - apply (qleT'_trans
             (Z.of_nat (Datatypes.S j) # 1)
             ((Z.of_nat (Datatypes.S j) # 1) * q_fact j)
             (q_fact (Datatypes.S j))).
    + apply (qleT'_trans (Z.of_nat (Datatypes.S j) # 1)
               ((Z.of_nat (Datatypes.S j) # 1) * 1%Q)
               ((Z.of_nat (Datatypes.S j) # 1) * q_fact j)).
      * apply qeq_imp_qle. apply qeq_imp_qeqT. symmetry. apply Qmult_1_r.
      * exact (eoe_mult_le_l (Z.of_nat (Datatypes.S j) # 1) 1%Q (q_fact j)
                 (eoe_fact_ge_one j)
                 (Qle_to_QleT' 0%Q (Z.of_nat (Datatypes.S j) # 1) (eoe_zsucc_pos j))).
    + apply qeq_imp_qle. apply qeq_imp_qeqT. apply Qeq_refl.
Defined.

Lemma eoe_fact_step_ge : forall k : nat, QleT' (q_fact k) (q_fact (Datatypes.S k)).
Proof.
  intro k.
  apply (qleT'_trans (q_fact k) (q_fact k * (Z.of_nat (Datatypes.S k) # 1))).
  - apply (qleT'_trans (q_fact k) (q_fact k * 1%Q)).
    + apply qeq_imp_qle. apply qeq_imp_qeqT. symmetry. apply Qmult_1_r.
    + exact (eoe_mult_le_l (q_fact k) 1%Q (Z.of_nat (Datatypes.S k) # 1)
               (Qle_to_QleT' 1%Q (Z.of_nat (Datatypes.S k) # 1) (eoe_zsucc_ge_one k))
               (eoe_qlt_to_qle0 (q_fact k) (q_fact_pos k))).
  - exact (qeq_imp_qle _ _
             (qeq_imp_qeqT _ _
                (Qmult_comm (q_fact k) (Z.of_nat (Datatypes.S k) # 1)))).
Defined.

Lemma eoe_fact_mono_add : forall d a : nat, QleT' (q_fact a) (q_fact (a + d)).
Proof.
  intros d a. induction d as [| d IH].
  - replace (a + 0)%nat with a by lia. apply Qle_to_QleT'. apply Qle_refl.
  - replace (a + Datatypes.S d)%nat with (Datatypes.S (a + d)) by lia.
    apply (qleT'_trans _ _ _ IH).
    apply eoe_fact_step_ge.
Defined.

Lemma eoe_fact_mono : forall a b : nat, NatLe a b -> QleT' (q_fact a) (q_fact b).
Proof.
  intros a b Hab.
  replace b with (a + (b - a))%nat by (pose proof (NatLe_drop _ _ Hab); lia).
  apply eoe_fact_mono_add.
Defined.

(* The unit power is one, and the positive-term structure of the partial    *)
(* sums of e.                                                               *)
Lemma eoe_q_pow_one : forall n : nat, QeqT (q_pow 1 n) 1.
Proof.
  induction n as [| n IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT.
    change (q_pow 1 (Datatypes.S n)) with (1 * q_pow 1 n)%Q.
    rewrite (qeqT_imp_qeq _ _ IH). apply Qmult_1_l.
Defined.

Lemma eoe_two_fact_pos : forall n : nat, QltT 0 ((1 + 1)%Q / q_fact n).
Proof.
  intro n.
  apply (eoe_lt_eq_l _ (0 * / q_fact n)).
  - apply qeq_imp_qeqT. rewrite Qmult_0_l. reflexivity.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_compat_r 0 (1 + 1)%Q (/ q_fact n)).
    + apply Qinv_lt_0_compat. exact (QltT_to_Qlt _ _ (q_fact_pos n)).
    + unfold Qlt. simpl. lia.
Defined.

Lemma eoe_term_pos : forall n : nat,
  QltT 0 (q_pow 1 (Datatypes.S n) / q_fact (Datatypes.S n)).
Proof.
  intro n.
  apply (eoe_lt_eq_r 0 (/ q_fact (Datatypes.S n))).
  - apply Qlt_to_QltT.
    apply Qinv_lt_0_compat. exact (QltT_to_Qlt _ _ (q_fact_pos (Datatypes.S n))).
  - apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (eoe_q_pow_one (Datatypes.S n))).
    unfold Qdiv. symmetry. apply Qmult_1_l.
Defined.

Lemma eoe_step_pos : forall n : nat,
  QltT 0 (exp_partial (Datatypes.S n) 1 - exp_partial n 1).
Proof.
  intro n.
  assert (Hd : exp_partial (Datatypes.S n) 1 - exp_partial n 1 ==
               q_pow 1 (Datatypes.S n) / q_fact (Datatypes.S n)).
  { simpl. ring. }
  apply (eoe_lt_eq_r 0 (q_pow 1 (Datatypes.S n) / q_fact (Datatypes.S n))).
  - apply eoe_term_pos.
  - apply qeq_imp_qeqT. apply (Qeq_sym _ _). exact Hd.
Defined.

Lemma eoe_mono_add : forall d m : nat, QleT' (exp_partial m 1) (exp_partial (m + d) 1).
Proof.
  intros d m. induction d as [| d IH].
  - replace (m + 0)%nat with m by lia. apply Qle_to_QleT'. apply Qle_refl.
  - replace (m + Datatypes.S d)%nat with (Datatypes.S (m + d)) by lia.
    apply Qle_to_QleT'.
    apply (Qle_trans _ (exp_partial (m + d) 1)).
    + exact (QleT'_to_Qle _ _ IH).
    + apply (proj2 (Qle_minus_iff (exp_partial (m + d) 1)
                                  (exp_partial (Datatypes.S (m + d)) 1))).
      apply (Qlt_le_weak 0 (exp_partial (Datatypes.S (m + d)) 1 -
                            exp_partial (m + d) 1)).
      exact (QltT_to_Qlt _ _ (eoe_step_pos (m + d))).
Defined.

Lemma eoe_mono : forall m n : nat, NatLe m n -> QleT' (exp_partial m 1) (exp_partial n 1).
Proof.
  intros m n Hmn.
  replace n with (m + (n - m))%nat by (pose proof (NatLe_drop _ _ Hmn); lia).
  apply eoe_mono_add.
Defined.

(* Explicit tail-bound ingredients: Qabs 1 == 1, the unit power, and the    *)
(* diff bound consumed at the unit point.                                   *)
Lemma eoe_one_abs : QeqT (Qabs 1) 1.
Proof.
  apply qeq_imp_qeqT. apply Qabs_pos. unfold Qle. simpl. lia.
Defined.

Lemma eoe_q_pow_one_abs : forall n : nat, QeqT (q_pow (Qabs 1) n) 1.
Proof.
  induction n as [| n IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT.
    change (q_pow (Qabs 1) (Datatypes.S n)) with (Qabs 1 * q_pow (Qabs 1) n)%Q.
    rewrite (qeqT_imp_qeq _ _ eoe_one_abs). rewrite (qeqT_imp_qeq _ _ IH).
    reflexivity.
Defined.

Lemma eoe_abs_flip : forall a b : Q, QeqT (Qabs (a - b)) (Qabs (b - a)).
Proof.
  intros a b. apply qeq_imp_qeqT.
  rewrite <- (Qabs_opp (a - b)).
  assert (Hr : (-(a - b) == (b - a))%Q) by ring.
  rewrite Hr. reflexivity.
Defined.

Lemma eoe_diff_bound : forall m n : nat, NatLe 1 m -> NatLe m n ->
  QleT' (Qabs (exp_partial n 1 - exp_partial m 1))
        ((q_pow (Qabs 1) m / q_fact m) * (1 + 1)%Q).
Proof.
  intros m n H1m Hmn.
  apply (exp_partial_diff_bound 1 (Qabs 1) m n).
  - apply qeq_imp_qeqT. reflexivity.
  - apply Qle_to_QleT'. unfold Qle. simpl. lia.
  - intros t Hmt.
    pose proof (NatLe_drop 1 m H1m) as H1m'.
    pose proof (NatLe_drop m t Hmt) as Hmt'.
    apply Qle_to_QleT'. unfold Qle. simpl. lia.
  - exact (NatLe_drop _ _ Hmn).
Defined.

Lemma eoe_tail_explicit : forall m n : nat, NatLe 1 m -> NatLe m n ->
  QleT' (Qabs (exp_partial n 1 - exp_partial m 1)) ((1 + 1)%Q / q_fact m).
Proof.
  intros m n H1m Hmn.
  apply Qle_to_QleT'.
  apply (Qle_trans _ ((q_pow (Qabs 1) m / q_fact m) * (1 + 1)%Q)).
  - exact (QleT'_to_Qle _ _ (eoe_diff_bound m n H1m Hmn)).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (eoe_q_pow_one_abs m)). unfold Qdiv. ring.
Defined.

(* Symmetric form: 1 <= n <= m gives |S_m - S_n| <= 2/n!.                   *)
Lemma eoe_abs_Qle : forall m n : nat, NatLe 1 n -> NatLe n m ->
  QleT' (Qabs (exp_partial m 1 - exp_partial n 1)) ((1 + 1)%Q / q_fact n).
Proof.
  intros m n H1n Hnm. exact (eoe_tail_explicit n m H1n Hnm).
Defined.

Theorem eoe_abs_bound : forall m n : nat, NatLe 1 n -> NatLe n m ->
  QleT' (Qabs (exp_partial m 1 - exp_partial n 1)) ((1 + 1)%Q / q_fact n).
Proof.
  intros m n H1n Hnm. exact (eoe_abs_Qle m n H1n Hnm).
Defined.

(* Main face: the explicit rational two-sided interval for e, with the gap  *)
(* width spelled out and every successor sandwiched between lo and hi.      *)
Theorem eoe_two_sided : forall n : nat, NatLe 1 n ->
  sigT (fun lo : Q =>
    sigT (fun hi : Q =>
      prod (QltT' 0 (hi - lo))
           (forall m : nat, NatLe n m ->
              prod (QleT' lo (exp_partial m 1))
                   (QleT' (Qabs (exp_partial m 1 - exp_partial n 1)) (hi - lo))))).
Proof.
  intros n H1n.
  exists (exp_partial n 1).
  exists (exp_partial n 1 + (1 + 1)%Q / q_fact n).
  split.
  - apply Qlt_to_QltT'.
    assert (Hgap : (exp_partial n 1 + (1 + 1)%Q / q_fact n) - exp_partial n 1 ==
                   (1 + 1)%Q / q_fact n) by ring.
    rewrite Hgap. exact (QltT_to_Qlt _ _ (eoe_two_fact_pos n)).
  - intros m Hnm.
    assert (Hnm' : (n <= m)%nat) by exact (NatLe_drop _ _ Hnm).
    split.
    + exact (eoe_mono n m Hnm).
    + apply (qleT'_weaken _ ((1 + 1)%Q / q_fact n) _).
      * exact (QleT'_to_Qle _ _ (eoe_abs_Qle m n H1n Hnm)).
      * ring.
Defined.

(* Computable precision support: N := S(ceil(2/eps)) as an explicit         *)
(* modulus.                                                                 *)
Definition eoe_modulus (eps : Q) : nat :=
  Datatypes.S (Z.to_nat (Qceiling ((1 + 1)%Q / eps))).

Lemma eoe_modulus_bound : forall eps : Q, QltT 0 eps ->
  QltT ((1 + 1)%Q / q_fact (eoe_modulus eps)) eps.
Proof.
  intros eps Heps.
  pose proof (QltT_to_Qlt _ _ Heps) as Hlt.
  unfold eoe_modulus.
  assert (Hinv0 : Qlt 0 (/ eps)) by (apply Qinv_lt_0_compat; exact Hlt).
  assert (H2e : Qlt 0 ((1 + 1)%Q / eps)).
  { apply QltT_to_Qlt.
    apply (eoe_lt_eq_l _ (0 * / eps)).
    - apply qeq_imp_qeqT. rewrite Qmult_0_l. reflexivity.
    - apply Qlt_to_QltT.
      apply (Qmult_lt_compat_r 0 (1 + 1)%Q (/ eps)).
      + exact Hinv0.
      + unfold Qlt. simpl. lia. }
  remember (Qceiling ((1 + 1)%Q / eps)) as c eqn:Hcdef.
  assert (Hle : Qle ((1 + 1)%Q / eps) (c # 1)) by (rewrite Hcdef; apply Qle_ceiling).
  assert (Hc1 : (1 <= c)%Z).
  { assert (Hlt1 : Qlt 0 (c # 1))
      by (apply (Qlt_le_trans 0 ((1 + 1)%Q / eps) (c # 1)); assumption).
    unfold Qlt in Hlt1. simpl in Hlt1. lia. }
  assert (Hk : Z.of_nat (Z.to_nat c) = c) by lia.
  assert (Hceil : Qle ((1 + 1)%Q / eps) ((Z.of_nat (Z.to_nat c)) # 1))
    by (rewrite Hk; exact Hle).
  assert (H2fact : Qle ((1 + 1)%Q / eps) (q_fact (Z.to_nat c))).
  { apply (Qle_trans _ ((Z.of_nat (Z.to_nat c)) # 1)).
    - exact Hceil.
    - exact (QleT'_to_Qle _ _ (eoe_fact_ge_self (Z.to_nat c))). }
  assert (Hmul : Qle ((1 + 1)%Q / eps * eps) (q_fact (Z.to_nat c) * eps)).
  { apply Qmult_le_compat_r.
    - exact H2fact.
    - apply (Qlt_le_weak 0 eps). exact Hlt. }
  assert (Hid : (1 + 1)%Q / eps * eps == (1 + 1)%Q).
  { field. intro Hzz. apply (Qlt_not_eq 0 eps Hlt). exact (Qeq_sym _ _ Hzz). }
  assert (H2 : Qle (1 + 1)%Q (q_fact (Z.to_nat c) * eps)).
  { apply (Qle_trans _ ((1 + 1)%Q / eps * eps)).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. symmetry. exact Hid.
    - exact Hmul. }
  assert (HN2 : Qle (1 + 1)%Q ((Z.of_nat (Datatypes.S (Z.to_nat c))) # 1)).
  { unfold Qle. simpl. lia. }
  assert (Hden : Qle ((1 + 1)%Q * q_fact (Z.to_nat c))
                     (q_fact (Datatypes.S (Z.to_nat c)))).
  { apply (Qle_trans _ ((Z.of_nat (Datatypes.S (Z.to_nat c)) # 1) * q_fact (Z.to_nat c))).
    - apply Qmult_le_compat_r.
      + exact HN2.
      + apply (Qlt_le_weak 0 (q_fact (Z.to_nat c))).
        exact (QltT_to_Qlt _ _ (q_fact_pos (Z.to_nat c))).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. reflexivity. }
  assert (Hstrict : Qlt (q_fact (Z.to_nat c)) ((1 + 1)%Q * q_fact (Z.to_nat c))).
  { apply QltT_to_Qlt.
    apply (eoe_lt_eq_l _ (1 * q_fact (Z.to_nat c))).
    - apply qeq_imp_qeqT. symmetry. apply Qmult_1_l.
    - apply Qlt_to_QltT.
      apply (Qmult_lt_compat_r 1 (1 + 1)%Q (q_fact (Z.to_nat c))).
      + exact (QltT_to_Qlt _ _ (q_fact_pos (Z.to_nat c))).
      + unfold Qlt. simpl. lia. }
  assert (HqN : Qlt (q_fact (Z.to_nat c)) (q_fact (Datatypes.S (Z.to_nat c)))).
  { apply (Qlt_le_trans (q_fact (Z.to_nat c)) ((1 + 1)%Q * q_fact (Z.to_nat c))).
    - exact Hstrict.
    - exact Hden. }
  assert (Hdrop : Qlt ((1 + 1)%Q / q_fact (Datatypes.S (Z.to_nat c)))
                      ((1 + 1)%Q / q_fact (Z.to_nat c))).
  { apply QltT_to_Qlt.
    apply (eoe_div_lt (1 + 1)%Q (q_fact (Datatypes.S (Z.to_nat c))) (q_fact (Z.to_nat c))).
    - apply Qlt_to_QltT. unfold Qlt. simpl. lia.
    - exact (q_fact_pos (Datatypes.S (Z.to_nat c))).
    - exact (q_fact_pos (Z.to_nat c)).
    - apply Qlt_to_QltT. exact HqN. }
  assert (H2inv : Qle ((1 + 1)%Q * / q_fact (Z.to_nat c))
                      ((q_fact (Z.to_nat c) * eps) * / q_fact (Z.to_nat c))).
  { apply Qmult_le_compat_r.
    - exact H2.
    - apply (Qlt_le_weak 0 (/ q_fact (Z.to_nat c))).
      apply Qinv_lt_0_compat. exact (QltT_to_Qlt _ _ (q_fact_pos (Z.to_nat c))). }
  assert (Hid2 : (q_fact (Z.to_nat c) * eps) * / q_fact (Z.to_nat c) == eps).
  { field. intro Hzz.
    apply (Qlt_not_eq 0 (q_fact (Z.to_nat c))
             (QltT_to_Qlt _ _ (q_fact_pos (Z.to_nat c)))).
    exact (Qeq_sym _ _ Hzz). }
  assert (Hfinal : Qle ((1 + 1)%Q / q_fact (Z.to_nat c)) eps).
  { apply (Qle_trans _ ((1 + 1)%Q * / q_fact (Z.to_nat c))).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. reflexivity.
    - apply (Qle_trans _ ((q_fact (Z.to_nat c) * eps) * / q_fact (Z.to_nat c))).
      + exact H2inv.
      + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hid2. }
  apply Qlt_to_QltT.
  apply (Qlt_le_trans _ ((1 + 1)%Q / q_fact (Z.to_nat c))).
  - exact Hdrop.
  - exact Hfinal.
Defined.

(* sigT Cauchy modulus: N explicit, extraction-ready.                       *)
Theorem eoe_cauchy_modulus : forall eps : Q, QltT' 0 eps ->
  sigT (fun N : nat => forall m n : nat, NatLe N m -> NatLe N n ->
    QltT' (Qabs (exp_partial m 1 - exp_partial n 1)) eps).
Proof.
  intros eps Heps.
  assert (Hlt : Qlt 0 eps) by exact (QltT'_to_Qlt _ _ Heps).
  exists (eoe_modulus eps).
  intros m n HNm HNn.
  assert (HNm' : (eoe_modulus eps <= m)%nat) by exact (NatLe_drop _ _ HNm).
  assert (HNn' : (eoe_modulus eps <= n)%nat) by exact (NatLe_drop _ _ HNn).
  apply Qlt_to_QltT'.
  assert (HN1 : (1 <= eoe_modulus eps)%nat) by (unfold eoe_modulus; lia).
  assert (H1m : (1 <= m)%nat) by lia.
  assert (H1n : (1 <= n)%nat) by lia.
  destruct (Nat.leb m n) eqn:E.
  - apply Nat.leb_le in E.
    apply (Qle_lt_trans _ ((1 + 1)%Q / q_fact (eoe_modulus eps))).
    + apply (Qle_trans _ ((1 + 1)%Q / q_fact m)).
      * rewrite (qeqT_imp_qeq _ _ (eoe_abs_flip (exp_partial m 1) (exp_partial n 1))).
        exact (QleT'_to_Qle _ _
                 (eoe_tail_explicit m n (NatLe_lift 1 m H1m) (NatLe_lift m n E))).
      * apply QleT'_to_Qle.
        apply eoe_div_le.
        -- apply Qlt_to_QltT. unfold Qlt. simpl. lia.
        -- exact (q_fact_pos m).
        -- exact (q_fact_pos (eoe_modulus eps)).
        -- exact (eoe_fact_mono (eoe_modulus eps) m HNm).
    + exact (QltT_to_Qlt _ _ (eoe_modulus_bound eps Heps)).
  - apply Nat.leb_gt in E.
    assert (Enm : (n <= m)%nat) by lia.
    apply (Qle_lt_trans _ ((1 + 1)%Q / q_fact (eoe_modulus eps))).
    + apply (Qle_trans _ ((1 + 1)%Q / q_fact n)).
      * exact (QleT'_to_Qle _ _
                 (eoe_tail_explicit n m (NatLe_lift 1 n H1n) (NatLe_lift n m Enm))).
      * apply QleT'_to_Qle.
        apply eoe_div_le.
        -- apply Qlt_to_QltT. unfold Qlt. simpl. lia.
        -- exact (q_fact_pos n).
        -- exact (q_fact_pos (eoe_modulus eps)).
        -- exact (eoe_fact_mono (eoe_modulus eps) n HNn).
    + exact (QltT_to_Qlt _ _ (eoe_modulus_bound eps Heps)).
Defined.

(* ================= Section 6: geometric policy-iteration family ================= *)

Local Open Scope nat_scope.

(* Discrete state table: the n states [0; 1; ...; n-1].                     *)
Definition m3_states (n : nat) : list nat := seq 0 n.

(* The list form of KL: a fold of the pointwise KL term.                    *)
Definition m3_kl_list (n : nat) (f g : nat -> Real)
    (Hf : forall i : nat, real_lt real_zero (f i))
    (Hg : forall i : nat, real_lt real_zero (g i)) : Real :=
  real_list_sum nat
    (fun i : nat => real_kl_term (f i) (g i) (Hf i) (Hg i))
    (m3_states n).

(* Geometric rate base: kappa := 1 - eta.                                   *)
Definition m3_kappa (eta : Real) : Real := real_plus real_one (real_opp eta).

(* kappa to the t-th power (repeated multiplication).                       *)
Fixpoint m3_rpow (a : Real) (t : nat) : Real :=
  match t with
  | Datatypes.O => real_one
  | Datatypes.S t' => real_mult a (m3_rpow a t')
  end.

(* t * x (repeated addition; the t-step accumulation of a per-step eps).    *)
Fixpoint m3_nmul (k : nat) (x : Real) : Real :=
  match k with
  | Datatypes.O => real_zero
  | Datatypes.S k' => real_plus x (m3_nmul k' x)
  end.

(* 1 + 1 > 0: the denominator of the halving budget.                        *)
Lemma m3_two_pos : real_lt real_zero (real_plus real_one real_one).
Proof.
  exact (real_eq_lt_lt real_zero (real_plus real_zero real_zero)
           (real_plus real_one real_one)
           (real_eq_sym (real_plus real_zero real_zero) real_zero
              kl_zero_plus_zero)
           (real_lt_plus_compat real_zero real_one real_zero real_one
              real_lt_zero_one real_lt_zero_one)).
Defined.

(* Eps halving: d := eps * inv(1+1), the unified budget of the recursion.   *)
Definition m3_half (eps : Real) : Real :=
  real_mult eps (real_inv_pos (real_plus real_one real_one) m3_two_pos).

Lemma m3_half_pos : forall eps : Real,
  real_lt real_zero eps -> real_lt real_zero (m3_half eps).
Proof.
  intros eps Heps.
  unfold m3_half.
  exact (real_mult_positive eps
           (real_inv_pos (real_plus real_one real_one) m3_two_pos)
           Heps
           (real_inv_pos_pos (real_plus real_one real_one) m3_two_pos)).
Defined.

Lemma m3_half_double_eq : forall eps : Real,
  real_eq (real_plus (m3_half eps) (m3_half eps)) eps.
Proof.
  intros eps. unfold m3_half.
  set (dd := real_mult eps (real_inv_pos (real_plus real_one real_one) m3_two_pos)).
  set (two := real_plus real_one real_one).
  apply (real_eq_trans (real_plus dd dd) (real_mult two dd)).
  - exact (real_eq_trans (real_plus dd dd)
             (real_plus (real_mult real_one dd) (real_mult real_one dd))
             (real_mult two dd)
             (RealSetoid.real_eq_plus_compat dd dd
                (real_mult real_one dd) (real_mult real_one dd)
                (real_eq_sym (real_mult real_one dd) dd (kl_mult_one_l dd))
                (real_eq_sym (real_mult real_one dd) dd (kl_mult_one_l dd)))
             (kl_sum_prod_r real_one real_one dd)).
  - exact (real_eq_trans (real_mult two dd)
             (real_mult eps (real_mult two (real_inv_pos two m3_two_pos)))
             eps
             (kl_swap3 two eps (real_inv_pos two m3_two_pos))
             (real_eq_trans
                (real_mult eps (real_mult two (real_inv_pos two m3_two_pos)))
                (real_mult eps real_one)
                eps
                (RealSetoid.real_eq_mult_compat eps
                   (real_mult two (real_inv_pos two m3_two_pos)) eps real_one
                   (real_eq_refl eps)
                   (real_inv_pos_correct two m3_two_pos))
                (real_mult_one eps))).
Defined.

(* Ring / order helpers.                                                    *)

(* eta + (1 - eta) == 1 *)
Lemma m3_ring_eta_kappa : forall eta : Real,
  real_eq (real_plus eta (m3_kappa eta)) real_one.
Proof.
  intros eta. destruct eta as [v Hv]. unfold m3_kappa.
  apply real_eq_of_zero_diff. intro n. simpl. apply qeq_imp_qeqT. ring.
Defined.

(* eta < 1 gives 0 < 1 - eta. *)
Lemma m3_kappa_pos : forall eta : Real,
  real_lt eta real_one -> real_lt real_zero (m3_kappa eta).
Proof.
  intros eta Hlt.
  unfold m3_kappa.
  exact (real_eq_lt_lt real_zero (real_plus eta (real_opp eta))
           (real_plus real_one (real_opp eta))
           (real_eq_sym (real_plus eta (real_opp eta)) real_zero
              (real_plus_opp eta))
           (real_lt_plus_compat_lt_le eta real_one (real_opp eta)
              (real_opp eta) Hlt (real_le_refl (real_opp eta)))).
Defined.

(* 0 < eta gives 1 - eta <= 1. *)
Lemma m3_kappa_le_one : forall eta : Real,
  real_lt real_zero eta -> real_le (m3_kappa eta) real_one.
Proof.
  intros eta Hpos. unfold m3_kappa. apply kl_lt_le_bridge.
  set (X := real_plus real_one (real_opp eta)).
  assert (Hstep1 : real_lt (real_plus real_zero X) (real_plus eta X))
    by exact (real_lt_plus_compat_lt_le real_zero eta X X Hpos (real_le_refl X)).
  assert (Hstep2 : real_lt (real_plus real_zero X) real_one)
    by exact (real_lt_eq_lt (real_plus real_zero X) (real_plus eta X) real_one
                Hstep1 (m3_ring_eta_kappa eta)).
  exact (real_eq_lt_lt (real_plus real_one (real_opp eta))
           (real_plus real_zero X) real_one
           (real_eq_trans (real_plus real_one (real_opp eta)) X (real_plus real_zero X)
              (real_eq_refl X)
              (real_eq_sym (real_plus real_zero X) X (kl_plus_zero_l X)))
           Hstep2).
Defined.

(* kappa <= 1 and 0 <= y give kappa * y <= y. *)
Lemma m3_le_kappa_mul : forall kappa y : Real,
  real_le real_zero y -> real_le kappa real_one ->
  real_le (real_mult kappa y) y.
Proof.
  intros kappa y Hy0 Hk1.
  apply (kl_le_eq_r (real_mult kappa y) (real_mult real_one y) y).
  - exact (real_le_mult_compat_weak kappa real_one y Hy0 Hk1).
  - apply kl_mult_one_l.
Defined.

(* 0 <= c and a <= b give c * a <= c * b (left multiplication form).        *)
Lemma m3_le_mult_compat_l : forall c a b : Real,
  real_le real_zero c -> real_le a b -> real_le (real_mult c a) (real_mult c b).
Proof.
  intros c a b Hc Hab.
  apply (kl_le_eq_r (real_mult c a) (real_mult b c) (real_mult c b)).
  - apply (kl_le_eq_l (real_mult a c) (real_mult b c) (real_mult c a)).
    + exact (real_le_mult_compat_weak a b c Hc Hab).
    + apply real_mult_comm.
  - apply real_mult_comm.
Defined.

(* Ring: a * (b + c) == a * b + a * c. *)
Lemma m3_distrib_l : forall a b c : Real,
  real_eq (real_mult a (real_plus b c)) (real_plus (real_mult a b) (real_mult a c)).
Proof.
  intros a b c. destruct a as [u Hu]. destruct b as [v Hv]. destruct c as [w Hw].
  apply real_eq_of_zero_diff. intro n. simpl. apply qeq_imp_qeqT. ring.
Defined.

(* Ring: a * (b * c) == (a * b) * c. *)
Lemma m3_ring_reassoc2 : forall a b c : Real,
  real_eq (real_mult a (real_mult b c)) (real_mult (real_mult a b) c).
Proof.
  intros a b c. destruct a as [u Hu]. destruct b as [v Hv]. destruct c as [w Hw].
  apply real_eq_of_zero_diff. intro n. simpl. apply qeq_imp_qeqT. ring.
Defined.

(* 0 < x gives 0 <= t * x. *)
Lemma m3_nmul_nonneg : forall (k : nat) (x : Real),
  real_lt real_zero x -> real_le real_zero (m3_nmul k x).
Proof.
  intros k x Hx. induction k as [| k IH].
  - apply real_le_refl.
  - exact (kl_le_eq_l (real_plus real_zero real_zero)
             (real_plus x (m3_nmul k x)) real_zero
             (real_le_plus_compat real_zero x real_zero (m3_nmul k x)
                (kl_lt_le_bridge real_zero x Hx) IH)
             kl_zero_plus_zero).
Defined.

(* 1 <= n makes the state table nonempty, on the Set-layer negation.        *)
Lemma m3_seq_nonnil : forall n : nat, NatLe 1 n -> Not (Id (m3_states n) nil).
Proof.
  intros n Hn Hnil. destruct n as [| m].
  - assert (Hc : False).
    { pose proof (NatLe_drop 1 0 Hn). lia. }
    exact (False_rect Empty_set Hc).
  - simpl in Hnil. inversion Hnil.
Defined.

(* A list sum of pointwise positive terms is positive (the partition-       *)
(* function positivity core).                                               *)
Lemma m3_interp_Z_pos2 : forall (n : nat) (Hn : NatLe 1 n) (q r : nat -> Real)
    (k e : Real)
    (Hq : forall i : nat, real_lt real_zero (q i))
    (Hr : forall i : nat, real_lt real_zero (r i)),
  real_lt real_zero
    (real_list_sum nat
       (fun i : nat => real_mult
          (real_pow_pos (q i) k (Hq i)) (real_pow_pos (r i) e (Hr i)))
       (m3_states n)).
Proof.
  intros n Hn q r k e Hq Hr.
  apply (real_list_sum_pos nat).
  - intro i.
    exact (real_mult_positive (real_pow_pos (q i) k (Hq i))
             (real_pow_pos (r i) e (Hr i))
             (cauchy_real_exp_pos (real_mult k (cw_log (q i) (Hq i))))
             (cauchy_real_exp_pos (real_mult e (cw_log (r i) (Hr i))))).
  - assert (Hnn : m3_states n <> nil).
    { intro Heq.
      pose proof (m3_seq_nonnil n Hn (eq_imp_id Heq)) as Hbad.
      destruct Hbad. }
    exact Hnn.
Defined.

(* The same positivity in the native real_interp_Z shape, for direct        *)
(* typing against the package component.                                    *)
Lemma m3_interp_Z_pos3 : forall (n : nat) (Hn : NatLe 1 n) (q r : nat -> Real)
    (k : Real)
    (Hq : forall i : nat, real_lt real_zero (q i))
    (Hr : forall i : nat, real_lt real_zero (r i)),
  real_lt real_zero (real_interp_Z n q r k Hq Hr).
Proof.
  intros n Hn q r k Hq Hr.
  exact (m3_interp_Z_pos2 n Hn q r (real_plus real_one (real_opp k)) k Hq Hr).
Defined.

(* Pointwise positivity of one update: pi'(i) := (r(i)^(1-k) * p(i)^k) *    *)
(* inv Z > 0.                                                               *)
Definition m3_step_pos_pt (n : nat) (r p : nat -> Real) (k : Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (Hp : forall i : nat, real_lt real_zero (p i))
    (HZ : real_lt real_zero (real_interp_Z n r p k Hr Hp))
    (i : nat)
  : real_lt real_zero (real_step_next n r p k Hr Hp HZ i) :=
  real_mult_positive
    (real_mult (real_pow_pos (r i) (real_plus real_one (real_opp k)) (Hr i))
               (real_pow_pos (p i) k (Hp i)))
    (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ)
    (real_mult_positive
       (real_pow_pos (r i) (real_plus real_one (real_opp k)) (Hr i))
       (real_pow_pos (p i) k (Hp i))
       (cauchy_real_exp_pos
          (real_mult (real_plus real_one (real_opp k)) (cw_log (r i) (Hr i))))
       (cauchy_real_exp_pos (real_mult k (cw_log (p i) (Hp i)))))
    (real_inv_pos_pos (real_interp_Z n r p k Hr Hp) HZ).

(* Normalization of one update: sum pi' == inv Z * Z == 1 (the partition    *)
(* function is absorbed).                                                   *)
Lemma m3_step_next_norm : forall (n : nat) (r p : nat -> Real) (k : Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (Hp : forall i : nat, real_lt real_zero (p i))
    (HZ : real_lt real_zero (real_interp_Z n r p k Hr Hp)),
  real_eq
    (real_list_sum nat (real_step_next n r p k Hr Hp HZ) (m3_states n))
    real_one.
Proof.
  intros n r p k Hr Hp HZ.
  exact (real_eq_trans
           (real_list_sum nat (real_step_next n r p k Hr Hp HZ) (m3_states n))
           (real_mult (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ)
                      (real_list_sum nat
                         (fun i : nat => real_mult
                            (real_pow_pos (r i) (real_plus real_one (real_opp k)) (Hr i))
                            (real_pow_pos (p i) k (Hp i)))
                         (m3_states n)))
           real_one
           (real_list_sum_linear_r nat
              (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ)
              (fun i : nat => real_mult
                 (real_pow_pos (r i) (real_plus real_one (real_opp k)) (Hr i))
                 (real_pow_pos (p i) k (Hp i)))
              (m3_states n))
           (real_eq_trans
              (real_mult (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ)
                         (real_list_sum nat
                            (fun i : nat => real_mult
                               (real_pow_pos (r i) (real_plus real_one (real_opp k)) (Hr i))
                               (real_pow_pos (p i) k (Hp i)))
                            (m3_states n)))
              (real_mult (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ)
                         (real_interp_Z n r p k Hr Hp))
              real_one
              (RealSetoid.real_eq_mult_compat
                 (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ)
                 (real_list_sum nat
                    (fun i : nat => real_mult
                       (real_pow_pos (r i) (real_plus real_one (real_opp k)) (Hr i))
                       (real_pow_pos (p i) k (Hp i)))
                    (m3_states n))
                 (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ)
                 (real_interp_Z n r p k Hr Hp)
                 (real_eq_refl (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ))
                 (real_eq_refl (real_interp_Z n r p k Hr Hp)))
              (real_eq_trans
                 (real_mult (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ)
                            (real_interp_Z n r p k Hr Hp))
                 (real_mult (real_interp_Z n r p k Hr Hp)
                            (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ))
                 real_one
                 (real_mult_comm (real_inv_pos (real_interp_Z n r p k Hr Hp) HZ)
                                 (real_interp_Z n r p k Hr Hp))
                 (real_inv_pos_correct (real_interp_Z n r p k Hr Hp) HZ)))).
Defined.

(* Policy-iteration sequence (sigT packaging: policy + pointwise            *)
(* positivity + partition-function positivity + normalization).             *)

(* The iteration package type: p := pi_t together with its pointwise        *)
(* positivity, the next partition-function positivity, and the              *)
(* normalization identity.                                                  *)
Definition m3_pkg_type (n : nat) (r : nat -> Real) (eta : Real)
    (Hr : forall i : nat, real_lt real_zero (r i)) : Type :=
  { p : nat -> Real &
    { Hp : forall i : nat, real_lt real_zero (p i) &
      { HZ : real_lt real_zero (real_interp_Z n r p (m3_kappa eta) Hr Hp) &
        real_eq (real_list_sum nat p (m3_states n)) real_one } } }.

(* pi_{t+1}(i) := pi*(i)^eta * pi_t(i)^(1-eta) / Z_t: the geometric         *)
(* interpolation policy update, one structural Fixpoint over t; the zero    *)
(* case carries the initial quadruple, the successor case rebuilds it       *)
(* through m3_step_pos_pt / m3_interp_Z_pos2 / m3_step_next_norm.           *)
Fixpoint m3_pi_pkg (n : nat) (p0 r : nat -> Real) (eta : Real) (Hn : NatLe 1 n)
    (Hp0 : forall i : nat, real_lt real_zero (p0 i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (HZ1 : real_lt real_zero (real_interp_Z n r p0 (m3_kappa eta) Hr Hp0))
    (Hnorm0 : real_eq (real_list_sum nat p0 (m3_states n)) real_one)
    (t : nat) {struct t} : m3_pkg_type n r eta Hr :=
  match t with
  | Datatypes.O => existT _ p0 (existT _ Hp0 (existT _ HZ1 Hnorm0))
  | Datatypes.S t' =>
      let pkg := m3_pi_pkg n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t' in
      let p := projT1 pkg in
      let Hp := projT1 (projT2 pkg) in
      let HZ := projT1 (projT2 (projT2 pkg)) in
      (existT _ (real_step_next n r p (m3_kappa eta) Hr Hp HZ)
         (existT _ (fun i : nat => m3_step_pos_pt n r p (m3_kappa eta) Hr Hp HZ i)
           (existT
              (fun HZ' : real_lt real_zero
                          (real_interp_Z n r
                             (real_step_next n r p (m3_kappa eta) Hr Hp HZ)
                             (m3_kappa eta) Hr
                             (fun i : nat =>
                                m3_step_pos_pt n r p (m3_kappa eta) Hr Hp HZ i)) =>
                 real_eq
                   (real_list_sum nat
                      (real_step_next n r p (m3_kappa eta) Hr Hp HZ)
                      (m3_states n))
                   real_one)
              (m3_interp_Z_pos3 n Hn r
                 (real_step_next n r p (m3_kappa eta) Hr Hp HZ)
                 (m3_kappa eta) Hr
                 (fun i : nat => m3_step_pos_pt n r p (m3_kappa eta) Hr Hp HZ i))
              (m3_step_next_norm n r p (m3_kappa eta) Hr Hp HZ)))
       : m3_pkg_type n r eta Hr)
  end.

(* The four projections: iterated policy sequence / pointwise positivity /  *)
(* partition-function positivity / normalization.                           *)
Definition m3_pi_seq (n : nat) (p0 r : nat -> Real) (eta : Real) (Hn : NatLe 1 n)
    (Hp0 : forall i : nat, real_lt real_zero (p0 i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (HZ1 : real_lt real_zero (real_interp_Z n r p0 (m3_kappa eta) Hr Hp0))
    (Hnorm0 : real_eq (real_list_sum nat p0 (m3_states n)) real_one)
    (t : nat) : nat -> Real :=
  projT1 (m3_pi_pkg n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t).

Definition m3_pi_seq_pos (n : nat) (p0 r : nat -> Real) (eta : Real) (Hn : NatLe 1 n)
    (Hp0 : forall i : nat, real_lt real_zero (p0 i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (HZ1 : real_lt real_zero (real_interp_Z n r p0 (m3_kappa eta) Hr Hp0))
    (Hnorm0 : real_eq (real_list_sum nat p0 (m3_states n)) real_one)
    (t : nat) :
  forall i : nat,
    real_lt real_zero (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t i) :=
  fun i : nat => projT1 (projT2 (m3_pi_pkg n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)) i.

Definition m3_pi_seq_Zpos (n : nat) (p0 r : nat -> Real) (eta : Real) (Hn : NatLe 1 n)
    (Hp0 : forall i : nat, real_lt real_zero (p0 i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (HZ1 : real_lt real_zero (real_interp_Z n r p0 (m3_kappa eta) Hr Hp0))
    (Hnorm0 : real_eq (real_list_sum nat p0 (m3_states n)) real_one)
    (t : nat) :
  real_lt real_zero
    (real_interp_Z n r (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
       (m3_kappa eta) Hr (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)) :=
  projT1 (projT2 (projT2 (m3_pi_pkg n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t))).

Definition m3_pi_seq_norm (n : nat) (p0 r : nat -> Real) (eta : Real) (Hn : NatLe 1 n)
    (Hp0 : forall i : nat, real_lt real_zero (p0 i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (HZ1 : real_lt real_zero (real_interp_Z n r p0 (m3_kappa eta) Hr Hp0))
    (Hnorm0 : real_eq (real_list_sum nat p0 (m3_states n)) real_one)
    (t : nat) :
  real_eq
    (real_list_sum nat (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t) (m3_states n))
    real_one :=
  projT2 (projT2 (projT2 (m3_pi_pkg n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t))).

(* One geometric-rate step (the eps form of the backward-KL contraction):   *)
(* KL(pi*||pi_{t+1}) <= (1 - eta) * KL(pi*||pi_t) + eps, the direct         *)
(* instantiation of the landed one-step bound at iteration step t.          *)
Corollary real_iter_step_geom_eps :
  forall (n : nat) (p0 r : nat -> Real) (eta : Real) (Hn : NatLe 1 n)
    (Hp0 : forall i : nat, real_lt real_zero (p0 i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (HZ1 : real_lt real_zero (real_interp_Z n r p0 (m3_kappa eta) Hr Hp0))
    (Hnorm0 : real_eq (real_list_sum nat p0 (m3_states n)) real_one)
    (Hnormr : real_eq (real_list_sum nat r (m3_states n)) real_one)
    (Heta_pos : real_lt real_zero eta)
    (Heta_lt1 : real_lt eta real_one),
  forall (t : nat) (eps : Real), real_lt real_zero eps ->
  real_le
    (m3_kl_list n r (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t)) Hr
       (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t)))
    (real_plus
       (real_mult (m3_kappa eta)
          (m3_kl_list n r (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t) Hr
             (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)))
       eps).
Proof.
  intros n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 Hnormr Heta_pos Heta_lt1 t eps Heps.
  exact (real_step_kl_eta_bound_eps n r
           (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
           (m3_kappa eta) Hr
           (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
           Hnormr (m3_pi_seq_norm n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
           (m3_pi_seq_Zpos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
           (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t))
           (m3_kappa_pos eta Heta_lt1) (m3_kappa_le_one eta Heta_pos)
           eps Heps).
Defined.

(* One backward-KL recursion step:                                         *)
(* KL(pi*||pi_{t+1}) <= (1-eta) KL(pi*||pi_t) + KL(pi_t||pi_{t+1}) + eps.   *)
(* The reversed one-step instance gives the first term with d := eps/2, the *)
(* Gibbs floor gives 0 <= KL(pi_t||pi_{t+1}) + d, and the halved budget     *)
(* absorbs eps.                                                             *)
Theorem real_iter_kl_step :
  forall (n : nat) (p0 r : nat -> Real) (eta : Real) (Hn : NatLe 1 n)
    (Hp0 : forall i : nat, real_lt real_zero (p0 i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (HZ1 : real_lt real_zero (real_interp_Z n r p0 (m3_kappa eta) Hr Hp0))
    (Hnorm0 : real_eq (real_list_sum nat p0 (m3_states n)) real_one)
    (Hnormr : real_eq (real_list_sum nat r (m3_states n)) real_one)
    (Heta_pos : real_lt real_zero eta)
    (Heta_lt1 : real_lt eta real_one),
  forall (t : nat) (eps : Real), real_lt real_zero eps ->
  real_le
    (m3_kl_list n r (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t)) Hr
       (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t)))
    (real_plus
       (real_mult (m3_kappa eta)
          (m3_kl_list n r (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t) Hr
             (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)))
       (real_plus
          (m3_kl_list n (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
             (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t))
             (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
             (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t)))
          eps)).
Proof.
  intros n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 Hnormr Heta_pos Heta_lt1 t eps Heps.
  assert (HnormP : forall s : nat,
            real_eq
              (real_list_sum nat (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 s)
                 (m3_states n))
              real_one)
    by exact (m3_pi_seq_norm n p0 r eta Hn Hp0 Hr HZ1 Hnorm0).
  set (A := real_mult (m3_kappa eta)
              (m3_kl_list n r (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t) Hr
                 (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t))).
  set (B := m3_kl_list n (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
              (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t))
              (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
              (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t))).
  set (d := m3_half eps).
  apply (real_le_trans
           (m3_kl_list n r (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t)) Hr
              (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t)))
           (real_plus (real_plus A d) (real_plus B d))
           (real_plus A (real_plus B eps))).
  - apply (real_le_trans
             (m3_kl_list n r (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t)) Hr
                (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t)))
             (real_plus A d)
             (real_plus (real_plus A d) (real_plus B d))).
    + exact (real_step_kl_eta_bound_eps n r
               (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
               (m3_kappa eta) Hr
               (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
               Hnormr (HnormP t)
               (m3_pi_seq_Zpos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
               (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t))
               (m3_kappa_pos eta Heta_lt1) (m3_kappa_le_one eta Heta_pos)
               d (m3_half_pos eps Heps)).
    + exact (kl_le_eq_l (real_plus (real_plus A d) real_zero)
               (real_plus (real_plus A d) (real_plus B d))
               (real_plus A d)
               (real_le_plus_compat (real_plus A d) (real_plus A d)
                  real_zero (real_plus B d)
                  (real_le_refl (real_plus A d))
                  (real_gibbs_inequality_eps nat (m3_states n)
                     (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
                     (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t))
                     (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)
                     (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t))
                     (HnormP t) (HnormP (Datatypes.S t)) d (m3_half_pos eps Heps)))
               (real_plus_zero (real_plus A d))).
  - exact (kl_eq_le_bridge (real_plus (real_plus A d) (real_plus B d))
             (real_plus A (real_plus B eps))
             (real_eq_trans (real_plus (real_plus A d) (real_plus B d))
             (real_plus (real_plus A B) (real_plus d d))
             (real_plus A (real_plus B eps))
             (real_plus_swap_mid A d B d)
             (real_eq_trans (real_plus (real_plus A B) (real_plus d d))
                (real_plus (real_plus A B) eps)
                (real_plus A (real_plus B eps))
                (RealSetoid.real_eq_plus_compat (real_plus A B) (real_plus d d)
                   (real_plus A B) eps
                   (real_eq_refl (real_plus A B))
                   (m3_half_double_eq eps))
                (real_eq_sym (real_plus A (real_plus B eps))
                   (real_plus (real_plus A B) eps)
                   (real_plus_assoc A B eps))))).
Defined.

(* The genuine geometric-rate iteration:                                   *)
(* KL(pi*||pi_t) <= (1-eta)^t * KL(pi*||pi_0) + t * eps, by induction on t  *)
(* over the one-step contraction with arithmetic error accumulation.        *)
Theorem real_iter_kl_geom :
  forall (n : nat) (p0 r : nat -> Real) (eta : Real) (Hn : NatLe 1 n)
    (Hp0 : forall i : nat, real_lt real_zero (p0 i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (HZ1 : real_lt real_zero (real_interp_Z n r p0 (m3_kappa eta) Hr Hp0))
    (Hnorm0 : real_eq (real_list_sum nat p0 (m3_states n)) real_one)
    (Hnormr : real_eq (real_list_sum nat r (m3_states n)) real_one)
    (Heta_pos : real_lt real_zero eta)
    (Heta_lt1 : real_lt eta real_one),
  forall (t : nat) (eps : Real), real_lt real_zero eps ->
  real_le
    (m3_kl_list n r (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t) Hr
       (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t))
    (real_plus
       (real_mult (m3_rpow (m3_kappa eta) t)
          (m3_kl_list n r p0 Hr Hp0))
       (m3_nmul t eps)).
Proof.
  intros n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 Hnormr Heta_pos Heta_lt1
         t eps Heps.
  induction t as [| t IH].
  - cbn [m3_rpow m3_nmul].
    apply kl_eq_le_bridge.
    apply (real_eq_sym
             (real_plus
                (real_mult real_one (m3_kl_list n r p0 Hr Hp0)) real_zero)
             (m3_kl_list n r p0 Hr Hp0)).
    exact (real_eq_trans
             (real_plus (real_mult real_one (m3_kl_list n r p0 Hr Hp0))
                        real_zero)
             (real_plus (m3_kl_list n r p0 Hr Hp0) real_zero)
             (m3_kl_list n r p0 Hr Hp0)
             (RealSetoid.real_eq_plus_compat
                (real_mult real_one (m3_kl_list n r p0 Hr Hp0)) real_zero
                (m3_kl_list n r p0 Hr Hp0) real_zero
                (kl_mult_one_l (m3_kl_list n r p0 Hr Hp0))
                (real_eq_refl real_zero))
             (real_plus_zero (m3_kl_list n r p0 Hr Hp0))).
  - cbn [m3_rpow m3_nmul].
    pose proof (real_iter_step_geom_eps n p0 r eta Hn Hp0 Hr HZ1 Hnorm0
                  Hnormr Heta_pos Heta_lt1 t eps Heps) as Hstep.
    set (KL0 := m3_kl_list n r p0 Hr Hp0).
    set (KLt := m3_kl_list n r
                  (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t) Hr
                  (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 t)).
    set (KLs := m3_kl_list n r
                  (m3_pi_seq n p0 r eta Hn Hp0 Hr HZ1 Hnorm0 (Datatypes.S t))
                  Hr
                  (m3_pi_seq_pos n p0 r eta Hn Hp0 Hr HZ1 Hnorm0
                     (Datatypes.S t))).
    set (Y := m3_nmul t eps).
    set (X := real_mult (m3_rpow (m3_kappa eta) t) KL0).
    assert (Hmono : real_le (real_mult (m3_kappa eta) KLt)
                            (real_mult (m3_kappa eta) (real_plus X Y))).
    { apply (m3_le_mult_compat_l (m3_kappa eta)).
      - exact (kl_lt_le_bridge real_zero (m3_kappa eta)
                 (m3_kappa_pos eta Heta_lt1)).
      - exact IH. }
    assert (Hchain : real_le KLs
                       (real_plus (real_mult (m3_kappa eta) (real_plus X Y))
                          eps)).
    { apply (real_le_trans KLs (real_plus (real_mult (m3_kappa eta) KLt) eps)).
      - exact Hstep.
      - exact (real_le_plus_compat (real_mult (m3_kappa eta) KLt)
                  (real_mult (m3_kappa eta) (real_plus X Y)) eps eps
                  Hmono (real_le_refl eps)). }
    apply (real_le_trans KLs
             (real_plus
                (real_mult (real_mult (m3_kappa eta) (m3_rpow (m3_kappa eta) t))
                   KL0)
                (real_plus (real_mult (m3_kappa eta) Y) eps))
             (real_plus
                (real_mult (real_mult (m3_kappa eta) (m3_rpow (m3_kappa eta) t))
                   KL0)
                (real_plus eps Y))).
    assert (HstepA : real_eq (real_plus (real_mult (m3_kappa eta) (real_plus X Y)) eps)
                               (real_plus (real_plus (real_mult (m3_kappa eta) X)
                                                  (real_mult (m3_kappa eta) Y)) eps)).
      { exact (RealSetoid.real_eq_plus_compat
                 (real_mult (m3_kappa eta) (real_plus X Y)) eps
                 (real_plus (real_mult (m3_kappa eta) X) (real_mult (m3_kappa eta) Y))
                 eps
                 (m3_distrib_l (m3_kappa eta) X Y)
                 (real_eq_refl eps)). }
    assert (HstepB : real_eq (real_plus (real_plus (real_mult (m3_kappa eta) X)
                                                     (real_mult (m3_kappa eta) Y)) eps)
                               (real_plus (real_mult (real_mult (m3_kappa eta)
                                                        (m3_rpow (m3_kappa eta) t)) KL0)
                                          (real_plus (real_mult (m3_kappa eta) Y) eps))).
      { exact (real_eq_trans
                 (real_plus (real_plus (real_mult (m3_kappa eta) X)
                                    (real_mult (m3_kappa eta) Y)) eps)
                 (real_plus (real_mult (m3_kappa eta) X)
                            (real_plus (real_mult (m3_kappa eta) Y) eps))
                 (real_plus (real_mult (real_mult (m3_kappa eta)
                                            (m3_rpow (m3_kappa eta) t)) KL0)
                            (real_plus (real_mult (m3_kappa eta) Y) eps))
                 (real_eq_sym
                    (real_plus (real_mult (m3_kappa eta) X)
                               (real_plus (real_mult (m3_kappa eta) Y) eps))
                    (real_plus (real_plus (real_mult (m3_kappa eta) X)
                                       (real_mult (m3_kappa eta) Y)) eps)
                    (real_plus_assoc (real_mult (m3_kappa eta) X)
                       (real_mult (m3_kappa eta) Y) eps))
                 (RealSetoid.real_eq_plus_compat
                    (real_mult (m3_kappa eta) X)
                    (real_plus (real_mult (m3_kappa eta) Y) eps)
                    (real_mult (real_mult (m3_kappa eta) (m3_rpow (m3_kappa eta) t))
                       KL0)
                    (real_plus (real_mult (m3_kappa eta) Y) eps)
                    (m3_ring_reassoc2 (m3_kappa eta) (m3_rpow (m3_kappa eta) t) KL0)
                    (real_eq_refl (real_plus (real_mult (m3_kappa eta) Y) eps)))). }
    + apply (kl_le_eq_r _ (real_plus (real_mult (m3_kappa eta) (real_plus X Y)) eps)).
      * exact Hchain.
      * exact (real_eq_trans
                 (real_plus (real_mult (m3_kappa eta) (real_plus X Y)) eps)
                 (real_plus (real_plus (real_mult (m3_kappa eta) X)
                                    (real_mult (m3_kappa eta) Y)) eps)
                 (real_plus (real_mult (real_mult (m3_kappa eta) (m3_rpow (m3_kappa eta) t))
                                  KL0)
                            (real_plus (real_mult (m3_kappa eta) Y) eps))
                 HstepA HstepB).
    + assert (HkapY : real_le (real_plus (real_mult (m3_kappa eta) Y) eps)
                              (real_plus eps Y)).
      { apply (kl_le_eq_r
                 (real_plus (real_mult (m3_kappa eta) Y) eps)
                 (real_plus Y eps) (real_plus eps Y)).
        - exact (real_le_plus_compat (real_mult (m3_kappa eta) Y) Y eps eps
                   (m3_le_kappa_mul (m3_kappa eta) Y
                      (m3_nmul_nonneg t eps Heps)
                      (m3_kappa_le_one eta Heta_pos))
                   (real_le_refl eps)).
        - exact (real_plus_comm Y eps). }
    exact (real_le_plus_compat
             (real_mult (real_mult (m3_kappa eta) (m3_rpow (m3_kappa eta) t)) KL0)
             (real_mult (real_mult (m3_kappa eta) (m3_rpow (m3_kappa eta) t)) KL0)
             (real_plus (real_mult (m3_kappa eta) Y) eps)
             (real_plus eps Y)
             (real_le_refl
                (real_mult (real_mult (m3_kappa eta) (m3_rpow (m3_kappa eta) t))
                   KL0))
             HkapY).
Defined.

(* ================= assumption audit ================= *)

Print Assumptions rotc_supersedes_rot_id_set.
Print Assumptions rotc_supersedes_rot_wit_set.
Print Assumptions llm_rot_id_superseded_set.
Print Assumptions deprecated_Hsup_mono_set.
Print Assumptions deprecated_H_adj_cross_phase_lb_set.
Print Assumptions deprecated_u12_phase_side_set.
Print Assumptions dep_map_llm_Pmid_zero_set.
Print Assumptions qle_Hsup_len_ub.
Print Assumptions qle_Hsup_cyc_spread.
Print Assumptions deprecated_cluster_fully_covered.
Print Assumptions H_lam_anti_mono_real_set.
Print Assumptions lam_opt_cross_phase_real_set.
Print Assumptions lam_opt_cross_phase_wit_set.
Print Assumptions uabS4_le_add_r.
Print Assumptions uabS4_abs_diff_triangle_le_eps.
Print Assumptions uabS4_abs_diff_triangle_le_B.
Print Assumptions uabS4_abs_sum_le_B_pair.
Print Assumptions uabS4_wlen.
Print Assumptions uabS4_wlen_pos.
Print Assumptions uabS4_cons_glue.
Print Assumptions uabS4_abs_list_sum_le_wt.
Print Assumptions uabS4_abs_list_sum_le_B.
Print Assumptions uabS4_abs_list_sum_le_eps.
Print Assumptions uabS4_lt_double_margin_le_half_contr.
Print Assumptions uabS4_diff_double_kill.
Print Assumptions tsi_le_plus_eps_r.
Print Assumptions tsi_rie_setoid.
Print Assumptions tsi_twp_is_boltzmann_weight.
Print Assumptions tsi_temp_weighted_normalized.
Print Assumptions tsi_temp_weighted_mix_normalized.
Print Assumptions tsi_temp_scale_duality.
Print Assumptions tsi_temp_weighted_relative.
Print Assumptions slc_band.
Print Assumptions slc_cons_neq_nil.
Print Assumptions slc_minus_r_plus_cancel.
Print Assumptions slc_plus_r_assoc_cancel.
Print Assumptions slc_plus_comm_r_shift.
Print Assumptions slc_kl_le_gain_plus_leg.
Print Assumptions slc_gain_le_kl_plus_leg.
Print Assumptions slc_gain_kl_two_sided_eps.
Print Assumptions slc_gain_ge_kl_minus_eps.
Print Assumptions slc_kl_boltz_self_zero.
Print Assumptions slc_second_law_kl_floor_eps_list.
Print Assumptions QltT'.
Print Assumptions QltT'_to_Qlt.
Print Assumptions Qlt_to_QltT'.
Print Assumptions qleT'_weaken.
Print Assumptions eoe_lt_eq_l.
Print Assumptions eoe_lt_eq_r.
Print Assumptions eoe_mult_le_l.
Print Assumptions eoe_qinv_le.
Print Assumptions eoe_div_le.
Print Assumptions eoe_div_lt.
Print Assumptions eoe_fact_ge_one.
Print Assumptions eoe_fact_ge_self.
Print Assumptions eoe_fact_step_ge.
Print Assumptions eoe_fact_mono_add.
Print Assumptions eoe_fact_mono.
Print Assumptions eoe_q_pow_one.
Print Assumptions eoe_two_fact_pos.
Print Assumptions eoe_term_pos.
Print Assumptions eoe_step_pos.
Print Assumptions eoe_mono_add.
Print Assumptions eoe_mono.
Print Assumptions eoe_one_abs.
Print Assumptions eoe_q_pow_one_abs.
Print Assumptions eoe_abs_flip.
Print Assumptions eoe_diff_bound.
Print Assumptions eoe_tail_explicit.
Print Assumptions eoe_abs_Qle.
Print Assumptions eoe_abs_bound.
Print Assumptions eoe_two_sided.
Print Assumptions eoe_modulus.
Print Assumptions eoe_modulus_bound.
Print Assumptions eoe_cauchy_modulus.
Print Assumptions m3_states.
Print Assumptions m3_kl_list.
Print Assumptions m3_kappa.
Print Assumptions m3_rpow.
Print Assumptions m3_nmul.
Print Assumptions m3_two_pos.
Print Assumptions m3_half.
Print Assumptions m3_half_pos.
Print Assumptions m3_half_double_eq.
Print Assumptions m3_ring_eta_kappa.
Print Assumptions m3_kappa_pos.
Print Assumptions m3_kappa_le_one.
Print Assumptions m3_le_kappa_mul.
Print Assumptions m3_le_mult_compat_l.
Print Assumptions m3_distrib_l.
Print Assumptions m3_ring_reassoc2.
Print Assumptions m3_nmul_nonneg.
Print Assumptions m3_seq_nonnil.
Print Assumptions m3_interp_Z_pos2.
Print Assumptions m3_interp_Z_pos3.
Print Assumptions m3_step_pos_pt.
Print Assumptions m3_step_next_norm.
Print Assumptions m3_pkg_type.
Print Assumptions m3_pi_pkg.
Print Assumptions m3_pi_seq.
Print Assumptions m3_pi_seq_pos.
Print Assumptions m3_pi_seq_Zpos.
Print Assumptions m3_pi_seq_norm.
Print Assumptions real_iter_step_geom_eps.
Print Assumptions real_iter_kl_step.
Print Assumptions real_iter_kl_geom.
