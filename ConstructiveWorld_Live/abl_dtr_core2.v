(* ========================================================================= *)
(* abl_dtr_core2.v -- Set-carried supply face for the DTPT_Rotation          *)
(* argument-resolution cluster (host items 37-72).                           *)
(* Mission. Forty-one named supply faces mirroring the host inventory by     *)
(*   name and face role: thirteen production routes (sorted normal form,    *)
(*   nonempty guard, nat-length reflexivity, permutation-reflexivity        *)
(*   mirror, witness forwarding, closed-form detector pins, Q-order         *)
(*   guards) and twenty-eight premise-free specializations of the landed   *)
(*   host conclusions over the canonical P0-cons and witness-list          *)
(*   instances, all supplied arguments explicit.                            *)
(* Dependencies. DTPT, DTPT_Entropy, DTPT_Rotation (landed twin toolbox);   *)
(*   S01_BaseRing, S02_CauchyComplete (Id/NatLe/QeqT/QleT'/QltT/InT/And    *)
(*   carriers and bridges); Stdlib QArith/Qabs/List/Arith/Lia.             *)
(* References. NsepBudgetVerify.v (header and audit-tail format);           *)
(*   DTPT_Rotation.v (Require discipline and host conclusion faces);        *)
(*   S01_BaseRing.v, LW0LeibWindow.v (decidable-carrier bridge style).      *)
(* Constructivity. Every statement face is Set-carried (SortedQ, NatLe,     *)
(*   QleT', QeqT, QltT, InT, Id, And); zero Prop statements, zero axioms,   *)
(*   zero admits, no classical logic. The nonempty guard rides the          *)
(*   decidable NatLe length face: the landed NeT carrier is extraction-     *)
(*   erased, so the consumed spread-bound cluster is re-derived here over   *)
(*   the NatLe guard (helper kit, all Defined). Sortedness uses the landed  *)
(*   DTPT_Entropy inductive SortedQ as-is (constructors carry a Prop-side   *)
(*   Forall bound: the landed existing form). The permutation-reflexivity  *)
(*   face is carried by the Set identity constructor Id: the landed tree   *)
(*   registers the stdlib Permutation face as Prop-shaped. All faces close *)
(*   Defined; vm_compute is confined to concrete closed pins.               *)
(* Build. rocq c -native-compiler no -q -Q <Set Live world root> ""         *)
(*   abl_dtr_core2.v (sandbox directory as workdir).                        *)
(* ========================================================================= *)

From Stdlib Require Import List.
From Stdlib Require Import Arith Lia.
From Stdlib Require Import Permutation.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
From Stdlib Require Import QArith.QArith QArith.Qabs.
Require Import DTPT.
Require Import DTPT_Entropy.
Require Import DTPT_Rotation.
Import DTPT_Entropy.
Import DTPT_Entropy.DTPT_Entropy.
Import DTPT_Rotation.DTPT_Rotation.
Import ListNotations.
Open Scope Q_scope.

(* ============================================================ *)
(* Helper kit: NatLe-guarded mirrors of the consumed spread-bound *)
(* cluster, free of the extraction-erased NeT carrier.            *)
(* ============================================================ *)

Lemma dtr_c2_hd_inT_nat : forall (l : list Q) (h : NatLe 1 (length l)),
  InT (hd 0 l) l.
Proof.
  destruct l as [| a rest]; intro h.
  - apply (False_rect (InT (hd 0 (@nil Q)) (@nil Q))).
    pose proof (NatLe_drop 1 0 h). simpl in *. lia.
  - cbn [hd]. apply InT_here.
Defined.

Lemma dtr_c2_lastq_inT_nat : forall l : list Q,
  NatLe 1 (length l) -> InT (lastq l) l.
Proof.
  intro l. induction l as [| a rest IH]; intro h.
  - apply (False_rect (InT (lastq (@nil Q)) (@nil Q))).
    pose proof (NatLe_drop 1 0 h). simpl in *. lia.
  - destruct rest as [| b bs].
    + cbn [lastq]. apply InT_here.
    + change (lastq (a :: b :: bs)) with (lastq (b :: bs)).
      apply InT_next. apply IH.
      apply NatLe_lift. simpl.
      pose proof (NatLe_drop 2 (length (a :: b :: bs)) h) as Hp.
      simpl in Hp. lia.
Defined.

Fixpoint dtr_c2_skipn_ne_nat (k : nat) (l : list Q)
  (h : NatLe (S k) (length l)) {struct l} :
  NatLe 1 (length (skipn k l)).
Proof.
  destruct l as [| a rest].
  - apply (False_rect (NatLe 1 (length (skipn k (@nil Q))))).
    pose proof (NatLe_drop (S k) 0 h). simpl in *. lia.
  - destruct k as [| k'].
    + cbn [skipn]. apply NatLe_lift. simpl. lia.
    + cbn [skipn]. apply dtr_c2_skipn_ne_nat.
      apply NatLe_lift. simpl.
      pose proof (NatLe_drop (S (S k')) (length (a :: rest)) h) as Hp.
      simpl in Hp. lia.
Defined.

Lemma dtr_c2_firstn_ne_nat : forall (k : nat) (l : list Q)
  (h1 : NatLe 1 k) (h2 : NatLe k (length l)),
  NatLe 1 (length (firstn k l)).
Proof.
  intros k l h1 h2. destruct l as [| a rest].
  - apply (False_rect (NatLe 1 (length (firstn k (@nil Q))))).
    pose proof (NatLe_drop k 0 h2) as Hp.
    pose proof (NatLe_drop 1 k h1) as Hq.
    lia.
  - destruct k as [| k'].
    + apply (False_rect (NatLe 1 (length (firstn 0 (a :: rest))))).
      pose proof (NatLe_drop 1 0 h1). simpl in *. lia.
    + cbn [firstn]. apply NatLe_lift. simpl. lia.
Defined.

Lemma dtr_c2_lastq_cons_kept_nat : forall (x : Q) (xs : list Q)
  (h : NatLe 1 (length xs)), Id (lastq (x :: xs)) (lastq xs).
Proof.
  intros x xs h. destruct xs as [| y ys].
  - apply (False_rect (Id (lastq [x]) (lastq (@nil Q)))).
    pose proof (NatLe_drop 1 0 h). simpl in *. lia.
  - apply eq_imp_id. reflexivity.
Defined.

Theorem dtr_c2_seam_kept : forall (l : list Q) (k : nat),
  NatLe (S k) (length l) -> Id (lastq (firstn (S k) l)) (hd 0 (skipn k l)).
Proof.
  intro l. induction l as [| a rest IH]; intros k Hk.
  - apply (False_rect (Id (lastq (firstn (S k) [])) (hd 0 (skipn k [])))).
    pose proof (NatLe_drop (S k) (length (@nil Q)) Hk). simpl in *. lia.
  - destruct k as [| k'].
    + apply eq_imp_id. reflexivity.
    + assert (Hk' : NatLe (S k') (length rest)).
      { apply NatLe_lift.
        pose proof (NatLe_drop (S (S k')) (length (a :: rest)) Hk) as Hp.
        simpl in Hp. lia. }
      assert (Hne : NatLe 1 (length (firstn (S k') rest))).
      { apply dtr_c2_firstn_ne_nat.
        - apply NatLe_lift. lia.
        - exact Hk'. }
      change (firstn (S (S k')) (a :: rest)) with (a :: firstn (S k') rest).
      change (skipn (S k') (a :: rest)) with (skipn k' rest).
      rewrite (id_eq _ _ (dtr_c2_lastq_cons_kept_nat a (firstn (S k') rest) Hne)).
      exact (IH k' Hk').
Defined.

Lemma dtr_c2_seam_order_nat : forall (l : list Q) (k : nat),
  SortedQ l -> NatLe 1 k -> NatLe (S k) (length l) ->
  QleT' (lastq (firstn k l)) (hd 0 (skipn k l)).
Proof.
  intros l k HS H0 Hlt. destruct k as [| k'].
  - apply (False_rect (QleT' (lastq (firstn 0 l)) (hd 0 (skipn 0 l)))).
    pose proof (NatLe_drop 1 0 H0). simpl in *. lia.
  - assert (Hk' : NatLe (S k') (length l)).
    { apply NatLe_lift.
      pose proof (NatLe_drop (S (S k')) (length l) Hlt) as Hp. simpl in Hp. lia. }
    assert (E : Id (lastq (firstn (S k') l)) (hd 0 (skipn k' l)))
      by exact (dtr_c2_seam_kept l k' Hk').
    rewrite (id_eq _ _ E).
    apply (sorted_hd_min (skipn k' l) (skipn_SortedQ l k' HS)
                         (hd 0 (skipn (S k') l))).
    apply (rs_skipn_S_incl l k').
    apply dtr_c2_hd_inT_nat. exact (dtr_c2_skipn_ne_nat (S k') l Hlt).
Defined.

Lemma dtr_c2_sorted_lastq_max_nat : forall (l : list Q), SortedQ l ->
  forall z : Q, InT z l -> QleT' z (lastq l).
Proof.
  induction l as [| a rest IH]; intros HS z Hin.
  - inversion Hin.
  - inversion HS as [| x0 xs0 HSr HFa]; subst.
    rewrite Forall_forall in HFa.
    destruct rest as [| b bs].
    + inversion Hin as [Heq | y0 l0 HinT]; subst.
      * apply Qle_to_QleT'. apply Qle_refl.
      * inversion HinT.
    + assert (Hne1 : NatLe 1 (length (b :: bs)))
        by (apply NatLe_lift; simpl; lia).
      inversion Hin as [Heq | y0 l0 HinT]; subst.
      * apply Qle_to_QleT'. apply HFa. apply pb_InT_drop.
        exact (dtr_c2_lastq_inT_nat (b :: bs) Hne1).
      * change (lastq (z :: b :: bs)) with (lastq (b :: bs)).
        exact (IH HSr z HinT).
Defined.

Lemma dtr_c2_sorted_sub_le_spread_nat : forall (l : list Q) (z w : Q),
  SortedQ l -> InT z l -> InT w l -> QleT' (z - w) (lastq l - hd 0 l).
Proof.
  intros l z w HS Hz Hw.
  assert (Hzm : QleT' z (lastq l)) by exact (dtr_c2_sorted_lastq_max_nat l HS z Hz).
  assert (Hwn : QleT' (hd 0 l) w) by exact (sorted_hd_min l HS w Hw).
  apply (snd (Qle_0_sub' (z - w) (lastq l - hd 0 l))).
  assert (Hr : (lastq l - hd 0 l - (z - w) == (lastq l - z) + (w - hd 0 l))%Q)
    by ring.
  apply (qleT_arg_eq 0 ((lastq l - z) + (w - hd 0 l))
                      (lastq l - hd 0 l - (z - w)));
    [ apply qeq_imp_qeqT; apply Qeq_sym; exact Hr | ].
  apply qadd_nonneg.
  - apply QleT'_to_Qle. apply (fst (Qle_0_sub' z (lastq l))). exact Hzm.
  - apply QleT'_to_Qle. apply (fst (Qle_0_sub' (hd 0 l) w)). exact Hwn.
Defined.

Lemma dtr_c2_app_seam_nat : forall (u v : list Q),
  NatLe 1 (length u) -> NatLe 1 (length v) ->
  QeqT (H_adj (u ++ v)) (H_adj u + H_adj v + Qabs (hd 0 v - lastq u)).
Proof.
  induction u as [| a rest IH]; intros v H1 H2.
  - apply (False_rect (QeqT (H_adj ([] ++ v))
                            (H_adj [] + H_adj v + Qabs (hd 0 v - lastq [])))).
    pose proof (NatLe_drop 1 0 H1). simpl in *. lia.
  - destruct rest as [| b bs].
    + destruct v as [| c v'].
      * apply (False_rect (QeqT (H_adj ([a] ++ []))
                                (H_adj [a] + H_adj []
                                        + Qabs (hd 0 [] - lastq [a])))).
        pose proof (NatLe_drop 1 0 H2). simpl in *. lia.
      * apply qeq_imp_qeqT.
        change (H_adj ([a] ++ c :: v')) with (Qabs (c - a) + H_adj (c :: v'))%Q.
        change (H_adj [a]) with 0%Q.
        change (lastq [a]) with a.
        change (hd 0 (c :: v')) with c.
        ring.
    + apply qeq_imp_qeqT.
      change (H_adj ((a :: b :: bs) ++ v))
        with (Qabs (b - a) + H_adj (b :: bs ++ v))%Q.
      change (H_adj (a :: b :: bs)) with (Qabs (b - a) + H_adj (b :: bs))%Q.
      change (lastq (a :: b :: bs)) with (lastq (b :: bs)).
      assert (H1' : NatLe 1 (length (b :: bs))) by (apply NatLe_lift; simpl; lia).
      replace (H_adj (b :: bs ++ v)) with (H_adj ((b :: bs) ++ v))
        by reflexivity.
      rewrite (qeqT_imp_qeq _ _ (IH v H1' H2)).
      ring.
Defined.

Lemma dtr_c2_exact_mid_nat : forall (k : nat) (l : list Q),
  SortedQ l -> NatLe 1 k -> NatLe (S k) (length l) ->
  QeqT (H_adj (rotc k l)) ((lastq l - hd 0 (skipn k l))
                           + (lastq l - hd 0 l)
                           + (lastq (firstn k l) - hd 0 l)).
Proof.
  intros k l HS H1 H2.
  assert (HSs : SortedQ (skipn k l)) by exact (skipn_SortedQ l k HS).
  assert (HSf : SortedQ (firstn k l)) by exact (firstn_SortedQ l k HS).
  assert (Hnes : NatLe 1 (length (skipn k l)))
    by exact (dtr_c2_skipn_ne_nat k l H2).
  assert (Hnef : NatLe 1 (length (firstn k l))).
  { apply dtr_c2_firstn_ne_nat.
    - exact H1.
    - apply NatLe_lift.
      pose proof (NatLe_drop (S k) (length l) H2) as Hp. lia. }
  apply qeq_imp_qeqT.
  assert (HE : H_adj (rotc k l) == H_adj (skipn k l ++ firstn k l))
    by reflexivity.
  rewrite HE.
  rewrite (qeqT_imp_qeq _ _
             (dtr_c2_app_seam_nat (skipn k l) (firstn k l) Hnes Hnef)).
  rewrite (qeqT_imp_qeq _ _ (xq_telescope (skipn k l) HSs)).
  rewrite (qeqT_imp_qeq _ _ (xq_telescope (firstn k l) HSf)).
  rewrite (id_eq _ _ (lastq_skipn_kept l k H2)).
  rewrite (id_eq _ _ (hd_firstn_kept k l H1)).
  assert (Hab : Qabs (hd 0 l - lastq l) == lastq l - hd 0 l).
  { rewrite (qeqT_imp_qeq _ _ (xq_abs_sub_comm (hd 0 l) (lastq l))).
    apply qeqT_imp_qeq. apply xq_abs_id.
    apply QleT'_to_Qle. apply (fst (Qle_0_sub' (hd 0 l) (lastq l))).
    apply xq_hd_le_lastq. exact HS. }
  rewrite Hab. ring.
Defined.

Lemma dtr_c2_spread3_ub : forall (k : nat) (l : list Q),
  SortedQ l -> NatLe 1 (length l) ->
  QleT' (H_adj (rotc k l)) (3 * (lastq l - hd 0 l)).
Proof.
  intros k l HS Hne.
  assert (Hsp : QleT' 0 (lastq l - hd 0 l)).
  { apply (fst (Qle_0_sub' (hd 0 l) (lastq l))). apply xq_hd_le_lastq. exact HS. }
  assert (Hmhd : InT (hd 0 l) l) by exact (dtr_c2_hd_inT_nat l Hne).
  assert (Hmlast : InT (lastq l) l) by exact (dtr_c2_lastq_inT_nat l Hne).
  destruct (cyc_nat_cases (length l) k) as [Hge | Hlt].
  - rewrite (id_eq _ _ (rotc_ge_len_id k l Hge)).
    apply Qle_to_QleT'.
    apply (Qle_trans (H_adj l) (lastq l - hd 0 l) (3 * (lastq l - hd 0 l))).
    + rewrite (qeqT_imp_qeq _ _ (xq_telescope l HS)). apply Qle_refl.
    + apply QleT'_to_Qle. apply cyc_le_triple. exact Hsp.
  - destruct k as [| k'].
    + rewrite (id_eq _ _ (rotc_0 l)).
      apply Qle_to_QleT'.
      apply (Qle_trans (H_adj l) (lastq l - hd 0 l) (3 * (lastq l - hd 0 l))).
      * rewrite (qeqT_imp_qeq _ _ (xq_telescope l HS)). apply Qle_refl.
      * apply QleT'_to_Qle. apply cyc_le_triple. exact Hsp.
    + assert (H1 : NatLe 1 (S k')) by (apply NatLe_lift; lia).
      assert (HEm : QeqT (H_adj (rotc (S k') l))
                    ((lastq l - hd 0 (skipn (S k') l))
                     + (lastq l - hd 0 l)
                     + (lastq (firstn (S k') l) - hd 0 l)))
        by exact (dtr_c2_exact_mid_nat (S k') l HS H1 Hlt).
      assert (Hmns : InT (hd 0 (skipn (S k') l)) l).
      { apply (skipn_incl l (S k')). apply dtr_c2_hd_inT_nat.
        exact (dtr_c2_skipn_ne_nat (S k') l Hlt). }
      assert (Hmfl : InT (lastq (firstn (S k') l)) l).
      { apply (firstn_incl l (S k')). apply dtr_c2_lastq_inT_nat.
        apply dtr_c2_firstn_ne_nat.
        - exact H1.
        - apply NatLe_lift.
          pose proof (NatLe_drop (S (S k')) (length l) Hlt) as Hp.
          simpl in Hp. lia. }
      assert (HT1 : QleT' (lastq l - hd 0 (skipn (S k') l)) (lastq l - hd 0 l))
        by exact (dtr_c2_sorted_sub_le_spread_nat l (lastq l)
                    (hd 0 (skipn (S k') l)) HS Hmlast Hmns).
      assert (HT3 : QleT' (lastq (firstn (S k') l) - hd 0 l) (lastq l - hd 0 l))
        by exact (dtr_c2_sorted_sub_le_spread_nat l (lastq (firstn (S k') l))
                    (hd 0 l) HS Hmfl Hmhd).
      assert (H3 : (3 * (lastq l - hd 0 l)
                    == (lastq l - hd 0 l) + (lastq l - hd 0 l)
                       + (lastq l - hd 0 l))%Q) by ring.
      apply Qle_to_QleT'.
      apply (Qle_trans _ ((lastq l - hd 0 (skipn (S k') l))
                        + (lastq l - hd 0 l)
                        + (lastq (firstn (S k') l) - hd 0 l))
                        (3 * (lastq l - hd 0 l))).
      * rewrite (qeqT_imp_qeq _ _ HEm). apply Qle_refl.
      * rewrite (qeqT_imp_qeq _ _ (qeq_imp_qeqT _ _ H3)).
        apply QleT'_to_Qle; apply qadd_le;
          [ apply QleT'_to_Qle; apply qadd_le;
              [ exact (QleT'_to_Qle _ _ HT1) | apply Qle_refl ]
          | exact (QleT'_to_Qle _ _ HT3) ].
Defined.

Lemma dtr_c2_spread2_ub : forall (l : list Q) (k : nat),
  SortedQ l -> NatLe 1 (length l) ->
  QleT' (H_adj (rotc k l)) (2 * (lastq l - hd 0 l)).
Proof.
  intros l k HS Hne.
  assert (Hsp : QleT' 0 (lastq l - hd 0 l)).
  { apply (fst (Qle_0_sub' (hd 0 l) (lastq l))).
    apply xq_hd_le_lastq. exact HS. }
  destruct (cyc_nat_cases (length l) k) as [Hge | Hlt].
  - rewrite (id_eq _ _ (rotc_ge_len_id k l Hge)).
    apply Qle_to_QleT'.
    apply (Qle_trans (H_adj l) (lastq l - hd 0 l) (2 * (lastq l - hd 0 l))).
    + rewrite (qeqT_imp_qeq _ _ (xq_telescope l HS)). apply Qle_refl.
    + apply QleT'_to_Qle. apply rs_le_double. exact Hsp.
  - destruct k as [| k'].
    + rewrite (id_eq _ _ (rotc_0 l)).
      apply Qle_to_QleT'.
      apply (Qle_trans (H_adj l) (lastq l - hd 0 l) (2 * (lastq l - hd 0 l))).
      * rewrite (qeqT_imp_qeq _ _ (xq_telescope l HS)). apply Qle_refl.
      * apply QleT'_to_Qle. apply rs_le_double. exact Hsp.
    + assert (H1 : NatLe 1 (S k')) by (apply NatLe_lift; lia).
      assert (HEm : QeqT (H_adj (rotc (S k') l))
                    ((lastq l - hd 0 (skipn (S k') l))
                     + (lastq l - hd 0 l)
                     + (lastq (firstn (S k') l) - hd 0 l)))
        by exact (dtr_c2_exact_mid_nat (S k') l HS H1 Hlt).
      assert (Hseam : QleT' (lastq (firstn (S k') l)) (hd 0 (skipn (S k') l)))
        by exact (dtr_c2_seam_order_nat l (S k') HS H1 Hlt).
      assert (Hsum : QleT' ((lastq l - hd 0 (skipn (S k') l))
                            + (lastq (firstn (S k') l) - hd 0 l))
                           (lastq l - hd 0 l)).
      { apply (snd (Qle_0_sub' _ _)).
        assert (Hr : (lastq l - hd 0 l
                      - ((lastq l - hd 0 (skipn (S k') l))
                         + (lastq (firstn (S k') l) - hd 0 l))
                      == hd 0 (skipn (S k') l) - lastq (firstn (S k') l))%Q)
          by ring.
        apply (qleT_arg_eq 0
                 (hd 0 (skipn (S k') l) - lastq (firstn (S k') l))
                 (lastq l - hd 0 l
                  - ((lastq l - hd 0 (skipn (S k') l))
                     + (lastq (firstn (S k') l) - hd 0 l)))).
        - apply qeq_imp_qeqT. apply Qeq_sym. exact Hr.
        - apply (fst (Qle_0_sub' (lastq (firstn (S k') l))
                                 (hd 0 (skipn (S k') l)))).
          exact Hseam. }
      apply Qle_to_QleT'.
      apply (Qle_trans _ ((lastq l - hd 0 (skipn (S k') l))
                        + (lastq l - hd 0 l)
                        + (lastq (firstn (S k') l) - hd 0 l))
                        (2 * (lastq l - hd 0 l))).
      * rewrite (qeqT_imp_qeq _ _ HEm). apply Qle_refl.
      * assert (H2s : (2 * (lastq l - hd 0 l)
                       == (lastq l - hd 0 l) + (lastq l - hd 0 l))%Q)
          by ring.
        rewrite (qeqT_imp_qeq _ _ (qeq_imp_qeqT _ _ H2s)).
        assert (Hrw : ((lastq l - hd 0 (skipn (S k') l))
                       + (lastq l - hd 0 l)
                       + (lastq (firstn (S k') l) - hd 0 l)
                       == (lastq l - hd 0 (skipn (S k') l)
                           + (lastq (firstn (S k') l) - hd 0 l))
                          + (lastq l - hd 0 l))%Q)
          by ring.
        rewrite Hrw.
        apply QleT'_to_Qle. apply qadd_le;
          [ exact (QleT'_to_Qle _ _ Hsum) | apply Qle_refl ].
Defined.

Lemma dtr_c2_Hsup_cyc_ub_nat : forall (l : list Q) (n : nat),
  SortedQ l -> NatLe 1 (length l) ->
  QleT' (Hsup_cyc l n) (3 * (lastq l - hd 0 l)).
Proof.
  intros l n HS Hne. induction n as [| n IH].
  - cbn [Hsup_cyc]. exact (dtr_c2_spread3_ub 0 l HS Hne).
  - cbn [Hsup_cyc]. unfold qmax2.
    destruct (Qle_bool (Hsup_cyc l n) (H_adj (rotc (S n) l))) eqn:E.
    + exact (dtr_c2_spread3_ub (S n) l HS Hne).
    + exact IH.
Defined.

(* ============================================================ *)
(* Supply block: constructor production routes (thirteen faces). *)
(* ============================================================ *)

(* Sorted normal form route: the landed P0-sortedness production face. *)
Theorem dtr_c2_sorted_P0 : forall l : list Q, SortedQ (P0 l).
Proof.
  intro l. exact (xq_P0_sorted l).
Defined.

(* Nonempty guard route: P0 keeps a cons list nonempty, carried by the
   decidable NatLe length face (see the header for the carrier mapping). *)
Theorem dtr_c2_P0_cons_ne :
  forall (x : Q) (xs : list Q), NatLe 1 (length (P0 (x :: xs))).
Proof.
  intros x xs. rewrite (id_eq _ _ (llm_P0_length_local (x :: xs))).
  apply NatLe_lift. simpl. lia.
Defined.

(* Nat-length reflexivity route: the Set-level nat order carrier. *)
Theorem dtr_c2_nat_le_len_id : forall l : list Q, NatLe (length l) (length l).
Proof.
  intro l. apply natle_reflT.
Defined.

(* Permutation-reflexivity mirror: the stdlib Permutation face is
   Prop-shaped in the landed tree, so the reflexive constructor face is
   carried by the Set identity family (declared in the header). *)
Theorem dtr_c2_perm_refl : forall l : list Q, Id l l.
Proof.
  intro l. exact id_refl.
Defined.

(* Sortedness witness route: the landed witness-column certificate. *)
Theorem dtr_c2_sorted_wit_002 : SortedQ [0; 0; 2].
Proof.
  exact sorted_wit_002.
Defined.

(* Detector closed-form pin: the witness column flags a deviation at one
   rotation step, carried by the Set identity family over bool. *)
Theorem dtr_c2_phase_dev_wit_true : Id (phase_dev [0; 1; 2] 1) true.
Proof.
  vm_compute. exact id_refl.
Defined.

(* Cross-phase upper-guard route at the witness column: the infinitesimal
   phase entropy stays below the normal-form entropy; the identity of the
   infinitesimal phase with the column reduces the goal to reflexivity of
   the decidable Q order carrier. *)
Theorem dtr_c2_Hadj_pinf_le_P0_wit : forall s : nat,
  QleT' (H_adj (Pinf [0; 1; 2] s)) (H_adj (P0 [0; 1; 2])).
Proof.
  intros s. rewrite (id_eq _ _ (Pinf_true_id [0; 1; 2] s)).
  apply QleT'_refl.
Defined.

(* Trivial Q-order guard: zero below one, decidable-carried. *)
Theorem dtr_c2_Qle_0_1 : QleT' 0 1.
Proof.
  unfold QleT'. vm_compute. exact id_refl.
Defined.

(* Unit-interval guard at the zero endpoint: the conjunction face of the
   two decidable order guards. *)
Theorem dtr_c2_Qle_01_bounds : And (QleT' 0 0) (QleT' 0 1).
Proof.
  split.
  - apply QleT'_refl.
  - unfold QleT'. vm_compute. exact id_refl.
Defined.

(* Canonical nonnegative rational guard: zero below the reciprocal
   denominator encoding of a nat, via the landed Z-length face. *)
Theorem dtr_c2_Qle_0_of_nat_pos : forall n : nat,
  QleT' 0 ((Z.of_nat n # 1)%Q).
Proof.
  intro n. exact (xq_Zlen_nonneg n).
Defined.

(* Computation-equality route: the normal form of the witness column is
   the column itself, carried by the Set identity family. *)
Theorem dtr_c2_P0_wit_012_eq : Id (P0 [0; 1; 2]) [0; 1; 2].
Proof.
  apply eq_imp_id. reflexivity.
Defined.

(* Phase-coincidence route at the constant column: the normal-form
   entropy equals the infinitesimal-phase entropy for every phase index. *)
Theorem dtr_c2_Hadj_phase_eq_wit : forall s : nat,
  QeqT (H_adj (P0 [0; 0; 2])) (H_adj (Pinf [0; 0; 2] s)).
Proof.
  intros s. rewrite (id_eq _ _ (Pinf_true_id [0; 0; 2] s)).
  apply eq_imp_id. reflexivity.
Defined.

(* Decider reverse pin: at the witness column the entropy of the rotated
   column exceeds the normal-form entropy, so the decidable order test
   answers false. *)
Theorem dtr_c2_Qle_bool_Hadj_wit_false :
  Id (Qle_bool (H_adj (rotc 1 [0; 1; 2])) (H_adj (P0 [0; 1; 2]))) false.
Proof.
  vm_compute. exact id_refl.
Defined.

(* ============================================================ *)
(* Specialization block: premise-free host-conclusion instances   *)
(* (twenty-eight faces); every supplied argument comes from the   *)
(* production routes above or an inline decidable guard.          *)
(* ============================================================ *)

(* Three-spread upper bound on the canonical P0-cons form. *)
Theorem dtr_c2_H_adj_rotc_ub3_P0cons :
  forall (k : nat) (x : Q) (l : list Q),
    QleT' (H_adj (rotc k (P0 (x :: l))))
          (3 * (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros k x l.
  exact (dtr_c2_spread3_ub k (P0 (x :: l)) (dtr_c2_sorted_P0 (x :: l))
                           (dtr_c2_P0_cons_ne x l)).
Defined.

(* Dynamic-supremum three-spread bound on the canonical P0-cons form. *)
Theorem dtr_c2_Hsup_cyc_ub_P0cons :
  forall (n : nat) (x : Q) (l : list Q),
    QleT' (Hsup_cyc (P0 (x :: l)) n)
          (3 * (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros n x l.
  exact (dtr_c2_Hsup_cyc_ub_nat (P0 (x :: l)) n (dtr_c2_sorted_P0 (x :: l))
                                (dtr_c2_P0_cons_ne x l)).
Defined.

(* Skipn segmentation law at the full-length index. *)
Theorem dtr_c2_hs_skipn_app_le_len :
  forall (b c : list Q),
    Id (skipn (length b) (b ++ c)) (skipn (length b) b ++ c).
Proof.
  intros b c. exact (hs_skipn_app_le b (length b) c (dtr_c2_nat_le_len_id b)).
Defined.

(* Firstn segmentation law at the full-length index. *)
Theorem dtr_c2_hs_firstn_app_le_len :
  forall (b c : list Q),
    Id (firstn (length b) (b ++ c)) (firstn (length b) b).
Proof.
  intros b c. exact (hs_firstn_app_le b (length b) c (dtr_c2_nat_le_len_id b)).
Defined.

(* Skipn cross-segment law at the full-length index. *)
Theorem dtr_c2_hs_skipn_app_r_len :
  forall (a c : list Q),
    Id (skipn (length a) (a ++ c)) (skipn (length a - length a) c).
Proof.
  intros a c. exact (hs_skipn_app_r a (length a) c (dtr_c2_nat_le_len_id a)).
Defined.

(* Guarded addition law at the witness column with two single-step
   rotations. *)
Theorem dtr_c2_rotc_add_local_wit :
  Id (rotc 1 (rotc 1 [0; 1; 2])) (rotc 2 [0; 1; 2]).
Proof.
  apply (rotc_add_local 1 1 [0; 1; 2]).
  apply NatLe_lift. simpl. lia.
Defined.

(* Idempotence of the pairwise maximum: the reflexive order guard. *)
Theorem dtr_c2_qmax2_le_refl : forall x : Q, QleT' (qmax2 x x) x.
Proof.
  intro x. apply qmax2_le. apply QleT'_refl.
Defined.

(* Monotonicity of the dynamic supremum from the zero base. *)
Theorem dtr_c2_Hsup_cyc_mono_from_0 :
  forall (l : list Q) (b : nat), QleT' (Hsup_cyc l 0) (Hsup_cyc l b).
Proof.
  intros l b. exact (Hsup_cyc_mono_from l 0 b (NatLe_lift 0 b (Nat.le_0_l b))).
Defined.

(* One-step freeze at the full-length boundary. *)
Theorem dtr_c2_Hsup_cyc_step_frozen_len :
  forall l : list Q,
    QeqT (Hsup_cyc l (S (length l))) (Hsup_cyc l (length l)).
Proof.
  intro l. exact (Hsup_cyc_step_frozen l (length l) (dtr_c2_nat_le_len_id l)).
Defined.

(* Freeze theorem at the witness column with step count seven. *)
Theorem dtr_c2_Hsup_cyc_stable_wit :
  QeqT (Hsup_cyc [0; 1; 2] 7) (Hsup_cyc [0; 1; 2] (length [0; 1; 2])).
Proof.
  apply (Hsup_cyc_stable [0; 1; 2] 7).
  apply NatLe_lift. simpl. lia.
Defined.

(* Self-doubling bound for canonical nonnegative rationals. *)
Theorem dtr_c2_rs_le_double_nat : forall n : nat,
  QleT' ((Z.of_nat n # 1)%Q) (2 * (Z.of_nat n # 1)).
Proof.
  intro n. exact (rs_le_double (Z.of_nat n # 1) (dtr_c2_Qle_0_of_nat_pos n)).
Defined.

(* Periodicity at the full-length boundary. *)
Theorem dtr_c2_rotc_periodic_len :
  forall l : list Q,
    Id (rotc (length l + length l) l) (rotc (length l) l).
Proof.
  intro l. exact (rotc_periodic l (length l) (dtr_c2_nat_le_len_id l)).
Defined.

(* Tail-element stripping on a double cons: both sides reduce to the
   common tail element. *)
Theorem dtr_c2_rs_lastq_cons_ne_cons :
  forall (x y : Q) (ys : list Q),
    Id (lastq (x :: y :: ys)) (lastq (y :: ys)).
Proof.
  intros x y ys. apply eq_imp_id. reflexivity.
Defined.

(* Rotation-point element equality on a double cons: both sides reduce
   to the second element. *)
Theorem dtr_c2_rs_lastq_firstn_hd_skipn_cons2 :
  forall (x y : Q) (l : list Q),
    Id (lastq (firstn 2 (x :: y :: l))) (hd 0 (skipn 1 (x :: y :: l))).
Proof.
  intros x y l. apply eq_imp_id. reflexivity.
Defined.

(* Adjacent-segment membership on a double cons, carried by the Set
   membership family InT. *)
Theorem dtr_c2_rs_skipn_S_incl_cons2 :
  forall (x y : Q) (l : list Q), InT y (skipn 0 (x :: y :: l)).
Proof.
  intros x y l.
  apply (rs_skipn_S_incl (x :: y :: l) 0 y).
  simpl. apply InT_here.
Defined.

(* Seam order at the witness column with a one-step rotation point:
   both sides reduce to the shared rotation element. *)
Theorem dtr_c2_rs_seam_order_wit :
  QleT' (lastq (firstn 1 [0; 0; 2])) (hd 0 (skipn 1 [0; 0; 2])).
Proof.
  apply QleT'_refl.
Defined.

(* Sharpened two-spread upper bound on the canonical P0-cons form. *)
Theorem dtr_c2_rotc_class_sharp_ub_P0cons :
  forall (k : nat) (x : Q) (l : list Q),
    QleT' (H_adj (rotc k (P0 (x :: l))))
          (2 * (lastq (P0 (x :: l)) - hd 0 (P0 (x :: l)))).
Proof.
  intros k x l.
  exact (dtr_c2_spread2_ub (P0 (x :: l)) k (dtr_c2_sorted_P0 (x :: l))
                           (dtr_c2_P0_cons_ne x l)).
Defined.

(* Sorted minimization: the normal-form entropy never exceeds the source
   entropy, via the landed minimization face. *)
Theorem dtr_c2_phcyc_min_perm_refl :
  forall l : list Q, QleT' (H_adj (P0 l)) (H_adj l).
Proof.
  intro l. exact (H_adj_P0_min l).
Defined.

(* Deviation-order face at the witness column. *)
Theorem dtr_c2_phase_dev_le_wit :
  QleT' (H_adj (P0 [0; 1; 2])) (H_adj (rotc 1 [0; 1; 2])).
Proof.
  exact (phase_dev_le [0; 1; 2] 1 dtr_c2_phase_dev_wit_true).
Defined.

(* Strict upgrade pin: zero strictly below one, carried by the decidable
   strict order carrier. *)
Theorem dtr_c2_phcyc_qle_false_lt_wit : QltT 0 1.
Proof.
  apply (phcyc_qle_false_ltT 0 1).
  vm_compute. exact id_refl.
Defined.

(* Phase stability at the witness column with zero rotation. *)
Theorem dtr_c2_phase_dev_stable_wit :
  QeqT (H_adj (rotc 0 [0; 1; 2])) (H_adj (P0 [0; 1; 2])).
Proof.
  assert (E : Id (phase_dev [0; 1; 2] 0) false) by (vm_compute; exact id_refl).
  exact (phase_dev_stable [0; 1; 2] 0 E).
Defined.

(* Zero-rotation detector pin at the sorted witness column. *)
Theorem dtr_c2_phase_dev_0_of_sorted_wit :
  Id (phase_dev [0; 1; 2] 0) false.
Proof.
  exact (phase_dev_0_of_sorted [0; 1; 2] dtr_c2_P0_wit_012_eq).
Defined.

(* Anti-monotonicity of the mixed entropy at the unit endpoints. *)
Theorem dtr_c2_H_lam_anti_mono_01 :
  forall (l : list Q) (s : nat), QleT' (H_lam l s 1) (H_lam l s 0).
Proof.
  intros l s. exact (H_lam_anti_mono l s 0 1 dtr_c2_Qle_0_1).
Defined.

(* Increasing direction at the witness column endpoints. *)
Theorem dtr_c2_H_lam_mono_diff_wit :
  forall s : nat, QleT' (H_lam [0; 1; 2] s 0) (H_lam [0; 1; 2] s 1).
Proof.
  intros s.
  exact (H_lam_mono_diff [0; 1; 2] s 0 1 (dtr_c2_Hadj_pinf_le_P0_wit s)
                         dtr_c2_Qle_0_1).
Defined.

(* Zero-slope constancy at the phase-coincident constant column. *)
Theorem dtr_c2_H_lam_const_when_eq_wit :
  forall (s : nat) (lam : Q),
    QeqT (H_lam [0; 0; 2] s lam) (H_adj (P0 [0; 0; 2])).
Proof.
  intros s lam.
  exact (H_lam_const_when_eq [0; 0; 2] s lam (dtr_c2_Hadj_phase_eq_wit s)).
Defined.

(* Selector value never exceeds the zero-endpoint mixture. *)
Theorem dtr_c2_lam_opt_min_0 : forall h0 h1 : Q,
  QleT' (lam_opt h0 h1 * h0 + (1 - lam_opt h0 h1) * h1)
        (0 * h0 + (1 - 0) * h1).
Proof.
  intros h0 h1. exact (lam_opt_min h0 h1 0 dtr_c2_Qle_01_bounds).
Defined.

(* Selector value in the mixed entropy never exceeds the zero endpoint. *)
Theorem dtr_c2_H_lam_lam_opt_min_0 :
  forall (l : list Q) (s : nat),
    QleT' (H_lam l s (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s))))
          (H_lam l s 0).
Proof.
  intros l s. exact (H_lam_lam_opt_min l s 0 dtr_c2_Qle_01_bounds).
Defined.

(* Selector value after alignment never exceeds the zero endpoint. *)
Theorem dtr_c2_lam_opt_min_align_0 :
  forall (l : list Q) (s : nat),
    QleT' (H_lam l s (align_lambda (lam_opt (H_adj (P0 l))
                                       (H_adj (Pinf l s)))))
          (H_lam l s 0).
Proof.
  intros l s. exact (lam_opt_min_align l s 0 dtr_c2_Qle_01_bounds).
Defined.

(* ============================================================ *)
(* Assumption audit tail: one line per face, all expected Closed. *)
(* ============================================================ *)

Print Assumptions dtr_c2_hd_inT_nat.
Print Assumptions dtr_c2_lastq_inT_nat.
Print Assumptions dtr_c2_skipn_ne_nat.
Print Assumptions dtr_c2_firstn_ne_nat.
Print Assumptions dtr_c2_lastq_cons_kept_nat.
Print Assumptions dtr_c2_seam_kept.
Print Assumptions dtr_c2_seam_order_nat.
Print Assumptions dtr_c2_sorted_lastq_max_nat.
Print Assumptions dtr_c2_sorted_sub_le_spread_nat.
Print Assumptions dtr_c2_app_seam_nat.
Print Assumptions dtr_c2_exact_mid_nat.
Print Assumptions dtr_c2_spread3_ub.
Print Assumptions dtr_c2_spread2_ub.
Print Assumptions dtr_c2_Hsup_cyc_ub_nat.
Print Assumptions dtr_c2_sorted_P0.
Print Assumptions dtr_c2_P0_cons_ne.
Print Assumptions dtr_c2_nat_le_len_id.
Print Assumptions dtr_c2_perm_refl.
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
Print Assumptions dtr_c2_phcyc_min_perm_refl.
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
