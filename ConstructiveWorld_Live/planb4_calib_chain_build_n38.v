(* ========================================================================= *)
(* Module   : planb4_calib_chain_build_n38                                   *)
(* Mission. Assemble the poleA and poleB Laurent lists and the rational      *)
(*   linear-form values abqA and abqB at window point n = 38 from the 15     *)
(*   block certificates of planb4_calib_chain_step_n38 via the split law of  *)
(*   planb4_calib_chain_glue_laur, together with per-window Qred             *)
(*   principal-part certificates for both channels.                          *)
(* Dependencies. zzm1_gauss, zzm2_qpoly, zzm1b_linform_bridge,               *)
(*   planb4_g1_laur_extract, planb4_g1_rs_channel, planb4_g1_ab_def,         *)
(*   planb4_calib_chain_glue_qred, planb4_calib_chain_glue_laur,             *)
(*   planb4_calib_chain_step_n38, and Stdlib QArith, Qcanon, ZArith, List.   *)
(* References. planb4_g1_ab_def.v, planb4_g1_rs_channel.v, and               *)
(*   planb3_g1_calib.v (frozen A/B calibration table at n = 38).             *)
(* Constructivity. All conclusions live in Set on the zzId carrier; proofs   *)
(*   are constructive, ending Defined; assumption-free, zero admits, and no  *)
(*   classical extensions.                                                   *)
(* Build. rocq c -native-compiler no -q -Q ConstructiveWorld_Live ""         *)
(*   planb4_calib_chain_build_n38.v                                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List Arith.PeanoNat Setoid.
Import ListNotations.
Require Import zzm1_gauss.
Require Import zzm2_qpoly.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_channel.
Require Import planb4_g1_ab_def.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_glue_laur.
Require Import planb4_calib_chain_step_n38.

Open Scope Q_scope.

(* Section 0: Set-carried bridges from boolean segment certificates to
   syntactic list equality and algebraic shift-power homomorphism at n = 38. *)
Fixpoint pb4cwin_all_den1 (l : list Q) : bool :=
  match l with
  | nil => true
  | x :: l' => andb (Pos.eqb (Qden x) 1%positive) (pb4cwin_all_den1 l')
  end.

Lemma pb4cwin_laur_go_eq_den1 :
  forall (k : nat) (den : list Q) (d0 : Q) (rem l : list Q),
    zzId (plq_eqb (planb4_g1_laur_go den d0 k rem) l) true ->
    zzId (pb4cwin_all_den1 l) true ->
    zzId (planb4_g1_laur_go den d0 k rem) l.
Proof.
  induction k as [| k IH]; intros den d0 rem l Hplq Hden.
  - destruct l as [| y l'].
    + exact zzIdR.
    + apply zzId_from_eq.
      pose proof (match Hplq in zzId _ b
                  return plq_eqb (planb4_g1_laur_go den d0 0 rem) (y :: l') = b with
                  | zzIdR => eq_refl end) as Hfalse.
      discriminate Hfalse.
  - destruct l as [| y l'].
    + apply zzId_from_eq.
      pose proof (match Hplq in zzId _ b
                  return plq_eqb (planb4_g1_laur_go den d0 (S k) rem) nil = b with
                  | zzIdR => eq_refl end) as Hfalse.
      discriminate Hfalse.
    + pose proof (match Hplq in zzId _ b
                  return plq_eqb (planb4_g1_laur_go den d0 (S k) rem) (y :: l') = b with
                  | zzIdR => eq_refl end) as Hplq_eq.
      pose proof (match Hden in zzId _ b
                  return pb4cwin_all_den1 (y :: l') = b with
                  | zzIdR => eq_refl end) as Hden_eq.
      cbn [planb4_g1_laur_go plq_eqb pb4cwin_all_den1] in Hplq_eq, Hden_eq.
      destruct (Qeq_bool (Qred (hd 0%Q rem / d0)) y) eqn:Hqeq; [| discriminate Hplq_eq].
      destruct (Pos.eqb (Qden y) 1%positive) eqn:Hden_y; [| discriminate Hden_eq].
      assert (Hhead : Qred (hd 0%Q rem / d0) = y).
      { apply Pos.eqb_eq in Hden_y.
        destruct y as [yn yd]; cbn [Qden] in Hden_y; subst yd.
        rewrite <- (Qred_identity (yn # 1) (Z.gcd_1_r yn)).
        apply Qred_complete.
        apply Qeq_trans with (y := Qred (hd 0%Q rem / d0)).
        - apply Qeq_sym. apply Qred_correct.
        - apply Qeq_bool_eq. exact Hqeq. }
      specialize (IH den d0
                     (planb4_g1_laur_sub (Qred (hd 0%Q rem / d0)) (tl rem) (tl den))
                     l' (zzId_from_eq Hplq_eq) (zzId_from_eq Hden_eq)).
      apply zzId_from_eq.
      cbn [planb4_g1_laur_go].
      f_equal.
      * exact Hhead.
      * exact (match IH in zzId _ t return _ = t with zzIdR => eq_refl end).
Defined.

Lemma pb4cwin_shp_hom_pair :
  (zzId (planb4_g1_shp 38)
        (ptrim (pscal (ppow (pshift_gen zz2_pQ [5%Q; -1%Q]) 76%nat) 5%Q)) *
   zzId (planb4_g1_shm 38) (planb4_g1_shp 38))%type.
Proof.
  assert (Hden1_plus : forall x y,
    Pos.eqb (Qden x) 1%positive = true ->
    Pos.eqb (Qden y) 1%positive = true ->
    Pos.eqb (Qden (x + y)%Q) 1%positive = true).
  { intros [a b] [c d] H1 H2. cbn [Qden] in *.
    apply Pos.eqb_eq in H1. apply Pos.eqb_eq in H2. subst. reflexivity. }
  assert (Hden1_mult : forall x y,
    Pos.eqb (Qden x) 1%positive = true ->
    Pos.eqb (Qden y) 1%positive = true ->
    Pos.eqb (Qden (x * y)%Q) 1%positive = true).
  { intros [a b] [c d] H1 H2. cbn [Qden] in *.
    apply Pos.eqb_eq in H1. apply Pos.eqb_eq in H2. subst. reflexivity. }
  assert (Hall_app : forall l1 l2,
    pb4cwin_all_den1 l1 = true -> pb4cwin_all_den1 l2 = true ->
    pb4cwin_all_den1 (l1 ++ l2) = true).
  { induction l1 as [| x t IH]; intros l2 H1 H2; [exact H2 |].
    cbn [pb4cwin_all_den1 app] in H1 |- *.
    destruct (Pos.eqb (Qden x) 1%positive); [| discriminate].
    apply IH; assumption. }
  assert (Hall_rev : forall l, pb4cwin_all_den1 l = true -> pb4cwin_all_den1 (rev l) = true).
  { induction l as [| x t IH]; intros H; [reflexivity |].
    cbn [pb4cwin_all_den1 rev] in H |- *.
    destruct (Pos.eqb (Qden x) 1%positive) eqn:Hx; [| discriminate].
    apply Hall_app; [apply IH; exact H | cbn [pb4cwin_all_den1]; rewrite Hx; reflexivity]. }
  assert (Hall_pdrop0 : forall l, pb4cwin_all_den1 l = true -> pb4cwin_all_den1 (pdrop0 l) = true).
  { induction l as [| x t IH]; intros H; [reflexivity |].
    cbn [pb4cwin_all_den1 pdrop0] in H |- *.
    destruct (Pos.eqb (Qden x) 1%positive) eqn:Hx; [| discriminate].
    destruct (Qeq_bool x 0).
    - apply IH; exact H.
    - cbn [pb4cwin_all_den1]; rewrite Hx; exact H. }
  assert (Hall_ptrim : forall l, pb4cwin_all_den1 l = true -> pb4cwin_all_den1 (ptrim l) = true).
  { intros l H. unfold ptrim. apply Hall_rev. apply Hall_pdrop0. apply Hall_rev. exact H. }
  assert (Hall_padd : forall p q,
    pb4cwin_all_den1 p = true -> pb4cwin_all_den1 q = true ->
    pb4cwin_all_den1 (padd p q) = true).
  { induction p as [| x p' IH]; intros q Hp Hq; [exact Hq |].
    destruct q as [| y q']; [exact Hp |].
    cbn [pb4cwin_all_den1 padd] in Hp, Hq |- *.
    destruct (Pos.eqb (Qden x) 1%positive) eqn:Hx; [| discriminate].
    destruct (Pos.eqb (Qden y) 1%positive) eqn:Hy; [| discriminate].
    rewrite (Hden1_plus x y Hx Hy). apply IH; assumption. }
  assert (Hall_pscal : forall p c,
    pb4cwin_all_den1 p = true -> Pos.eqb (Qden c) 1%positive = true ->
    pb4cwin_all_den1 (pscal p c) = true).
  { induction p as [| x p' IH]; intros c Hp Hc; [reflexivity |].
    cbn [pb4cwin_all_den1 pscal map] in Hp |- *.
    destruct (Pos.eqb (Qden x) 1%positive) eqn:Hx; [| discriminate].
    rewrite (Hden1_mult c x Hc Hx). apply IH; assumption. }
  assert (Hall_pmul : forall p q,
    pb4cwin_all_den1 p = true -> pb4cwin_all_den1 q = true ->
    pb4cwin_all_den1 (pmul p q) = true).
  { induction p as [| x p' IH]; intros q Hp Hq; [reflexivity |].
    cbn [pb4cwin_all_den1 pmul] in Hp |- *.
    destruct (Pos.eqb (Qden x) 1%positive) eqn:Hx; [| discriminate].
    apply Hall_padd; [apply Hall_pscal; assumption |].
    cbn [pb4cwin_all_den1]. apply IH; assumption. }
  assert (Hall_ppow : forall p k,
    pb4cwin_all_den1 p = true -> pb4cwin_all_den1 (ppow p k) = true).
  { intros p k Hp. induction k as [| k' IH]; [reflexivity |].
    cbn [ppow]. apply Hall_pmul; assumption. }
  assert (Hall_pshift_go : forall lin p acc wc,
    pb4cwin_all_den1 lin = true -> pb4cwin_all_den1 p = true ->
    pb4cwin_all_den1 acc = true -> pb4cwin_all_den1 wc = true ->
    pb4cwin_all_den1 (pshift_go lin p acc wc) = true).
  { intros lin p; induction p as [| c t IH]; intros acc wc Hlin Hp Hacc Hwc; [exact Hacc |].
    cbn [pb4cwin_all_den1 pshift_go] in Hp |- *.
    destruct (Pos.eqb (Qden c) 1%positive) eqn:Hc; [| discriminate].
    apply IH; [exact Hlin | exact Hp | apply Hall_padd; [exact Hacc | apply Hall_pscal; assumption] | apply Hall_pmul; assumption]. }

  set (peq := fun p q : list Q => forall i : nat, nth i p 0%Q == nth i q 0%Q).
  assert (peq_refl : forall p, peq p p) by (intros p i; reflexivity).
  assert (peq_sym : forall p q, peq p q -> peq q p) by (intros p q H i; symmetry; apply H).
  assert (peq_trans : forall p q r, peq p q -> peq q r -> peq p r)
    by (intros p q r H1 H2 i; transitivity (nth i q 0%Q); [apply H1 | apply H2]).
  assert (nth_nil : forall i, nth i nil 0%Q = 0%Q) by (intros [| i]; reflexivity).
  assert (nth_sing0 : forall i, nth i [0%Q] 0%Q = 0%Q) by (intros [| [| i]]; reflexivity).

  assert (nth_padd : forall p q i, nth i (padd p q) 0%Q == nth i p 0%Q + nth i q 0%Q).
  { induction p as [| x p' IH]; intros q i.
    - cbn [padd]. rewrite nth_nil. ring.
    - destruct q as [| y q']; cbn [padd].
      + rewrite nth_nil. ring.
      + destruct i as [| i']; cbn [nth]; [reflexivity | apply IH]. }
  assert (nth_pscal : forall p c i, nth i (pscal p c) 0%Q == c * nth i p 0%Q).
  { induction p as [| x p' IH]; intros c i.
    - cbn [pscal map]. rewrite nth_nil. ring.
    - destruct i as [| i']; cbn [pscal map nth]; [reflexivity | apply IH]. }

  assert (padd_morph : forall p1 p2 q1 q2, peq p1 p2 -> peq q1 q2 -> peq (padd p1 q1) (padd p2 q2)).
  { intros p1 p2 q1 q2 H1 H2 i. rewrite !nth_padd, (H1 i), (H2 i). reflexivity. }
  assert (padd_assoc : forall p q r, peq (padd (padd p q) r) (padd p (padd q r))).
  { intros p q r i. rewrite !nth_padd. ring. }
  assert (padd_0_l : forall p, peq (padd [0%Q] p) p).
  { intros p i. rewrite nth_padd, nth_sing0. ring. }
  assert (padd_0_r : forall p, peq (padd p [0%Q]) p).
  { intros p i. rewrite nth_padd, nth_sing0. ring. }
  assert (pscal_morph : forall p q c, peq p q -> peq (pscal p c) (pscal q c)).
  { intros p q c H i. rewrite !nth_pscal, (H i). reflexivity. }
  assert (pscal_pscal : forall p c d, peq (pscal (pscal p c) d) (pscal p (d * c))).
  { intros p c d i. rewrite !nth_pscal. ring. }
  assert (cons0_morph : forall p q, peq p q -> peq (0%Q :: p) (0%Q :: q)).
  { intros p q H [| i]; cbn [nth]; [reflexivity | apply H]. }

  assert (pmul_padd_l : forall p1 p2 q, peq (pmul (padd p1 p2) q) (padd (pmul p1 q) (pmul p2 q))).
  { induction p1 as [| x p1' IH]; intros p2 q.
    - intro i. cbn [padd]. rewrite nth_padd. cbn [pmul]. rewrite nth_nil. ring.
    - destruct p2 as [| y p2'].
      + intro i. cbn [padd]. rewrite nth_padd. cbn [pmul]. rewrite nth_nil. ring.
      + intro i. cbn [padd pmul].
        rewrite !nth_padd, !nth_pscal.
        destruct i as [| i']; cbn [nth]; [ring |].
        specialize (IH p2' q i'). rewrite nth_padd in IH. rewrite IH. ring. }
  assert (pmul_pscal_l : forall p c q, peq (pmul (pscal p c) q) (pscal (pmul p q) c)).
  { induction p as [| x p' IH]; intros c q i.
    - cbn [pscal map pmul]. rewrite nth_nil. ring.
    - change (pscal (x :: p') c) with ((c * x)%Q :: pscal p' c).
      cbn [pmul]. rewrite !nth_pscal, !nth_padd, !nth_pscal.
      destruct i as [| i']; cbn [nth]; [ring |].
      specialize (IH c q i'). rewrite nth_pscal in IH. rewrite IH. ring. }
  assert (pmul_cons_r : forall p y q, peq (pmul p (y :: q)) (padd (pscal p y) (0%Q :: pmul p q))).
  { induction p as [| x p' IH]; intros y q i.
    - cbn [pmul pscal map]. rewrite nth_padd, ?nth_nil, nth_sing0. ring.
    - change (pscal (x :: p') y) with ((y * x)%Q :: pscal p' y).
      cbn [pmul]. rewrite !nth_padd.
      destruct i as [| i']; cbn [nth]; [cbn [pscal map nth]; ring |].
      rewrite !nth_padd, !nth_pscal. cbn [nth].
      specialize (IH y q i'). rewrite nth_padd, nth_pscal in IH.
      rewrite IH. destruct i'; cbn [nth]; ring. }
  assert (pmul_nil_r : forall p, peq (pmul p nil) nil).
  { induction p as [| x p' IH]; intros i; [reflexivity |].
    cbn [pmul]. rewrite nth_padd, nth_pscal, ?nth_nil. destruct i as [| i']; cbn [nth]; [ring |].
    rewrite (IH i'), nth_nil. ring. }
  assert (pmul_comm : forall p q, peq (pmul p q) (pmul q p)).
  { induction p as [| x p' IH]; intros q.
    - apply peq_sym. apply pmul_nil_r.
    - cbn [pmul]. eapply peq_trans.
      + apply padd_morph; [apply peq_refl | apply cons0_morph; apply IH].
      + apply peq_sym. apply pmul_cons_r. }
  assert (pmul_morph_r : forall p q1 q2, peq q1 q2 -> peq (pmul p q1) (pmul p q2)).
  { induction p as [| x p' IH]; intros q1 q2 H; [apply peq_refl |].
    cbn [pmul]. apply padd_morph; [apply pscal_morph; exact H | apply cons0_morph; apply IH; exact H]. }
  assert (pmul_morph : forall p1 p2 q1 q2, peq p1 p2 -> peq q1 q2 -> peq (pmul p1 q1) (pmul p2 q2)).
  { intros p1 p2 q1 q2 Hp Hq.
    eapply peq_trans; [apply pmul_morph_r; exact Hq |].
    eapply peq_trans; [apply pmul_comm |].
    eapply peq_trans; [apply pmul_morph_r; exact Hp | apply pmul_comm]. }
  assert (pmul_assoc : forall p q r, peq (pmul (pmul p q) r) (pmul p (pmul q r))).
  { induction p as [| x p' IH]; intros q r; [apply peq_refl |].
    cbn [pmul]. eapply peq_trans; [apply pmul_padd_l |].
    apply padd_morph.
    - apply pmul_pscal_l.
    - cbn [pmul]. eapply peq_trans; [| apply cons0_morph; apply IH].
      intro i. rewrite nth_padd, nth_pscal. ring. }
  assert (pmul_1_l : forall p, peq (pmul [1%Q] p) p).
  { intros p i. cbn [pmul]. rewrite nth_padd, nth_pscal, nth_sing0. ring. }
  assert (pmul_1_r : forall p, peq (pmul p [1%Q]) p).
  { intros p. eapply peq_trans; [apply pmul_comm | apply pmul_1_l]. }
  assert (pmul_0_l : forall p, peq (pmul [0%Q] p) [0%Q]).
  { intros p i. cbn [pmul]. rewrite nth_padd, nth_pscal, !nth_sing0. ring. }
  assert (pmul_padd_r : forall p q1 q2, peq (pmul p (padd q1 q2)) (padd (pmul p q1) (pmul p q2))).
  { intros p q1 q2.
    eapply peq_trans; [apply pmul_comm |].
    eapply peq_trans; [apply pmul_padd_l |].
    apply padd_morph; apply pmul_comm. }
  assert (pmul_pscal_r : forall p q c, peq (pmul p (pscal q c)) (pscal (pmul p q) c)).
  { intros p q c.
    eapply peq_trans; [apply pmul_comm |].
    eapply peq_trans; [apply pmul_pscal_l |].
    apply pscal_morph; apply pmul_comm. }

  assert (pshift_go_acc : forall lin p acc wc,
    peq (pshift_go lin p acc wc) (padd acc (pmul wc (pshift_go lin p [0%Q] [1%Q])))).
  { intros lin p; induction p as [| c t IH]; intros acc wc.
    - cbn [pshift_go]. intro i. rewrite nth_padd, (pmul_comm wc [0%Q] i), (pmul_0_l wc i), nth_sing0. ring.
    - cbn [pshift_go].
      eapply peq_trans; [apply IH |].
      eapply peq_trans; [apply padd_assoc |].
      apply padd_morph; [apply peq_refl |].
      apply peq_sym.
      eapply peq_trans; [apply pmul_morph_r; apply IH |].
      eapply peq_trans; [apply pmul_padd_r |].
      apply padd_morph.
      + eapply peq_trans; [apply pmul_padd_r |].
        eapply peq_trans.
        { apply padd_morph; [eapply peq_trans; [apply pmul_comm | apply pmul_0_l] | apply pmul_pscal_r]. }
        eapply peq_trans; [apply padd_0_l | apply pscal_morph; apply pmul_1_r].
      + eapply peq_trans; [apply peq_sym; apply pmul_assoc |].
        apply pmul_morph; [| apply peq_refl].
        apply pmul_morph; [apply peq_refl | apply pmul_1_l]. }
  assert (pshift_go_padd : forall lin p q,
    peq (pshift_go lin (padd p q) [0%Q] [1%Q])
        (padd (pshift_go lin p [0%Q] [1%Q]) (pshift_go lin q [0%Q] [1%Q]))).
  { intros lin p; induction p as [| x p' IH]; intros q.
    - cbn [padd pshift_go]. apply peq_sym. apply padd_0_l.
    - destruct q as [| y q'].
      + cbn [padd pshift_go]. apply peq_sym. apply padd_0_r.
      + cbn [padd pshift_go].
        eapply peq_trans; [apply pshift_go_acc |].
        eapply peq_trans; [apply padd_morph; [apply peq_refl | apply pmul_morph_r; apply IH] |].
        eapply peq_trans; [apply padd_morph; [apply peq_refl | apply pmul_padd_r] |].
        apply peq_sym.
        eapply peq_trans; [apply padd_morph; apply pshift_go_acc |].
        intro i. rewrite ?nth_padd, ?nth_pscal, ?nth_sing0.
        destruct i; cbn [padd pscal map nth]; [ring | destruct i; cbn [nth]; ring]. }
  assert (pshift_go_pscal : forall lin p c,
    peq (pshift_go lin (pscal p c) [0%Q] [1%Q])
        (pscal (pshift_go lin p [0%Q] [1%Q]) c)).
  { intros lin p; induction p as [| x p' IH]; intros c.
    - change (pscal nil c) with (@nil Q). cbn [pshift_go]. intro i. rewrite nth_pscal, nth_sing0. ring.
    - change (pscal (x :: p') c) with ((c * x)%Q :: pscal p' c).
      cbn [pshift_go].
      eapply peq_trans; [apply pshift_go_acc |].
      eapply peq_trans; [apply padd_morph; [apply peq_refl | apply pmul_morph_r; apply IH] |].
      eapply peq_trans; [apply padd_morph; [apply peq_refl | apply pmul_pscal_r] |].
      apply peq_sym.
      eapply peq_trans; [apply pscal_morph; apply pshift_go_acc |].
      intro i. rewrite ?nth_pscal, ?nth_padd, ?nth_pscal, ?nth_sing0.
      destruct i; cbn [padd pscal map nth]; [ring | destruct i; cbn [nth]; ring]. }
  assert (pshift_go_pmul : forall lin p q,
    peq (pshift_go lin (pmul p q) [0%Q] [1%Q])
        (pmul (pshift_go lin p [0%Q] [1%Q]) (pshift_go lin q [0%Q] [1%Q]))).
  { intros lin p; induction p as [| x p' IH]; intros q.
    - cbn [pmul pshift_go]. apply peq_sym. apply pmul_0_l.
    - cbn [pmul].
      eapply peq_trans; [apply pshift_go_padd |].
      eapply peq_trans; [apply padd_morph; [apply pshift_go_pscal | apply peq_refl] |].
      assert (Hcons : peq (pshift_go lin (0%Q :: pmul p' q) [0%Q] [1%Q])
                          (pmul lin (pshift_go lin (pmul p' q) [0%Q] [1%Q]))).
      { cbn [pshift_go].
        eapply peq_trans; [apply pshift_go_acc |].
        eapply peq_trans.
        { apply padd_morph; [| apply pmul_morph; [apply pmul_1_l | apply peq_refl]].
          intro i. rewrite ?nth_padd, ?nth_pscal, ?nth_sing0.
          destruct i; cbn [padd pscal map nth]; [ring | destruct i; cbn [nth]; ring]. }
        apply padd_0_l. }
      eapply peq_trans; [apply padd_morph; [apply peq_refl | eapply peq_trans; [apply Hcons | apply pmul_morph_r; apply IH]] |].
      apply peq_sym.
      cbn [pshift_go].
      eapply peq_trans; [apply pmul_morph; [apply pshift_go_acc | apply peq_refl] |].
      eapply peq_trans; [apply pmul_padd_l |].
      apply padd_morph.
      + eapply peq_trans; [apply pmul_padd_l |].
        eapply peq_trans; [apply padd_morph; [apply pmul_0_l | apply pmul_pscal_l] |].
        eapply peq_trans; [apply padd_0_l | apply pscal_morph; apply pmul_1_l].
      + eapply peq_trans; [apply pmul_assoc |].
        apply pmul_morph; [apply pmul_1_l | apply peq_refl]. }
  assert (pshift_go_ppow : forall lin p k,
    peq (pshift_go lin (ppow p k) [0%Q] [1%Q])
        (ppow (pshift_go lin p [0%Q] [1%Q]) k)).
  { intros lin p k; induction k as [| k' IH].
    - cbn [ppow pshift_go]. intro i. rewrite ?nth_padd, ?nth_pscal, ?nth_sing0.
      destruct i; cbn [padd pscal map nth]; [ring | destruct i; cbn [nth]; ring].
    - cbn [ppow]. eapply peq_trans; [apply pshift_go_pmul |].
      apply pmul_morph; [exact IH | apply peq_refl]. }

  assert (nth_rev_pdrop0 : forall l, peq (rev (pdrop0 (rev l))) l).
  { assert (Hrev : forall r i,
      nth i (rev (pdrop0 r)) 0%Q == nth i (rev r) 0%Q).
    { induction r as [| x r' IH]; intros i.
      - cbn [pdrop0 rev]. rewrite nth_sing0, nth_nil. reflexivity.
      - cbn [pdrop0 rev].
        destruct (Qeq_bool x 0) eqn:Hx.
        + rewrite IH. apply Qeq_bool_eq in Hx.
          destruct (Nat.lt_ge_cases i (length (rev r'))) as [Hlt | Hge].
          * rewrite app_nth1; [reflexivity | exact Hlt].
          * rewrite nth_overflow; [| exact Hge].
            rewrite app_nth2; [| exact Hge].
            destruct (i - length (rev r'))%nat as [| [| d]]; cbn [nth]; [symmetry; exact Hx | reflexivity | reflexivity].
        + reflexivity. }
    intros l i. rewrite Hrev, rev_involutive. reflexivity. }
  assert (peq_ptrim : forall l, peq (ptrim l) l) by (intros l; apply nth_rev_pdrop0).

  assert (pdrop0_eq_den1 : forall r1 r2,
    pb4cwin_all_den1 r1 = true -> pb4cwin_all_den1 r2 = true ->
    peq (rev r1) (rev r2) -> pdrop0 r1 = pdrop0 r2).
  { assert (Hcanon : forall r,
      pb4cwin_all_den1 r = true ->
      (pdrop0 r = [0%Q] /\ forall i, nth i (rev r) 0%Q == 0%Q) \/
      (exists x t, pdrop0 r = x :: t /\ Qeq_bool x 0 = false /\
                   pb4cwin_all_den1 (x :: t) = true /\
                   peq (rev (x :: t)) (rev r))).
    { induction r as [| x r' IH]; intros Hden.
      - left. split; [reflexivity | intros i; rewrite nth_nil; reflexivity].
      - cbn [pb4cwin_all_den1] in Hden.
        destruct (Pos.eqb (Qden x) 1%positive) eqn:Hx; [| discriminate].
        cbn [pdrop0]. destruct (Qeq_bool x 0) eqn:Hx0.
        + destruct (IH Hden) as [[Hp Hz] | [y [t [Hp [Hy [Hdt Hpeq]]]]]].
          * left. split; [exact Hp |].
            intros i. cbn [rev]. apply Qeq_bool_eq in Hx0.
            destruct (Nat.lt_ge_cases i (length (rev r'))) as [Hlt | Hge].
            -- rewrite app_nth1; [apply Hz | exact Hlt].
            -- rewrite app_nth2; [| exact Hge].
               destruct (i - length (rev r'))%nat as [| [| d]]; cbn [nth]; [exact Hx0 | reflexivity | reflexivity].
          * right. exists y, t. repeat split; try assumption.
            intros i. rewrite (Hpeq i). cbn [rev]. apply Qeq_bool_eq in Hx0.
            destruct (Nat.lt_ge_cases i (length (rev r'))) as [Hlt | Hge].
            -- rewrite app_nth1; [reflexivity | exact Hlt].
            -- rewrite nth_overflow; [| exact Hge].
               rewrite app_nth2; [| exact Hge].
               destruct (i - length (rev r'))%nat as [| [| d]]; cbn [nth]; [symmetry; exact Hx0 | reflexivity | reflexivity].
        + right. exists x, r'.
          split; [reflexivity |].
          split; [exact Hx0 |].
          split; [cbn [pb4cwin_all_den1]; rewrite Hx; exact Hden | apply peq_refl]. }
    assert (Hlen_eq : forall a b,
      length a = length b ->
      pb4cwin_all_den1 a = true -> pb4cwin_all_den1 b = true ->
      peq a b -> a = b).
    { induction a as [| x a' IH]; intros [| y b'] Hlen Ha Hb Hpeq; try discriminate; [reflexivity |].
      cbn [pb4cwin_all_den1] in Ha, Hb.
      destruct (Pos.eqb (Qden x) 1%positive) eqn:Hx; [| discriminate].
      destruct (Pos.eqb (Qden y) 1%positive) eqn:Hy; [| discriminate].
      f_equal.
      - specialize (Hpeq 0%nat). cbn [nth] in Hpeq.
        apply Pos.eqb_eq in Hx. apply Pos.eqb_eq in Hy.
        destruct x as [xn xd], y as [yn yd]. cbn [Qden] in Hx, Hy. subst.
        unfold Qeq in Hpeq; cbn in Hpeq. rewrite !Z.mul_1_r in Hpeq. subst. reflexivity.
      - apply IH; [inversion Hlen; reflexivity | exact Ha | exact Hb |].
        intros i. apply (Hpeq (S i)). }
    intros r1 r2 H1 H2 Hpeq.
    destruct (Hcanon r1 H1) as [[Hp1 Hz1] | [x1 [t1 [Hp1 [Hx1 [Hd1 Heq1]]]]]];
    destruct (Hcanon r2 H2) as [[Hp2 Hz2] | [x2 [t2 [Hp2 [Hx2 [Hd2 Heq2]]]]]].
    - rewrite Hp1, Hp2. reflexivity.
    - exfalso.
      assert (Hlast : nth (length (rev t2)) (rev (x2 :: t2)) 0%Q == x2).
      { cbn [rev]. rewrite app_nth2; [| apply Nat.le_refl]. rewrite Nat.sub_diag. reflexivity. }
      assert (Hz : x2 == 0%Q).
      { transitivity (nth (length (rev t2)) (rev (x2 :: t2)) 0%Q); [symmetry; exact Hlast |].
        transitivity (nth (length (rev t2)) (rev r2) 0%Q); [apply Heq2 |].
        transitivity (nth (length (rev t2)) (rev r1) 0%Q); [symmetry; apply Hpeq | apply Hz1]. }
      apply Qeq_eq_bool in Hz. rewrite Hx2 in Hz. discriminate.
    - exfalso.
      assert (Hlast : nth (length (rev t1)) (rev (x1 :: t1)) 0%Q == x1).
      { cbn [rev]. rewrite app_nth2; [| apply Nat.le_refl]. rewrite Nat.sub_diag. reflexivity. }
      assert (Hz : x1 == 0%Q).
      { transitivity (nth (length (rev t1)) (rev (x1 :: t1)) 0%Q); [symmetry; exact Hlast |].
        transitivity (nth (length (rev t1)) (rev r1) 0%Q); [apply Heq1 |].
        transitivity (nth (length (rev t1)) (rev r2) 0%Q); [apply Hpeq | apply Hz2]. }
      apply Qeq_eq_bool in Hz. rewrite Hx1 in Hz. discriminate.
    - rewrite Hp1, Hp2.
      assert (Heq12 : peq (rev (x1 :: t1)) (rev (x2 :: t2))).
      { eapply peq_trans; [exact Heq1 | eapply peq_trans; [exact Hpeq | apply peq_sym; exact Heq2]]. }
      assert (Hlen : length (rev (x1 :: t1)) = length (rev (x2 :: t2))).
      { destruct (Nat.lt_trichotomy (length (rev (x1 :: t1))) (length (rev (x2 :: t2)))) as [Hlt | [Heq | Hgt]].
        - exfalso.
          assert (Hlast : nth (length (rev t2)) (rev (x2 :: t2)) 0%Q == x2).
          { cbn [rev]. rewrite app_nth2; [| apply Nat.le_refl]. rewrite Nat.sub_diag. reflexivity. }
          assert (Hov : nth (length (rev t2)) (rev (x1 :: t1)) 0%Q = 0%Q).
          { apply nth_overflow. apply Nat.lt_succ_r.
            rewrite !length_rev in Hlt |- *. cbn [length] in Hlt |- *. exact Hlt. }
          assert (Hz : x2 == 0%Q).
          { transitivity (nth (length (rev t2)) (rev (x2 :: t2)) 0%Q); [symmetry; exact Hlast |].
            transitivity (nth (length (rev t2)) (rev (x1 :: t1)) 0%Q); [symmetry; apply Heq12 | rewrite Hov; reflexivity]. }
          apply Qeq_eq_bool in Hz. rewrite Hx2 in Hz. discriminate.
        - exact Heq.
        - exfalso.
          assert (Hlast : nth (length (rev t1)) (rev (x1 :: t1)) 0%Q == x1).
          { cbn [rev]. rewrite app_nth2; [| apply Nat.le_refl]. rewrite Nat.sub_diag. reflexivity. }
          assert (Hov : nth (length (rev t1)) (rev (x2 :: t2)) 0%Q = 0%Q).
          { apply nth_overflow. apply Nat.lt_succ_r.
            rewrite !length_rev in Hgt |- *. cbn [length] in Hgt |- *. exact Hgt. }
          assert (Hz : x1 == 0%Q).
          { transitivity (nth (length (rev t1)) (rev (x1 :: t1)) 0%Q); [symmetry; exact Hlast |].
            transitivity (nth (length (rev t1)) (rev (x2 :: t2)) 0%Q); [apply Heq12 | rewrite Hov; reflexivity]. }
          apply Qeq_eq_bool in Hz. rewrite Hx1 in Hz. discriminate. }
      assert (Hrev_eq : rev (x1 :: t1) = rev (x2 :: t2)).
      { apply Hlen_eq; [exact Hlen | apply Hall_rev; exact Hd1 | apply Hall_rev; exact Hd2 | exact Heq12]. }
      rewrite <- (rev_involutive (x1 :: t1)), <- (rev_involutive (x2 :: t2)), Hrev_eq. reflexivity. }

  assert (peq_ptrim_eq : forall p q,
    pb4cwin_all_den1 p = true -> pb4cwin_all_den1 q = true ->
    peq p q -> ptrim p = ptrim q).
  { intros p q Hp Hq Hpeq. unfold ptrim. f_equal.
    apply pdrop0_eq_den1; [apply Hall_rev; exact Hp | apply Hall_rev; exact Hq |].
    rewrite !rev_involutive. exact Hpeq. }

  assert (ppow_morph : forall p q k, peq p q -> peq (ppow p k) (ppow q k)).
  { intros p q k H; induction k as [| k' IH]; [apply peq_refl |].
    cbn [ppow]. apply pmul_morph; assumption. }
  assert (ppow_neg_even : forall q m, peq (ppow (pscal q (-1)%Q) (m + m)%nat) (ppow q (m + m)%nat)).
  { intros q m.
    induction m as [| m' IH]; [apply peq_refl |].
    rewrite Nat.add_succ_r. cbn [Nat.add ppow].
    eapply peq_trans; [apply pmul_morph; [apply pmul_morph; [exact IH | apply peq_refl] | apply peq_refl] |].
    eapply peq_trans; [apply pmul_pscal_r |].
    eapply peq_trans; [apply pscal_morph; apply pmul_morph; [apply pmul_pscal_r | apply peq_refl] |].
    eapply peq_trans; [apply pscal_morph; apply pmul_pscal_l |].
    eapply peq_trans; [apply pscal_pscal |].
    intro i. rewrite nth_pscal. ring. }

  split; apply zzId_from_eq.
  - unfold planb4_g1_shp, planb4_g1_np, pshift_gen.
    apply peq_ptrim_eq.
    + apply Hall_pshift_go; [reflexivity | apply Hall_pscal; [apply Hall_ppow; reflexivity | reflexivity] | reflexivity | reflexivity].
    + apply Hall_pscal; [apply Hall_ppow; apply Hall_ptrim; apply Hall_pshift_go; reflexivity | reflexivity].
    + eapply peq_trans; [apply pshift_go_pscal |].
      apply pscal_morph.
      eapply peq_trans; [apply pshift_go_ppow |].
      apply ppow_morph. apply peq_sym. apply peq_ptrim.
  - unfold planb4_g1_shm, planb4_g1_shp, planb4_g1_np, pshift_gen.
    apply peq_ptrim_eq.
    + apply Hall_pshift_go; [reflexivity | apply Hall_pscal; [apply Hall_ppow; reflexivity | reflexivity] | reflexivity | reflexivity].
    + apply Hall_pshift_go; [reflexivity | apply Hall_pscal; [apply Hall_ppow; reflexivity | reflexivity] | reflexivity | reflexivity].
    + eapply peq_trans; [apply pshift_go_pscal |].
      eapply peq_trans; [| apply peq_sym; apply pshift_go_pscal].
      apply pscal_morph.
      eapply peq_trans; [apply pshift_go_ppow |].
      eapply peq_trans; [| apply peq_sym; apply pshift_go_ppow].
      assert (Hneg : peq (pshift_go [-5%Q; 1%Q] zz2_pQ [0%Q] [1%Q])
                         (pscal (pshift_go [5%Q; -1%Q] zz2_pQ [0%Q] [1%Q]) (-1)%Q)).
      { assert (Heq : pshift_go [-5%Q; 1%Q] zz2_pQ [0%Q] [1%Q] =
                      pscal (pshift_go [5%Q; -1%Q] zz2_pQ [0%Q] [1%Q]) (-1)%Q)
          by (vm_compute; reflexivity).
        rewrite Heq. apply peq_refl. }
      eapply peq_trans; [apply ppow_morph; exact Hneg |].
      change (2 * 38)%nat with (38 + 38)%nat.
      apply ppow_neg_even.
Defined.

Print Assumptions pb4cwin_all_den1.
Print Assumptions pb4cwin_laur_go_eq_den1.
Print Assumptions pb4cwin_shp_hom_pair.

Local Ltac rw_zz h :=
  let H := fresh "H" in
  pose proof (match h in zzId _ y return _ = y with zzIdR => eq_refl end) as H;
  rewrite H; clear H.

Local Ltac rw_seg h :=
  let H := fresh "H" in
  pose proof (match pb4cwin_laur_go_eq_den1 _ _ _ _ _ h zzIdR
              in zzId _ y return _ = y with zzIdR => eq_refl end) as H;
  rewrite H; clear H.

(* Chain-tail literals: the full pole lists and the frozen A/B table rows at n = 38. *)
Definition pb4cwin_lit_poleA_n38 : list Q :=
  [(14387075021206524039987405076038730179608706869324253351509072316526326478581105114925117110359006649629763697935533011888806751403986532066931086979239688693350400#1)%Q; (-45139764803692631133933032221270485714370450395185827689046798167628549407829631372808184842567559261410736338325055801500411896890901468709805400776229813632368640#1)%Q; (139624898825493106978747021867965294089686022827923984706005981149476134457682499015136508254720792508849524183631020535040033413845803293505592130416811257207193600#1)%Q; (-425760687412971424855616069117719835703320453718853827443869389780534304432895914584116260131985968379241602991485011011554158597866732828159003866738028942721024000#1)%Q; (1279819862276230097685321883601751574245603466102819119709791885319717233026650634452070628266714180249670821572492907779750317514397861750055515372010843836252160000#1)%Q; (-3792218882304844077692972894350831412979844154453162502453737530497135713109011014572711192350299787269541940717461516619527241884055351479290254120897950515200000000#1)%Q; (11075900044061699090198677167861509557706141031020218202517382148110453208295721874264451995130296005984070294243887763060408711648130187398225051981333552693248000000#1)%Q; (-31884873651511000339280676189978575890062352607105685497195805544528137536570676654786510771349441965630711164408127034605684793954568127017976458531240746680320000000#1)%Q; (90466648588463226314006137961639246426715326534293427051331572353251115928379339351904086281040956975545178531612640308074380566521519568439805804153607605452800000000#1)%Q; (-252969190834147586690653428448210546203588352534949278558138041421645007519481537945580888201375432211763397827035709354687090697881554371890455603075646226432000000000#1)%Q; (697105300322941800377918710844781292054955546814579509977321439644001059563094914977897026343156352127422446159316289016896130192540545002154901361217503232000000000000#1)%Q; (-1893024066172897316056450196858256292179553496338629325070743177491954309307828699822385879631833840099280350271845213230131770718057126250629134245498873446400000000000#1)%Q; (5065418322165579543985120589941037022164596122783824038275703067589611262235106204672455964638374600112411939824420329151960219900534697200157868188254601216000000000000#1)%Q; (-13355169541723979268696195063852852197543013911751469618034287593807648799595744005170280404168058536285008228695953974637059427855390987262374557417042083840000000000000#1)%Q; (34692124713572794980255445411016293870036537318177765032337064230273748638054497280126914142988346966899323348957612223089227462815336402828942954089519513600000000000000#1)%Q; (-88783302366411324432823337748795894528498521837397516592982465826422547116812630147793760616948005758828123155011607516850583415563795456374326270781030400000000000000000#1)%Q; (223831430697572678829504422347731878076275340245301752755371550897282419572429935817931767351291476241546893469227783185571860833343625009293398888153088000000000000000000#1)%Q; (-555865421703042197707948667806270126940930009805754511612775019436418492588917077914485244256733309548235602143759630656140929418649690222967229901701120000000000000000000#1)%Q; (1359707285612222294875994463374088965742661865016518265378749623630233659061512125282306796755804767010387465034327650678735566914215341634741777255628800000000000000000000#1)%Q; (-3275786871908109908003074651216901709420407044151957580548854675577435315395946303189042543962730451469208515576885824090863560606013306225527724441600000000000000000000000#1)%Q; (7772244423727158207554637273969914070103557352600978051594514542303185739643572113287359871755790987041290645454510037235362810458180200511698349588480000000000000000000000#1)%Q; (-18159457172807205926464627747046239893614212662747317872986419728688196503923843741509423476972983422806157444647202405210756420793923899648456104345600000000000000000000000#1)%Q; (41778101412366319609672638633295924889119958098245283551924806219277003252330390787059829386902686345739922605556862606293142084158916235397351604224000000000000000000000000#1)%Q; (-94633865151361655520057665545684044869991865280723489382789232876327316067491013543815465854867938285009603948435263580958545856756833563775304990720000000000000000000000000#1)%Q; (211036644956708305774703857979263420230490116341355494677641301067756519942347091011668268142440453660237425925643300735308721619907331745255312588800000000000000000000000000#1)%Q; (-463279077475474189056822154450491787180080220272950955232901404193534243109977972009270322985385760373379526373278100281739282054388927654094962688000000000000000000000000000#1)%Q; (1001059310241903521222605540157144505770101799044050506265480972003627624538707409343574571689713592508231973188915513045826610229531080575743426560000000000000000000000000000#1)%Q; (-2128955987953113479361501575602167086820591567065348073142568094853885592797948555536215675492048496214995080445535837502310295849814769337054003200000000000000000000000000000#1)%Q; (4455735133249735015954421418412234739866062200505175254841553777562467032042594103944427179879639199795266069999742860703928407723400198617038848000000000000000000000000000000#1)%Q; (-9176403214612585008461024835365233239802979749740883053431442821889131725583616498018515593557305200869172208333581391381505516101727065913425920000000000000000000000000000000#1)%Q; (18594273142932473207202528248822465697770247508815145701614255390993501506568944419213911816605550861697368154242496737124418210563231605745254400000000000000000000000000000000#1)%Q; (-37067317838244801590206507850592105601671882229493723300497275386244119234774009830139935401227564001744969289823248905844944917440625374343987200000000000000000000000000000000#1)%Q; (72687282494633816107369849045076760672022303718297710301305434712443364634291950213464836032605096098810923593101965857477522103872654963376128000000000000000000000000000000000#1)%Q; (-140194017210686082919937953917235122819230793309509166538930441343457099765668776125064025723783316644152229538350766627681873839009998328299520000000000000000000000000000000000#1)%Q; (265920060478963262020811299990904243009953187840126966993011704045171984764179040382468558430601131048913356951126235272612593896581619305676800000000000000000000000000000000000#1)%Q; (-495984798074694125466752299969899773495694111609702947531704918132620748866961661557768015664825372792696532648782475887130517843580750397440000000000000000000000000000000000000#1)%Q; (909545783074095589070737898400644407902275891119498333818180331223499367482839399934256749897209742074039040222798281941886954763202351595520000000000000000000000000000000000000#1)%Q; (-1639687722473071604420042510938479676287248138711031304337676523689455064801211331440932506998176721048007625474598806325806234727212698828800000000000000000000000000000000000000#1)%Q; (2905478352214605650378743929392950516059350140531943816525838450126313345384532113488449232021415541141637069741153466282930825946948698112000000000000000000000000000000000000000#1)%Q; (-5059779873105450517194835841691209768483107884544961534517425957123538424376652498582825486294022402310764986619213242160182713803635425280000000000000000000000000000000000000000#1)%Q; (8658418905144372367191327297878899374010618488702747998656637237889624382833774934295850440238874144971606613265924833439054750241783808000000000000000000000000000000000000000000#1)%Q; (-14557001979099370248787295087238417535507183081063972442454753978562170232460390332346383962559399429487229572370572159233636201974988800000000000000000000000000000000000000000000#1)%Q; (24041571044667198514982623957923739547993549512372401901763427171604098791142619242276597911782666957904421492755612820219067008811008000000000000000000000000000000000000000000000#1)%Q; (-38997807381650601775972099918558374367681053198543869263253018167503667116388334141083241382687671985557319799588421961287539418464256000000000000000000000000000000000000000000000#1)%Q; (62119862159022944918351169411570355883447328130788642725656844241803214405682440259508583932691540052516279557237717713903880178237440000000000000000000000000000000000000000000000#1)%Q; (-97153343700280545779573284088171037268887225749973724957573241177799769530834142217693579988735162538207362968349987204057136942284800000000000000000000000000000000000000000000000#1)%Q; (149156933248847343389173159287009866704649684090556352792920653977200727860150152363197026666909854613418158185198793967084064735232000000000000000000000000000000000000000000000000#1)%Q; (-224753429212166522881492794382603822096381122780511187420181168227207475620020144099561688759480626084570186392121068784367026831360000000000000000000000000000000000000000000000000#1)%Q; (332324500626108121474530074377895945330858382221797499427246647528545304430219139836416029822884115914958900469611152863220098662400000000000000000000000000000000000000000000000000#1)%Q; (-482086081237153635346390988657137095326793591898072979828869193254492769434106943411379887547010143266367103848046273394930352128000000000000000000000000000000000000000000000000000#1)%Q; (685966678990152567770387845321372783591869416199217799280265769851217532791482805492774569494033862202891138158952299015637565440000000000000000000000000000000000000000000000000000#1)%Q; (-957203896155551371462519490082518777778479288737895281189232445824032669182236179105624084037893688080932141777777970278492536832000000000000000000000000000000000000000000000000000#1)%Q; (1309581077515974825982323705648237879885146030975698177944103643603600448183924292006170554858450773231407992700046628896825671680000000000000000000000000000000000000000000000000000#1)%Q; (-1756251971996415052716132155655095494435177765801974301280671196256675398774672337214574407154159645741708333039152567378195251200000000000000000000000000000000000000000000000000000#1)%Q; (2308150464664667066256595029664063832097542750690774997946421880694223662146994347725651288092757386498631084307086403916791808000000000000000000000000000000000000000000000000000000#1)%Q; (-2972054723971826350688790655033136512006480881300867261210083837780110869020401573276319029699328329277103485950612335493120000000000000000000000000000000000000000000000000000000000#1)%Q; (3748464554649118152738043968457919703305891854753610429604278670542346686572281408461715953559731483134519159252639382136422400000000000000000000000000000000000000000000000000000000#1)%Q; (-4629544421189122857919132862657572125647086962100904751923349134892575013792122981622529905764937712407070254388462030422016000000000000000000000000000000000000000000000000000000000#1)%Q; (5597463098988451791782001555584820169269030410553249675381455850419540785129047502966496983142430619375779973617825758576640000000000000000000000000000000000000000000000000000000000#1)%Q; (-6623500963414095731345291757683762782891660231344757888896456348629841636802381863552061361362461106145813589299918641561600000000000000000000000000000000000000000000000000000000000#1)%Q; (7668275299235758613641835775475566944538665604209440034936566379955584879547797435920634149695134690631997161410343731200000000000000000000000000000000000000000000000000000000000000#1)%Q; (-8683337892455313567745349092531230284436084455460328990463430956751466971164725299731153738777339987532069819847194705920000000000000000000000000000000000000000000000000000000000000#1)%Q; (9614226676813390689856294666000592439935229133193567452979176890902900983697082669758109517347472887139959301875748044800000000000000000000000000000000000000000000000000000000000000#1)%Q; (-10404821956075478701744826193410683662852149374133267770268056681538654937135830115321160641130439556465398193797988352000000000000000000000000000000000000000000000000000000000000000#1)%Q; (11002604317887004843304601324299236519087764002790164136256255324001855404045598669576871460035003872873296450111406080000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-11364186510476131643912112359922545296123774682324139169265266321836796757461789353939827903526004603783456646758400000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (11460349854097453640530469774729008461196202055680632610261771042760598620469745230889493113120909135417652438630400000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-11279801957762692123043047191273475712465845916782401476175583492801263671483506068996610884290527459205716115456000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (10831007877285124220485157607892482703279109650917101849103182727509429400776438923177514366596712978794330193920000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-10141719827711839886853934328614694518333619645781206989849801235102915983350850696360889211428137343576440832000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (9256195398551928301887563243464827838651396100782198712553450829459212853188062239978853229927433571103932416000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-8230479176059238239771172059186607910995070579767006479323594380424241782999529177051631316938529510040535040000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (7126446508243038511710795605776054368300614713614147818239471375943695147528329154582225160294736817291264000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-6005500626726260051599165263722496633111016532683845109800244515706142529587249088941908733367517848797184000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (4922834859491948812987336013059946248671649101788633349269146387870482488253958842445508014195085410304000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-3923020160856324202519626952036709955734706567059286065909824126569742325960930162113928418042864625254400000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (3037394785730014859920743764104559447379531212337272308107821231879488992084459879950725620155559224279040000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-2283386425938079060614508430425534286018552270862177382868362508263971426806495210314436224110464440729600000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (1665565808616735159291017084821586779829113743516925773874306303617304459286874651877769577990312689664000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-1177981800431231611932530188011794065026098767625075164149171425473188724839506978653651653740996853760000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (807201604216119277777206185643993707181310166953558664017947968631988309886338336403511215915008000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-535481975313086928921849388016490151315982653899083894075244122784827105387507828671698097582112768000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (343604322086276839116332444227262692142806535273306918992641241966590162654350244825896468999045120000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-213074571781108670171561032802151376204935788102865922647957138650488517785852501138335224089804800000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (127569485692044876544277528142124282046533125175630298839649782861136679143858387524260894605312000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-73664662019730367264430531383672121122034284658594222647948491688471613854168321203055362048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (40981998749618647391123654918841550511471887183157310436872902222950416085181675484133877350400000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-21940119424774191763620074073860588749566667932232905324845769979415759940926027517107634176000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (11288844421047209745294247621350021695006694919917848690092626673915982227412643079247626240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-5574879300009136208436154445334834668478225752698354886374159995868365396014585096018329600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (2638523316342420813222893774816700106179012896408579922974332496131822909695287361536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-1194915897284510120202093612897062442396463735386609240945108940947722033195321498009600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (516912298121272918287785790336742626062735694999461210809436412204357978559677988864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-213198694178712189304682157067744623017854130842422369185752245887390883367784284160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (83665972154249816631531833824427083235070705119152386713368350430726946959025766400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-31169554426381080534271006454530620158055589421301896140070719490673568152289280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (10996368162519414505276089586587835715705974691571417275861158783148375450583040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-3663589253395847429114835782433942166082551835390082368759069671553010080153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (1149124689820429158073339988075450885501006194312765614850874122760223719424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-338167249231624513195317138924263479820976079101906364695364081005897973760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (93005065354324017772533539794771792603801274034725463895503244590317568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-23799302408844250902856248680421718918297573101690268124750288073732915200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (5637535827925111900460815285642781080561703543448187088496320627867648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-1228883611700782705333189388551865948085736209588523517119023095480320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (244798274940934882911320810361404639855222856352109107407968062668800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-44196127418038664077669855795035063200057752384338858029455769600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (7159451005940171823615560673771602019131861900886847123819069440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-1027793757312625472367618623827889557746202986492282388715929600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (128715146266386775405922959537440828474474184206423408246784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-13775328847506349677081949556398139298579458380054617128960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (1224882698938102303882760206339190827043600335309373440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-86872924718899992350401406214596733840029738233495552000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (4607326821777963211241874103699304239659872031866880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-162420787429938234464432943323352546520356565811200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (2854495385411919762116571938898990272765493248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q].
Definition pb4cwin_lit_poleB_n38 : list Q :=
  [(14387075021206524039987405076038730179608706869324253351509072316526326478581105114925117110359006649629763697935533011888806751403986532066931086979239688693350400#1)%Q; (-45139764803692631133933032221270485714370450395185827689046798167628549407829631372808184842567559261410736338325055801500411896890901468709805400776229813632368640#1)%Q; (139624898825493106978747021867965294089686022827923984706005981149476134457682499015136508254720792508849524183631020535040033413845803293505592130416811257207193600#1)%Q; (-425760687412971424855616069117719835703320453718853827443869389780534304432895914584116260131985968379241602991485011011554158597866732828159003866738028942721024000#1)%Q; (1279819862276230097685321883601751574245603466102819119709791885319717233026650634452070628266714180249670821572492907779750317514397861750055515372010843836252160000#1)%Q; (-3792218882304844077692972894350831412979844154453162502453737530497135713109011014572711192350299787269541940717461516619527241884055351479290254120897950515200000000#1)%Q; (11075900044061699090198677167861509557706141031020218202517382148110453208295721874264451995130296005984070294243887763060408711648130187398225051981333552693248000000#1)%Q; (-31884873651511000339280676189978575890062352607105685497195805544528137536570676654786510771349441965630711164408127034605684793954568127017976458531240746680320000000#1)%Q; (90466648588463226314006137961639246426715326534293427051331572353251115928379339351904086281040956975545178531612640308074380566521519568439805804153607605452800000000#1)%Q; (-252969190834147586690653428448210546203588352534949278558138041421645007519481537945580888201375432211763397827035709354687090697881554371890455603075646226432000000000#1)%Q; (697105300322941800377918710844781292054955546814579509977321439644001059563094914977897026343156352127422446159316289016896130192540545002154901361217503232000000000000#1)%Q; (-1893024066172897316056450196858256292179553496338629325070743177491954309307828699822385879631833840099280350271845213230131770718057126250629134245498873446400000000000#1)%Q; (5065418322165579543985120589941037022164596122783824038275703067589611262235106204672455964638374600112411939824420329151960219900534697200157868188254601216000000000000#1)%Q; (-13355169541723979268696195063852852197543013911751469618034287593807648799595744005170280404168058536285008228695953974637059427855390987262374557417042083840000000000000#1)%Q; (34692124713572794980255445411016293870036537318177765032337064230273748638054497280126914142988346966899323348957612223089227462815336402828942954089519513600000000000000#1)%Q; (-88783302366411324432823337748795894528498521837397516592982465826422547116812630147793760616948005758828123155011607516850583415563795456374326270781030400000000000000000#1)%Q; (223831430697572678829504422347731878076275340245301752755371550897282419572429935817931767351291476241546893469227783185571860833343625009293398888153088000000000000000000#1)%Q; (-555865421703042197707948667806270126940930009805754511612775019436418492588917077914485244256733309548235602143759630656140929418649690222967229901701120000000000000000000#1)%Q; (1359707285612222294875994463374088965742661865016518265378749623630233659061512125282306796755804767010387465034327650678735566914215341634741777255628800000000000000000000#1)%Q; (-3275786871908109908003074651216901709420407044151957580548854675577435315395946303189042543962730451469208515576885824090863560606013306225527724441600000000000000000000000#1)%Q; (7772244423727158207554637273969914070103557352600978051594514542303185739643572113287359871755790987041290645454510037235362810458180200511698349588480000000000000000000000#1)%Q; (-18159457172807205926464627747046239893614212662747317872986419728688196503923843741509423476972983422806157444647202405210756420793923899648456104345600000000000000000000000#1)%Q; (41778101412366319609672638633295924889119958098245283551924806219277003252330390787059829386902686345739922605556862606293142084158916235397351604224000000000000000000000000#1)%Q; (-94633865151361655520057665545684044869991865280723489382789232876327316067491013543815465854867938285009603948435263580958545856756833563775304990720000000000000000000000000#1)%Q; (211036644956708305774703857979263420230490116341355494677641301067756519942347091011668268142440453660237425925643300735308721619907331745255312588800000000000000000000000000#1)%Q; (-463279077475474189056822154450491787180080220272950955232901404193534243109977972009270322985385760373379526373278100281739282054388927654094962688000000000000000000000000000#1)%Q; (1001059310241903521222605540157144505770101799044050506265480972003627624538707409343574571689713592508231973188915513045826610229531080575743426560000000000000000000000000000#1)%Q; (-2128955987953113479361501575602167086820591567065348073142568094853885592797948555536215675492048496214995080445535837502310295849814769337054003200000000000000000000000000000#1)%Q; (4455735133249735015954421418412234739866062200505175254841553777562467032042594103944427179879639199795266069999742860703928407723400198617038848000000000000000000000000000000#1)%Q; (-9176403214612585008461024835365233239802979749740883053431442821889131725583616498018515593557305200869172208333581391381505516101727065913425920000000000000000000000000000000#1)%Q; (18594273142932473207202528248822465697770247508815145701614255390993501506568944419213911816605550861697368154242496737124418210563231605745254400000000000000000000000000000000#1)%Q; (-37067317838244801590206507850592105601671882229493723300497275386244119234774009830139935401227564001744969289823248905844944917440625374343987200000000000000000000000000000000#1)%Q; (72687282494633816107369849045076760672022303718297710301305434712443364634291950213464836032605096098810923593101965857477522103872654963376128000000000000000000000000000000000#1)%Q; (-140194017210686082919937953917235122819230793309509166538930441343457099765668776125064025723783316644152229538350766627681873839009998328299520000000000000000000000000000000000#1)%Q; (265920060478963262020811299990904243009953187840126966993011704045171984764179040382468558430601131048913356951126235272612593896581619305676800000000000000000000000000000000000#1)%Q; (-495984798074694125466752299969899773495694111609702947531704918132620748866961661557768015664825372792696532648782475887130517843580750397440000000000000000000000000000000000000#1)%Q; (909545783074095589070737898400644407902275891119498333818180331223499367482839399934256749897209742074039040222798281941886954763202351595520000000000000000000000000000000000000#1)%Q; (-1639687722473071604420042510938479676287248138711031304337676523689455064801211331440932506998176721048007625474598806325806234727212698828800000000000000000000000000000000000000#1)%Q; (2905478352214605650378743929392950516059350140531943816525838450126313345384532113488449232021415541141637069741153466282930825946948698112000000000000000000000000000000000000000#1)%Q; (-5059779873105450517194835841691209768483107884544961534517425957123538424376652498582825486294022402310764986619213242160182713803635425280000000000000000000000000000000000000000#1)%Q; (8658418905144372367191327297878899374010618488702747998656637237889624382833774934295850440238874144971606613265924833439054750241783808000000000000000000000000000000000000000000#1)%Q; (-14557001979099370248787295087238417535507183081063972442454753978562170232460390332346383962559399429487229572370572159233636201974988800000000000000000000000000000000000000000000#1)%Q; (24041571044667198514982623957923739547993549512372401901763427171604098791142619242276597911782666957904421492755612820219067008811008000000000000000000000000000000000000000000000#1)%Q; (-38997807381650601775972099918558374367681053198543869263253018167503667116388334141083241382687671985557319799588421961287539418464256000000000000000000000000000000000000000000000#1)%Q; (62119862159022944918351169411570355883447328130788642725656844241803214405682440259508583932691540052516279557237717713903880178237440000000000000000000000000000000000000000000000#1)%Q; (-97153343700280545779573284088171037268887225749973724957573241177799769530834142217693579988735162538207362968349987204057136942284800000000000000000000000000000000000000000000000#1)%Q; (149156933248847343389173159287009866704649684090556352792920653977200727860150152363197026666909854613418158185198793967084064735232000000000000000000000000000000000000000000000000#1)%Q; (-224753429212166522881492794382603822096381122780511187420181168227207475620020144099561688759480626084570186392121068784367026831360000000000000000000000000000000000000000000000000#1)%Q; (332324500626108121474530074377895945330858382221797499427246647528545304430219139836416029822884115914958900469611152863220098662400000000000000000000000000000000000000000000000000#1)%Q; (-482086081237153635346390988657137095326793591898072979828869193254492769434106943411379887547010143266367103848046273394930352128000000000000000000000000000000000000000000000000000#1)%Q; (685966678990152567770387845321372783591869416199217799280265769851217532791482805492774569494033862202891138158952299015637565440000000000000000000000000000000000000000000000000000#1)%Q; (-957203896155551371462519490082518777778479288737895281189232445824032669182236179105624084037893688080932141777777970278492536832000000000000000000000000000000000000000000000000000#1)%Q; (1309581077515974825982323705648237879885146030975698177944103643603600448183924292006170554858450773231407992700046628896825671680000000000000000000000000000000000000000000000000000#1)%Q; (-1756251971996415052716132155655095494435177765801974301280671196256675398774672337214574407154159645741708333039152567378195251200000000000000000000000000000000000000000000000000000#1)%Q; (2308150464664667066256595029664063832097542750690774997946421880694223662146994347725651288092757386498631084307086403916791808000000000000000000000000000000000000000000000000000000#1)%Q; (-2972054723971826350688790655033136512006480881300867261210083837780110869020401573276319029699328329277103485950612335493120000000000000000000000000000000000000000000000000000000000#1)%Q; (3748464554649118152738043968457919703305891854753610429604278670542346686572281408461715953559731483134519159252639382136422400000000000000000000000000000000000000000000000000000000#1)%Q; (-4629544421189122857919132862657572125647086962100904751923349134892575013792122981622529905764937712407070254388462030422016000000000000000000000000000000000000000000000000000000000#1)%Q; (5597463098988451791782001555584820169269030410553249675381455850419540785129047502966496983142430619375779973617825758576640000000000000000000000000000000000000000000000000000000000#1)%Q; (-6623500963414095731345291757683762782891660231344757888896456348629841636802381863552061361362461106145813589299918641561600000000000000000000000000000000000000000000000000000000000#1)%Q; (7668275299235758613641835775475566944538665604209440034936566379955584879547797435920634149695134690631997161410343731200000000000000000000000000000000000000000000000000000000000000#1)%Q; (-8683337892455313567745349092531230284436084455460328990463430956751466971164725299731153738777339987532069819847194705920000000000000000000000000000000000000000000000000000000000000#1)%Q; (9614226676813390689856294666000592439935229133193567452979176890902900983697082669758109517347472887139959301875748044800000000000000000000000000000000000000000000000000000000000000#1)%Q; (-10404821956075478701744826193410683662852149374133267770268056681538654937135830115321160641130439556465398193797988352000000000000000000000000000000000000000000000000000000000000000#1)%Q; (11002604317887004843304601324299236519087764002790164136256255324001855404045598669576871460035003872873296450111406080000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-11364186510476131643912112359922545296123774682324139169265266321836796757461789353939827903526004603783456646758400000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (11460349854097453640530469774729008461196202055680632610261771042760598620469745230889493113120909135417652438630400000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-11279801957762692123043047191273475712465845916782401476175583492801263671483506068996610884290527459205716115456000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (10831007877285124220485157607892482703279109650917101849103182727509429400776438923177514366596712978794330193920000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-10141719827711839886853934328614694518333619645781206989849801235102915983350850696360889211428137343576440832000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (9256195398551928301887563243464827838651396100782198712553450829459212853188062239978853229927433571103932416000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-8230479176059238239771172059186607910995070579767006479323594380424241782999529177051631316938529510040535040000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (7126446508243038511710795605776054368300614713614147818239471375943695147528329154582225160294736817291264000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-6005500626726260051599165263722496633111016532683845109800244515706142529587249088941908733367517848797184000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (4922834859491948812987336013059946248671649101788633349269146387870482488253958842445508014195085410304000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-3923020160856324202519626952036709955734706567059286065909824126569742325960930162113928418042864625254400000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (3037394785730014859920743764104559447379531212337272308107821231879488992084459879950725620155559224279040000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-2283386425938079060614508430425534286018552270862177382868362508263971426806495210314436224110464440729600000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (1665565808616735159291017084821586779829113743516925773874306303617304459286874651877769577990312689664000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-1177981800431231611932530188011794065026098767625075164149171425473188724839506978653651653740996853760000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (807201604216119277777206185643993707181310166953558664017947968631988309886338336403511215915008000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-535481975313086928921849388016490151315982653899083894075244122784827105387507828671698097582112768000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (343604322086276839116332444227262692142806535273306918992641241966590162654350244825896468999045120000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-213074571781108670171561032802151376204935788102865922647957138650488517785852501138335224089804800000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (127569485692044876544277528142124282046533125175630298839649782861136679143858387524260894605312000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-73664662019730367264430531383672121122034284658594222647948491688471613854168321203055362048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (40981998749618647391123654918841550511471887183157310436872902222950416085181675484133877350400000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-21940119424774191763620074073860588749566667932232905324845769979415759940926027517107634176000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (11288844421047209745294247621350021695006694919917848690092626673915982227412643079247626240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-5574879300009136208436154445334834668478225752698354886374159995868365396014585096018329600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (2638523316342420813222893774816700106179012896408579922974332496131822909695287361536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-1194915897284510120202093612897062442396463735386609240945108940947722033195321498009600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (516912298121272918287785790336742626062735694999461210809436412204357978559677988864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-213198694178712189304682157067744623017854130842422369185752245887390883367784284160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (83665972154249816631531833824427083235070705119152386713368350430726946959025766400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-31169554426381080534271006454530620158055589421301896140070719490673568152289280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (10996368162519414505276089586587835715705974691571417275861158783148375450583040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-3663589253395847429114835782433942166082551835390082368759069671553010080153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (1149124689820429158073339988075450885501006194312765614850874122760223719424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-338167249231624513195317138924263479820976079101906364695364081005897973760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (93005065354324017772533539794771792603801274034725463895503244590317568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-23799302408844250902856248680421718918297573101690268124750288073732915200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (5637535827925111900460815285642781080561703543448187088496320627867648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-1228883611700782705333189388551865948085736209588523517119023095480320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (244798274940934882911320810361404639855222856352109107407968062668800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-44196127418038664077669855795035063200057752384338858029455769600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (7159451005940171823615560673771602019131861900886847123819069440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-1027793757312625472367618623827889557746202986492282388715929600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (128715146266386775405922959537440828474474184206423408246784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-13775328847506349677081949556398139298579458380054617128960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (1224882698938102303882760206339190827043600335309373440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-86872924718899992350401406214596733840029738233495552000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (4607326821777963211241874103699304239659872031866880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (-162420787429938234464432943323352546520356565811200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q; (2854495385411919762116571938898990272765493248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#1)%Q].
Definition pb4cwin_litA_n38 : Z := (29749551099471504844052923064016943761511487113454279488393134980085710771552961255264883676794504290454963160124480483516172614363801802640807376411864115045417583709199152123809600897024000)%Z.
Definition pb4cwin_litB_n38 : Z := (-9469576224491639341677931855679882324987909261251650095503606847342559832284029001372998724035201155925879783145583608518591067094005350722958145018540737125785899816051815818946490217600000)%Z.

(* Remainder-state certificates: each bridges one block boundary via an
   8-step pb4cwin_rem evaluation against the next block state literal. *)
Example pb4cwin_remcertA_n38_i1 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              (planb4_g1_shp 38))
       pb4cwin_state_n38_i1.
Proof.
  apply zzId_from_eq.
  rw_zz (fst pb4cwin_shp_hom_pair).
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i1).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i1.

Example pb4cwin_remcertA_n38_i2 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i1)
       pb4cwin_state_n38_i2.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i2).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i2.

Example pb4cwin_remcertA_n38_i3 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i2)
       pb4cwin_state_n38_i3.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i3).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i3.

Example pb4cwin_remcertA_n38_i4 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i3)
       pb4cwin_state_n38_i4.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i4).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i4.

Example pb4cwin_remcertA_n38_i5 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i4)
       pb4cwin_state_n38_i5.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i5).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i5.

Example pb4cwin_remcertA_n38_i6 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i5)
       pb4cwin_state_n38_i6.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i6).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i6.

Example pb4cwin_remcertA_n38_i7 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i6)
       pb4cwin_state_n38_i7.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i7).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i7.

Example pb4cwin_remcertA_n38_i8 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i7)
       pb4cwin_state_n38_i8.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i8).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i8.

Example pb4cwin_remcertA_n38_i9 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i8)
       pb4cwin_state_n38_i9.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i9).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i9.

Example pb4cwin_remcertA_n38_i10 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i9)
       pb4cwin_state_n38_i10.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i10).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i10.

Example pb4cwin_remcertA_n38_i11 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i10)
       pb4cwin_state_n38_i11.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i11).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i11.

Example pb4cwin_remcertA_n38_i12 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i11)
       pb4cwin_state_n38_i12.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i12).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i12.

Example pb4cwin_remcertA_n38_i13 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i12)
       pb4cwin_state_n38_i13.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i13).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i13.

Example pb4cwin_remcertA_n38_i14 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_state_n38_i13)
       pb4cwin_state_n38_i14.
Proof.
  apply zzId_from_eq.
  set (d := planb4_g1_denw 38).
  vm_cast_no_check (eq_refl pb4cwin_state_n38_i14).
Defined.
Print Assumptions pb4cwin_remcertA_n38_i14.

(* poleA channel: assemble the chain tail from the 15 block certificates. *)
Lemma pb4cwin_poleAeq_n38 :
  zzId (planb4_g1_poleA 38) pb4cwin_lit_poleA_n38.
Proof.
  apply zzId_from_eq.
  unfold planb4_g1_poleA.
  unfold planb4_g1_laur.
  change ((3 * 38 + 1)%nat) with ((8 + 107)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 107%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (planb4_g1_shp 38)).
  assert (Hs0 : pb4cwin_state_n38_i0 = planb4_g1_shp 38) by (unfold pb4cwin_state_n38_i0; reflexivity).
  rewrite <- Hs0.
  rw_seg pb4cwin_segA_n38_i0.
  rewrite Hs0. clear Hs0.
  change 107%nat with ((8 + 99)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 99%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat (planb4_g1_shp 38))).
  rw_zz pb4cwin_remcertA_n38_i1.
  rw_seg pb4cwin_segA_n38_i1.
  change 99%nat with ((8 + 91)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 91%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i1)).
  rw_zz pb4cwin_remcertA_n38_i2.
  rw_seg pb4cwin_segA_n38_i2.
  change 91%nat with ((8 + 83)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 83%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i2)).
  rw_zz pb4cwin_remcertA_n38_i3.
  rw_seg pb4cwin_segA_n38_i3.
  change 83%nat with ((8 + 75)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 75%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i3)).
  rw_zz pb4cwin_remcertA_n38_i4.
  rw_seg pb4cwin_segA_n38_i4.
  change 75%nat with ((8 + 67)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 67%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i4)).
  rw_zz pb4cwin_remcertA_n38_i5.
  rw_seg pb4cwin_segA_n38_i5.
  change 67%nat with ((8 + 59)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 59%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i5)).
  rw_zz pb4cwin_remcertA_n38_i6.
  rw_seg pb4cwin_segA_n38_i6.
  change 59%nat with ((8 + 51)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 51%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i6)).
  rw_zz pb4cwin_remcertA_n38_i7.
  rw_seg pb4cwin_segA_n38_i7.
  change 51%nat with ((8 + 43)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 43%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i7)).
  rw_zz pb4cwin_remcertA_n38_i8.
  rw_seg pb4cwin_segA_n38_i8.
  change 43%nat with ((8 + 35)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 35%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i8)).
  rw_zz pb4cwin_remcertA_n38_i9.
  rw_seg pb4cwin_segA_n38_i9.
  change (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 35%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_state_n38_i9))
    with (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (8 + 27)%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_state_n38_i9)).
  rw_zz (pb4cwin_laur_go_split 8%nat 27%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i9)).
  rw_zz pb4cwin_remcertA_n38_i10.
  rw_seg pb4cwin_segA_n38_i10.
  change (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 27%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_state_n38_i10))
    with (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (8 + 19)%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_state_n38_i10)).
  rw_zz (pb4cwin_laur_go_split 8%nat 19%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i10)).
  rw_zz pb4cwin_remcertA_n38_i11.
  rw_seg pb4cwin_segA_n38_i11.
  change (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 19%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_state_n38_i11))
    with (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (8 + 11)%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_state_n38_i11)).
  rw_zz (pb4cwin_laur_go_split 8%nat 11%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i11)).
  rw_zz pb4cwin_remcertA_n38_i12.
  rw_seg pb4cwin_segA_n38_i12.
  change (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 11%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_state_n38_i12))
    with (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (8 + 3)%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_state_n38_i12)).
  rw_zz (pb4cwin_laur_go_split 8%nat 3%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_state_n38_i12)).
  rw_zz pb4cwin_remcertA_n38_i13.
  rw_seg pb4cwin_segA_n38_i13.
  rw_zz pb4cwin_remcertA_n38_i14.
  rw_seg pb4cwin_segA_n38_i14.
  match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end.
Defined.
Print Assumptions pb4cwin_poleAeq_n38.
Lemma pb4cwin_build_poleA_n38 :
  zzId (plq_eqb (planb4_g1_poleA 38) pb4cwin_lit_poleA_n38) true.
Proof.
  apply zzId_from_eq.
  rw_zz pb4cwin_poleAeq_n38.
  match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end.
Defined.
Print Assumptions pb4cwin_build_poleA_n38.

(* Remainder-state certificates: each bridges one block boundary via an
   8-step pb4cwin_rem evaluation against the next block state literal. *)
Example pb4cwin_remcertB_n38_i1 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              (planb4_g1_shm 38))
       pb4cwin_stateB_n38_i1.
Proof.
  apply zzId_from_eq.
  rw_zz (snd pb4cwin_shp_hom_pair).
  rw_zz pb4cwin_remcertA_n38_i1.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i1).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i1.

Example pb4cwin_remcertB_n38_i2 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i1)
       pb4cwin_stateB_n38_i2.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i1 = pb4cwin_state_n38_i1)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i1).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i2.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i2).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i2.

Example pb4cwin_remcertB_n38_i3 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i2)
       pb4cwin_stateB_n38_i3.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i2 = pb4cwin_state_n38_i2)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i2).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i3.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i3).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i3.

Example pb4cwin_remcertB_n38_i4 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i3)
       pb4cwin_stateB_n38_i4.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i3 = pb4cwin_state_n38_i3)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i3).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i4.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i4).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i4.

Example pb4cwin_remcertB_n38_i5 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i4)
       pb4cwin_stateB_n38_i5.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i4 = pb4cwin_state_n38_i4)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i4).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i5.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i5).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i5.

Example pb4cwin_remcertB_n38_i6 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i5)
       pb4cwin_stateB_n38_i6.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i5 = pb4cwin_state_n38_i5)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i5).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i6.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i6).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i6.

Example pb4cwin_remcertB_n38_i7 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i6)
       pb4cwin_stateB_n38_i7.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i6 = pb4cwin_state_n38_i6)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i6).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i7.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i7).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i7.

Example pb4cwin_remcertB_n38_i8 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i7)
       pb4cwin_stateB_n38_i8.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i7 = pb4cwin_state_n38_i7)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i7).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i8.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i8).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i8.

Example pb4cwin_remcertB_n38_i9 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i8)
       pb4cwin_stateB_n38_i9.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i8 = pb4cwin_state_n38_i8)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i8).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i9.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i9).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i9.

Example pb4cwin_remcertB_n38_i10 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i9)
       pb4cwin_stateB_n38_i10.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i9 = pb4cwin_state_n38_i9)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i9).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i10.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i10).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i10.

Example pb4cwin_remcertB_n38_i11 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i10)
       pb4cwin_stateB_n38_i11.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i10 = pb4cwin_state_n38_i10)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i10).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i11.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i11).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i11.

Example pb4cwin_remcertB_n38_i12 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i11)
       pb4cwin_stateB_n38_i12.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i11 = pb4cwin_state_n38_i11)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i11).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i12.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i12).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i12.

Example pb4cwin_remcertB_n38_i13 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i12)
       pb4cwin_stateB_n38_i13.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i12 = pb4cwin_state_n38_i12)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i12).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i13.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i13).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i13.

Example pb4cwin_remcertB_n38_i14 :
  zzId (pb4cwin_rem (planb4_g1_denw 38)
              (hd 0%Q (planb4_g1_denw 38)) 8%nat
              pb4cwin_stateB_n38_i13)
       pb4cwin_stateB_n38_i14.
Proof.
  apply zzId_from_eq.
  assert (Hs : pb4cwin_stateB_n38_i13 = pb4cwin_state_n38_i13)
    by vm_cast_no_check (eq_refl pb4cwin_state_n38_i13).
  rewrite Hs.
  rw_zz pb4cwin_remcertA_n38_i14.
  vm_cast_no_check (eq_refl pb4cwin_stateB_n38_i14).
Defined.
Print Assumptions pb4cwin_remcertB_n38_i14.

(* poleB channel: assemble the chain tail from the 15 block certificates. *)
Lemma pb4cwin_poleBeq_n38 :
  zzId (planb4_g1_poleB 38) pb4cwin_lit_poleB_n38.
Proof.
  apply zzId_from_eq.
  unfold planb4_g1_poleB.
  unfold planb4_g1_laur.
  change ((3 * 38 + 1)%nat) with ((8 + 107)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 107%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (planb4_g1_shm 38)).
  assert (Hs0 : pb4cwin_stateB_n38_i0 = planb4_g1_shm 38) by (unfold pb4cwin_stateB_n38_i0; reflexivity).
  rewrite <- Hs0.
  rw_seg pb4cwin_segB_n38_i0.
  rewrite Hs0. clear Hs0.
  change 107%nat with ((8 + 99)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 99%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat (planb4_g1_shm 38))).
  rw_zz pb4cwin_remcertB_n38_i1.
  rw_seg pb4cwin_segB_n38_i1.
  change 99%nat with ((8 + 91)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 91%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i1)).
  rw_zz pb4cwin_remcertB_n38_i2.
  rw_seg pb4cwin_segB_n38_i2.
  change 91%nat with ((8 + 83)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 83%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i2)).
  rw_zz pb4cwin_remcertB_n38_i3.
  rw_seg pb4cwin_segB_n38_i3.
  change 83%nat with ((8 + 75)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 75%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i3)).
  rw_zz pb4cwin_remcertB_n38_i4.
  rw_seg pb4cwin_segB_n38_i4.
  change 75%nat with ((8 + 67)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 67%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i4)).
  rw_zz pb4cwin_remcertB_n38_i5.
  rw_seg pb4cwin_segB_n38_i5.
  change 67%nat with ((8 + 59)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 59%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i5)).
  rw_zz pb4cwin_remcertB_n38_i6.
  rw_seg pb4cwin_segB_n38_i6.
  change 59%nat with ((8 + 51)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 51%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i6)).
  rw_zz pb4cwin_remcertB_n38_i7.
  rw_seg pb4cwin_segB_n38_i7.
  change 51%nat with ((8 + 43)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 43%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i7)).
  rw_zz pb4cwin_remcertB_n38_i8.
  rw_seg pb4cwin_segB_n38_i8.
  change 43%nat with ((8 + 35)%nat).
  rw_zz (pb4cwin_laur_go_split 8%nat 35%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i8)).
  rw_zz pb4cwin_remcertB_n38_i9.
  rw_seg pb4cwin_segB_n38_i9.
  change (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 35%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_stateB_n38_i9))
    with (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (8 + 27)%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_stateB_n38_i9)).
  rw_zz (pb4cwin_laur_go_split 8%nat 27%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i9)).
  rw_zz pb4cwin_remcertB_n38_i10.
  rw_seg pb4cwin_segB_n38_i10.
  change (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 27%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_stateB_n38_i10))
    with (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (8 + 19)%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_stateB_n38_i10)).
  rw_zz (pb4cwin_laur_go_split 8%nat 19%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i10)).
  rw_zz pb4cwin_remcertB_n38_i11.
  rw_seg pb4cwin_segB_n38_i11.
  change (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 19%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_stateB_n38_i11))
    with (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (8 + 11)%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_stateB_n38_i11)).
  rw_zz (pb4cwin_laur_go_split 8%nat 11%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i11)).
  rw_zz pb4cwin_remcertB_n38_i12.
  rw_seg pb4cwin_segB_n38_i12.
  change (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 11%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_stateB_n38_i12))
    with (planb4_g1_laur_go (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) (8 + 3)%nat
             (pb4cwin_rem (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38)) 8%nat pb4cwin_stateB_n38_i12)).
  rw_zz (pb4cwin_laur_go_split 8%nat 3%nat (planb4_g1_denw 38) (hd 0%Q (planb4_g1_denw 38))
               (pb4cwin_rem ((planb4_g1_denw 38)) ((hd 0%Q (planb4_g1_denw 38))) 8%nat pb4cwin_stateB_n38_i12)).
  rw_zz pb4cwin_remcertB_n38_i13.
  rw_seg pb4cwin_segB_n38_i13.
  rw_zz pb4cwin_remcertB_n38_i14.
  rw_seg pb4cwin_segB_n38_i14.
  match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end.
Defined.
Print Assumptions pb4cwin_poleBeq_n38.
Lemma pb4cwin_build_poleB_n38 :
  zzId (plq_eqb (planb4_g1_poleB 38) pb4cwin_lit_poleB_n38) true.
Proof.
  apply zzId_from_eq.
  rw_zz pb4cwin_poleBeq_n38.
  match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end.
Defined.
Print Assumptions pb4cwin_build_poleB_n38.
Lemma pb4cwin_abqAeq_n38 :
  zzId (planb4_abqA 38) (inject_Z pb4cwin_litA_n38).
Proof.
  apply zzId_from_eq.
  unfold planb4_abqA.
  unfold planb4_rs.
  rw_zz pb4cwin_poleAeq_n38.
  rw_zz pb4cwin_poleBeq_n38.
  match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end.
Defined.
Print Assumptions pb4cwin_abqAeq_n38.
Lemma pb4cwin_build_abqA_n38 :
  zzId (Qeq_bool (planb4_abqA 38) (inject_Z pb4cwin_litA_n38)) true.
Proof.
  apply zzId_from_eq.
  rw_zz pb4cwin_abqAeq_n38.
  match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end.
Defined.
Print Assumptions pb4cwin_build_abqA_n38.
Lemma pb4cwin_abqBeq_n38 :
  zzId (planb4_abqB 38) (inject_Z pb4cwin_litB_n38).
Proof.
  apply zzId_from_eq.
  unfold planb4_abqB.
  unfold planb4_ss.
  rw_zz pb4cwin_poleAeq_n38.
  rw_zz pb4cwin_poleBeq_n38.
  match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end.
Defined.
Print Assumptions pb4cwin_abqBeq_n38.
Lemma pb4cwin_build_abqB_n38 :
  zzId (Qeq_bool (planb4_abqB 38) (inject_Z pb4cwin_litB_n38)) true.
Proof.
  apply zzId_from_eq.
  rw_zz pb4cwin_abqBeq_n38.
  match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end.
Defined.
Print Assumptions pb4cwin_build_abqB_n38.
(* A channel principal part: per-window Qred certificates over the poleA literal. *)
Definition pb4cwin_fA_n38 : nat -> Q :=
  fun jj => match jj with
           | O => 0%Q
           | S j => (nth (S j) pb4cwin_lit_poleA_n38 0%Q
                     * (((Z.opp (fst (gz_im_neg_frac (mkz 4 2) (S j)))) # 1)
                        / ((snd (gz_im_neg_frac (mkz 4 2) (S j))) # 1))%Q
                     / (Z.of_nat (S j) # 1)%Q)%Q
           end.
Print Assumptions pb4cwin_fA_n38.
Definition pb4cwin_winA_n38_i0 : Q := (-57356005154941015072177961226173599607191890953127801137522384995782344696740774636981557238677872992957114441360083079205320672233107594418741215308352586029989888#21)%Q.
Example pb4cwin_foldsegA_n38_i0 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((0 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i0) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i0.
Definition pb4cwin_winA_n38_i1 : Q := (-167259554034089767846686616675434530981683097100470165927228764864160531003288356834732587796044137263426055658002505056725416710952852427876805880155547174050988032#9009)%Q.
Example pb4cwin_foldsegA_n38_i1 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((8 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i1) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i1.
Definition pb4cwin_winA_n38_i2 : Q := (68452964610907955426072279798763742760243231388496743604061490039966170532692978063290713390510655087782216429960460057778879803999003321190329801560022387722813440#223839)%Q.
Example pb4cwin_foldsegA_n38_i2 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((16 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i2) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i2.
Definition pb4cwin_winA_n38_i3 : Q := (-366663717020682910631789038270431653194190623587587881984011683056401029694367067301018781863425422430842215248032420546256156236200251548023386920280205100580864#245427)%Q.
Example pb4cwin_foldsegA_n38_i3 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((24 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i3) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i3.
Definition pb4cwin_winA_n38_i4 : Q := (405209944711610646390475951865729276422135287052199823284262447836720806307574148269081745356506106544871557423280064039986279182554428125863519303852684738560#191919)%Q.
Example pb4cwin_foldsegA_n38_i4 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((32 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i4) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i4.
Definition pb4cwin_winA_n38_i5 : Q := (-476308047558634717474528003649369624093839555846997662608770099557964195275388019862676147354915683092382400833869792724552800027030369100903194373746851840#745749)%Q.
Example pb4cwin_foldsegA_n38_i5 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((40 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i5) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i5.
Definition pb4cwin_winA_n38_i6 : Q := (-8291753007674145536155687204407144751155617860689072437116982297950033161436176637851195582757097675763338001009441180125757289091264437056531090940887040#170459289)%Q.
Example pb4cwin_foldsegA_n38_i6 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((48 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i6) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i6.
Definition pb4cwin_winA_n38_i7 : Q := (14378071299733320546115413858737197553799446758167156782623335832163186171940265459677853745657595642919199435833163305316087262309063079741314039808#1076103)%Q.
Example pb4cwin_foldsegA_n38_i7 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((56 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i7) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i7.
Definition pb4cwin_winA_n38_i8 : Q := (-114381382086093543301222416350981250802865602430423682420132779389116973975830264439789968650530929529329988802266338160711222547556507582464#357)%Q.
Example pb4cwin_foldsegA_n38_i8 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((64 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i8) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i8.
Definition pb4cwin_winA_n38_i9 : Q := (194651295377281707675608028294091733618401295161758288171415963102583539158415156526138922218745732137179476329723363503474537735166281908224#166777611)%Q.
Example pb4cwin_foldsegA_n38_i9 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((72 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i9) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i9.
Definition pb4cwin_winA_n38_i10 : Q := (-20451457688708861908925296248340564215039550173745461245141600214602721050890987113221962415071139481097162628625068053924259479515299840#40903491699)%Q.
Example pb4cwin_foldsegA_n38_i10 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((80 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i10) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i10.
Definition pb4cwin_winA_n38_i11 : Q := (124262047042015132324440883860775180773233423491834905666207066402540515073858410241072580116123646400165240283924013519432843264#22196257083)%Q.
Example pb4cwin_foldsegA_n38_i11 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((88 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i11) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i11.
Definition pb4cwin_winA_n38_i12 : Q := (1375466969414497176254318836453514168691993489468101500957685208063933233381169022665029583025096017290287028746577772544#7565155227)%Q.
Example pb4cwin_foldsegA_n38_i12 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((96 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i12) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i12.
Definition pb4cwin_winA_n38_i13 : Q := (-3052753558914797038382577176108017629377046821148022298913833421549543757327843774127051285003521615954928730112#68682042429)%Q.
Example pb4cwin_foldsegA_n38_i13 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((104 + t)%nat))
                   8%nat))
       pb4cwin_winA_n38_i13) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i13.
Definition pb4cwin_winA_n38_i14 : Q := (36371115637135652409481152357326211554210010145256535741280676286497733028343600791735500800#6441)%Q.
Example pb4cwin_foldsegA_n38_i14 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n38 ((112 + t)%nat))
                   3%nat))
       pb4cwin_winA_n38_i14) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegA_n38_i14.
(* B channel principal part: per-window Qred certificates over the poleB literal. *)
Definition pb4cwin_fB_n38 : nat -> Q :=
  fun jj => match jj with
           | O => 0%Q
           | S j => (nth (S j) pb4cwin_lit_poleB_n38 0%Q
                     * (((Z.opp (fst (gz_im_neg_frac (mkz 6 2) (S j)))) # 1)
                        / ((snd (gz_im_neg_frac (mkz 6 2) (S j))) # 1))%Q
                     / (Z.of_nat (S j) # 1)%Q)%Q
           end.
Print Assumptions pb4cwin_fB_n38.
Definition pb4cwin_winB_n38_i0 : Q := (-10749955667741369834660043213310915156618597469885296553453314240483501716019253972392817218898026184152383726429478879567504687574990568861947863286205966654111744#7)%Q.
Example pb4cwin_foldsegB_n38_i0 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((0 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i0) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i0.
Definition pb4cwin_winB_n38_i1 : Q := (17664162769461575225402325625734308005611620139460812881327855233366582289157430628399591405159772952146528753356087010474667815510293276424426527931742860446007296#9009)%Q.
Example pb4cwin_foldsegB_n38_i1 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((8 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i1) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i1.
Definition pb4cwin_winB_n38_i2 : Q := (-110351890586443378881538214186586392870886336624364553850820615862764502394670061299056142025659088746489028472430657060546915325635424715296668485485983988449280#74613)%Q.
Example pb4cwin_foldsegB_n38_i2 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((16 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i2) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i2.
Definition pb4cwin_winB_n38_i3 : Q := (95168535375493507346778912953525496768547124640477572276197045709688093966707870698220543573614499947518334877002741062397238246802131724970676830841348292608#245427)%Q.
Example pb4cwin_foldsegB_n38_i3 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((24 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i3) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i3.
Definition pb4cwin_winB_n38_i4 : Q := (-4785409772586239370261667600022041896068573535940290745465034772089234192934056988427981083148396056799060886357254269636653745691608034975866447336570880#162393)%Q.
Example pb4cwin_foldsegB_n38_i4 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((32 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i4) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i4.
Definition pb4cwin_winB_n38_i5 : Q := (276503547226183591605857279400741068369210361206935808106821027921860470865408472075437282488529773234974375668512097285196070905280133617953013760000#745749)%Q.
Example pb4cwin_foldsegB_n38_i5 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((40 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i5) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i5.
Definition pb4cwin_winB_n38_i6 : Q := (40509426361020578388956934059165957013947790485436502837321696751103122323329851169987224231520521511810528688324341103791900670393030052860133376#6313307)%Q.
Example pb4cwin_foldsegB_n38_i6 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((48 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i6) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i6.
Definition pb4cwin_winB_n38_i7 : Q := (-65231556613788276024306889590288401216455614443412795797571929264586615225889012012233974071347496876206342863896706402081645720109383155712#1076103)%Q.
Example pb4cwin_foldsegB_n38_i7 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((56 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i7) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i7.
Definition pb4cwin_winB_n38_i8 : Q := (314540318290932270363851652563659620901892105093056815241315598392251481638553797859910220226529992398396810959306814158601195618304#3927)%Q.
Example pb4cwin_foldsegB_n38_i8 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((64 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i8) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i8.
Definition pb4cwin_winB_n38_i9 : Q := (-216798315000453832821833181929415951872523621454242467120277443144274117794153523507580797527282342925693366087400273158864896000#12829047)%Q.
Example pb4cwin_foldsegB_n38_i9 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((72 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i9) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i9.
Definition pb4cwin_winB_n38_i10 : Q := (16953581364969071113131588413739874295218260575730080852110978782809241591700219165580365121503978858404706012688773812322304#40903491699)%Q.
Example pb4cwin_foldsegB_n38_i10 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((80 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i10) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i10.
Definition pb4cwin_winB_n38_i11 : Q := (-481218215283424418100294051851319936664838829278759883110588060593045804418447814846010918489466786933284530028544#7398752361)%Q.
Example pb4cwin_foldsegB_n38_i11 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((88 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i11) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i11.
Definition pb4cwin_winB_n38_i12 : Q := (-59287161677347387248027770524502899461047240791409337221820043521562959016143331330971414599883067102330880#83216707497)%Q.
Example pb4cwin_foldsegB_n38_i12 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((96 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i12) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i12.
Definition pb4cwin_winB_n38_i13 : Q := (231069867931584113255259403654159061616328434492936219906948419727074430217583160578772001882112#22894014143)%Q.
Example pb4cwin_foldsegB_n38_i13 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((104 + t)%nat))
                   8%nat))
       pb4cwin_winB_n38_i13) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i13.
Definition pb4cwin_winB_n38_i14 : Q := (-168463480467554419113378222875972854710433388433102535926774781445773721600#2147)%Q.
Example pb4cwin_foldsegB_n38_i14 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n38 ((112 + t)%nat))
                   3%nat))
       pb4cwin_winB_n38_i14) true.
Proof. vm_cast_no_check (zzIdR (x := true)). Defined.
Print Assumptions pb4cwin_foldsegB_n38_i14.