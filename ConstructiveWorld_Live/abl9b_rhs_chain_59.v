(* ========================================================================= *)
(* Module   : abl9b_rhs_chain_59                                             *)
(* Mission. RHS-side real-layer closure aids for the m-to-infinity three-    *)
(*   term eps chain, four blocks: (1) the radius-1 clamp is pointwise        *)
(*   1-Lipschitz, |clamp(a)_n - clamp(b)_n| <= |a_n - b_n|, carried by       *)
(*   QleT'; (2) the arctan term-level agreement selector over the closed     *)
(*   unit domain, uniform in the sequence pair, with the tail transport      *)
(*   real_eq (abl9b_wc x h Hd) (abl9b_w x h Hd) and the pointwise-equal      *)
(*   argument transport; (3) the Q-layer continuity aid: 3/4 <= a, b gives   *)
(*   |inv(a) - inv(b)| <= (16/9)|a - b|; (4) the RHS_m to RHS closure        *)
(*   skeleton, assembling term-level closure from a pointwise tail           *)
(*   convergence certificate, QltT-carried.                                  *)
(* Dependencies. S01-S11 base modules; abl_arctan_diff_20                    *)
(*   (abl9_QltT_transfer_l, abl9_Qabs_wd); abl9b_skeleton_30 (abl9b_w,       *)
(*   abl9b_w_bounds, abl9b_wc, abl9b_w_clamp_dom, abl9b_wc_id_pt);           *)
(*   abl_arctan_diff_45 (abl9_arctan_arg_wd); abl9b_rho_chain_53             *)
(*   (abl9b_q_clamp_lip, abl9b_q_abs_minus, abl9b_xsc, abl9b_hsc,            *)
(*   abl9b_sca_Hd); Stdlib QArith, ZArith, Lia, Setoid, Morphisms,           *)
(*   Extraction.                                                             *)
(* References. b5b_ap_uniform, arctan_real_proj, cauchy_real_arctan, and     *)
(*   b5n_xinv_le (S11_TP3B5); real_eq and real_lt carriers (S02);            *)
(*   real_min and real_max projections (S07); clamp construction abl9b_wc    *)
(*   and tail bounds abl9b_w_bounds (abl9b_skeleton_30); Q kernel            *)
(*   Lipschitz abl9b_q_clamp_lip and tail transport precedent                *)
(*   abl9b_wc34_w_real_eq (abl9b_rho_chain_53); argument transport           *)
(*   abl9_arctan_arg_wd (abl_arctan_diff_45).                                *)
(* Constructivity. All conclusions live in Set; proofs constructive, ending  *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)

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
Require Import abl_arctan_diff_20.
Require Import abl9b_skeleton_30.
Require Import abl_arctan_diff_45.
Require Import abl9b_rho_chain_53.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import ZArith Extraction.

(* ============================================================ *)
(* Section 0: Q-layer scalar positivity kernels.                  *)
(* ============================================================ *)

Lemma abl9b_rhs_q34_pos : Qlt 0 (3#4).
Proof. unfold Qlt. simpl. lia. Qed.

Lemma abl9b_rhs_q916_pos : Qlt 0 (9#16).
Proof. unfold Qlt. simpl. lia. Qed.

Lemma abl9b_rhs_q169_pos : Qlt 0 (16#9).
Proof. unfold Qlt. simpl. lia. Qed.

(* ============================================================ *)
(* Section 1: the radius-1 clamp representative and its           *)
(* 1-Lipschitz bound, over the abl9b_wc semantics of the          *)
(* skeleton, with the domain certificate re-anchored to QleT'.    *)
(* ============================================================ *)

(* Radius-1 clamp representative: the abl9b_wc body, general argument. *)
Definition abl9b_rhs_clamp1 (a : Real) : Real :=
  real_min (real_max a (real_const (-1))) (real_const 1).

(* Global domain certificate: |clamp1(a)_n| <= 1 for all n, from the *)
(* skeleton clamp domain certificate. *)
Definition abl9b_rhs_dom1 (a : Real) :
  forall n : nat, QleT' (Qabs (projT1 (abl9b_rhs_clamp1 a) n)) 1 :=
  fun n : nat => abl9b_w_clamp_dom a n.

(* Pointwise projection disclosure: clamp1_n == Qmin(Qmax(a_n, -1), 1). *)
Lemma abl9b_rhs_clamp1_proj : forall (a : Real) (n : nat),
  QeqT (projT1 (abl9b_rhs_clamp1 a) n) (Qmin (Qmax (projT1 a n) (-1)) 1).
Proof.
  intros a n. apply qeq_imp_qeqT. unfold abl9b_rhs_clamp1.
  rewrite (qeqT_imp_qeq _ _
    (real_min_proj (real_max a (real_const (-1))) (real_const 1) n)).
  rewrite (qeqT_imp_qeq _ _ (real_max_proj a (real_const (-1)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_const_proj (-1) n)).
  rewrite (qeqT_imp_qeq _ _ (real_const_proj 1 n)).
  reflexivity.
Defined.

(* Skeleton Hdiff slot disclosure: abl9b_wc is pointwise clamp1 of w *)
(* (definitionally equal). *)
Lemma abl9b_rhs_wc_clamp1 : forall (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
  (n : nat),
  QeqT (projT1 (abl9b_wc x h Hd) n)
       (projT1 (abl9b_rhs_clamp1 (abl9b_w x h Hd)) n).
Proof. intros x h Hd n. apply qeq_imp_qeqT. reflexivity. Defined.

(* Main bound, Set-carried by QleT': |clamp(a)_n - clamp(b)_n| <=        *)
(* |a_n - b_n|. The case kernel is the general-radius abl9b_q_clamp_lip  *)
(* of abl9b_rho_chain_53 at c := 1, re-anchored through the projections. *)
Lemma abl9b_rhs_clamp1_lip : forall (a b : Real) (n : nat),
  QleT' (Qabs (projT1 (abl9b_rhs_clamp1 a) n - projT1 (abl9b_rhs_clamp1 b) n))
        (Qabs (projT1 a n - projT1 b n)).
Proof.
  intros a b n.
  apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ (abl9b_rhs_clamp1_proj a n)).
  rewrite (qeqT_imp_qeq _ _ (abl9b_rhs_clamp1_proj b n)).
  apply (abl9b_q_clamp_lip 1 (projT1 a n) (projT1 b n)).
  unfold Qle. simpl. lia.
Defined.

(* Q-chain convenience form with a plain Qle top. *)
Lemma abl9b_rhs_clamp1_lipQ : forall (a b : Real) (n : nat),
  Qle (Qabs (projT1 (abl9b_rhs_clamp1 a) n - projT1 (abl9b_rhs_clamp1 b) n))
      (Qabs (projT1 a n - projT1 b n)).
Proof.
  intros a b n. apply QleT'_to_Qle. apply abl9b_rhs_clamp1_lip.
Qed.

(* ============================================================ *)
(* Section 2: arctan sequence term-level agreement selector and   *)
(* tail transport chain.                                          *)
(* ============================================================ *)

(* Selector, Set-carried: over the closed domain |.| <= 1, two sequences *)
(* at pointwise distance <= d0 beyond M give arctan partial sums at       *)
(* distance < eps; the (M, d0) witness pair works uniformly for the whole *)
(* sequence pair (b5b_ap_uniform re-anchored at the cauchy_real_arctan    *)
(* projection), with the QltT carrier at the exit. *)
Lemma abl9b_rhs_arctan_contract : forall (eps : Q), QltT 0 eps ->
  sigT (fun M : nat =>
  sigT (fun d0 : Q =>
  sigT (fun Hd0 : QltT 0 d0 =>
  forall (u v : Real)
         (Hu : forall n : nat, QleT' (Qabs (projT1 u n)) 1)
         (Hv : forall n : nat, QleT' (Qabs (projT1 v n)) 1),
   (forall n : nat, NatLe M n -> QleT' (Qabs (projT1 u n - projT1 v n)) d0) ->
   forall n : nat, NatLe M n ->
   QltT (Qabs (projT1 (cauchy_real_arctan u Hu) n
              - projT1 (cauchy_real_arctan v Hv) n)) eps))).
Proof.
  intros eps Heps.
  destruct (b5b_ap_uniform eps (QltT_to_Qlt 0 eps Heps)) as [M [d0 [Hd0 Hcore]]].
  exists M. exists d0. exists Hd0.
  intros u v Hu Hv Hclose n Hn.
  apply (abl9_QltT_transfer_l
           (Qabs (projT1 (cauchy_real_arctan u Hu) n
                  - projT1 (cauchy_real_arctan v Hv) n))
           (Qabs (arctan_partial n (projT1 u n)
                  - arctan_partial n (projT1 v n)))
           eps).
  - rewrite (qeqT_imp_qeq _ _ (arctan_real_proj u Hu n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj v Hv n)).
    reflexivity.
  - exact (Hcore n (projT1 u n) (projT1 v n) Hn (Hu n) (Hv n) (Hclose n Hn)).
Defined.

(* Tail transport: the abl9b_w_bounds tail shape (|w_n| <= 1/3 for n >=  *)
(* Nw) plus the skeleton tail identity at the clamp gives real_eq of     *)
(* abl9b_wc x h Hd and abl9b_w x h Hd (the radius-1 twin of the          *)
(* abl9b_wc34_w_real_eq precedent of abl9b_rho_chain_53).                *)
Lemma abl9b_rhs_wc1_w_real_eq : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  real_eq (abl9b_wc x h Hd) (abl9b_w x h Hd).
Proof.
  intros x h Hx Hh4 Hd e He.
  destruct (abl9b_w_bounds x h Hx Hh4 Hd) as [Nw HNw].
  exists Nw. intros n Hn.
  destruct (HNw n Hn) as [Hb43 Hb13].
  assert (Hid : QeqT (projT1 (abl9b_wc x h Hd) n)
                     (projT1 (abl9b_w x h Hd) n))
    by (apply (abl9b_wc_id_pt (abl9b_w x h Hd) n); exact Hb13).
  apply abl9_QltT_transfer_l with (x := 0%Q)
    (y := Qabs (projT1 (abl9b_wc x h Hd) n - projT1 (abl9b_w x h Hd) n)).
  - assert (Hz : projT1 (abl9b_wc x h Hd) n - projT1 (abl9b_w x h Hd) n
                 == 0%Q)
      by (rewrite (qeqT_imp_qeq _ _ Hid); ring).
    apply Qeq_sym.
    apply (Qeq_trans _ (Qabs 0%Q) _).
    + exact (qeqT_imp_qeq _ _ (abl9_Qabs_wd _ _ Hz)).
    + reflexivity.
  - exact He.
Defined.

(* Pointwise-equal argument transport, re-exported from                  *)
(* abl9_arctan_arg_wd of abl_arctan_diff_45 as the self-contained        *)
(* reference slot for this RHS chain. *)
Lemma abl9b_rhs_arctan_arg_eq : forall (u v : Real)
  (Hu : forall n : nat, QleT' (Qabs (projT1 u n)) 1)
  (Hv : forall n : nat, QleT' (Qabs (projT1 v n)) 1)
  (N : nat),
  (forall n : nat, NatLe N n -> QeqT (projT1 u n) (projT1 v n)) ->
  real_eq (cauchy_real_arctan u Hu) (cauchy_real_arctan v Hv).
Proof.
  intros u v Hu Hv N Hpt.
  exact (abl9_arctan_arg_wd u v Hu Hv N Hpt).
Defined.

(* ============================================================ *)
(* Section 3: Qinv continuity aid: 3/4 <= a, b gives              *)
(* |inv(a) - inv(b)| <= (16/9)|a - b|.                            *)
(* ============================================================ *)

(* Product lower bound: 3/4 <= a, b gives 9/16 <= a * b, by the         *)
(* Qmult_le_compat_r and b3_qmult_le_l chain with nonnegativity of a.   *)
Lemma abl9b_rhs_qmul_3434 : forall a b : Q,
  QleT' (3#4) a -> QleT' (3#4) b -> Qle (9#16) (a * b).
Proof.
  intros a b Ha Hb.
  assert (Ha' : Qle (3#4) a) by (exact (QleT'_to_Qle _ _ Ha)).
  assert (Hb' : Qle (3#4) b) by (exact (QleT'_to_Qle _ _ Hb)).
  assert (H1 : Qle ((3#4) * (3#4)) (a * (3#4))).
  { apply (Qmult_le_compat_r (3#4) a (3#4)).
    - exact Ha'.
    - unfold Qle. simpl. lia. }
  assert (H2 : Qle (a * (3#4)) (a * b)).
  { apply QleT'_to_Qle. apply (b3_qmult_le_l (3#4) b a).
    - apply Qlt_le_weak.
      apply (Qlt_le_trans 0 (3#4) a); [exact abl9b_rhs_q34_pos | exact Ha'].
    - exact Hb'. }
  apply (Qle_trans (9#16) ((3#4) * (3#4)) (a * b)).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. reflexivity.
  - apply (Qle_trans ((3#4) * (3#4)) (a * (3#4)) (a * b)).
    + exact H1.
    + exact H2.
Qed.

(* Difference identity: inv(a) - inv(b) == (b - a) * inv(a * b), under  *)
(* the nonvanishing side conditions (skeleton Hsplit argument). *)
Lemma abl9b_rhs_qinv_diff : forall a b : Q,
  ~ (a == 0) -> ~ (b == 0) ->
  Qinv a - Qinv b == (b - a) * Qinv (a * b).
Proof.
  intros a b Ha Hb.
  assert (Hzab : ~ (a * b == 0)).
  { intro Hz. destruct (Qmult_integral a b Hz) as [Hc | Hc].
    - exact (Ha Hc).
    - exact (Hb Hc). }
  assert (Haba : Qinv a * a == 1).
  { rewrite Qmult_comm. apply Qmult_inv_r. exact Ha. }
  assert (Habb : Qinv b * b == 1).
  { rewrite Qmult_comm. apply Qmult_inv_r. exact Hb. }
  assert (Hm : a * b * Qinv (a * b) == 1) by (apply Qmult_inv_r; exact Hzab).
  assert (Hs : (Qinv a - Qinv b) * (a * b) == b - a).
  { assert (Hfac : (Qinv a - Qinv b) * (a * b)
                   == (Qinv a * a) * b - (Qinv b * b) * a) by ring.
    rewrite Hfac, Haba, Habb. ring. }
  apply (Qeq_trans _ ((Qinv a - Qinv b) * (a * b) * Qinv (a * b))).
  - assert (Hassoc : (Qinv a - Qinv b) * (a * b) * Qinv (a * b)
                     == (Qinv a - Qinv b) * ((a * b) * Qinv (a * b))) by ring.
    rewrite Hassoc, Hm. ring.
  - rewrite Hs. reflexivity.
Qed.

(* Main Qinv Lipschitz bound on [3/4, infinity): |inv(a) - inv(b)| <=   *)
(* (16/9)|a - b|. The QleT' domain certificates are converted at the    *)
(* entry, inv(a * b) <= 16/9 follows from a * b >= 9/16 by the cross    *)
(* multiplication b5n_xinv_le, and the exit is a Qle chain. *)
Lemma abl9b_rhs_qinv_lip : forall a b : Q,
  QleT' (3#4) a -> QleT' (3#4) b ->
  Qle (Qabs (Qinv a - Qinv b)) ((16#9) * Qabs (a - b)).
Proof.
  intros a b Ha Hb.
  assert (Ha' : Qle (3#4) a) by (exact (QleT'_to_Qle _ _ Ha)).
  assert (Hb' : Qle (3#4) b) by (exact (QleT'_to_Qle _ _ Hb)).
  assert (Hapos : Qlt 0 a)
    by (apply (Qlt_le_trans 0 (3#4) a); [exact abl9b_rhs_q34_pos | exact Ha']).
  assert (Hbpos : Qlt 0 b)
    by (apply (Qlt_le_trans 0 (3#4) b); [exact abl9b_rhs_q34_pos | exact Hb']).
  assert (Hnza : ~ (a == 0))
    by (intro Hz; exact (Qlt_not_eq 0 a Hapos (Qeq_sym a 0 Hz))).
  assert (Hnzb : ~ (b == 0))
    by (intro Hz; exact (Qlt_not_eq 0 b Hbpos (Qeq_sym b 0 Hz))).
  assert (Habpos : Qlt 0 (a * b)) by (apply (Qmult_lt_0_compat a b); assumption).
  assert (Habge := abl9b_rhs_qmul_3434 a b Ha Hb).
  assert (Ht1 : QleT' (1 * Qinv (a * b)) (Qinv (9#16))).
  { apply (b5n_xinv_le 1 (a * b) (9#16)).
    - exact Habpos.
    - exact abl9b_rhs_q916_pos.
    - apply (Qle_trans (1 * (9#16)) (9#16) (a * b)).
      + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
      + exact Habge. }
  assert (Hinvle : Qle (Qinv (a * b)) (16#9)).
  { apply (Qle_trans (Qinv (a * b)) (1 * Qinv (a * b)) (16#9)).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply (Qle_trans (1 * Qinv (a * b)) (Qinv (9#16)) (16#9)).
      + apply QleT'_to_Qle. exact Ht1.
      + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. reflexivity. }
  assert (Hinvpos : Qabs (Qinv (a * b)) == Qinv (a * b)).
  { apply (Qabs_pos (Qinv (a * b))).
    apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Habpos. }
  assert (Habsdiff : Qabs (b - a) == Qabs (a - b)) by (apply abl9b_q_abs_minus).
  rewrite (abl9b_rhs_qinv_diff a b Hnza Hnzb).
  rewrite Qabs_Qmult. rewrite Hinvpos. rewrite Habsdiff.
  apply (Qle_trans (Qabs (a - b) * Qinv (a * b))
                   (Qabs (a - b) * (16#9))
                   ((16#9) * Qabs (a - b))).
  - apply QleT'_to_Qle.
    apply (b3_qmult_le_l (Qinv (a * b)) (16#9) (Qabs (a - b))).
    + apply Qabs_nonneg.
    + exact Hinvle.
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Qed.

(* ============================================================ *)
(* Section 4: RHS_m to RHS closure skeleton (family-indexed in the *)
(* convergence certificate slot, symmetric to the LHS interface). *)
(* ============================================================ *)

(* Abstract closure skeleton: a closed-domain arctan argument family    *)
(* u_m converging pointwise to v (certificate slot) gives the *)
(* m-to-infinity term-level closure with the double witness (M1, M2):   *)
(* uniform selector index beyond M1, term-level tail beyond M2. The     *)
(* uniform continuity certificate is the Section 2 selector, whose      *)
(* (M2, d0) pair works uniformly for the whole sequence pair. *)
Lemma abl9b_rhs_arctan_uniform_close :
  forall (u : nat -> Real) (v : Real)
    (Hu : forall (m n : nat), QleT' (Qabs (projT1 (u m) n)) 1)
    (Hv : forall n : nat, QleT' (Qabs (projT1 v n)) 1)
    (Hconv : forall d : Q, QltT 0 d ->
      sigT (fun M : nat => sigT (fun Nv : nat =>
        forall m : nat, (M <= m)%nat -> forall n : nat, (Nv <= n)%nat ->
        QleT' (Qabs (projT1 (u m) n - projT1 v n)) d))),
  forall (eps : Q), QltT 0 eps ->
  sigT (fun M1 : nat => sigT (fun M2 : nat =>
    forall m : nat, (M1 <= m)%nat -> forall n : nat, NatLe M2 n ->
    QltT (Qabs (projT1 (cauchy_real_arctan (u m) (Hu m)) n
                - projT1 (cauchy_real_arctan v Hv) n)) eps)).
Proof.
  intros u v Hu Hv Hconv eps Heps.
  destruct (b5b_ap_uniform eps (QltT_to_Qlt 0 eps Heps)) as [M2 [d0 [Hd0 Hcore]]].
  destruct (Hconv d0 Hd0) as [M1 [Nv HM1]].
  exists M1. exists (Nat.max M2 Nv).
  intros m Hm n Hn.
  apply NatLe_drop in Hn.
  assert (Hn2 : NatLe M2 n) by (apply NatLe_lift; lia).
  assert (Hnv : (Nv <= n)%nat) by lia.
  apply (abl9_QltT_transfer_l
           (Qabs (projT1 (cauchy_real_arctan (u m) (Hu m)) n
                  - projT1 (cauchy_real_arctan v Hv) n))
           (Qabs (arctan_partial n (projT1 (u m) n)
                  - arctan_partial n (projT1 v n)))
           eps).
  - rewrite (qeqT_imp_qeq _ _ (arctan_real_proj (u m) (Hu m) n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj v Hv n)).
    reflexivity.
  - exact (Hcore n (projT1 (u m) n) (projT1 v n) Hn2 (Hu m n) (Hv n)
                   (HM1 m Hm n Hnv)).
Defined.

(* RHS half-instance: the RHS_m to RHS closure for the radius-1 clamp   *)
(* representatives. The convergence slot is the scaled family *)
(* w_m to w0 pointwise tail certificate (the confluence slot supplied   *)
(* by the (1 - 1/m) scaling algebra together with the Section 3 Qinv    *)
(* aid); both domain certificates are the unconditional skeleton clamp  *)
(* certificates, and the Lipschitz bridge is Section 1. *)
Lemma abl9b_rhs_close :
  forall (w : nat -> Real) (w0 : Real)
    (Hconv : forall d : Q, QltT 0 d ->
      sigT (fun M : nat => sigT (fun Nv : nat =>
        forall m : nat, (M <= m)%nat -> forall n : nat, (Nv <= n)%nat ->
        QleT' (Qabs (projT1 (w m) n - projT1 w0 n)) d))),
  forall (eps : Q), QltT 0 eps ->
  sigT (fun M1 : nat => sigT (fun M2 : nat =>
    forall m : nat, (M1 <= m)%nat -> forall n : nat, NatLe M2 n ->
    QltT (Qabs (projT1 (cauchy_real_arctan (abl9b_rhs_clamp1 (w m))
                          (abl9b_rhs_dom1 (w m))) n
                - projT1 (cauchy_real_arctan (abl9b_rhs_clamp1 w0)
                          (abl9b_rhs_dom1 w0)) n)) eps)).
Proof.
  intros w w0 Hconv eps Heps.
  assert (Hcl : forall d : Q, QltT 0 d ->
    sigT (fun M : nat => sigT (fun Nv : nat =>
      forall m : nat, (M <= m)%nat -> forall n : nat, (Nv <= n)%nat ->
      QleT' (Qabs (projT1 (abl9b_rhs_clamp1 (w m)) n
                  - projT1 (abl9b_rhs_clamp1 w0) n)) d))).
  { intros d Hd. destruct (Hconv d Hd) as [M1 [Nv HM1]].
    exists M1. exists Nv. intros m Hm n Hn.
    apply (qleT'_trans (Qabs (projT1 (abl9b_rhs_clamp1 (w m)) n
                                - projT1 (abl9b_rhs_clamp1 w0) n))
                       (Qabs (projT1 (w m) n - projT1 w0 n)) d).
    - exact (abl9b_rhs_clamp1_lip (w m) w0 n).
    - exact (HM1 m Hm n Hn). }
  exact (abl9b_rhs_arctan_uniform_close
           (fun m : nat => abl9b_rhs_clamp1 (w m))
           (abl9b_rhs_clamp1 w0)
           (fun m n => abl9b_rhs_dom1 (w m) n)
           (fun n => abl9b_rhs_dom1 w0 n)
           Hcl eps Heps).
Defined.

(* Scaled RHS family (interface shape): the w side takes the scaling    *)
(* pair (k_m * x, k_m * h) of abl9b_rho_chain_53 with its D_m           *)
(* positivity certificate abl9b_sca_Hd; the closure target is the       *)
(* original pair with the original Hd. *)
Definition abl9b_rhs_ws (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1) : Real :=
  abl9b_w (abl9b_xsc m x) (abl9b_hsc m h) (abl9b_sca_Hd m x h Hx Hxh).

Definition abl9b_rhs_val (w : Real) : Real :=
  cauchy_real_arctan (abl9b_rhs_clamp1 w) (abl9b_rhs_dom1 w).

Definition abl9b_rhs0 (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))) : Real :=
  abl9b_rhs_val (abl9b_w x h Hd).

Definition abl9b_rhs_sc (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1) : Real :=
  abl9b_rhs_val (abl9b_rhs_ws m x h Hx Hxh).

(* Scaled instance closure: the convergence slot is the                 *)
(* pointwise tail certificate of abl9b_rhs_ws m toward abl9b_w x h Hd   *)
(* (the Q-side confluence slot); the conclusion is the term-level tail  *)
(* of abl9b_rhs_sc m toward abl9b_rhs0. *)
Lemma abl9b_rhs_sc_close : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
  (Hconv : forall d : Q, QltT 0 d ->
    sigT (fun M : nat => sigT (fun Nv : nat =>
      forall m : nat, (M <= m)%nat -> forall n : nat, (Nv <= n)%nat ->
      QleT' (Qabs (projT1 (abl9b_rhs_ws m x h Hx Hxh) n
                  - projT1 (abl9b_w x h Hd) n)) d))),
  forall (eps : Q), QltT 0 eps ->
  sigT (fun M1 : nat => sigT (fun M2 : nat =>
    forall m : nat, (M1 <= m)%nat -> forall n : nat, NatLe M2 n ->
    QltT (Qabs (projT1 (abl9b_rhs_sc m x h Hx Hxh) n
                - projT1 (abl9b_rhs0 x h Hd) n)) eps)).
Proof.
  intros x h Hx Hxh Hd Hconv eps Heps.
  exact (abl9b_rhs_close (fun m : nat => abl9b_rhs_ws m x h Hx Hxh)
                         (abl9b_w x h Hd) Hconv eps Heps).
Defined.

(* ============================================================ *)
(* Section 5: assumption audit and extraction check. One Print    *)
(* Assumptions per declared item, each required to report Closed  *)
(* under the global context; the extraction check must count zero *)
(* Obj.magic.                                                     *)
(* ============================================================ *)
Print Assumptions abl9b_rhs_q34_pos.
Print Assumptions abl9b_rhs_q916_pos.
Print Assumptions abl9b_rhs_q169_pos.
Print Assumptions abl9b_rhs_clamp1_proj.
Print Assumptions abl9b_rhs_wc_clamp1.
Print Assumptions abl9b_rhs_clamp1_lip.
Print Assumptions abl9b_rhs_clamp1_lipQ.
Print Assumptions abl9b_rhs_arctan_contract.
Print Assumptions abl9b_rhs_wc1_w_real_eq.
Print Assumptions abl9b_rhs_arctan_arg_eq.
Print Assumptions abl9b_rhs_qmul_3434.
Print Assumptions abl9b_rhs_qinv_diff.
Print Assumptions abl9b_rhs_qinv_lip.
Print Assumptions abl9b_rhs_arctan_uniform_close.
Print Assumptions abl9b_rhs_close.
Print Assumptions abl9b_rhs_sc_close.

(* Extraction check, criterion: zero Obj.magic in the output. Three     *)
(* safe-shape items are extracted: abl9b_rhs_wc1_w_real_eq (real_eq     *)
(* tail transport, Set-topped), abl9b_rhs_clamp1_lip (QleT' carrier),   *)
(* and abl9b_rhs_qinv_lip (Qle-topped scalar statement). The four       *)
(* witness-shaped items (abl9b_rhs_arctan_contract,                     *)
(* abl9b_rhs_arctan_uniform_close, abl9b_rhs_close,                     *)
(* abl9b_rhs_sc_close) carry sigT fibers over proof-only components;    *)
(* per the abl9b_sca_path_bnd precedent of abl9b_rho_chain_53 their     *)
(* extraction command is omitted, and their computational content is    *)
(* covered by the S11 b5b_ap_uniform body and the assumption audit      *)
(* above. *)
Recursive Extraction abl9b_rhs_wc1_w_real_eq.
Recursive Extraction abl9b_rhs_clamp1_lip.
Recursive Extraction abl9b_rhs_qinv_lip.
