(* Mission. Tailchain leaf/corollary face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith Qabs Qround List Lia Lqa.
Require Import cwb_cp89_lnkit.
Require Import cp89c_s1_leaf_table.
Require Import cp89c_s1_leaf_vsum.
Require Import cp89c_s1_leaf_gamma.
Require Import cp89c_s1_leaf_ratio.
Require Import cp89c_s2_leaf_period.
Require Import cp89c_s2_leaf_range.
Require Import cp89c_s2_leaf_mean.
Require Import leaf_constants.

(* ===================== sums over lists of indices ===================== *)

Definition tlL_sum (f : N -> Q) (l : list N) : Q :=
  fold_right (fun (k : N) (acc : Q) => (f k + acc)%Q) (0 # 1)%Q l.

Lemma tlL_sum_cons : forall (f : N -> Q) (k : N) (l : list N),
  QeqT (tlL_sum f (k :: l)) ((f k + tlL_sum f l)%Q).
Proof. intros f k l. apply qeq_imp_qeqT. reflexivity. Qed.

Lemma tlL_sum_plus : forall (f h : N -> Q) (l : list N),
  QeqT (tlL_sum (fun k => (f k + h k)%Q) l) ((tlL_sum f l + tlL_sum h l)%Q).
Proof.
  intros f h l. apply qeq_imp_qeqT. induction l as [|a l IH].
  - unfold tlL_sum. cbn [fold_right]. ring.
  - assert (H1 := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => (f k + h k)%Q) a l)).
    assert (H2 := qeqT_imp_qeq _ _ (tlL_sum_cons f a l)).
    assert (H3 := qeqT_imp_qeq _ _ (tlL_sum_cons h a l)).
    rewrite H1, H2, H3, IH. ring.
Qed.

Lemma tlL_sum_opp : forall (f : N -> Q) (l : list N),
  QeqT (tlL_sum (fun k => (- f k)%Q) l) (- tlL_sum f l)%Q.
Proof.
  intros f l. apply qeq_imp_qeqT. induction l as [|a l IH].
  - unfold tlL_sum. cbn [fold_right]. ring.
  - assert (H1 := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => (- f k)%Q) a l)).
    assert (H2 := qeqT_imp_qeq _ _ (tlL_sum_cons f a l)).
    rewrite H1, H2, IH. ring.
Qed.

Lemma tlL_sum_scale_l : forall (c : Q) (f : N -> Q) (l : list N),
  QeqT (tlL_sum (fun k => (c * f k)%Q) l) ((c * tlL_sum f l)%Q).
Proof.
  intros c f l. apply qeq_imp_qeqT. induction l as [|a l IH].
  - unfold tlL_sum. cbn [fold_right]. ring.
  - assert (H1 := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => (c * f k)%Q) a l)).
    assert (H2 := qeqT_imp_qeq _ _ (tlL_sum_cons f a l)).
    rewrite H1, H2, IH. ring.
Qed.

Lemma tlL_sum_scale_r : forall (c : Q) (f : N -> Q) (l : list N),
  QeqT (tlL_sum (fun k => (f k * c)%Q) l) ((tlL_sum f l * c)%Q).
Proof.
  intros c f l. apply qeq_imp_qeqT. induction l as [|a l IH].
  - unfold tlL_sum. cbn [fold_right]. ring.
  - assert (H1 := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => (f k * c)%Q) a l)).
    assert (H2 := qeqT_imp_qeq _ _ (tlL_sum_cons f a l)).
    rewrite H1, H2, IH. ring.
Qed.

Lemma tlL_sum_ext : forall (f h : N -> Q) (l : list N),
  (forall k, In k l -> (f k == h k)%Q) -> QeqT (tlL_sum f l) (tlL_sum h l).
Proof.
  intros f h l H. apply qeq_imp_qeqT. induction l as [|a l IH].
  - unfold tlL_sum. cbn [fold_right]. ring.
  - assert (H1 := qeqT_imp_qeq _ _ (tlL_sum_cons f a l)).
    assert (H2 := qeqT_imp_qeq _ _ (tlL_sum_cons h a l)).
    rewrite H1, H2, (H a (or_introl eq_refl)).
    rewrite (IH (fun j Hj => H j (or_intror Hj))).
    ring.
Qed.

Lemma tlL_sum_mono : forall (f h : N -> Q) (l : list N),
  (forall k, In k l -> (f k <= h k)%Q) -> QleT' (tlL_sum f l) (tlL_sum h l).
Proof.
  intros f h l H. apply le_imp_qleT. induction l as [|a l IH].
  - exact (Qle_refl _).
  - assert (H1 := qeqT_imp_qeq _ _ (tlL_sum_cons f a l)).
    assert (H2 := qeqT_imp_qeq _ _ (tlL_sum_cons h a l)).
    assert (Ha := H a (or_introl eq_refl)).
    assert (Ht := IH (fun j Hj => H j (or_intror Hj))).
    rewrite H1, H2. lra.
Qed.

Lemma tlL_sum_cons_lt : forall (f h : N -> Q) (k : N) (l : list N),
  (f k < h k)%Q -> (forall j, In j l -> (f j <= h j)%Q) ->
  QltT (tlL_sum f (k :: l)) (tlL_sum h (k :: l)).
Proof.
  intros f h k l Hk Hl. apply qlt_imp_qltT.
  assert (H1 := qeqT_imp_qeq _ _ (tlL_sum_cons f k l)).
  assert (H2 := qeqT_imp_qeq _ _ (tlL_sum_cons h k l)).
  assert (Hm := qleT_imp_le _ _ (tlL_sum_mono f h l Hl)).
  rewrite H1, H2. lra.
Qed.

Lemma tlL_sum_inj_Z : forall (z : N -> Z) (l : list N),
  QeqT (tlL_sum (fun k => inject_Z (z k)) l)
       (inject_Z (fold_right (fun (k : N) (acc : Z) => (Z.add (z k) acc)%Z) (0 : Z) l)).
Proof.
  intros z l. apply qeq_imp_qeqT. induction l as [|a l IH].
  - reflexivity.
  - assert (Hc := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => inject_Z (z k)) a l)).
    rewrite Hc, IH. cbn [fold_right]. rewrite <- inject_Z_plus. reflexivity.
Qed.

(* ===================== the support of the weight table ===================== *)

(* The support cp89_R17 of the desk-side table, with its first entry taken
   apart: the entry 1 carries the weight 1, so the term of index 1 makes the
   per-term bounds strict after the summation. *)

Definition tlL_R17_tail : list N :=
  ((2 : N) :: (3 : N) :: (5 : N) :: (6 : N) :: (7 : N) :: (10 : N) :: (11 : N) ::
   (13 : N) :: (14 : N) :: (15 : N) :: (30 : N) :: (42 : N) :: (110 : N) ::
   (182 : N) :: nil)%N.

Lemma tlL_R17_cons : cp89_R17 = ((1 : N) :: tlL_R17_tail).
Proof. reflexivity. Qed.

Lemma tlL_In_tail : forall k, In k tlL_R17_tail -> In k cp89_R17.
Proof. intros k Hk. rewrite tlL_R17_cons. right. exact Hk. Qed.

Lemma tlL_R17_window_true :
  forallb (fun k => andb (N.leb (1 : N) k) (N.leb k (182 : N))) cp89_R17 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tlL_R17_bounds : forall k, In k cp89_R17 ->
  prod (Id (N.leb (1 : N) k) true) (Id (N.leb k (182 : N)) true).
Proof.
  intros k Hk.
  assert (H := proj1 (forallb_forall _ _) tlL_R17_window_true k Hk).
  apply andb_true_iff in H. destruct H as [H1 H2].
  split.
  - rewrite H1. apply id_refl.
  - rewrite H2. apply id_refl.
Qed.

Lemma tlL_R17_pos : forall k, In k cp89_R17 -> (0 < k)%N.
Proof.
  intros k Hk. destruct (tlL_R17_bounds k Hk) as [Hb1 Hb2].
  exact (N.lt_le_trans 0 1 k (N.lt_0_succ 0)
           (proj1 (N.leb_le 1 k) (id_eq_true _ Hb1))).
Qed.

Lemma tlL_abs_one_true :
  forallb (fun k => Z.eqb (Z.abs (cp89_v k)) (1 : Z)) cp89_R17 = true.
Proof. vm_compute. reflexivity. Qed.

(* On the support every weight is 1 or -1. *)
Lemma tlL_v_cases : forall k, In k cp89_R17 ->
  sumbool (cp89_v k = (1 : Z)) (cp89_v k = (-1 : Z)).
Proof.
  intros k Hk.
  assert (H := proj1 (forallb_forall _ _) tlL_abs_one_true k Hk).
  apply Z.eqb_eq in H.
  remember (cp89_v k) as z eqn:Hz. destruct z as [|p|p].
  - discriminate H.
  - left. change (Z.pos p = (1 : Z))%Z in H. exact H.
  - right. change (Z.pos p = (1 : Z))%Z in H. apply (Pos2Z.inj p xH) in H.
    rewrite H. reflexivity.
Qed.

(* ===================== the table as rational functions ===================== *)

Definition tlL_qN (n : N) : Q := inject_Z (Z.of_N n).
Definition tlL_kq (k : N) : Q := tlL_qN k.
Definition tlL_vq (k : N) : Q := inject_Z (cp89_v k).
Definition tlL_avq (k : N) : Q := inject_Z (Z.abs (cp89_v k)).
Definition tlL_vpos (k : N) : Q :=
  if Z.ltb (0 : Z) (cp89_v k) then tlL_vq k else (0 # 1)%Q.
Definition tlL_vneg (k : N) : Q :=
  if Z.ltb (cp89_v k) (0 : Z) then tlL_vq k else (0 # 1)%Q.

Lemma tlL_vsum : QeqT (tlL_sum tlL_vq cp89_R17) (-3)%Q.
Proof.
  assert (Hz : cp89_vsum_Z = (-3 : Z)) by exact (proj1 (Z.eqb_eq _ _) cp89_vsum_Z_eq).
  apply qeq_imp_qeqT. unfold tlL_vq.
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_inj_Z cp89_v cp89_R17)).
  change (fold_right (fun (k : N) (acc : Z) => (Z.add (cp89_v k) acc)%Z) (0 : Z) cp89_R17)
    with cp89_vsum_Z.
  rewrite Hz. reflexivity.
Qed.

Lemma tlL_avsum : QeqT (tlL_sum tlL_avq cp89_R17) (15 # 1)%Q.
Proof. unfold QeqT. vm_compute. apply id_refl. Qed.

Lemma tlL_vpos_vneg : forall k, QeqT (tlL_vpos k + tlL_vneg k)%Q (tlL_vq k).
Proof.
  intro k. unfold tlL_vpos, tlL_vneg.
  destruct (Z.ltb (0 : Z) (cp89_v k)) eqn:E1; destruct (Z.ltb (cp89_v k) (0 : Z)) eqn:E2.
  - apply Z.ltb_lt in E1. apply Z.ltb_lt in E2. exfalso. lia.
  - apply qeq_imp_qeqT. ring.
  - apply qeq_imp_qeqT. ring.
  - assert (Hz : cp89_v k = (0 : Z)) by (apply Z.ltb_ge in E1; apply Z.ltb_ge in E2; lia).
    unfold tlL_vq. rewrite Hz. apply qeq_imp_qeqT. ring.
Qed.

Lemma tlL_vpos_sum : QeqT (tlL_sum tlL_vpos cp89_R17) (6 # 1)%Q.
Proof. unfold QeqT. vm_compute. apply id_refl. Qed.

Lemma tlL_vneg_sum : QeqT (tlL_sum tlL_vneg cp89_R17) (-9)%Q.
Proof. unfold QeqT. vm_compute. apply id_refl. Qed.

Lemma tlL_qN_nonneg : forall n : N, QleT' (0 # 1)%Q (tlL_qN n).
Proof.
  intro n. apply le_imp_qleT. unfold tlL_qN, inject_Z, Qle. cbn [Qnum Qden].
  assert (H := N2Z.is_nonneg n). lia.
Qed.

Lemma tlL_frac_shift : forall a x k : Q, QeqT ((a / k) * x)%Q (a * (x / k))%Q.
Proof. intros a x k. apply qeq_imp_qeqT. unfold Qdiv. ring. Qed.

Lemma tlL_frac_prod : forall a b x : Q, QeqT ((a * b) / x)%Q (a * (b / x))%Q.
Proof. intros a b x. apply qeq_imp_qeqT. unfold Qdiv. ring. Qed.

Lemma tlL_inj_frac : forall (a : Z) (p : positive),
  QeqT (inject_Z a / inject_Z (Zpos p))%Q (Qmake a p).
Proof.
  intros a p. apply qeq_imp_qeqT.
  destruct a as [|q|q]; unfold Qdiv, Qmult, Qinv, inject_Z; unfold Qeq; cbn [Qnum Qden]; cbn; lia.
Qed.

(* Condition (1.14) of the paper, in the arithmetic of this module. *)
Lemma tlL_ratio : QeqT (tlL_sum (fun k => (tlL_vq k / tlL_kq k)%Q) cp89_R17) (0 # 1)%Q.
Proof.
  assert (Hpt : forall k, In k cp89_R17 ->
             (tlL_vq k / tlL_kq k == Qmake (cp89_v k) (cp89_data_Npos k))%Q).
  { intros k _. unfold tlL_vq, tlL_kq, tlL_qN. destruct k as [|p].
    - reflexivity.
    - exact (qeqT_imp_qeq _ _ (tlL_inj_frac (cp89_v (Npos p)) p)). }
  apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
  exact (Qeq_trans _ _ _ (Qeq_sym _ _ (Qred_correct cp89_vsum_ratio))
           (proj1 (Qeq_bool_iff _ _) cp89_v_cond114)).
Qed.

(* ===================== gamma ===================== *)

(* gamma = sum over the support of |v(k)| k, the value cp89_gamma of the
   desk-side leaf in rational form. *)

Definition tlL_gsum : Q := tlL_sum (fun k => (tlL_avq k * tlL_kq k)%Q) cp89_R17.
Definition tlL_gamma : Q := tlL_qN cp89_gamma.

Lemma tlL_gsum_step : forall k : N,
  QeqT (tlL_avq k * tlL_kq k)%Q (tlL_qN (N.mul (Z.to_N (Z.abs (cp89_v k))) k)).
Proof.
  intro k. apply qeq_imp_qeqT. unfold tlL_avq, tlL_kq, tlL_qN.
  rewrite N2Z.inj_mul. rewrite inject_Z_mult.
  assert (Hz : (0 <= Z.abs (cp89_v k))%Z) by (apply Z.abs_nonneg).
  rewrite (Z2N.id (Z.abs (cp89_v k)) Hz). reflexivity.
Qed.

Lemma tlL_gsum_fold : forall l : list N,
  QeqT (tlL_sum (fun k => (tlL_avq k * tlL_kq k)%Q) l)
       (tlL_qN (fold_right (fun (k : N) (acc : N) => (N.add (N.mul (Z.to_N (Z.abs (cp89_v k))) k) acc)%N)
                           (0 : N) l)).
Proof.
  intro l. apply qeq_imp_qeqT. induction l as [|a l IH].
  - reflexivity.
  - assert (Hc := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => (tlL_avq k * tlL_kq k)%Q) a l)).
    assert (Hs := qeqT_imp_qeq _ _ (tlL_gsum_step a)).
    rewrite Hc, IH. cbn [fold_right].
    assert (Hstep : (tlL_qN (N.mul (Z.to_N (Z.abs (cp89_v a))) a)
                     + tlL_qN (fold_right (fun (k : N) (acc : N) => (N.add (N.mul (Z.to_N (Z.abs (cp89_v k))) k) acc)%N)
                                          (0 : N) l)
                     == tlL_qN (N.add (N.mul (Z.to_N (Z.abs (cp89_v a))) a)
                                      (fold_right (fun (k : N) (acc : N) => (N.add (N.mul (Z.to_N (Z.abs (cp89_v k))) k) acc)%N)
                                                  (0 : N) l)))%Q).
    { unfold tlL_qN. rewrite N2Z.inj_add, inject_Z_plus. reflexivity. }
    rewrite <- Hstep, Hs. reflexivity.
Qed.

Lemma tlL_gsum_eq : QeqT tlL_gsum tlL_gamma.
Proof.
  apply qeq_imp_qeqT. unfold tlL_gsum, tlL_gamma.
  rewrite (qeqT_imp_qeq _ _ (tlL_gsum_fold cp89_R17)).
  assert (H := proj1 (N.eqb_eq _ _) cp89_gamma_eq).
  change (fold_right (fun (k : N) (acc : N) => (N.add (N.mul (Z.to_N (Z.abs (cp89_v k))) k) acc)%N)
                     (0 : N) cp89_R17)
    with cp89_gamma.
  rewrite H. reflexivity.
Qed.

Lemma tlL_gamma_eq : QeqT tlL_gamma (451 # 1)%Q.
Proof.
  unfold tlL_gamma, tlL_qN.
  assert (H := proj1 (N.eqb_eq _ _) cp89_gamma_eq). rewrite H.
  apply qeq_imp_qeqT. reflexivity.
Qed.

(* ===================== w, s_plus, s_minus ===================== *)

Definition tlL_half : Q := (1 # 2)%Q.
Definition tlL_w : Q := (3 # 2)%Q.
Definition tlL_s_plus : Q := (4 # 1)%Q.
Definition tlL_s_minus : Q := (-1)%Q.
Definition tlL_maxR : Q := (182 # 1)%Q.

(* w is the mean value of F over the period, the definition given with
   Lemma 3 (p. 314).  It is one half of the negative weight sum: the weight
   sum is -3 (tlL_vsum), so w = 3/2.  Printed lines that differ from the
   machine are not followed, as the route document directs (section 5, R1):
   p. 322 prints w = 1/2 where the scan gives 3/2; p. 321 prints F0 without
   the term -[x/30] demanded by v(30) = -1; p. 315 prints the constraint on
   a_s with p0 and q0 exchanged.  The tail-chain contract writes
   w = - sum v(r_k), which is the weight sum 3; the paper and the route
   document (s_plus - w = 5/2, h with the factor 3/2 on log 2 pi) use the
   mean value 3/2, and this module follows them. *)
Lemma tlL_w_vsum : QeqT tlL_w (- (tlL_half * tlL_sum tlL_vq cp89_R17))%Q.
Proof.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ tlL_vsum). unfold tlL_w, tlL_half. ring.
Qed.

Lemma tlL_w_mean : QeqT tlL_w (inject_Z cp89_F_sum_tau / inject_Z (30030 : Z))%Q.
Proof.
  apply qeq_imp_qeqT.
  assert (Hnz : ~ (inject_Z (30030 : Z) == (0 # 1))%Q)
    by (unfold Qeq, inject_Z; cbn [Qnum Qden]; lia).
  assert (H2 : (inject_Z (2 * cp89_F_sum_tau) == inject_Z (3 * 30030))%Q)
    by (rewrite cp89_F_mean; reflexivity).
  rewrite !inject_Z_mult in H2.
  change (inject_Z (2 : Z)) with (2 # 1)%Q in H2.
  change (inject_Z (3 : Z)) with (3 # 1)%Q in H2.
  unfold Qdiv.
  assert (Hy : (2 * (inject_Z cp89_F_sum_tau * / inject_Z (30030 : Z)) == (3 # 1))%Q).
  { change (inject_Z cp89_F_sum_tau * / inject_Z (30030 : Z))
      with (inject_Z cp89_F_sum_tau / inject_Z (30030 : Z))%Q.
    rewrite <- (qeqT_imp_qeq _ _ (tlL_frac_prod (2 # 1) (inject_Z cp89_F_sum_tau) (inject_Z (30030 : Z)))).
    rewrite H2. unfold Qdiv. rewrite <- Qmult_assoc.
    rewrite (Qmult_inv_r (inject_Z (30030 : Z)) Hnz). ring. }
  unfold tlL_w. lra.
Qed.

Lemma tlL_w_pos : QltT (0 # 1)%Q tlL_w.
Proof. unfold QltT. vm_compute. apply id_refl. Qed.

Lemma tlL_w_nonneg : QleT' (0 # 1)%Q tlL_w.
Proof. unfold QleT'. vm_compute. apply id_refl. Qed.

Lemma tlL_w_abs : QeqT (Qabs tlL_w) tlL_w.
Proof. unfold QeqT. vm_compute. apply id_refl. Qed.

(* s_plus - w = 5/2. *)
Lemma tlL_gap : QeqT (tlL_s_plus - tlL_w)%Q ((5 # 2)%Q).
Proof. unfold QeqT. vm_compute. apply id_refl. Qed.

Lemma tlL_gap_pos : QltT (0 # 1)%Q (tlL_s_plus - tlL_w)%Q.
Proof. unfold QltT. vm_compute. apply id_refl. Qed.

(* s_plus - w = w - s_minus, the line quoted in the proof of Lemma 3 from
   condition (1.20) of the paper. *)
Lemma tlL_gap_sym : QeqT (tlL_s_plus - tlL_w)%Q (tlL_w - tlL_s_minus)%Q.
Proof. unfold QeqT. vm_compute. apply id_refl. Qed.

(* The bounds of F are attained in the period: F(439) = 4 and F(2530) = -1,
   so s_plus and s_minus are the maximum and the minimum of F. *)
Lemma tlL_s_attained :
  prod (Id (cp89_F (439 : N)) (4 : Z)) (Id (cp89_F (2530 : N)) (-1 : Z)).
Proof. split; vm_compute; apply id_refl. Qed.

(* ===================== F on rational arguments ===================== *)

Definition tlL_q (x : Q) (k : N) : Q := (x / tlL_qN k)%Q.
Definition tlL_fl (x : Q) (k : N) : N := Z.to_N (Qfloor (tlL_q x k)).
Definition tlL_nq (x : Q) (k : N) : Q := tlL_qN (tlL_fl x k).
Definition tlL_frac (x : Q) (k : N) : Q := (tlL_q x k - tlL_nq x k)%Q.
Definition tlL_Fq (x : Q) : Q := tlL_sum (fun k => (tlL_vq k * tlL_nq x k)%Q) cp89_R17.

Lemma tlL_floor_div_raw : forall (n d p : positive),
  Qfloor ((Zpos n # d) / inject_Z (Zpos p)) = Z.div (Zpos n) (Zpos (Pos.mul d p)).
Proof.
  intros n d p. unfold Qfloor, Qdiv, Qmult, Qinv, inject_Z. cbn.
  rewrite Pos.mul_comm. reflexivity.
Qed.

Lemma tlL_fl_div : forall (x : Q) (k : N), QleT' (0 # 1)%Q x -> (0 < k)%N ->
  tlL_fl x k = N.div (Z.to_N (Qfloor x)) k.
Proof.
  intros [n d] k Hx Hk. destruct k as [|p]; [lia|].
  apply qleT_imp_le in Hx. destruct n as [|p2|p2].
  - reflexivity.
  - unfold tlL_fl, tlL_q, tlL_qN. cbn [Z.of_N].
    rewrite tlL_floor_div_raw.
    rewrite Z2N.inj_div by lia. cbn [Z.to_N].
    unfold Qfloor. cbn [Qnum Qden].
    rewrite Z2N.inj_div by lia. cbn [Z.to_N].
    rewrite N.Div0.div_div by discriminate. reflexivity.
  - unfold Qle in Hx. cbn [Qnum Qden] in Hx. lia.
Qed.

Lemma tlL_fl_facts : forall (x : Q) (k : N), QleT' (0 # 1)%Q x -> (0 < k)%N ->
  prod (QleT' (0 # 1)%Q (tlL_nq x k))
  (prod (QleT' (tlL_nq x k) (tlL_q x k))
        (QltT (tlL_q x k) ((tlL_nq x k + (1 # 1))%Q))).
Proof.
  intros x k Hx Hk. apply qleT_imp_le in Hx.
  assert (Hkq : (0 < inject_Z (Z.of_N k))%Q).
  { change (0 # 1)%Q with (inject_Z (0 : Z)). rewrite <- Zlt_Qlt.
    apply (proj1 (N2Z.inj_lt 0 k)). exact Hk. }
  assert (Hq0 : (0 <= tlL_q x k)%Q).
  { unfold tlL_q, tlL_qN. unfold Qdiv. apply Qmult_le_0_compat; [exact Hx | apply Qinv_le_0_compat; lra]. }
  assert (Hf0 : (0 <= Qfloor (tlL_q x k))%Z).
  { assert (H := Qfloor_resp_le (inject_Z (0 : Z)) (tlL_q x k)).
    rewrite Qfloor_Z in H. apply H. exact Hq0. }
  assert (Hid : (Z.of_N (tlL_fl x k) = Qfloor (tlL_q x k))%Z)
    by (unfold tlL_fl; apply Z2N.id; exact Hf0).
  split.
  - unfold tlL_nq. apply tlL_qN_nonneg.
  - split.
    + apply le_imp_qleT.
      assert (H := Qfloor_le (tlL_q x k)). rewrite <- Hid in H.
      exact H.
    + apply qlt_imp_qltT.
      assert (H := Qlt_floor (tlL_q x k)). rewrite <- Hid in H.
      rewrite inject_Z_plus in H. exact H.
Qed.

Lemma tlL_Fq_inj : forall m : N, QeqT (tlL_Fq (tlL_qN m)) (inject_Z (cp89_F m)).
Proof.
  intro m. apply qeq_imp_qeqT.
  assert (Hfm : Qfloor (tlL_qN m) = Z.of_N m).
  { unfold tlL_qN. rewrite Qfloor_Z. reflexivity. }
  assert (Hpt : forall k, In k cp89_R17 ->
             (tlL_vq k * tlL_nq (tlL_qN m) k
              == inject_Z (Z.mul (cp89_v k) (Z.of_N (N.div m k))))%Q).
  { intros k Hk. destruct (tlL_R17_bounds k Hk) as [Hb1 Hb2].
    assert (H1 : (0 < k)%N) by exact (tlL_R17_pos k Hk).
    unfold tlL_nq. rewrite (tlL_fl_div (tlL_qN m) k).
    - rewrite Hfm, N2Z.id. unfold tlL_qN, tlL_vq. rewrite inject_Z_mult. reflexivity.
    - apply tlL_qN_nonneg.
    - exact H1. }
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
  exact (qeqT_imp_qeq _ _ (tlL_sum_inj_Z (fun k => Z.mul (cp89_v k) (Z.of_N (N.div m k))) cp89_R17)).
Qed.

(* The boundedness |F(x) - w| <= s_plus - w of the period machine, condition
   (1.20) of the paper, for a nonnegative rational argument. *)
Lemma tlL_F_bound : forall x : Q, QleT' (0 # 1)%Q x ->
  QleT' (Qabs ((tlL_Fq x - tlL_w)%Q)) ((tlL_s_plus - tlL_w)%Q).
Proof.
  intros x Hx. apply le_imp_qleT.
  set (m := Z.to_N (Qfloor x)).
  assert (Hfl : forall k, (0 < k)%N -> tlL_fl x k = N.div m k)
    by (intros k Hk; exact (tlL_fl_div x k Hx Hk)).
  assert (Hpt : forall k, In k cp89_R17 -> (tlL_nq x k == tlL_nq (tlL_qN m) k)%Q).
  { intros k Hk. destruct (tlL_R17_bounds k Hk) as [Hb1 Hb2].
    assert (H1 : (0 < k)%N) by exact (tlL_R17_pos k Hk).
    unfold tlL_nq. rewrite (Hfl k H1).
    rewrite (tlL_fl_div (tlL_qN m) k (tlL_qN_nonneg m) H1).
    assert (Hfm : Qfloor (tlL_qN m) = Z.of_N m)
      by (unfold tlL_qN; rewrite Qfloor_Z; reflexivity).
    rewrite Hfm, (N2Z.id m). reflexivity. }
  assert (Hpt2 : forall k, In k cp89_R17 ->
             (tlL_vq k * tlL_nq x k == tlL_vq k * tlL_nq (tlL_qN m) k)%Q).
  { intros k Hk. rewrite (Hpt k Hk). reflexivity. }
  assert (Heq := qeqT_imp_qeq _ _ (tlL_sum_ext (fun k => (tlL_vq k * tlL_nq x k)%Q)
                                          (fun k => (tlL_vq k * tlL_nq (tlL_qN m) k)%Q) cp89_R17 Hpt2)).
  change (tlL_sum (fun k => (tlL_vq k * tlL_nq x k)%Q) cp89_R17) with (tlL_Fq x).
  rewrite Heq.
  rewrite (qeqT_imp_qeq _ _ (tlL_Fq_inj m)).
  assert (Hb := cp89_F_bounds m). destruct Hb as [Hm1 Hm2].
  assert (Hq1 : (inject_Z (-1 : Z) <= inject_Z (cp89_F m))%Q) by (rewrite <- Zle_Qle; exact Hm1).
  assert (Hq2 : (inject_Z (cp89_F m) <= inject_Z (4 : Z))%Q) by (rewrite <- Zle_Qle; exact Hm2).
  change (inject_Z (-1 : Z)) with (-1)%Q in Hq1.
  change (inject_Z (4 : Z)) with (4 # 1)%Q in Hq2.
  unfold tlL_s_plus, tlL_w. apply Qabs_Qle_condition. lra.
Qed.

(* ===================== the bracket family ===================== *)

(* Reading of the logarithm at a rational t >= 1 through the atanh series of
   the ln kit.  With tau = (t - 1) / (t + 1) in [0, 1) one has
   t = (1 + tau) / (1 - tau), so log t = 2 atanh(tau).  The lower edge is the
   partial sum of the kit, the upper edge is the partial sum plus its
   explicit rational remainder.  The depth K is explicit. *)
Definition tlL_tau (t : Q) : Q := ((t - 1) / (t + 1))%Q.
Definition tlL_lb (K : nat) (t : Q) : Q := (2 * atanhQ_sum K (tlL_tau t))%Q.
Definition tlL_ub (K : nat) (t : Q) : Q :=
  (2 * (atanhQ_sum K (tlL_tau t) + atanhQ_tail K (tlL_tau t)))%Q.

Lemma tlL_tau_nonneg : forall t : Q, QleT' (1 # 1)%Q t -> QleT' (0 # 1)%Q (tlL_tau t).
Proof.
  intros t Ht. apply le_imp_qleT.
  assert (Ht' := qleT_imp_le _ _ Ht).
  unfold tlL_tau. unfold Qdiv.
  apply Qmult_le_0_compat.
  - lra.
  - apply Qinv_le_0_compat. lra.
Qed.

Lemma tlL_tau_lt1 : forall t : Q, QleT' (1 # 1)%Q t -> QltT (tlL_tau t) (1 # 1)%Q.
Proof.
  intros t Ht. apply qlt_imp_qltT.
  assert (Ht' := qleT_imp_le _ _ Ht).
  assert (Hb : (0 < / (t + 1))%Q) by (apply cp89_qinv_lt0; lra).
  assert (Hnz : ~ ((t + 1) == (0 # 1))%Q) by lra.
  unfold tlL_tau. unfold Qdiv.
  assert (H : ((t - 1) * / (t + 1) < (t + 1) * / (t + 1))%Q).
  { apply Qmult_lt_compat_r; [exact Hb | lra]. }
  rewrite (Qmult_inv_r (t + 1) Hnz) in H. lra.
Qed.

Lemma tlL_lb_nonneg : forall (K : nat) (t : Q), QleT' (1 # 1)%Q t -> QleT' (0 # 1)%Q (tlL_lb K t).
Proof.
  intros K t Ht. apply le_imp_qleT.
  assert (H0 := qleT_imp_le _ _ (tlL_tau_nonneg t Ht)).
  assert (H := cp89_atanhQ_sum_pos (tlL_tau t) K H0).
  unfold tlL_lb. lra.
Qed.

(* Mixed validity of the pair at the same depth: the lower edge does not
   exceed the upper edge. *)
Lemma tlL_lb_le_ub : forall (K : nat) (t : Q), QleT' (1 # 1)%Q t -> QleT' (tlL_lb K t) (tlL_ub K t).
Proof.
  intros K t Ht. apply le_imp_qleT.
  assert (H0 := qleT_imp_le _ _ (tlL_tau_nonneg t Ht)).
  assert (Hmono := qleT_imp_le _ _ (cp89_atanhQ_mono (tlL_tau t) K 1 H0)).
  replace (K + 1)%nat with (S K) in Hmono by lia.
  assert (Hup := qleT_imp_le _ _ (ln_atanh_upper (tlL_tau t) K (tlL_tau_nonneg t Ht) (tlL_tau_lt1 t Ht))).
  unfold tlL_lb, tlL_ub. lra.
Qed.

Lemma tlL_kq_ge1 : forall k, In k cp89_R17 -> QleT' (1 # 1)%Q (tlL_kq k).
Proof.
  intros k Hk. apply le_imp_qleT. unfold tlL_kq, tlL_qN.
  change (1 # 1)%Q with (inject_Z (1 : Z)). rewrite <- Zle_Qle.
  destruct (tlL_R17_bounds k Hk) as [Hb1 Hb2].
  apply (proj1 (N2Z.inj_le 1 k)). apply N.leb_le. exact (id_eq_true _ Hb1).
Qed.

(* ===================== h ===================== *)

(* h = (1/2) sum |v(k)| log k + |w| log 2 pi.  The first sum is carried by a
   reading g of the logarithm on the support, the constant by a reading c.
   The ln kit has no carrier for pi, so the reading of log 2 pi is an
   explicit rational argument of the faces below. *)
Definition tlL_hsum (g : Q -> Q) : Q := tlL_sum (fun k => (tlL_avq k * g (tlL_kq k))%Q) cp89_R17.
Definition tlL_h (g : Q -> Q) (c : Q) : Q := (tlL_half * tlL_hsum g + Qabs tlL_w * c)%Q.
Definition tlL_h_lo (K : nat) (clo : Q) : Q := tlL_h (tlL_lb K) clo.
Definition tlL_h_hi (K : nat) (chi : Q) : Q := tlL_h (tlL_ub K) chi.

(* The largest reading of log 2 pi that keeps the upper bracket of h at
   depth K below the certified constant cp89_h_cert of the data leaf. *)
Definition tlL_cstar (K : nat) : Q := ((cp89_h_cert - tlL_half * tlL_hsum (tlL_ub K)) * (2 # 3))%Q.

Lemma tlL_h_cert_gate : forall (K : nat) (chi : Q), QleT' chi (tlL_cstar K) ->
  QleT' (tlL_h_hi K chi) cp89_h_cert.
Proof.
  intros K chi H. apply le_imp_qleT.
  assert (H' := qleT_imp_le _ _ H).
  assert (HQ := qeqT_imp_qeq _ _ tlL_w_abs).
  unfold tlL_h_hi, tlL_h. rewrite HQ.
  unfold tlL_cstar, tlL_half, tlL_w in *. lra.
Qed.

(* ===================== the decomposition of sigma ===================== *)

(* sigma(x) = sum over the support of v(k) log [x / k]!, with the factorial
   logarithm read as the sum of g over the integers 1 .. [x / k]. *)
Definition tlL_Gsum (g : Q -> Q) (n : N) : Q :=
  fold_right (fun (j : nat) (acc : Q) => (g (tlL_qN (N.of_nat j)) + acc)%Q) (0 # 1)%Q
             (seq 1 (N.to_nat n)).
Definition tlL_sigma (g : Q -> Q) (x : Q) : Q :=
  tlL_sum (fun k => (tlL_vq k * tlL_Gsum g (tlL_fl x k))%Q) cp89_R17.
Definition tlL_omega (g : Q -> Q) : Q :=
  tlL_sum (fun k => (- (tlL_vq k * g (tlL_kq k)) / tlL_kq k)%Q) cp89_R17.
(* The per-term error of Stirling's formula at u = x / k, read through
   g and c:  [x/k]! -> Gsum,  log u -> g(x) - g(k),  log 2 pi -> c. *)
Definition tlL_eps (g : Q -> Q) (c x : Q) (k : N) : Q :=
  (tlL_Gsum g (tlL_fl x k) - (tlL_nq x k + tlL_half) * (g x - g (tlL_kq k))
   + tlL_q x k - tlL_half * c)%Q.

Lemma tlL_sum_vnq : forall x : Q,
  QeqT (tlL_sum (fun k => (tlL_vq k * (tlL_nq x k + tlL_half))%Q) cp89_R17) ((tlL_Fq x - tlL_w)%Q).
Proof.
  intros x. apply qeq_imp_qeqT.
  assert (Hpt : forall k, In k cp89_R17 ->
    (tlL_vq k * (tlL_nq x k + tlL_half) == tlL_vq k * tlL_nq x k + tlL_half * tlL_vq k)%Q)
    by (intros k _; ring).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_plus (fun k => (tlL_vq k * tlL_nq x k)%Q)
                                           (fun k => (tlL_half * tlL_vq k)%Q) cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_l tlL_half tlL_vq cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ tlL_w_vsum).
  rewrite (qeqT_imp_qeq _ _ tlL_vsum).
  change (tlL_sum (fun k => (tlL_vq k * tlL_nq x k)%Q) cp89_R17) with (tlL_Fq x).
  unfold tlL_half, tlL_w. ring.
Qed.

Lemma tlL_sum_q : forall x : Q, QeqT (tlL_sum (fun k => (tlL_vq k * tlL_q x k)%Q) cp89_R17) (0 # 1)%Q.
Proof.
  intros x. apply qeq_imp_qeqT.
  assert (Hpt : forall k, In k cp89_R17 -> (tlL_vq k * tlL_q x k == (tlL_vq k / tlL_kq k) * x)%Q).
  { intros k _. unfold tlL_q. apply Qeq_sym.
    exact (qeqT_imp_qeq _ _ (tlL_frac_shift (tlL_vq k) x (tlL_kq k))). }
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_r x (fun k => (tlL_vq k / tlL_kq k)%Q) cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ tlL_ratio). ring.
Qed.

Lemma tlL_sum_abs_div : forall x : Q,
  QeqT (tlL_sum (fun k => (tlL_avq k * (tlL_kq k / x))%Q) cp89_R17) (tlL_gsum / x)%Q.
Proof.
  intros x. apply qeq_imp_qeqT.
  assert (Hpt : forall k, In k cp89_R17 ->
             (tlL_avq k * (tlL_kq k / x) == (tlL_avq k * tlL_kq k) / x)%Q).
  { intros k _. apply Qeq_sym. exact (qeqT_imp_qeq _ _ (tlL_frac_prod (tlL_avq k) (tlL_kq k) x)). }
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
  unfold tlL_gsum. unfold Qdiv.
  rewrite <- (qeqT_imp_qeq _ _ (tlL_sum_scale_r (/ x) (fun k => (tlL_avq k * tlL_kq k)%Q) cp89_R17)).
  ring.
Qed.

Lemma tlL_sum_zero : forall l : list N, QeqT (tlL_sum (fun _ => (0 # 1)%Q) l) (0 # 1)%Q.
Proof.
  intro l. apply qeq_imp_qeqT. induction l as [|a l IH].
  - unfold tlL_sum. cbn [fold_right]. ring.
  - assert (Hc := qeqT_imp_qeq _ _ (tlL_sum_cons (fun _ => (0 # 1)%Q) a l)).
    rewrite Hc, IH. ring.
Qed.

(* The decomposition identity of the paper (p. 315), for an arbitrary reading
   (g, c) of the logarithm and of the constant:
     sigma(x) = omega x + (F(x) - w) g(x)
                + sum_k v(k) ({x/k} - 1/2) g(k) - w c + sum_k v(k) eps_k.
   It uses the two table identities sum v(k) / k = 0 and sum v(k) = -3.
   The printed line of the paper carries the floor of x / k where the
   fractional part {x/k} is meant; the line above is the corrected form of
   the route document (B.6).  The identity holds for every reading, hence
   for the lower and the upper bracket of every depth. *)
Lemma tlL_sigma_decomp : forall (g : Q -> Q) (c x : Q),
  QeqT (tlL_sigma g x)
       ((tlL_omega g * x + (tlL_Fq x - tlL_w) * g x
         + tlL_sum (fun k => (tlL_vq k * (tlL_frac x k - tlL_half) * g (tlL_kq k))%Q) cp89_R17
         - tlL_w * c
         + tlL_sum (fun k => (tlL_vq k * tlL_eps g c x k)%Q) cp89_R17)%Q).
Proof.
  intros g c x. apply qeq_imp_qeqT. unfold tlL_sigma.
  set (f1 := fun k => (tlL_vq k * tlL_Gsum g (tlL_fl x k))%Q).
  set (f2 := fun k => (- (tlL_vq k * (tlL_nq x k + tlL_half) * g x))%Q).
  set (f3 := fun k => (tlL_vq k * (tlL_nq x k + tlL_half) * g (tlL_kq k))%Q).
  set (f4 := fun k => (tlL_vq k * tlL_q x k)%Q).
  set (f5 := fun k => (- (tlL_half * c) * tlL_vq k)%Q).
  assert (Hsplit : (tlL_sum (fun k => (tlL_vq k * tlL_eps g c x k)%Q) cp89_R17
                    == tlL_sum f1 cp89_R17
                       + (tlL_sum f2 cp89_R17
                          + (tlL_sum f3 cp89_R17 + (tlL_sum f4 cp89_R17 + tlL_sum f5 cp89_R17))))%Q).
  { transitivity (tlL_sum (fun k => (f1 k + (f2 k + (f3 k + (f4 k + f5 k))))%Q) cp89_R17).
    - assert (Hpt : forall k, In k cp89_R17 ->
                     (tlL_vq k * tlL_eps g c x k == (f1 k + (f2 k + (f3 k + (f4 k + f5 k)))))%Q)
        by (intros k _; unfold tlL_eps, f1, f2, f3, f4, f5; ring).
      exact (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
    - rewrite !(qeqT_imp_qeq _ _ (tlL_sum_plus _ _ _)). reflexivity. }
  assert (HB : (tlL_sum f2 cp89_R17 == - (tlL_Fq x - tlL_w) * g x)%Q).
  { unfold f2.
    assert (Hpt : forall k, In k cp89_R17 ->
             (- (tlL_vq k * (tlL_nq x k + tlL_half) * g x)
              == - (tlL_vq k * (tlL_nq x k + tlL_half)) * g x)%Q) by (intros k _; ring).
    rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
    rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_r (g x) (fun k => (- (tlL_vq k * (tlL_nq x k + tlL_half)))%Q)
                                       cp89_R17)).
    rewrite (qeqT_imp_qeq _ _ (tlL_sum_opp (fun k => (tlL_vq k * (tlL_nq x k + tlL_half))%Q) cp89_R17)).
    rewrite (qeqT_imp_qeq _ _ (tlL_sum_vnq x)).
    ring. }
  assert (HC : (tlL_sum f4 cp89_R17 == (0 # 1))%Q).
  { unfold f4. exact (qeqT_imp_qeq _ _ (tlL_sum_q x)). }
  assert (HD : (tlL_omega g * x
                + tlL_sum (fun k => (tlL_vq k * (tlL_frac x k - tlL_half) * g (tlL_kq k))%Q) cp89_R17
                + tlL_sum f3 cp89_R17 == (0 # 1))%Q).
  { unfold f3. unfold tlL_omega.
    rewrite <- (qeqT_imp_qeq _ _ (tlL_sum_scale_r x (fun k => (- (tlL_vq k * g (tlL_kq k)) / tlL_kq k)%Q)
                                       cp89_R17)).
    rewrite <- (qeqT_imp_qeq _ _ (tlL_sum_plus _ _ _)).
    rewrite <- (qeqT_imp_qeq _ _ (tlL_sum_plus _ _ _)).
    assert (Hpt : forall k, In k cp89_R17 ->
             ((- (tlL_vq k * g (tlL_kq k)) / tlL_kq k) * x
              + tlL_vq k * (tlL_frac x k - tlL_half) * g (tlL_kq k)
              + tlL_vq k * (tlL_nq x k + tlL_half) * g (tlL_kq k) == (0 # 1))%Q).
    { intros k _.
      assert (Hs := qeqT_imp_qeq _ _ (tlL_frac_shift (- (tlL_vq k * g (tlL_kq k))) x (tlL_kq k))).
      rewrite Hs. unfold tlL_frac, tlL_q, tlL_kq, tlL_qN. unfold Qdiv. ring. }
    exact (Qeq_trans _ _ _ (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt))
             (qeqT_imp_qeq _ _ (tlL_sum_zero cp89_R17))). }
  assert (HE : (tlL_sum f5 cp89_R17 == tlL_w * c)%Q).
  { unfold f5.
    rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_l (- (tlL_half * c)) tlL_vq cp89_R17)).
    rewrite (qeqT_imp_qeq _ _ tlL_w_vsum).
    rewrite (qeqT_imp_qeq _ _ tlL_vsum).
    unfold tlL_half, tlL_w. ring. }
  rewrite Hsplit, HB, HC, HE. lra.
Qed.

(* The bracket instances of the decomposition, at the explicit depth K. *)
Lemma tlL_sigma_decomp_lb : forall (K : nat) (c x : Q),
  QeqT (tlL_sigma (tlL_lb K) x)
       ((tlL_omega (tlL_lb K) * x + (tlL_Fq x - tlL_w) * tlL_lb K x
         + tlL_sum (fun k => (tlL_vq k * (tlL_frac x k - tlL_half) * tlL_lb K (tlL_kq k))%Q) cp89_R17
         - tlL_w * c
         + tlL_sum (fun k => (tlL_vq k * tlL_eps (tlL_lb K) c x k)%Q) cp89_R17)%Q).
Proof. intros K c x. exact (tlL_sigma_decomp (tlL_lb K) c x). Qed.

Lemma tlL_sigma_decomp_ub : forall (K : nat) (c x : Q),
  QeqT (tlL_sigma (tlL_ub K) x)
       ((tlL_omega (tlL_ub K) * x + (tlL_Fq x - tlL_w) * tlL_ub K x
         + tlL_sum (fun k => (tlL_vq k * (tlL_frac x k - tlL_half) * tlL_ub K (tlL_kq k))%Q) cp89_R17
         - tlL_w * c
         + tlL_sum (fun k => (tlL_vq k * tlL_eps (tlL_ub K) c x k)%Q) cp89_R17)%Q).
Proof. intros K c x. exact (tlL_sigma_decomp (tlL_ub K) c x). Qed.

(* ===================== the error sum ===================== *)

Definition tlL_vsum_eps (eps : N -> Q) : Q := tlL_sum (fun k => (tlL_vq k * eps k)%Q) cp89_R17.

Lemma tlL_avq_abs : forall k, QeqT (Qabs (tlL_vq k))%Q (tlL_avq k).
Proof. intro k. apply qeq_imp_qeqT. unfold tlL_avq, tlL_vq, inject_Z.
  apply Qeq_sym. exact (Zabs_Qabs (cp89_v k) 1). Qed.

(* (2.10), applied term by term: if |eps k| < k / x on the support, then
   |sum v(k) eps k| < (sum |v(k)| k) / x = gamma / x.  The bound is an
   explicit premise, so the face is a theorem of the form "if, then". *)
Lemma tlL_eps_sum_bound : forall (eps : N -> Q) (x : Q),
  (forall k, In k cp89_R17 -> QltT (Qabs (eps k))%Q ((tlL_kq k / x)%Q)) ->
  QltT (Qabs (tlL_vsum_eps eps))%Q ((tlL_gamma / x)%Q).
Proof.
  intros eps x Heps. apply qlt_imp_qltT.
  assert (Htri : forall l : list N,
     (Qabs (tlL_sum (fun k => (tlL_vq k * eps k)%Q) l)
      <= tlL_sum (fun k => (tlL_avq k * Qabs (eps k))%Q) l)%Q).
  { intro l. induction l as [|a l IH].
    - unfold tlL_sum. cbn [fold_right].
      assert (Hz : (Qabs (0 # 1) == (0 # 1))%Q) by reflexivity. lra.
    - assert (Hc := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => (tlL_vq k * eps k)%Q) a l)).
      assert (Hc2 := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => (tlL_avq k * Qabs (eps k))%Q) a l)).
      rewrite Hc, Hc2.
      assert (Ht := Qabs_triangle (tlL_vq a * eps a) (tlL_sum (fun k => (tlL_vq k * eps k)%Q) l)).
      assert (Hm : (Qabs (tlL_vq a * eps a) == Qabs (tlL_vq a) * Qabs (eps a))%Q) by exact (Qabs_Qmult (tlL_vq a) (eps a)).
      assert (Hab := qeqT_imp_qeq _ _ (tlL_avq_abs a)).
      rewrite Hab in Hm. lra. }
  assert (Hav : forall k, (0 <= tlL_avq k)%Q).
  { intro k. unfold tlL_avq, inject_Z. rewrite Zabs_Qabs. apply Qabs_nonneg. }
  assert (Hone : In (1 : N) cp89_R17) by (rewrite tlL_R17_cons; left; reflexivity).
  assert (Hlt : (tlL_sum (fun k => (tlL_avq k * Qabs (eps k))%Q) cp89_R17
                  < tlL_sum (fun k => (tlL_avq k * (tlL_kq k / x))%Q) cp89_R17)%Q).
  { rewrite tlL_R17_cons.
    assert (Hc1 := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => (tlL_avq k * Qabs (eps k))%Q) (1 : N) tlL_R17_tail)).
    assert (Hc2 := qeqT_imp_qeq _ _ (tlL_sum_cons (fun k => (tlL_avq k * (tlL_kq k / x))%Q) (1 : N) tlL_R17_tail)).
    assert (Hhead : (tlL_avq (1 : N) * Qabs (eps (1 : N)) < tlL_avq (1 : N) * (tlL_kq (1 : N) / x))%Q).
    { assert (H1 : (tlL_avq (1 : N) == (1 # 1))%Q) by reflexivity.
      assert (H2 : (tlL_kq (1 : N) == (1 # 1))%Q) by reflexivity.
      assert (Ha := qltT_imp_lt _ _ (Heps (1 : N) Hone)).
      rewrite H2 in Ha. rewrite H1, H2. lra. }
    assert (Htail : (tlL_sum (fun k => (tlL_avq k * Qabs (eps k))%Q) tlL_R17_tail
                     <= tlL_sum (fun k => (tlL_avq k * (tlL_kq k / x))%Q) tlL_R17_tail)%Q).
    { apply (qleT_imp_le _ _). apply tlL_sum_mono.
      intros j Hj.
      rewrite (Qmult_comm (tlL_avq j) (Qabs (eps j))), (Qmult_comm (tlL_avq j) ((tlL_kq j / x)%Q)).
      apply (Qmult_le_compat_r (Qabs (eps j)) ((tlL_kq j / x)%Q) (tlL_avq j)).
      - apply Qlt_le_weak. exact (qltT_imp_lt _ _ (Heps j (tlL_In_tail j Hj))).
      - exact (Hav j). }
    rewrite Hc1, Hc2. lra. }
  assert (Hsum := qeqT_imp_qeq _ _ (tlL_sum_abs_div x)).
  assert (Hg := qeqT_imp_qeq _ _ tlL_gsum_eq).
  rewrite Hg in Hsum.
  assert (Ht := Htri cp89_R17).
  unfold tlL_vsum_eps. lra.
Qed.

Lemma tlL_eps_sum_bound_decomp : forall (g : Q -> Q) (c x : Q),
  (forall k, In k cp89_R17 -> QltT (Qabs (tlL_eps g c x k))%Q ((tlL_kq k / x)%Q)) ->
  QltT (Qabs (tlL_sum (fun k => (tlL_vq k * tlL_eps g c x k)%Q) cp89_R17))%Q ((tlL_gamma / x)%Q).
Proof. intros g c x H. exact (tlL_eps_sum_bound (tlL_eps g c x) x H). Qed.

(* ===================== the two-sided reading ===================== *)

(* tlL_pick k a b selects a for a positive weight and b otherwise. *)
Definition tlL_pick (k : N) (a b : Q) : Q := if Z.ltb (0 : Z) (cp89_v k) then a else b.

Definition tlL_sigma_hi (lo hi : Q -> Q) (x : Q) : Q :=
  tlL_sum (fun k => tlL_pick k (tlL_vq k * tlL_Gsum hi (tlL_fl x k)) (tlL_vq k * tlL_Gsum lo (tlL_fl x k)))
          cp89_R17.
Definition tlL_sigma_lo (lo hi : Q -> Q) (x : Q) : Q :=
  tlL_sum (fun k => tlL_pick k (tlL_vq k * tlL_Gsum lo (tlL_fl x k)) (tlL_vq k * tlL_Gsum hi (tlL_fl x k)))
          cp89_R17.
Definition tlL_omega_lo (lo hi : Q -> Q) : Q :=
  - tlL_sum (fun k => (tlL_pick k (tlL_vq k * hi (tlL_kq k)) (tlL_vq k * lo (tlL_kq k)) / tlL_kq k)%Q) cp89_R17.
Definition tlL_omega_hi (lo hi : Q -> Q) : Q :=
  - tlL_sum (fun k => (tlL_pick k (tlL_vq k * lo (tlL_kq k)) (tlL_vq k * hi (tlL_kq k)) / tlL_kq k)%Q) cp89_R17.

Definition tlL_term_hi (lo hi : Q -> Q) (x : Q) (k : N) : Q :=
  (tlL_vq k * (tlL_pick k (tlL_Gsum hi (tlL_fl x k)) (tlL_Gsum lo (tlL_fl x k))
               + tlL_pick k (hi (tlL_kq k)) (lo (tlL_kq k)) * tlL_q x k))%Q.
Definition tlL_term_lo (lo hi : Q -> Q) (x : Q) (k : N) : Q :=
  (tlL_vq k * (tlL_pick k (tlL_Gsum lo (tlL_fl x k)) (tlL_Gsum hi (tlL_fl x k))
               + tlL_pick k (lo (tlL_kq k)) (hi (tlL_kq k)) * tlL_q x k))%Q.

(* Upper and lower reading of sigma(x) - omega x: each term carries its own
   bracket, chosen by the sign of its weight. *)
Definition tlL_upper (lo hi : Q -> Q) (x : Q) : Q := tlL_sum (tlL_term_hi lo hi x) cp89_R17.
Definition tlL_lower (lo hi : Q -> Q) (x : Q) : Q := tlL_sum (tlL_term_lo lo hi x) cp89_R17.

Lemma tlL_upper_eq : forall (lo hi : Q -> Q) (x : Q),
  QeqT (tlL_upper lo hi x) ((tlL_sigma_hi lo hi x - tlL_omega_lo lo hi * x)%Q).
Proof.
  intros lo hi x. apply qeq_imp_qeqT. unfold tlL_upper.
  assert (Hpt : forall k, In k cp89_R17 ->
    (tlL_term_hi lo hi x k
     == tlL_pick k (tlL_vq k * tlL_Gsum hi (tlL_fl x k)) (tlL_vq k * tlL_Gsum lo (tlL_fl x k))
        + tlL_pick k (tlL_vq k * hi (tlL_kq k)) (tlL_vq k * lo (tlL_kq k)) * tlL_q x k)%Q).
  { intros k _. unfold tlL_term_hi, tlL_pick. destruct (Z.ltb (0 : Z) (cp89_v k)); ring. }
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_plus (fun k => tlL_pick k (tlL_vq k * tlL_Gsum hi (tlL_fl x k))
                                                         (tlL_vq k * tlL_Gsum lo (tlL_fl x k)))
                                           (fun k => (tlL_pick k (tlL_vq k * hi (tlL_kq k)) (tlL_vq k * lo (tlL_kq k))
                                                      * tlL_q x k)%Q) cp89_R17)).
  assert (Hpt2 : forall k, In k cp89_R17 ->
    (tlL_pick k (tlL_vq k * hi (tlL_kq k)) (tlL_vq k * lo (tlL_kq k)) * tlL_q x k
     == (tlL_pick k (tlL_vq k * hi (tlL_kq k)) (tlL_vq k * lo (tlL_kq k)) / tlL_kq k) * x)%Q).
  { intros k _. unfold tlL_q. apply Qeq_sym.
    exact (qeqT_imp_qeq _ _ (tlL_frac_shift (tlL_pick k (tlL_vq k * hi (tlL_kq k)) (tlL_vq k * lo (tlL_kq k)))
                                            x (tlL_kq k))). }
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt2)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_r x (fun k => (tlL_pick k (tlL_vq k * hi (tlL_kq k)) (tlL_vq k * lo (tlL_kq k))
                                                         / tlL_kq k)%Q) cp89_R17)).
  unfold tlL_sigma_hi, tlL_omega_lo. ring.
Qed.
Lemma tlL_lower_eq : forall (lo hi : Q -> Q) (x : Q),
  QeqT (tlL_lower lo hi x) ((tlL_sigma_lo lo hi x - tlL_omega_hi lo hi * x)%Q).
Proof.
  intros lo hi x. apply qeq_imp_qeqT. unfold tlL_lower.
  assert (Hpt : forall k, In k cp89_R17 ->
    (tlL_term_lo lo hi x k
     == tlL_pick k (tlL_vq k * tlL_Gsum lo (tlL_fl x k)) (tlL_vq k * tlL_Gsum hi (tlL_fl x k))
        + tlL_pick k (tlL_vq k * lo (tlL_kq k)) (tlL_vq k * hi (tlL_kq k)) * tlL_q x k)%Q).
  { intros k _. unfold tlL_term_lo, tlL_pick. destruct (Z.ltb (0 : Z) (cp89_v k)); ring. }
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_plus (fun k => tlL_pick k (tlL_vq k * tlL_Gsum lo (tlL_fl x k))
                                                         (tlL_vq k * tlL_Gsum hi (tlL_fl x k)))
                                           (fun k => (tlL_pick k (tlL_vq k * lo (tlL_kq k)) (tlL_vq k * hi (tlL_kq k))
                                                      * tlL_q x k)%Q) cp89_R17)).
  assert (Hpt2 : forall k, In k cp89_R17 ->
    (tlL_pick k (tlL_vq k * lo (tlL_kq k)) (tlL_vq k * hi (tlL_kq k)) * tlL_q x k
     == (tlL_pick k (tlL_vq k * lo (tlL_kq k)) (tlL_vq k * hi (tlL_kq k)) / tlL_kq k) * x)%Q).
  { intros k _. unfold tlL_q. apply Qeq_sym.
    exact (qeqT_imp_qeq _ _ (tlL_frac_shift (tlL_pick k (tlL_vq k * lo (tlL_kq k)) (tlL_vq k * hi (tlL_kq k)))
                                            x (tlL_kq k))). }
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt2)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_r x (fun k => (tlL_pick k (tlL_vq k * lo (tlL_kq k)) (tlL_vq k * hi (tlL_kq k))
                                                         / tlL_kq k)%Q) cp89_R17)).
  unfold tlL_sigma_lo, tlL_omega_hi. ring.
Qed.

(* The values of the table functions at an index of positive, respectively
   negative weight. *)
Lemma tlL_values_one : forall k : N, cp89_v k = (1 : Z) ->
  prod (tlL_vq k = (1 # 1)%Q)
  (prod (tlL_avq k = (1 # 1)%Q)
  (prod (tlL_vpos k = (1 # 1)%Q)
  (prod (tlL_vneg k = (0 # 1)%Q)
        (forall a b : Q, tlL_pick k a b = a)))).
Proof.
  intros k Hv. unfold tlL_vpos, tlL_vneg, tlL_pick, tlL_vq, tlL_avq. rewrite Hv.
  split; [reflexivity | split; [reflexivity | split; [reflexivity |
  split; [reflexivity | intros a b; reflexivity]]]].
Qed.

Lemma tlL_values_minus : forall k : N, cp89_v k = (-1 : Z) ->
  prod (tlL_vq k = (-1)%Q)
  (prod (tlL_avq k = (1 # 1)%Q)
  (prod (tlL_vpos k = (0 # 1)%Q)
  (prod (tlL_vneg k = (-1)%Q)
        (forall a b : Q, tlL_pick k a b = b)))).
Proof.
  intros k Hv. unfold tlL_vpos, tlL_vneg, tlL_pick, tlL_vq, tlL_avq. rewrite Hv.
  split; [reflexivity | split; [reflexivity | split; [reflexivity |
  split; [reflexivity | intros a b; reflexivity]]]].
Qed.

(* Upper and lower reading of the per-term error eps_k of the decomposition:
   every occurrence of the logarithm carries its own bracket, chosen by the
   sign of the term.  log x enters as lo x or hi x, log k as lo k or hi k,
   the factorial logarithm as the lower or the upper bracket of the reading. *)
Definition tlL_eps_hi (lo hi : Q -> Q) (clo x : Q) (k : N) : Q :=
  (tlL_Gsum hi (tlL_fl x k) - (tlL_nq x k + tlL_half) * (lo x - hi (tlL_kq k))
   + tlL_q x k - tlL_half * clo)%Q.
Definition tlL_eps_lo (lo hi : Q -> Q) (chi x : Q) (k : N) : Q :=
  (tlL_Gsum lo (tlL_fl x k) - (tlL_nq x k + tlL_half) * (hi x - lo (tlL_kq k))
   + tlL_q x k - tlL_half * chi)%Q.

(* The per-term bound (2.10) in bracket form, at every index of the
   support:  - k / x < eps_lo k  and  eps_hi k < k / x. *)
Definition tlL_hyp_210 (lo hi : Q -> Q) (clo chi x : Q) : Set :=
  forall k, In k cp89_R17 ->
    prod (QltT (- ((tlL_kq k / x)%Q)) (tlL_eps_lo lo hi chi x k))
         (QltT (tlL_eps_hi lo hi clo x k) ((tlL_kq k / x)%Q)).

(* The bounds obtained from one term: the x part carries the upper bracket
   of log x, the k part one half of the upper bracket of log k. *)
Definition tlL_bhi (lo hi : Q -> Q) (clo chi x : Q) (k : N) : Q :=
  (tlL_vq k * (tlL_nq x k + tlL_half) * hi x + tlL_avq k * tlL_half * hi (tlL_kq k)
   - tlL_vq k * tlL_q x k
   + (tlL_vpos k * (tlL_half * clo) + tlL_vneg k * (tlL_half * chi))
   + tlL_avq k * (tlL_kq k / x))%Q.
Definition tlL_blo (lo hi : Q -> Q) (clo chi x : Q) (k : N) : Q :=
  (tlL_vq k * (tlL_nq x k + tlL_half) * lo x - tlL_avq k * tlL_half * hi (tlL_kq k)
   - tlL_vq k * tlL_q x k
   + (tlL_vpos k * (tlL_half * chi) + tlL_vneg k * (tlL_half * clo))
   - tlL_avq k * (tlL_kq k / x))%Q.

Lemma tlL_term_hi_le : forall (lo hi : Q -> Q) (clo chi x : Q) (k : N),
  In k cp89_R17 ->
  QleT' (0 # 1)%Q (lo x) -> QleT' (lo x) (hi x) ->
  QleT' (0 # 1)%Q (lo (tlL_kq k)) -> QleT' (lo (tlL_kq k)) (hi (tlL_kq k)) ->
  QleT' (0 # 1)%Q x ->
  QltT (- ((tlL_kq k / x)%Q)) (tlL_eps_lo lo hi chi x k) ->
  QltT (tlL_eps_hi lo hi clo x k) ((tlL_kq k / x)%Q) ->
  QltT (tlL_term_hi lo hi x k) (tlL_bhi lo hi clo chi x k).
Proof.
  intros lo hi clo chi x k Hk Hx0 Hx1 Hk0 Hk1 Hx Hlo Hhi.
  apply qlt_imp_qltT.
  assert (Hlo' := qltT_imp_lt _ _ Hlo).
  assert (Hhi' := qltT_imp_lt _ _ Hhi).
  assert (Hx0' := qleT_imp_le _ _ Hx0). assert (Hx1' := qleT_imp_le _ _ Hx1).
  assert (Hk0' := qleT_imp_le _ _ Hk0). assert (Hk1' := qleT_imp_le _ _ Hk1).
  assert (Hx' := qleT_imp_le _ _ Hx).
  destruct (tlL_fl_facts x k Hx (tlL_R17_pos k Hk)) as [Hf0 [Hf1 Hf2]].
  assert (Hf0' := qleT_imp_le _ _ Hf0). assert (Hf1' := qleT_imp_le _ _ Hf1).
  assert (Hf2' := qltT_imp_lt _ _ Hf2).
  destruct (tlL_v_cases k Hk) as [Hv | Hv].
  - destruct (tlL_values_one k Hv) as [E1 [E2 [E3 [E4 E5]]]].
    unfold tlL_term_hi, tlL_bhi.
    rewrite E1, E2, E3, E4, (E5 (tlL_Gsum hi (tlL_fl x k)) (tlL_Gsum lo (tlL_fl x k))),
            (E5 (hi (tlL_kq k)) (lo (tlL_kq k))).
    unfold tlL_eps_hi in Hhi'. unfold tlL_half in Hhi' |- *.
    assert (Ha : (0 <= (tlL_nq x k + (1 # 2)) * (hi x - lo x))%Q)
      by (apply Qmult_le_0_compat; lra).
    assert (Hb : (0 <= (tlL_nq x k + (1 # 1) - tlL_q x k) * hi (tlL_kq k))%Q)
      by (apply Qmult_le_0_compat; lra).
    lra.
  - destruct (tlL_values_minus k Hv) as [E1 [E2 [E3 [E4 E5]]]].
    unfold tlL_term_hi, tlL_bhi.
    rewrite E1, E2, E3, E4, (E5 (tlL_Gsum hi (tlL_fl x k)) (tlL_Gsum lo (tlL_fl x k))),
            (E5 (hi (tlL_kq k)) (lo (tlL_kq k))).
    unfold tlL_eps_lo in Hlo'. unfold tlL_half in Hlo' |- *.
    assert (Hc : ((tlL_nq x k + (1 # 2) - tlL_q x k) * lo (tlL_kq k) <= (1 # 2) * lo (tlL_kq k))%Q)
      by (apply Qmult_le_compat_r; lra).
    lra.
Qed.

Lemma tlL_term_lo_ge : forall (lo hi : Q -> Q) (clo chi x : Q) (k : N),
  In k cp89_R17 ->
  QleT' (0 # 1)%Q (lo x) -> QleT' (lo x) (hi x) ->
  QleT' (0 # 1)%Q (lo (tlL_kq k)) -> QleT' (lo (tlL_kq k)) (hi (tlL_kq k)) ->
  QleT' (0 # 1)%Q x ->
  QltT (- ((tlL_kq k / x)%Q)) (tlL_eps_lo lo hi chi x k) ->
  QltT (tlL_eps_hi lo hi clo x k) ((tlL_kq k / x)%Q) ->
  QltT (tlL_blo lo hi clo chi x k) (tlL_term_lo lo hi x k).
Proof.
  intros lo hi clo chi x k Hk Hx0 Hx1 Hk0 Hk1 Hx Hlo Hhi.
  apply qlt_imp_qltT.
  assert (Hlo' := qltT_imp_lt _ _ Hlo).
  assert (Hhi' := qltT_imp_lt _ _ Hhi).
  assert (Hx0' := qleT_imp_le _ _ Hx0). assert (Hx1' := qleT_imp_le _ _ Hx1).
  assert (Hk0' := qleT_imp_le _ _ Hk0). assert (Hk1' := qleT_imp_le _ _ Hk1).
  assert (Hx' := qleT_imp_le _ _ Hx).
  destruct (tlL_fl_facts x k Hx (tlL_R17_pos k Hk)) as [Hf0 [Hf1 Hf2]].
  assert (Hf0' := qleT_imp_le _ _ Hf0). assert (Hf1' := qleT_imp_le _ _ Hf1).
  assert (Hf2' := qltT_imp_lt _ _ Hf2).
  destruct (tlL_v_cases k Hk) as [Hv | Hv].
  - destruct (tlL_values_one k Hv) as [E1 [E2 [E3 [E4 E5]]]].
    unfold tlL_term_lo, tlL_blo.
    rewrite E1, E2, E3, E4, (E5 (tlL_Gsum lo (tlL_fl x k)) (tlL_Gsum hi (tlL_fl x k))),
            (E5 (lo (tlL_kq k)) (hi (tlL_kq k))).
    unfold tlL_eps_lo in Hlo'. unfold tlL_half in Hlo' |- *.
    assert (Hd : (- (1 # 2) * lo (tlL_kq k) <= (tlL_q x k - tlL_nq x k - (1 # 2)) * lo (tlL_kq k))%Q)
      by (apply Qmult_le_compat_r; lra).
    assert (Hn : (0 <= (tlL_nq x k + (1 # 2)) * (hi x - lo x))%Q)
      by (apply Qmult_le_0_compat; lra).
    lra.
  - destruct (tlL_values_minus k Hv) as [E1 [E2 [E3 [E4 E5]]]].
    unfold tlL_term_lo, tlL_blo.
    rewrite E1, E2, E3, E4, (E5 (tlL_Gsum lo (tlL_fl x k)) (tlL_Gsum hi (tlL_fl x k))),
            (E5 (lo (tlL_kq k)) (hi (tlL_kq k))).
    unfold tlL_eps_hi in Hhi'. unfold tlL_half in Hhi' |- *.
    assert (He : (0 <= (tlL_nq x k + (1 # 1) - tlL_q x k) * hi (tlL_kq k))%Q)
      by (apply Qmult_le_0_compat; lra).
    lra.
Qed.

(* The sums of the per-term bounds over the support. *)
Lemma tlL_bhi_sum : forall (lo hi : Q -> Q) (clo chi x : Q),
  QeqT (tlL_sum (tlL_bhi lo hi clo chi x) cp89_R17)
       ((tlL_Fq x - tlL_w) * hi x + tlL_half * tlL_hsum hi + (3 # 1) * clo - ((9 # 2)%Q) * chi
        + tlL_gamma / x)%Q.
Proof.
  intros lo hi clo chi x. apply qeq_imp_qeqT.
  assert (Hpt : forall k, In k cp89_R17 ->
    (tlL_bhi lo hi clo chi x k
     == ((tlL_vq k * (tlL_nq x k + tlL_half)) * hi x
         + (tlL_half * (tlL_avq k * hi (tlL_kq k))
            + (- (tlL_vq k * tlL_q x k)
               + ((tlL_half * clo) * tlL_vpos k
                  + ((tlL_half * chi) * tlL_vneg k + tlL_avq k * (tlL_kq k / x)))))))%Q)
    by (intros k _; unfold tlL_bhi; ring).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
  rewrite !(qeqT_imp_qeq _ _ (tlL_sum_plus _ _ _)). cbn beta.
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_r (hi x) (fun k => (tlL_vq k * (tlL_nq x k + tlL_half))%Q) cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_vnq x)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_l tlL_half (fun k => (tlL_avq k * hi (tlL_kq k))%Q) cp89_R17)).
  change (tlL_sum (fun k => (tlL_avq k * hi (tlL_kq k))%Q) cp89_R17) with (tlL_hsum hi).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_opp (fun k => (tlL_vq k * tlL_q x k)%Q) cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_q x)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_l (tlL_half * clo) tlL_vpos cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ tlL_vpos_sum).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_l (tlL_half * chi) tlL_vneg cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ tlL_vneg_sum).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_abs_div x)).
  rewrite (qeqT_imp_qeq _ _ tlL_gsum_eq).
  unfold tlL_half. ring.
Qed.

Lemma tlL_blo_sum : forall (lo hi : Q -> Q) (clo chi x : Q),
  QeqT (tlL_sum (tlL_blo lo hi clo chi x) cp89_R17)
       ((tlL_Fq x - tlL_w) * lo x - tlL_half * tlL_hsum hi + (3 # 1) * chi - ((9 # 2)%Q) * clo
        - tlL_gamma / x)%Q.
Proof.
  intros lo hi clo chi x. apply qeq_imp_qeqT.
  assert (Hpt : forall k, In k cp89_R17 ->
    (tlL_blo lo hi clo chi x k
     == ((tlL_vq k * (tlL_nq x k + tlL_half)) * lo x
         + (- (tlL_half * (tlL_avq k * hi (tlL_kq k)))
            + (- (tlL_vq k * tlL_q x k)
               + ((tlL_half * chi) * tlL_vpos k
                  + ((tlL_half * clo) * tlL_vneg k + - (tlL_avq k * (tlL_kq k / x))))))))%Q)
    by (intros k _; unfold tlL_blo; ring).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_ext _ _ _ Hpt)).
  rewrite !(qeqT_imp_qeq _ _ (tlL_sum_plus _ _ _)). cbn beta.
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_r (lo x) (fun k => (tlL_vq k * (tlL_nq x k + tlL_half))%Q) cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_vnq x)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_opp (fun k => (tlL_half * (tlL_avq k * hi (tlL_kq k)))%Q) cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_l tlL_half (fun k => (tlL_avq k * hi (tlL_kq k))%Q) cp89_R17)).
  change (tlL_sum (fun k => (tlL_avq k * hi (tlL_kq k))%Q) cp89_R17) with (tlL_hsum hi).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_opp (fun k => (tlL_vq k * tlL_q x k)%Q) cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_q x)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_l (tlL_half * chi) tlL_vpos cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ tlL_vpos_sum).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_scale_l (tlL_half * clo) tlL_vneg cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ tlL_vneg_sum).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_opp (fun k => (tlL_avq k * (tlL_kq k / x))%Q) cp89_R17)).
  rewrite (qeqT_imp_qeq _ _ (tlL_sum_abs_div x)).
  rewrite (qeqT_imp_qeq _ _ tlL_gsum_eq).
  unfold tlL_half. ring.
Qed.

(* The right side of (2.5), read through hi and chi. *)
Definition tlL_rhs (hi : Q -> Q) (chi x : Q) : Q :=
  ((tlL_s_plus - tlL_w) * hi x + tlL_h hi chi + tlL_gamma / x)%Q.

(* Lemma 3 for an arbitrary reading (lo, hi) of the bracket pair and an
   arbitrary rational bracket clo <= chi of log 2 pi, under coherence
   conditions on the reading.  The per-term bound (2.10) and the boundedness
   of F are explicit hypotheses. *)
Lemma tlL_lemma3_reading : forall (lo hi : Q -> Q) (clo chi x : Q),
  QltT tlL_maxR x ->
  QleT' (0 # 1)%Q (lo x) -> QleT' (lo x) (hi x) ->
  (forall k, In k cp89_R17 ->
     prod (QleT' (0 # 1)%Q (lo (tlL_kq k))) (QleT' (lo (tlL_kq k)) (hi (tlL_kq k)))) ->
  QleT' (0 # 1)%Q clo -> QleT' clo chi ->
  tlL_hyp_210 lo hi clo chi x ->
  QleT' (Qabs ((tlL_Fq x - tlL_w)%Q)) ((tlL_s_plus - tlL_w)%Q) ->
  prod (QltT (tlL_upper lo hi x) (tlL_rhs hi chi x))
       (QltT (- (tlL_rhs hi chi x))%Q (tlL_lower lo hi x)).
Proof.
  intros lo hi clo chi x Hx Hx0 Hx1 Hcoh Hc0 Hc1 Heps HF.
  assert (Hxlt := qltT_imp_lt _ _ Hx).
  assert (Hxge : QleT' (0 # 1)%Q x) by (apply le_imp_qleT; unfold tlL_maxR in Hxlt; lra).
  assert (Hhi : forall k, In k cp89_R17 -> (tlL_term_hi lo hi x k < tlL_bhi lo hi clo chi x k)%Q).
  { intros k Hk. destruct (Heps k Hk) as [Hk1 Hk2]. destruct (Hcoh k Hk) as [Hd1 Hd2].
    exact (qltT_imp_lt _ _ (tlL_term_hi_le lo hi clo chi x k Hk Hx0 Hx1 Hd1 Hd2 Hxge Hk1 Hk2)). }
  assert (Hlo : forall k, In k cp89_R17 -> (tlL_blo lo hi clo chi x k < tlL_term_lo lo hi x k)%Q).
  { intros k Hk. destruct (Heps k Hk) as [Hk1 Hk2]. destruct (Hcoh k Hk) as [Hd1 Hd2].
    exact (qltT_imp_lt _ _ (tlL_term_lo_ge lo hi clo chi x k Hk Hx0 Hx1 Hd1 Hd2 Hxge Hk1 Hk2)). }
  assert (Hone : In (1 : N) cp89_R17) by (rewrite tlL_R17_cons; left; reflexivity).
  assert (HU : (tlL_upper lo hi x < tlL_sum (tlL_bhi lo hi clo chi x) cp89_R17)%Q).
  { unfold tlL_upper. rewrite tlL_R17_cons.
    apply qltT_imp_lt. apply tlL_sum_cons_lt.
    - exact (Hhi (1 : N) Hone).
    - intros j Hj. apply Qlt_le_weak. exact (Hhi j (tlL_In_tail j Hj)). }
  assert (HL : (tlL_sum (tlL_blo lo hi clo chi x) cp89_R17 < tlL_lower lo hi x)%Q).
  { unfold tlL_lower. rewrite tlL_R17_cons.
    apply qltT_imp_lt. apply tlL_sum_cons_lt.
    - exact (Hlo (1 : N) Hone).
    - intros j Hj. apply Qlt_le_weak. exact (Hlo j (tlL_In_tail j Hj)). }
  assert (HUs := qeqT_imp_qeq _ _ (tlL_bhi_sum lo hi clo chi x)).
  assert (HLs := qeqT_imp_qeq _ _ (tlL_blo_sum lo hi clo chi x)).
  assert (HQ := qeqT_imp_qeq _ _ tlL_w_abs).
  assert (HF' := qleT_imp_le _ _ HF).
  apply Qabs_Qle_condition in HF'.
  assert (Hx0' := qleT_imp_le _ _ Hx0). assert (Hx1' := qleT_imp_le _ _ Hx1).
  assert (Hc0' := qleT_imp_le _ _ Hc0). assert (Hc1' := qleT_imp_le _ _ Hc1).
  assert (Hgap' := qltT_imp_lt _ _ tlL_gap_pos).
  unfold tlL_s_plus, tlL_w in *.
  assert (Hsa : (0 <= ((4 # 1) - tlL_Fq x) * hi x)%Q) by (apply Qmult_le_0_compat; lra).
  assert (Hsb : (- ((4 # 1) - (3 # 2)) * lo x <= (tlL_Fq x - (3 # 2)) * lo x)%Q)
    by (apply Qmult_le_compat_r; lra).
  assert (Hsc : (0 <= ((4 # 1) - (3 # 2)) * (hi x - lo x))%Q) by (apply Qmult_le_0_compat; lra).
  split.
  - apply qlt_imp_qltT. unfold tlL_rhs, tlL_h, tlL_w. rewrite HQ.
    unfold tlL_half, tlL_s_plus in *. lra.
  - apply qlt_imp_qltT. unfold tlL_rhs, tlL_h, tlL_w. rewrite HQ.
    unfold tlL_half, tlL_s_plus in *. lra.
Qed.

(* The output face (2.5): Lemma 3 at the explicit depth K of the bracket
   pair of the ln kit.  The per-term bound (2.10) and the boundedness
   |F(x) - w| <= s_plus - w are explicit hypotheses; the face is a theorem
   of the form "if, then". *)
Lemma tlL_lemma3 : forall (K : nat) (clo chi x : Q),
  QltT tlL_maxR x ->
  QleT' (0 # 1)%Q clo -> QleT' clo chi ->
  tlL_hyp_210 (tlL_lb K) (tlL_ub K) clo chi x ->
  QleT' (Qabs ((tlL_Fq x - tlL_w)%Q)) ((tlL_s_plus - tlL_w)%Q) ->
  prod (QltT (tlL_upper (tlL_lb K) (tlL_ub K) x) (tlL_rhs (tlL_ub K) chi x))
       (QltT (- (tlL_rhs (tlL_ub K) chi x))%Q (tlL_lower (tlL_lb K) (tlL_ub K) x)).
Proof.
  intros K clo chi x Hx Hc0 Hc1 Heps HF.
  assert (Hxlt := qltT_imp_lt _ _ Hx).
  assert (Hx1 : QleT' (1 # 1)%Q x) by (apply le_imp_qleT; unfold tlL_maxR in Hxlt; lra).
  apply (tlL_lemma3_reading (tlL_lb K) (tlL_ub K) clo chi x Hx).
  - apply tlL_lb_nonneg. exact Hx1.
  - apply tlL_lb_le_ub. exact Hx1.
  - intros k Hk. split.
    + apply tlL_lb_nonneg. exact (tlL_kq_ge1 k Hk).
    + apply tlL_lb_le_ub. exact (tlL_kq_ge1 k Hk).
  - exact Hc0.
  - exact Hc1.
  - exact Heps.
  - exact HF.
Qed.

Print Assumptions tlL_lemma3.
Print Assumptions tlL_lemma3_reading.
Print Assumptions tlL_eps_sum_bound.
Print Assumptions tlL_eps_sum_bound_decomp.
Print Assumptions tlL_sigma_decomp.
Print Assumptions tlL_sigma_decomp_lb.
Print Assumptions tlL_sigma_decomp_ub.
Print Assumptions tlL_h_cert_gate.
Print Assumptions tlL_F_bound.
Print Assumptions tlL_upper_eq.
Print Assumptions tlL_lower_eq.
Print Assumptions tlL_term_hi_le.
Print Assumptions tlL_term_lo_ge.
Print Assumptions tlL_bhi_sum.
Print Assumptions tlL_blo_sum.
Print Assumptions tlL_gamma_eq.
Print Assumptions tlL_gsum_eq.
Print Assumptions tlL_w_mean.
Print Assumptions tlL_gap_sym.
Print Assumptions tlL_s_attained.
Print Assumptions tlL_lb_le_ub.
Print Assumptions tlL_lb_nonneg.
Print Assumptions tlL_ratio.
