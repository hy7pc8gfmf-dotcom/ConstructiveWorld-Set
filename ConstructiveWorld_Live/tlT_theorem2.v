(* Mission. Tailchain leaf/corollary face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import List Lia Lqa.
Require Import cwb_cp89_lnkit.

Open Scope Q_scope.

(* ==================== order carriers ==================== *)

(* The strict rational order carrier. The ln kit exports the strict order
   under the name QltT and exports no QltT'. This twin is the same type:
   it unfolds to the very same identity type, so a face stated with QltT'
   and a ln kit lemma stated with QltT are interchangeable. *)
Definition QltT' (x y : Q) : Set := Id (Qle_bool y x) false.

(* The nat order carriers, in the same identity-type pattern. *)
Definition tlT_NatLeT (a b : nat) : Set := Id (Nat.leb a b) true.

Definition tlT_NatLtT (a b : nat) : Set := Id (Nat.ltb a b) true.

(* Laws of the nat order carrier, stated in the carrier alone. *)
Lemma tlT_NatLeT_trans : forall a b c : nat,
    tlT_NatLeT a b -> tlT_NatLeT b c -> tlT_NatLeT a c.
Proof.
  intros a b c Hab Hbc. unfold tlT_NatLeT.
  pose proof (proj1 (Nat.leb_le a b) (id_eq_true _ Hab)) as Eab.
  pose proof (proj1 (Nat.leb_le b c) (id_eq_true _ Hbc)) as Ebc.
  rewrite (proj2 (Nat.leb_le a c) (Nat.le_trans a b c Eab Ebc)).
  apply id_refl.
Qed.

Lemma tlT_NatLeT_max_l : forall a b : nat, tlT_NatLeT a (Nat.max a b).
Proof.
  intros a b. unfold tlT_NatLeT.
  rewrite (proj2 (Nat.leb_le a (Nat.max a b)) (Nat.le_max_l a b)).
  apply id_refl.
Qed.

Lemma tlT_NatLeT_max_r : forall a b : nat, tlT_NatLeT b (Nat.max a b).
Proof.
  intros a b. unfold tlT_NatLeT.
  rewrite (proj2 (Nat.leb_le b (Nat.max a b)) (Nat.le_max_r a b)).
  apply id_refl.
Qed.

(* Weakening 2 <= a to 1 <= a inside the carrier. *)
Lemma tlT_NatLeT_one_of_two : forall a : nat, tlT_NatLeT 2 a -> tlT_NatLeT 1 a.
Proof.
  intros a H. unfold tlT_NatLeT.
  pose proof (proj1 (Nat.leb_le 2 a) (id_eq_true _ H)) as E.
  rewrite (proj2 (Nat.leb_le 1 a) (ltac:(lia))).
  apply id_refl.
Qed.

Lemma tlT_NatLeT_add_r : forall a m : nat, tlT_NatLeT a (a + m)%nat.
Proof.
  intros a m. unfold tlT_NatLeT.
  rewrite (proj2 (Nat.leb_le a (a + m)) (Nat.le_add_r a m)).
  apply id_refl.
Qed.

(* Laws of the boolean conjunction in the carrier. *)
Lemma tlT_andb_left : forall b c : bool, Id (andb b c) true -> Id b true.
Proof.
  intros b c H. destruct b.
  - apply id_refl.
  - exact H.
Qed.

Lemma tlT_andb_right : forall b c : bool, Id (andb b c) true -> Id c true.
Proof.
  intros b c H. destruct b.
  - exact H.
  - discriminate (id_eq_true _ H).
Qed.

Lemma tlT_andb_intro : forall b c : bool,
    Id b true -> Id c true -> Id (andb b c) true.
Proof.
  intros b c Hb Hc. rewrite (id_eq_true _ Hb), (id_eq_true _ Hc).
  apply id_refl.
Qed.

(* ==================== the nat copy in Q ==================== *)

Definition tlT_q (n : nat) : Q := (Z.of_nat n # 1)%Q.

Lemma tlT_q_pos : forall d : nat, tlT_NatLeT 1 d -> QltT' 0 (tlT_q d).
Proof.
  intros d Hd. apply qlt_imp_qltT.
  pose proof (proj1 (Nat.leb_le 1 d) (id_eq_true _ Hd)) as Hd'.
  unfold tlT_q, Qlt. cbn [Qnum Qden].
  rewrite ?Z.mul_1_r, ?Z.mul_0_l. lia.
Qed.

Lemma tlT_q_nonneg : forall d : nat, QleT' 0 (tlT_q d).
Proof.
  intro d. apply le_imp_qleT.
  unfold tlT_q, Qle. cbn [Qnum Qden].
  rewrite ?Z.mul_1_r, ?Z.mul_0_l. lia.
Qed.

Lemma tlT_q_mono : forall a b : nat, tlT_NatLeT a b -> QleT' (tlT_q a) (tlT_q b).
Proof.
  intros a b H. apply le_imp_qleT.
  pose proof (proj1 (Nat.leb_le a b) (id_eq_true _ H)) as H'.
  unfold tlT_q, Qle. cbn [Qnum Qden].
  rewrite ?Z.mul_1_r. lia.
Qed.

Lemma tlT_q_lt_inv : forall a b : nat, QltT' (tlT_q a) (tlT_q b) -> tlT_NatLtT a b.
Proof.
  intros a b H. apply qltT_imp_lt in H.
  unfold tlT_q, Qlt in H. cbn [Qnum Qden] in H.
  assert (Hab : (a < b)%nat) by lia.
  unfold tlT_NatLtT. rewrite (proj2 (Nat.ltb_lt a b) Hab).
  apply id_refl.
Qed.

Lemma tlT_natlt_succ_le : forall a b : nat, tlT_NatLtT a (S b) -> tlT_NatLeT a b.
Proof.
  intros a b H. unfold tlT_NatLtT in H.
  pose proof (proj1 (Nat.ltb_lt a (S b)) (id_eq_true _ H)) as E.
  unfold tlT_NatLeT. rewrite (proj2 (Nat.leb_le a b) (ltac:(lia))).
  apply id_refl.
Qed.

Lemma tlT_q_mul : forall a b : nat, QeqT (tlT_q (a * b)) (tlT_q a * tlT_q b).
Proof.
  intros a b. apply qeq_imp_qeqT.
  unfold tlT_q, Qmult. cbn [Qnum Qden].
  rewrite Nat2Z.inj_mul, ?Pos.mul_1_r, ?Z.mul_1_r. reflexivity.
Qed.

(* The reciprocal order on the nat copies: a larger denominator carries a
   smaller reciprocal. It is read off the contravariant strict order law of
   the reciprocals, applied to the nat copy order. *)
Lemma tlT_qinv_le : forall d e : nat,
    tlT_NatLeT 1 d -> tlT_NatLeT d e -> QleT' (/ tlT_q e) (/ tlT_q d).
Proof.
  intros d e Hd Hde.
  apply le_imp_qleT.
  apply Qnot_lt_le. intro Hlt.
  apply (proj2 (Qinv_lt_contravar (tlT_q e) (tlT_q d)
                 (qltT_imp_lt _ _ (tlT_q_pos e (tlT_NatLeT_trans 1 d e Hd Hde)))
                 (qltT_imp_lt _ _ (tlT_q_pos d Hd)))) in Hlt.
  apply (Qlt_not_le _ _ Hlt).
  apply qleT_imp_le. apply tlT_q_mono. exact Hde.
Qed.

(* Index law of the induction step: for n at least 1 and a denominator at
   least 2, every x below n + 1 divided by the denominator lies below n. *)
Lemma tlT_div_lt : forall (n d : nat) (x : Q),
    tlT_NatLeT 1 n -> tlT_NatLeT 2 d ->
    QltT' x (tlT_q (S n)) -> QltT' (x / tlT_q d) (tlT_q n).
Proof.
  intros n d x Hn Hd Hx.
  apply qlt_imp_qltT.
  pose proof (proj1 (Nat.leb_le 1 n) (id_eq_true _ Hn)) as Hn'.
  pose proof (proj1 (Nat.leb_le 2 d) (id_eq_true _ Hd)) as Hd'.
  apply (Qlt_shift_div_r x (tlT_q d) (tlT_q n)
           (qltT_imp_lt _ _ (tlT_q_pos d (tlT_NatLeT_one_of_two d Hd)))).
  rewrite <- (qeqT_imp_qeq _ _ (tlT_q_mul n d)).
  apply (Qlt_le_trans _ (tlT_q (S n))).
  - apply qltT_imp_lt. exact Hx.
  - apply qleT_imp_le. apply tlT_q_mono.
    unfold tlT_NatLeT. rewrite (proj2 (Nat.leb_le (S n) (n * d)) (ltac:(nia))).
    apply id_refl.
Qed.

Lemma tlT_div_mono_l : forall (u v : Q) (d : nat),
    QleT' u v -> QleT' (u / tlT_q d) (v / tlT_q d).
Proof.
  intros u v d H. apply qleT_imp_le in H. apply le_imp_qleT.
  change (u / tlT_q d) with (u * / tlT_q d).
  change (v / tlT_q d) with (v * / tlT_q d).
  apply Qmult_le_compat_r.
  - exact H.
  - apply Qinv_le_0_compat. apply qleT_imp_le. apply tlT_q_nonneg.
Qed.

(* The lower end of the finite segment: N / N0 is at most N / d as soon as
   the denominator d does not exceed N0. *)
Lemma tlT_seg_lo : forall (N d N0 : nat) (x : Q),
    tlT_NatLeT 1 d -> tlT_NatLeT d N0 -> QleT' (tlT_q N) x ->
    QleT' (tlT_q N / tlT_q N0) (x / tlT_q d).
Proof.
  intros N d N0 x Hd HdN0 HNx.
  apply le_imp_qleT. apply qleT_imp_le in HNx.
  apply (Qle_trans _ (tlT_q N / tlT_q d)).
  - change (tlT_q N / tlT_q N0) with (tlT_q N * / tlT_q N0).
    change (tlT_q N / tlT_q d) with (tlT_q N * / tlT_q d).
    rewrite (Qmult_comm (tlT_q N) (/ tlT_q N0)), (Qmult_comm (tlT_q N) (/ tlT_q d)).
    apply (Qmult_le_compat_r (/ tlT_q N0) (/ tlT_q d) (tlT_q N)).
    + apply qleT_imp_le. apply tlT_qinv_le; [ exact Hd | exact HdN0 ].
    + apply qleT_imp_le. apply tlT_q_nonneg.
  - apply qleT_imp_le. apply tlT_div_mono_l.
    apply le_imp_qleT. exact HNx.
Qed.

(* ==================== the integer part of a rational point ==================== *)

Definition tlT_floor (x : Q) : nat := Z.to_nat ((Qnum x / Z.pos (Qden x))%Z).

Lemma tlT_floor_le : forall x : Q, QleT' 0 x -> QleT' (tlT_q (tlT_floor x)) x.
Proof.
  intros x Hx. apply le_imp_qleT.
  assert (Hx' : (0 <= x)%Q) by exact (qleT_imp_le _ _ Hx).
  destruct x as [xn xd].
  unfold tlT_floor, tlT_q, Qle. cbn [Qnum Qden].
  remember (xn / Z.pos xd)%Z as qz eqn:Hqdef.
  assert (Hd : (0 < Z.pos xd)%Z) by apply Pos2Z.is_pos.
  assert (Hnz : (Z.pos xd <> 0)%Z) by (intro Hc; rewrite Hc in Hd; lia).
  pose proof (Z.div_mod xn (Z.pos xd) Hnz) as Hdm.
  destruct (Z.mod_pos_bound xn (Z.pos xd) Hd) as [Hm0 Hm1].
  rewrite <- Hqdef in Hdm.
  assert (Hnum0 : (0 <= xn)%Z).
  { unfold Qle in Hx'. cbn [Qnum Qden] in Hx'. lia. }
  assert (Hq0 : (0 <= qz)%Z) by (rewrite Hqdef; apply Z.div_pos; lia).
  rewrite ?Z.mul_1_r.
  rewrite Z2Nat.id by exact Hq0.
  lia.
Qed.

Lemma tlT_floor_lt : forall x : Q, QleT' 0 x -> QltT' x (tlT_q (S (tlT_floor x))).
Proof.
  intros x Hx. apply qlt_imp_qltT.
  assert (Hx' : (0 <= x)%Q) by exact (qleT_imp_le _ _ Hx);
  destruct x as [xn xd];
  unfold tlT_floor, tlT_q, Qlt. cbn [Qnum Qden];
  remember (xn / Z.pos xd)%Z as qz eqn:Hqdef;
  assert (Hd : (0 < Z.pos xd)%Z) by apply Pos2Z.is_pos;
  assert (Hnz : (Z.pos xd <> 0)%Z) by (intro Hc; rewrite Hc in Hd; lia);
  pose proof (Z.div_mod xn (Z.pos xd) Hnz) as Hdm;
  destruct (Z.mod_pos_bound xn (Z.pos xd) Hd) as [Hm0 Hm1];
  rewrite <- Hqdef in Hdm;
  assert (Hnum0 : (0 <= xn)%Z)
    by (unfold Qle in Hx'; cbn [Qnum Qden] in Hx'; lia);
  assert (Hq0 : (0 <= qz)%Z) by (rewrite Hqdef; apply Z.div_pos; lia);
  rewrite Nat2Z.inj_succ;
  rewrite Z2Nat.id by exact Hq0;
  rewrite ?Z.mul_1_r;
  rewrite <- Z.add_1_r, Z.mul_add_distr_r, Z.mul_1_l;
  rewrite (Z.mul_comm qz (Z.pos xd));
  rewrite Hdm;
  lia.
Qed.

(* ==================== list membership and bounded quantification in Set ==================== *)

(* Membership of a list, carried by Set. The standard library membership
   In is a Prop, so a Set-carried twin is used in every statement. The
   lemmas below are stated on the two carriers that occur in the data:
   nat and nat * nat. *)
Inductive tlT_InT {A : Set} (x : A) : list A -> Set :=
  | tlT_InT_head : forall l : list A, tlT_InT x (x :: l)
  | tlT_InT_tail : forall (y : A) (l : list A), tlT_InT x l -> tlT_InT x (y :: l).

Lemma tlT_InT_app_l : forall (x : nat) (l1 l2 : list nat),
    tlT_InT x l1 -> tlT_InT x (l1 ++ l2).
Proof.
  intros x l1 l2 H. induction H as [l | y l H IH].
  - apply tlT_InT_head.
  - apply tlT_InT_tail. exact IH.
Qed.

Lemma tlT_InT_app_r : forall (x : nat) (l1 l2 : list nat),
    tlT_InT x l2 -> tlT_InT x (l1 ++ l2).
Proof.
  intros x l1. induction l1 as [| a l1 IH]; intros l2 H; simpl.
  - exact H.
  - apply tlT_InT_tail. apply IH. exact H.
Qed.

Lemma tlT_InT_map_pair : forall (f : nat * nat -> nat) (p : nat * nat)
                             (l : list (nat * nat)),
    tlT_InT p l -> tlT_InT (f p) (map f l).
Proof.
  intros f p l H. induction H as [l | y l H IH].
  - apply tlT_InT_head.
  - apply tlT_InT_tail. simpl. exact IH.
Qed.

(* A member of a list all of whose elements pass a boolean test passes the
   test itself. *)
Lemma tlT_forallb_InT_nat : forall (c : nat -> bool) (l : list nat) (a : nat),
    Id (forallb c l) true -> tlT_InT a l -> Id (c a) true.
Proof.
  intros c l a H Hin. revert H.
  induction Hin as [l | y l Hin IH]; intro H.
  - exact (tlT_andb_left _ _ H).
  - apply IH. exact (tlT_andb_right _ _ H).
Qed.

Lemma tlT_forallb_InT_pair : forall (c : nat * nat -> bool) (l : list (nat * nat))
                                (p : nat * nat),
    Id (forallb c l) true -> tlT_InT p l -> Id (c p) true.
Proof.
  intros c l p H Hin. revert H.
  induction Hin as [l | y l Hin IH]; intro H.
  - exact (tlT_andb_left _ _ H).
  - apply IH. exact (tlT_andb_right _ _ H).
Qed.

Lemma tlT_forallb_app_l : forall (c : nat -> bool) (l1 l2 : list nat),
    Id (forallb c (l1 ++ l2)) true -> Id (forallb c l1) true.
Proof.
  intros c l1. induction l1 as [| a l1 IH]; intros l2 H; simpl.
  - apply id_refl.
  - apply tlT_andb_intro.
    + exact (tlT_andb_left _ _ H).
    + exact (IH l2 (tlT_andb_right _ _ H)).
Qed.

Lemma tlT_forallb_app_r : forall (c : nat -> bool) (l1 l2 : list nat),
    Id (forallb c (l1 ++ l2)) true -> Id (forallb c l2) true.
Proof.
  intros c l1. induction l1 as [| a l1 IH]; intros l2 H; simpl.
  - exact H.
  - exact (IH l2 (tlT_andb_right _ _ H)).
Qed.

(* ==================== finite sums over lists ==================== *)

Fixpoint tlT_sumf {A : Set} (f : A -> Q) (l : list A) : Q :=
  match l with
  | nil => 0
  | a :: l' => f a + tlT_sumf f l'
  end.

(* The two sum laws below are used on the interval pairs only. *)
Lemma tlT_sumf_zero_pair : forall l : list (nat * nat),
    QeqT (tlT_sumf (fun _ : nat * nat => 0) l) 0.
Proof.
  intro l. induction l as [| a l IH].
  - apply id_refl.
  - cbn [tlT_sumf]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ IH). reflexivity.
Qed.

Lemma tlT_sumf_minus_pair : forall (f g : nat * nat -> Q) (l : list (nat * nat)),
    QeqT (tlT_sumf (fun a => f a - g a) l) (tlT_sumf f l - tlT_sumf g l).
Proof.
  intros f g l. induction l as [| a l IH].
  - apply id_refl.
  - cbn [tlT_sumf]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ IH). lra.
Qed.

(* Depth alignment: if each list term is bounded by a fixed value from some
   depth on, then the depth-wise sums of the terms are bounded by the sum
   of the values from the largest of the term depths on. The law is stated
   on each of the two carriers of the data. *)
Lemma tlT_sumf_eventually_nat :
  forall (f : nat -> nat -> Q) (g : nat -> Q) (l : list nat),
    (forall a : nat, tlT_InT a l ->
       { K0 : nat & forall K : nat, tlT_NatLeT K0 K -> QleT' (f K a) (g a) }) ->
    { K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
       QleT' (tlT_sumf (fun a => f K a) l) (tlT_sumf g l) }.
Proof.
  intros f g l. induction l as [| a l IH]; intro H.
  - exists 0%nat. intros K _.
    apply le_imp_qleT. apply Qle_refl.
  - destruct (H a (tlT_InT_head a l)) as [K1 H1].
    destruct (IH (fun b Hb => H b (tlT_InT_tail b a l Hb))) as [K2 H2].
    exists (Nat.max K1 K2). intros K HK.
    cbn [tlT_sumf].
    apply le_imp_qleT.
    pose proof (H1 K (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_l K1 K2) HK)) as H1K.
    pose proof (H2 K (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_r K1 K2) HK)) as H2K.
    apply qleT_imp_le in H1K. apply qleT_imp_le in H2K.
    lra.
Qed.

Lemma tlT_sumf_eventually_pair :
  forall (f : nat -> nat * nat -> Q) (g : nat * nat -> Q) (l : list (nat * nat)),
    (forall p : nat * nat, tlT_InT p l ->
       { K0 : nat & forall K : nat, tlT_NatLeT K0 K -> QleT' (f K p) (g p) }) ->
    { K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
       QleT' (tlT_sumf (fun p => f K p) l) (tlT_sumf g l) }.
Proof.
  intros f g l. induction l as [| p l IH]; intro H.
  - exists 0%nat. intros K _.
    apply le_imp_qleT. apply Qle_refl.
  - destruct (H p (tlT_InT_head p l)) as [K1 H1].
    destruct (IH (fun q Hq => H q (tlT_InT_tail q p l Hq))) as [K2 H2].
    exists (Nat.max K1 K2). intros K HK.
    cbn [tlT_sumf].
    apply le_imp_qleT.
    pose proof (H1 K (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_l K1 K2) HK)) as H1K.
    pose proof (H2 K (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_r K1 K2) HK)) as H2K.
    apply qleT_imp_le in H1K. apply qleT_imp_le in H2K.
    lra.
Qed.

(* ==================== the instance data and the constants (2.30), (2.31) ==================== *)

(* The finite data of Theorem 2: the threshold N, the bound N0 of every
   denominator, the two omega values, the two lambda bounds of the finite
   segment, and the four index lists. Aup carries the denominators a_s with
   s- < s <= s+, Alo those with 1 < s <= s+, I and J carry the interval
   pairs (b_k, c_k). Nothing of a concrete instance is fixed here. *)
Record tlT_data : Set := tlT_mkData {
  tlT_N : nat;
  tlT_N0 : nat;
  tlT_om_plus : Q;
  tlT_om_minus : Q;
  tlT_lam_plus : Q -> Q;
  tlT_lam_minus : Q -> Q;
  tlT_Aup : list nat;
  tlT_Alo : list nat;
  tlT_I : list (nat * nat);
  tlT_J : list (nat * nat)
}.

(* The lambda bounds evaluated at the point N / d. *)
Definition tlT_lam_plus_at (D : tlT_data) (d : nat) : Q :=
  tlT_lam_plus D (tlT_q (tlT_N D) / tlT_q d).

Definition tlT_lam_minus_at (D : tlT_data) (d : nat) : Q :=
  tlT_lam_minus D (tlT_q (tlT_N D) / tlT_q d).

(* The share of one denominator: lambda(N / d) / d. *)
Definition tlT_share_plus (D : tlT_data) (d : nat) : Q :=
  tlT_lam_plus_at D d / tlT_q d.

Definition tlT_share_minus (D : tlT_data) (d : nat) : Q :=
  tlT_lam_minus_at D d / tlT_q d.

(* The share of one interval pair: lambda-(N / b) / b - lambda+(N / c) / c. *)
Definition tlT_pair_lam (D : tlT_data) (p : nat * nat) : Q :=
  tlT_share_minus D (fst p) - tlT_share_plus D (snd p).

(* The constant L_plus of (2.30). *)
Definition tlT_L_plus (D : tlT_data) : Q :=
  tlT_om_plus D + tlT_sumf (tlT_share_plus D) (tlT_Aup D)
  - tlT_sumf (tlT_pair_lam D) (tlT_I D).

(* The constant L_minus of (2.31). *)
Definition tlT_L_minus (D : tlT_data) : Q :=
  tlT_om_minus D - tlT_sumf (tlT_share_plus D) (tlT_Alo D)
  + tlT_sumf (tlT_pair_lam D) (tlT_J D).

(* ==================== the bracket families and the identity expressions ==================== *)

(* lo K y and hi K y are the lower and the upper bracket of psi(y) / y at
   depth K; slo K x and shi K x those of sigma(x) / x. The share of one
   denominator at depth K is the bracket value at the divided point,
   divided by the denominator. *)
Definition tlT_term (b : nat -> Q -> Q) (K : nat) (x : Q) (d : nat) : Q :=
  b K (x / tlT_q d) / tlT_q d.

(* The share of one interval pair at depth K. *)
Definition tlT_pair_term (lo hi : nat -> Q -> Q) (K : nat) (x : Q) (p : nat * nat) : Q :=
  tlT_term lo K x (fst p) - tlT_term hi K x (snd p).

(* The right side of (2.13) below the sigma bracket, and the right side of
   (2.14) above the sigma bracket, both at depth K. *)
Definition tlT_Tplus (lo hi : nat -> Q -> Q) (K : nat) (x : Q)
    (Aup : list nat) (I : list (nat * nat)) : Q :=
  tlT_sumf (fun a => tlT_term hi K x a) Aup
  - tlT_sumf (fun p => tlT_pair_term lo hi K x p) I.

Definition tlT_Tminus (lo hi : nat -> Q -> Q) (K : nat) (x : Q)
    (Alo : list nat) (J : list (nat * nat)) : Q :=
  - tlT_sumf (fun a => tlT_term hi K x a) Alo
  + tlT_sumf (fun p => tlT_pair_term lo hi K x p) J.

(* ==================== the input types ==================== *)

(* Mixed validity of the psi bracket in the depth: the upper bracket
   decreases with the depth, the lower bracket increases with it. *)
Definition tlT_mono_hi (hi : nat -> Q -> Q) : Set :=
  forall (K K' : nat) (y : Q), tlT_NatLeT K K' -> QleT' (hi K' y) (hi K y).

Definition tlT_mono_lo (lo : nat -> Q -> Q) : Set :=
  forall (K K' : nat) (y : Q), tlT_NatLeT K K' -> QleT' (lo K y) (lo K' y).

(* The Chebyshev identity (2.13) in bracket form, at every depth: the
   lower bracket of psi(x) / x stays below the upper bracket of the right
   side, each term of the right side being taken on its safe side. *)
Definition tlT_hyp_213 (lo hi slo shi : nat -> Q -> Q) (N : nat)
    (Aup : list nat) (I : list (nat * nat)) : Set :=
  forall (K : nat) (x : Q), QleT' (tlT_q N) x ->
    QleT' (lo K x) (shi K x + tlT_Tplus lo hi K x Aup I).

(* The Chebyshev identity (2.14) in bracket form, at every depth. *)
Definition tlT_hyp_214 (lo hi slo shi : nat -> Q -> Q) (N : nat)
    (Alo : list nat) (J : list (nat * nat)) : Set :=
  forall (K : nat) (x : Q), QleT' (tlT_q N) x ->
    QleT' (slo K x + tlT_Tminus lo hi K x Alo J) (hi K x).

(* The sigma window (2.29) with room for the bracket width: from some depth
   on, the upper sigma bracket plus the width of the psi bracket at x stays
   below omega+, and the lower sigma bracket minus that width stays above
   omega-. The paper reads it at zero width, omega- < sigma(x)/x < omega+;
   the bracket form needs the room because the step bounds the upper
   bracket of psi(x) / x, not the function itself. *)
Definition tlT_hyp_window (lo hi slo shi : nat -> Q -> Q)
    (om_plus om_minus : Q) (N : nat) : Set :=
  forall x : Q, QleT' (tlT_q N) x ->
    { K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
        prod (QltT' (hi K x - lo K x + shi K x) om_plus)
             (QltT' om_minus (slo K x - (hi K x - lo K x))) }.

(* Order of the lambda bounds on the finite segment: lambda+ does not
   increase and lambda- does not decrease below N. *)
Definition tlT_hyp_lam (N : nat) (lam_minus lam_plus : Q -> Q) : Set :=
  forall p q : Q, QleT' p q -> QltT' q (tlT_q N) ->
    prod (QleT' (lam_plus q) (lam_plus p)) (QleT' (lam_minus p) (lam_minus q)).

(* The bound L+ above psi(t) / t from some depth on, the bound L- below it,
   and the pair of both: the bracket form of L- < psi(t)/t < L+. *)
Definition tlT_bnd_hi (hi : nat -> Q -> Q) (L : Q) (t : Q) : Set :=
  { K0 : nat & forall K : nat, tlT_NatLeT K0 K -> QltT' (hi K t) L }.

Definition tlT_bnd_lo (lo : nat -> Q -> Q) (L : Q) (t : Q) : Set :=
  { K0 : nat & forall K : nat, tlT_NatLeT K0 K -> QltT' L (lo K t) }.

Definition tlT_bounds (lo hi : nat -> Q -> Q) (Lm Lp : Q) (t : Q) : Set :=
  prod (tlT_bnd_hi hi Lp t) (tlT_bnd_lo lo Lm t).

(* The finite segment (2.28): the certificate type of the concrete table.
   On N / N0 <= x < N the upper bracket of psi(x) / x is bounded by
   lambda+(x) and the lower bracket by lambda-(x), from some depth on. *)
Definition tlT_base (N N0 : nat) (lam_minus lam_plus : Q -> Q)
    (lo hi : nat -> Q -> Q) : Set :=
  forall x : Q, QleT' (tlT_q N / tlT_q N0) x -> QltT' x (tlT_q N) ->
    prod ({ K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
              QleT' (hi K x) (lam_plus x) })
         ({ K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
              QleT' (lam_minus x) (lo K x) }).

(* ==================== the conditions (2.32), (2.33) and the denominators ==================== *)

(* The conditions (2.32), (2.33) as a boolean test on the data:
   L+ <= lambda+(N / a_s) for s- < s <= s+ and for 1 < s <= s+,
   lambda-(N / b_k) <= L- and L+ <= lambda+(N / c_k) for k in I and in J.
   On a concrete instance the test is closed by computation. *)
Definition tlT_pair_compat_ok (D : tlT_data) (l : list (nat * nat)) : bool :=
  forallb (fun p : nat * nat =>
             andb (Qle_bool (tlT_lam_minus_at D (fst p)) (tlT_L_minus D))
                  (Qle_bool (tlT_L_plus D) (tlT_lam_plus_at D (snd p)))) l.

Definition tlT_compat_ok (D : tlT_data) : bool :=
  andb (forallb (fun a : nat => Qle_bool (tlT_L_plus D) (tlT_lam_plus_at D a))
                  (tlT_Aup D ++ tlT_Alo D))
       (andb (tlT_pair_compat_ok D (tlT_I D)) (tlT_pair_compat_ok D (tlT_J D))).

(* Every denominator of the data: N is at least 2, and each denominator is
   at least 2 and at most N0. *)
Definition tlT_denoms (D : tlT_data) : list nat :=
  tlT_Aup D ++ tlT_Alo D
  ++ map fst (tlT_I D) ++ map snd (tlT_I D)
  ++ map fst (tlT_J D) ++ map snd (tlT_J D).

Definition tlT_denoms_ok (D : tlT_data) : bool :=
  andb (Nat.leb 2 (tlT_N D))
       (forallb (fun d : nat => andb (Nat.leb 2 d) (Nat.leb d (tlT_N0 D)))
                (tlT_denoms D)).

(* Reading the boolean tests off the data, member by member. *)
Lemma tlT_compat_Aup : forall (D : tlT_data), Id (tlT_compat_ok D) true ->
    forall a : nat, tlT_InT a (tlT_Aup D) -> QleT' (tlT_L_plus D) (tlT_lam_plus_at D a).
Proof.
  intros D H a Hin.
  assert (Hl : Id (forallb (fun a : nat => Qle_bool (tlT_L_plus D) (tlT_lam_plus_at D a))
                         (tlT_Aup D ++ tlT_Alo D)) true)
    by exact (tlT_andb_left _ _ H).
  exact (tlT_forallb_InT_nat _ _ a (tlT_forallb_app_l _ _ _ Hl) Hin).
Qed.

Lemma tlT_compat_Alo : forall (D : tlT_data), Id (tlT_compat_ok D) true ->
    forall a : nat, tlT_InT a (tlT_Alo D) -> QleT' (tlT_L_plus D) (tlT_lam_plus_at D a).
Proof.
  intros D H a Hin.
  assert (Hl : Id (forallb (fun a : nat => Qle_bool (tlT_L_plus D) (tlT_lam_plus_at D a))
                         (tlT_Aup D ++ tlT_Alo D)) true)
    by exact (tlT_andb_left _ _ H).
  exact (tlT_forallb_InT_nat _ _ a (tlT_forallb_app_r _ _ _ Hl) Hin).
Qed.

Lemma tlT_compat_pair : forall (D : tlT_data) (l : list (nat * nat)),
    Id (tlT_pair_compat_ok D l) true ->
    forall p : nat * nat, tlT_InT p l ->
    prod (QleT' (tlT_lam_minus_at D (fst p)) (tlT_L_minus D))
         (QleT' (tlT_L_plus D) (tlT_lam_plus_at D (snd p))).
Proof.
  intros D l H p Hin.
  assert (Hb := tlT_forallb_InT_pair _ _ p H Hin).
  split.
  - exact (tlT_andb_left _ _ Hb).
  - exact (tlT_andb_right _ _ Hb).
Qed.

Lemma tlT_N_ge_two : forall D : tlT_data, Id (tlT_denoms_ok D) true ->
    tlT_NatLeT 2 (tlT_N D).
Proof.
  intros D H. exact (tlT_andb_left _ _ H).
Qed.

Lemma tlT_denoms_bound : forall D : tlT_data, Id (tlT_denoms_ok D) true ->
    forall d : nat, tlT_InT d (tlT_denoms D) ->
    prod (tlT_NatLeT 2 d) (tlT_NatLeT d (tlT_N0 D)).
Proof.
  intros D H d Hin.
  assert (Hb := tlT_forallb_InT_nat _ _ d (tlT_andb_right _ _ H) Hin).
  split.
  - exact (tlT_andb_left _ _ Hb).
  - exact (tlT_andb_right _ _ Hb).
Qed.

Lemma tlT_denoms_Aup : forall (D : tlT_data) (d : nat),
    tlT_InT d (tlT_Aup D) -> tlT_InT d (tlT_denoms D).
Proof.
  intros D d H. unfold tlT_denoms.
  apply tlT_InT_app_l. exact H.
Qed.

Lemma tlT_denoms_Alo : forall (D : tlT_data) (d : nat),
    tlT_InT d (tlT_Alo D) -> tlT_InT d (tlT_denoms D).
Proof.
  intros D d H. unfold tlT_denoms.
  apply tlT_InT_app_r. apply tlT_InT_app_l. exact H.
Qed.

Lemma tlT_denoms_fst_I : forall (D : tlT_data) (p : nat * nat),
    tlT_InT p (tlT_I D) -> tlT_InT (fst p) (tlT_denoms D).
Proof.
  intros D p H. unfold tlT_denoms.
  apply tlT_InT_app_r. apply tlT_InT_app_r. apply tlT_InT_app_l.
  apply (tlT_InT_map_pair fst). exact H.
Qed.

Lemma tlT_denoms_snd_I : forall (D : tlT_data) (p : nat * nat),
    tlT_InT p (tlT_I D) -> tlT_InT (snd p) (tlT_denoms D).
Proof.
  intros D p H. unfold tlT_denoms.
  apply tlT_InT_app_r. apply tlT_InT_app_r. apply tlT_InT_app_r.
  apply tlT_InT_app_l. apply (tlT_InT_map_pair snd). exact H.
Qed.

Lemma tlT_denoms_fst_J : forall (D : tlT_data) (p : nat * nat),
    tlT_InT p (tlT_J D) -> tlT_InT (fst p) (tlT_denoms D).
Proof.
  intros D p H. unfold tlT_denoms.
  apply tlT_InT_app_r. apply tlT_InT_app_r. apply tlT_InT_app_r.
  apply tlT_InT_app_r. apply tlT_InT_app_l. apply (tlT_InT_map_pair fst). exact H.
Qed.

Lemma tlT_denoms_snd_J : forall (D : tlT_data) (p : nat * nat),
    tlT_InT p (tlT_J D) -> tlT_InT (snd p) (tlT_denoms D).
Proof.
  intros D p H. unfold tlT_denoms.
  apply tlT_InT_app_r. apply tlT_InT_app_r. apply tlT_InT_app_r.
  apply tlT_InT_app_r. apply tlT_InT_app_r. apply (tlT_InT_map_pair snd). exact H.
Qed.

(* ==================== the per-denominator bounds ==================== *)

(* Upper bound at one denominator. For x in [n, n + 1) and n >= N the upper
   bracket of psi(x / d) / (x / d) is bounded by lambda+(N / d) from some
   depth on: by the induction input when x / d lies in [N, n), and by the
   finite segment when x / d lies below N. The paper uses the index law
   N / d <= x / d < (n + 1) / d < n and the order of the lambda bounds. *)
Lemma tlT_den_hi : forall (D : tlT_data) (lo hi : nat -> Q -> Q) (n d : nat) (x : Q),
    tlT_NatLeT 2 (tlT_N D) ->
    tlT_NatLeT (tlT_N D) n ->
    QleT' (tlT_q n) x -> QltT' x (tlT_q (S n)) ->
    tlT_NatLeT 2 d -> tlT_NatLeT d (tlT_N0 D) ->
    tlT_mono_hi hi ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    QleT' (tlT_L_plus D) (tlT_lam_plus_at D d) ->
    (forall t : Q, QleT' (tlT_q (tlT_N D)) t -> QltT' t (tlT_q n) ->
       tlT_bnd_hi hi (tlT_L_plus D) t) ->
    { K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
        QleT' (hi K (x / tlT_q d)) (tlT_lam_plus_at D d) }.
Proof.
  intros D lo hi n d x HN Hn Hx1 Hx2 Hd2 HdN0 Hmono Hlam Hbase Hcompat HIH.
  assert (HNx : QleT' (tlT_q (tlT_N D)) x).
  { apply le_imp_qleT. apply qleT_imp_le in Hx1.
    pose proof (qleT_imp_le _ _ (tlT_q_mono (tlT_N D) n Hn)). lra. }
  destruct (Qle_bool (tlT_q (tlT_N D)) (x / tlT_q d)) eqn:E.
  - destruct (HIH (x / tlT_q d) (qleT_of _ _ E)
               (tlT_div_lt n d x (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_one_of_two _ HN) Hn)
                  Hd2 Hx2)) as [K1 H1].
    exists K1. intros K HK.
    apply le_imp_qleT.
    pose proof (H1 K HK) as H1K. pose proof (Hmono K1 K (x / tlT_q d) HK) as HmK.
    apply qltT_imp_lt in H1K. apply qleT_imp_le in HmK.
    apply qleT_imp_le in Hcompat.
    unfold tlT_lam_plus_at in *. lra.
  - assert (Hylt : QltT' (x / tlT_q d) (tlT_q (tlT_N D))) by exact (qltT_of _ _ E).
    assert (Hyge : QleT' (tlT_q (tlT_N D) / tlT_q (tlT_N0 D)) (x / tlT_q d))
      by exact (tlT_seg_lo (tlT_N D) d (tlT_N0 D) x (tlT_NatLeT_one_of_two d Hd2)
                  HdN0 HNx).
    assert (Hyd : QleT' (tlT_q (tlT_N D) / tlT_q d) (x / tlT_q d))
      by exact (tlT_div_mono_l _ _ d HNx).
    destruct (Hbase (x / tlT_q d) Hyge Hylt) as [[K2 H2] [K2' H2']].
    destruct (Hlam (tlT_q (tlT_N D) / tlT_q d) (x / tlT_q d) Hyd Hylt) as [Hlp Hlm].
    exists K2. intros K HK.
    apply le_imp_qleT.
    pose proof (H2 K HK) as H2K. apply qleT_imp_le in H2K. apply qleT_imp_le in Hlp.
    unfold tlT_lam_plus_at in *. lra.
Qed.

(* Lower bound at one denominator, in the same two ranges. *)
Lemma tlT_den_lo : forall (D : tlT_data) (lo hi : nat -> Q -> Q) (n d : nat) (x : Q),
    tlT_NatLeT 2 (tlT_N D) ->
    tlT_NatLeT (tlT_N D) n ->
    QleT' (tlT_q n) x -> QltT' x (tlT_q (S n)) ->
    tlT_NatLeT 2 d -> tlT_NatLeT d (tlT_N0 D) ->
    tlT_mono_lo lo ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    QleT' (tlT_lam_minus_at D d) (tlT_L_minus D) ->
    (forall t : Q, QleT' (tlT_q (tlT_N D)) t -> QltT' t (tlT_q n) ->
       tlT_bnd_lo lo (tlT_L_minus D) t) ->
    { K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
        QleT' (tlT_lam_minus_at D d) (lo K (x / tlT_q d)) }.
Proof.
  intros D lo hi n d x HN Hn Hx1 Hx2 Hd2 HdN0 Hmono Hlam Hbase Hcompat HIH.
  assert (HNx : QleT' (tlT_q (tlT_N D)) x).
  { apply le_imp_qleT. apply qleT_imp_le in Hx1.
    pose proof (qleT_imp_le _ _ (tlT_q_mono (tlT_N D) n Hn)). lra. }
  destruct (Qle_bool (tlT_q (tlT_N D)) (x / tlT_q d)) eqn:E.
  - destruct (HIH (x / tlT_q d) (qleT_of _ _ E)
               (tlT_div_lt n d x (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_one_of_two _ HN) Hn)
                  Hd2 Hx2)) as [K1 H1].
    exists K1. intros K HK.
    apply le_imp_qleT.
    pose proof (H1 K HK) as H1K. pose proof (Hmono K1 K (x / tlT_q d) HK) as HmK.
    apply qltT_imp_lt in H1K. apply qleT_imp_le in HmK.
    apply qleT_imp_le in Hcompat.
    unfold tlT_lam_minus_at in *. lra.
  - assert (Hylt : QltT' (x / tlT_q d) (tlT_q (tlT_N D))) by exact (qltT_of _ _ E).
    assert (Hyge : QleT' (tlT_q (tlT_N D) / tlT_q (tlT_N0 D)) (x / tlT_q d))
      by exact (tlT_seg_lo (tlT_N D) d (tlT_N0 D) x (tlT_NatLeT_one_of_two d Hd2)
                  HdN0 HNx).
    assert (Hyd : QleT' (tlT_q (tlT_N D) / tlT_q d) (x / tlT_q d))
      by exact (tlT_div_mono_l _ _ d HNx).
    destruct (Hbase (x / tlT_q d) Hyge Hylt) as [[K2' H2'] [K2 H2]].
    destruct (Hlam (tlT_q (tlT_N D) / tlT_q d) (x / tlT_q d) Hyd Hylt) as [Hlp Hlm].
    exists K2. intros K HK.
    apply le_imp_qleT.
    pose proof (H2 K HK) as H2K. apply qleT_imp_le in H2K. apply qleT_imp_le in Hlm.
    unfold tlT_lam_minus_at in *. lra.
Qed.

(* The same two bounds in share form, divided by the denominator. *)
Lemma tlT_den_hi_share : forall (D : tlT_data) (lo hi : nat -> Q -> Q) (n d : nat) (x : Q),
    tlT_NatLeT 2 (tlT_N D) ->
    tlT_NatLeT (tlT_N D) n ->
    QleT' (tlT_q n) x -> QltT' x (tlT_q (S n)) ->
    tlT_NatLeT 2 d -> tlT_NatLeT d (tlT_N0 D) ->
    tlT_mono_hi hi ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    QleT' (tlT_L_plus D) (tlT_lam_plus_at D d) ->
    (forall t : Q, QleT' (tlT_q (tlT_N D)) t -> QltT' t (tlT_q n) ->
       tlT_bnd_hi hi (tlT_L_plus D) t) ->
    { K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
        QleT' (tlT_term hi K x d) (tlT_share_plus D d) }.
Proof.
  intros D lo hi n d x HN Hn Hx1 Hx2 Hd2 HdN0 Hmono Hlam Hbase Hcompat HIH.
  destruct (tlT_den_hi D lo hi n d x HN Hn Hx1 Hx2 Hd2 HdN0 Hmono Hlam Hbase Hcompat HIH)
    as [K0 H0].
  exists K0. intros K HK.
  unfold tlT_term, tlT_share_plus.
  exact (tlT_div_mono_l _ _ d (H0 K HK)).
Qed.

Lemma tlT_den_lo_share : forall (D : tlT_data) (lo hi : nat -> Q -> Q) (n d : nat) (x : Q),
    tlT_NatLeT 2 (tlT_N D) ->
    tlT_NatLeT (tlT_N D) n ->
    QleT' (tlT_q n) x -> QltT' x (tlT_q (S n)) ->
    tlT_NatLeT 2 d -> tlT_NatLeT d (tlT_N0 D) ->
    tlT_mono_lo lo ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    QleT' (tlT_lam_minus_at D d) (tlT_L_minus D) ->
    (forall t : Q, QleT' (tlT_q (tlT_N D)) t -> QltT' t (tlT_q n) ->
       tlT_bnd_lo lo (tlT_L_minus D) t) ->
    { K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
        QleT' (tlT_share_minus D d) (tlT_term lo K x d) }.
Proof.
  intros D lo hi n d x HN Hn Hx1 Hx2 Hd2 HdN0 Hmono Hlam Hbase Hcompat HIH.
  destruct (tlT_den_lo D lo hi n d x HN Hn Hx1 Hx2 Hd2 HdN0 Hmono Hlam Hbase Hcompat HIH)
    as [K0 H0].
  exists K0. intros K HK.
  unfold tlT_term, tlT_share_minus.
  exact (tlT_div_mono_l _ _ d (H0 K HK)).
Qed.

(* One interval pair: from some depth on, the bracket pair term dominates
   the lambda pair share. The lower bracket enters at b, the upper bracket
   at c, exactly as in the right sides of (2.13) and (2.14). *)
Lemma tlT_pair_slack : forall (D : tlT_data) (lo hi : nat -> Q -> Q) (n : nat) (x : Q)
                           (p : nat * nat),
    Id (tlT_denoms_ok D) true ->
    tlT_NatLeT 2 (tlT_N D) ->
    tlT_NatLeT (tlT_N D) n ->
    QleT' (tlT_q n) x -> QltT' x (tlT_q (S n)) ->
    tlT_mono_hi hi -> tlT_mono_lo lo ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    prod (QleT' (tlT_lam_minus_at D (fst p)) (tlT_L_minus D))
         (QleT' (tlT_L_plus D) (tlT_lam_plus_at D (snd p))) ->
    prod (tlT_NatLeT 2 (fst p)) (tlT_NatLeT (fst p) (tlT_N0 D)) ->
    prod (tlT_NatLeT 2 (snd p)) (tlT_NatLeT (snd p) (tlT_N0 D)) ->
    (forall t : Q, QleT' (tlT_q (tlT_N D)) t -> QltT' t (tlT_q n) ->
       tlT_bounds lo hi (tlT_L_minus D) (tlT_L_plus D) t) ->
    { K0 : nat & forall K : nat, tlT_NatLeT K0 K ->
        QleT' (tlT_pair_lam D p - tlT_pair_term lo hi K x p) 0 }.
Proof.
  intros D lo hi n x p Hok HN2 Hn Hx1 Hx2 HmonoHi HmonoLo Hlam Hbase Hcp Hdb Hdc HIH.
  destruct (tlT_den_hi_share D lo hi n (snd p) x HN2 Hn Hx1 Hx2
              (fst Hdc) (snd Hdc) HmonoHi Hlam Hbase
              (snd Hcp) (fun t H1 H2 => fst (HIH t H1 H2))) as [Kc Hc'].
  destruct (tlT_den_lo_share D lo hi n (fst p) x HN2 Hn Hx1 Hx2
              (fst Hdb) (snd Hdb) HmonoLo Hlam Hbase
              (fst Hcp) (fun t H1 H2 => snd (HIH t H1 H2))) as [Kb Hb'].
  exists (Nat.max Kc Kb). intros K HK.
  pose proof (Hc' K (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_l Kc Kb) HK)) as HKc.
  pose proof (Hb' K (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_r Kc Kb) HK)) as HKb.
  apply qleT_imp_le in HKc. apply qleT_imp_le in HKb.
  unfold tlT_pair_lam, tlT_pair_term, tlT_term, tlT_share_minus, tlT_share_plus in *.
  apply le_imp_qleT. lra.
Qed.

(* ==================== the one-sided steps ==================== *)

(* Upper side of the step on [n, n + 1): (2.35) followed by the induction
   input and the finite segment. The strictness is that of the sigma
   window; the depth is aligned on the window depth and the term depths. *)
Lemma tlT_step_hi : forall (D : tlT_data) (lo hi slo shi : nat -> Q -> Q)
                        (n : nat) (x : Q),
    Id (tlT_denoms_ok D) true -> Id (tlT_compat_ok D) true ->
    tlT_NatLeT (tlT_N D) n ->
    QleT' (tlT_q n) x -> QltT' x (tlT_q (S n)) ->
    tlT_mono_hi hi -> tlT_mono_lo lo ->
    tlT_hyp_213 lo hi slo shi (tlT_N D) (tlT_Aup D) (tlT_I D) ->
    tlT_hyp_window lo hi slo shi (tlT_om_plus D) (tlT_om_minus D) (tlT_N D) ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    (forall t : Q, QleT' (tlT_q (tlT_N D)) t -> QltT' t (tlT_q n) ->
       tlT_bounds lo hi (tlT_L_minus D) (tlT_L_plus D) t) ->
    tlT_bnd_hi hi (tlT_L_plus D) x.
Proof.
  intros D lo hi slo shi n x Hok Hc Hn Hx1 Hx2 HmonoHi HmonoLo H213 Hwin Hlam Hbase HIH.
  assert (HN2 : tlT_NatLeT 2 (tlT_N D)) by exact (tlT_N_ge_two D Hok).
  assert (HNx : QleT' (tlT_q (tlT_N D)) x).
  { apply le_imp_qleT. apply qleT_imp_le in Hx1.
    pose proof (qleT_imp_le _ _ (tlT_q_mono (tlT_N D) n Hn)). lra. }
  destruct (Hwin x HNx) as [Kw Hw].
  destruct (tlT_sumf_eventually_nat (fun K a => tlT_term hi K x a)
              (tlT_share_plus D) (tlT_Aup D)
    (fun a Hin =>
       tlT_den_hi_share D lo hi n a x HN2 Hn Hx1 Hx2
         (fst (tlT_denoms_bound D Hok a (tlT_denoms_Aup D a Hin)))
         (snd (tlT_denoms_bound D Hok a (tlT_denoms_Aup D a Hin)))
         HmonoHi Hlam Hbase (tlT_compat_Aup D Hc a Hin)
         (fun t H1 H2 => fst (HIH t H1 H2))))
    as [KA HA].
  destruct (tlT_sumf_eventually_pair
              (fun K p => tlT_pair_lam D p - tlT_pair_term lo hi K x p)
              (fun _ : nat * nat => 0) (tlT_I D)
    (fun p Hin =>
       tlT_pair_slack D lo hi n x p Hok HN2 Hn Hx1 Hx2 HmonoHi HmonoLo Hlam Hbase
         (tlT_compat_pair D (tlT_I D) (tlT_andb_left _ _ (tlT_andb_right _ _ Hc)) p Hin)
         (tlT_denoms_bound D Hok (fst p) (tlT_denoms_fst_I D p Hin))
         (tlT_denoms_bound D Hok (snd p) (tlT_denoms_snd_I D p Hin))
         HIH))
    as [KI HI].
  exists (Nat.max Kw (Nat.max KA KI)). intros K HK.
  apply qlt_imp_qltT.
  pose proof (Hw K (tlT_NatLeT_trans _ _ _
             (tlT_NatLeT_max_l Kw (Nat.max KA KI)) HK)) as HW.
  pose proof (HA K (tlT_NatLeT_trans _ _ _
             (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_l KA KI)
                (tlT_NatLeT_max_r Kw (Nat.max KA KI))) HK)) as HAK.
  pose proof (HI K (tlT_NatLeT_trans _ _ _
             (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_r KA KI)
                (tlT_NatLeT_max_r Kw (Nat.max KA KI))) HK)) as HIK.
  cbv beta in HAK, HIK.
  pose proof (H213 K x HNx) as H213K.
  destruct HW as [HW1 HW2].
  apply qltT_imp_lt in HW1.
  apply qleT_imp_le in H213K. apply qleT_imp_le in HAK. apply qleT_imp_le in HIK.
  pose proof (tlT_sumf_minus_pair (tlT_pair_lam D)
               (fun p => tlT_pair_term lo hi K x p) (tlT_I D)) as Hsum.
  cbv beta in Hsum.
  rewrite (qeqT_imp_qeq _ _ Hsum) in HIK.
  rewrite (qeqT_imp_qeq _ _ (tlT_sumf_zero_pair (tlT_I D))) in HIK.
  unfold tlT_L_plus, tlT_Tplus in *. lra.
Qed.

(* Lower side of the step on [n, n + 1): (2.36) followed by the induction
   input and the finite segment. *)
Lemma tlT_step_lo : forall (D : tlT_data) (lo hi slo shi : nat -> Q -> Q)
                        (n : nat) (x : Q),
    Id (tlT_denoms_ok D) true -> Id (tlT_compat_ok D) true ->
    tlT_NatLeT (tlT_N D) n ->
    QleT' (tlT_q n) x -> QltT' x (tlT_q (S n)) ->
    tlT_mono_hi hi -> tlT_mono_lo lo ->
    tlT_hyp_214 lo hi slo shi (tlT_N D) (tlT_Alo D) (tlT_J D) ->
    tlT_hyp_window lo hi slo shi (tlT_om_plus D) (tlT_om_minus D) (tlT_N D) ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    (forall t : Q, QleT' (tlT_q (tlT_N D)) t -> QltT' t (tlT_q n) ->
       tlT_bounds lo hi (tlT_L_minus D) (tlT_L_plus D) t) ->
    tlT_bnd_lo lo (tlT_L_minus D) x.
Proof.
  intros D lo hi slo shi n x Hok Hc Hn Hx1 Hx2 HmonoHi HmonoLo H214 Hwin Hlam Hbase HIH.
  assert (HN2 : tlT_NatLeT 2 (tlT_N D)) by exact (tlT_N_ge_two D Hok).
  assert (HNx : QleT' (tlT_q (tlT_N D)) x).
  { apply le_imp_qleT. apply qleT_imp_le in Hx1.
    pose proof (qleT_imp_le _ _ (tlT_q_mono (tlT_N D) n Hn)). lra. }
  destruct (Hwin x HNx) as [Kw Hw].
  destruct (tlT_sumf_eventually_nat (fun K a => tlT_term hi K x a)
              (tlT_share_plus D) (tlT_Alo D)
    (fun a Hin =>
       tlT_den_hi_share D lo hi n a x HN2 Hn Hx1 Hx2
         (fst (tlT_denoms_bound D Hok a (tlT_denoms_Alo D a Hin)))
         (snd (tlT_denoms_bound D Hok a (tlT_denoms_Alo D a Hin)))
         HmonoHi Hlam Hbase (tlT_compat_Alo D Hc a Hin)
         (fun t H1 H2 => fst (HIH t H1 H2))))
    as [KA HA].
  destruct (tlT_sumf_eventually_pair
              (fun K p => tlT_pair_lam D p - tlT_pair_term lo hi K x p)
              (fun _ : nat * nat => 0) (tlT_J D)
    (fun p Hin =>
       tlT_pair_slack D lo hi n x p Hok HN2 Hn Hx1 Hx2 HmonoHi HmonoLo Hlam Hbase
         (tlT_compat_pair D (tlT_J D) (tlT_andb_right _ _ (tlT_andb_right _ _ Hc)) p Hin)
         (tlT_denoms_bound D Hok (fst p) (tlT_denoms_fst_J D p Hin))
         (tlT_denoms_bound D Hok (snd p) (tlT_denoms_snd_J D p Hin))
         HIH))
    as [KJ HJ].
  exists (Nat.max Kw (Nat.max KA KJ)). intros K HK.
  apply qlt_imp_qltT.
  pose proof (Hw K (tlT_NatLeT_trans _ _ _
             (tlT_NatLeT_max_l Kw (Nat.max KA KJ)) HK)) as HW.
  pose proof (HA K (tlT_NatLeT_trans _ _ _
             (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_l KA KJ)
                (tlT_NatLeT_max_r Kw (Nat.max KA KJ))) HK)) as HAK.
  pose proof (HJ K (tlT_NatLeT_trans _ _ _
             (tlT_NatLeT_trans _ _ _ (tlT_NatLeT_max_r KA KJ)
                (tlT_NatLeT_max_r Kw (Nat.max KA KJ))) HK)) as HJ.
  cbv beta in HAK, HJ.
  pose proof (H214 K x HNx) as H214K.
  destruct HW as [HW1 HW2].
  apply qltT_imp_lt in HW2.
  apply qleT_imp_le in H214K. apply qleT_imp_le in HAK. apply qleT_imp_le in HJ.
  pose proof (tlT_sumf_minus_pair (tlT_pair_lam D)
               (fun p => tlT_pair_term lo hi K x p) (tlT_J D)) as Hsum.
  cbv beta in Hsum.
  rewrite (qeqT_imp_qeq _ _ Hsum) in HJ.
  rewrite (qeqT_imp_qeq _ _ (tlT_sumf_zero_pair (tlT_J D))) in HJ.
  unfold tlT_L_minus, tlT_Tminus in *. lra.
Qed.

(* ==================== the contract faces ==================== *)

(* The induction step. For every integer n >= N: if the bounds hold on
   [N, n), they hold on [n, n + 1). The finite segment, the identities
   (2.13), (2.14), the sigma window and the bracket laws are explicit
   arguments. *)
Theorem tlT_induction_step :
  forall (D : tlT_data) (lo hi slo shi : nat -> Q -> Q) (n : nat),
    Id (tlT_denoms_ok D) true -> Id (tlT_compat_ok D) true ->
    tlT_NatLeT (tlT_N D) n ->
    tlT_mono_hi hi -> tlT_mono_lo lo ->
    tlT_hyp_213 lo hi slo shi (tlT_N D) (tlT_Aup D) (tlT_I D) ->
    tlT_hyp_214 lo hi slo shi (tlT_N D) (tlT_Alo D) (tlT_J D) ->
    tlT_hyp_window lo hi slo shi (tlT_om_plus D) (tlT_om_minus D) (tlT_N D) ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    (forall t : Q, QleT' (tlT_q (tlT_N D)) t -> QltT' t (tlT_q n) ->
       tlT_bounds lo hi (tlT_L_minus D) (tlT_L_plus D) t) ->
    forall x : Q, QleT' (tlT_q n) x -> QltT' x (tlT_q (S n)) ->
    tlT_bounds lo hi (tlT_L_minus D) (tlT_L_plus D) x.
Proof.
  intros D lo hi slo shi n Hok Hc Hn HmonoHi HmonoLo H213 H214 Hwin Hlam Hbase HIH x Hx1 Hx2.
  split.
  - exact (tlT_step_hi D lo hi slo shi n x Hok Hc Hn Hx1 Hx2 HmonoHi HmonoLo
             H213 Hwin Hlam Hbase HIH).
  - exact (tlT_step_lo D lo hi slo shi n x Hok Hc Hn Hx1 Hx2 HmonoHi HmonoLo
             H214 Hwin Hlam Hbase HIH).
Qed.

(* The induction on the integer, from N on. The induction statement is that
   the bounds hold on the whole of [N, N + m): the step at N + m needs the
   bounds on all of [N, N + m), not only on the last unit interval. *)
Lemma tlT_run : forall (D : tlT_data) (lo hi slo shi : nat -> Q -> Q),
    Id (tlT_denoms_ok D) true -> Id (tlT_compat_ok D) true ->
    tlT_mono_hi hi -> tlT_mono_lo lo ->
    tlT_hyp_213 lo hi slo shi (tlT_N D) (tlT_Aup D) (tlT_I D) ->
    tlT_hyp_214 lo hi slo shi (tlT_N D) (tlT_Alo D) (tlT_J D) ->
    tlT_hyp_window lo hi slo shi (tlT_om_plus D) (tlT_om_minus D) (tlT_N D) ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    forall m : nat, forall x : Q,
      QleT' (tlT_q (tlT_N D)) x -> QltT' x (tlT_q ((tlT_N D + m)%nat)) ->
      tlT_bounds lo hi (tlT_L_minus D) (tlT_L_plus D) x.
Proof.
  intros D lo hi slo shi Hok Hc HmonoHi HmonoLo H213 H214 Hwin Hlam Hbase.
  induction m as [| m IH]; intros x Hx1 Hx2.
  - exfalso. rewrite Nat.add_0_r in Hx2.
    apply qleT_imp_le in Hx1. apply qltT_imp_lt in Hx2. lra.
  - destruct (Qle_bool (tlT_q ((tlT_N D + m)%nat)) x) eqn:E.
    + assert (Hx2' : QltT' x (tlT_q (S ((tlT_N D + m)%nat)))).
      { rewrite <- Nat.add_succ_r. exact Hx2. }
      apply (tlT_induction_step D lo hi slo shi ((tlT_N D + m)%nat) Hok Hc
               (tlT_NatLeT_add_r (tlT_N D) m)
               HmonoHi HmonoLo H213 H214 Hwin Hlam Hbase).
      * intros t Ht1 Ht2. exact (IH t Ht1 Ht2).
      * exact (qleT_of _ _ E).
      * exact Hx2'.
    + exact (IH x Hx1 (qltT_of _ _ E)).
Qed.

(* Theorem 2, (2.34): for every x >= N the bounds hold, in bracket form
   from some depth on at each point. The induction is the one on the
   integer part of x. *)
Theorem tlT_theorem2 :
  forall (D : tlT_data) (lo hi slo shi : nat -> Q -> Q),
    Id (tlT_denoms_ok D) true -> Id (tlT_compat_ok D) true ->
    tlT_mono_hi hi -> tlT_mono_lo lo ->
    tlT_hyp_213 lo hi slo shi (tlT_N D) (tlT_Aup D) (tlT_I D) ->
    tlT_hyp_214 lo hi slo shi (tlT_N D) (tlT_Alo D) (tlT_J D) ->
    tlT_hyp_window lo hi slo shi (tlT_om_plus D) (tlT_om_minus D) (tlT_N D) ->
    tlT_hyp_lam (tlT_N D) (tlT_lam_minus D) (tlT_lam_plus D) ->
    tlT_base (tlT_N D) (tlT_N0 D) (tlT_lam_minus D) (tlT_lam_plus D) lo hi ->
    forall x : Q, QleT' (tlT_q (tlT_N D)) x ->
    tlT_bounds lo hi (tlT_L_minus D) (tlT_L_plus D) x.
Proof.
  intros D lo hi slo shi Hok Hc HmonoHi HmonoLo H213 H214 Hwin Hlam Hbase x Hx.
  assert (Hx0 : QleT' 0 x).
  { apply le_imp_qleT. apply qleT_imp_le in Hx.
    pose proof (qleT_imp_le _ _ (tlT_q_nonneg (tlT_N D))) as HN0. lra. }
  assert (Hnx : QleT' (tlT_q (tlT_floor x)) x) by exact (tlT_floor_le x Hx0).
  assert (Hlt : QltT' x (tlT_q (S (tlT_floor x)))) by exact (tlT_floor_lt x Hx0).
  assert (HnN : tlT_NatLeT (tlT_N D) (tlT_floor x)).
  { apply tlT_natlt_succ_le. apply (tlT_q_lt_inv (tlT_N D)).
    apply qleT_imp_le in Hx. apply qltT_imp_lt in Hlt.
    exact (qlt_imp_qltT (tlT_q (tlT_N D)) (tlT_q (S (tlT_floor x))) (ltac:(lra))). }
  assert (Hneq : (((tlT_N D + ((S (tlT_floor x) - tlT_N D)%nat))%nat)
                  = (S (tlT_floor x))%nat)).
  { pose proof (proj1 (Nat.leb_le _ _) (id_eq_true _ HnN)) as E. lia. }
  exact (tlT_run D lo hi slo shi Hok Hc HmonoHi HmonoLo H213 H214 Hwin Hlam Hbase
            ((S (tlT_floor x) - tlT_N D)%nat) x Hx
            (ltac:(rewrite Hneq; exact Hlt))).
Qed.

(* ==================== concrete checks ==================== *)

(* A first consistency check. On the data N = 2, N0 = 1, omega+ = 1,
   omega- = -1, constant zero lambda bounds and empty index lists, with
   the zero bracket family, every input is inhabited and the resulting
   bounds read 0 < 1 and -1 < 0. *)
Definition tlT_toy : tlT_data :=
  tlT_mkData 2%nat 1%nat 1 (-1) (fun _ : Q => 0) (fun _ : Q => 0)
    (@nil nat) (@nil nat) (@nil (nat * nat)) (@nil (nat * nat)).

Lemma tlT_inputs_consistent : forall x : Q, QleT' 2 x ->
    tlT_bounds (fun _ _ => 0) (fun _ _ => 0) (-1) 1 x.
Proof.
  intros x Hx.
  apply (tlT_theorem2 tlT_toy (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)).
  - apply id_refl.
  - apply id_refl.
  - intros K K' y HK. apply id_refl.
  - intros K K' y HK. apply id_refl.
  - intros K y Hy. apply id_refl.
  - intros K y Hy. apply id_refl.
  - intros y Hy. exists 0%nat. intros K HK. split; apply id_refl.
  - intros p q Hpq Hq. split; apply id_refl.
  - intros y Hy Hly. split.
    + exists 0%nat. intros K HK. apply id_refl.
    + exists 0%nat. intros K HK. apply id_refl.
  - exact Hx.
Qed.

(* The unit step at the origin, read as a bracket family that does not
   depend on the depth. *)
Definition tlT_step (y : Q) : Q := if Qle_bool 0 y then 1 else 0.

(* The two boolean facts that fix the value of the step on the points that
   occur in the check below. *)
Lemma tlT_qle_bool_pos : forall y : Q, QleT' 1 y -> Id (Qle_bool 0 y) true.
Proof.
  intros y Hy. apply qleT_of. apply (proj2 (Qle_bool_iff 0 y)).
  apply Qlt_le_weak. apply qleT_imp_le in Hy. lra.
Qed.

Lemma tlT_qle_bool_div : forall (d : nat) (x : Q),
    tlT_NatLeT 1 d -> QleT' 12 x -> Id (Qle_bool 0 (x / tlT_q d)) true.
Proof.
  intros d x Hd Hx. apply qleT_of. apply (proj2 (Qle_bool_iff 0 (x / tlT_q d))).
  apply Qlt_le_weak. apply qltT_imp_lt. apply qlt_imp_qltT.
  apply qleT_imp_le in Hx.
  assert (Hq : (0 < tlT_q d)%Q)
    by exact (qltT_imp_lt _ _ (tlT_q_pos d Hd)).
  assert (Hinv : (0 < / tlT_q d)%Q) by (apply Qinv_lt_0_compat; exact Hq).
  change (x / tlT_q d) with (x * / tlT_q d).
  apply Qmult_lt_0_compat.
  - lra.
  - exact Hinv.
Qed.

(* A second consistency check, this one with non-empty index lists and the
   step bracket family above: N = 12, N0 = 5, omega+ = 9/10, omega- = 3/4,
   lambda+ = 2, lambda- = 0, sigma = 4/5, Aup = Alo = [3], I = [(4, 5)],
   J empty. The constants read L+ = 9/10 + 2/3 + 2/5 and L- = 3/4 - 2/3;
   the two identities read 1 <= 4/5 + 1/3 - (1/4 - 1/5) and
   4/5 - 1/3 <= 1; the window reads 4/5 < 9/10 and 3/4 < 4/5. Every input
   is inhabited, and the theorem gives L- < 1 < L+. The two values of the
   constants are pinned below by computation. *)
Definition tlT_toy2 : tlT_data :=
  tlT_mkData 12%nat 5%nat (9 # 10) (3 # 4) (fun _ : Q => 2) (fun _ : Q => 0)
    (3%nat :: @nil nat) (3%nat :: @nil nat)
    ((4%nat, 5%nat) :: @nil (nat * nat)) (@nil (nat * nat)).

Lemma tlT_toy2_L_plus_value :
  Id (Qeq_bool (Qred (tlT_L_plus tlT_toy2)) (Qred (59 # 30))) true.
Proof. vm_compute. apply id_refl. Qed.

Lemma tlT_toy2_L_minus_value :
  Id (Qeq_bool (Qred (tlT_L_minus tlT_toy2)) (Qred (1 # 12))) true.
Proof. vm_compute. apply id_refl. Qed.

Lemma tlT_step_witness : forall x : Q, QleT' 12 x ->
    tlT_bounds (fun _ y => tlT_step y) (fun _ y => tlT_step y)
      (tlT_L_minus tlT_toy2) (tlT_L_plus tlT_toy2) x.
Proof.
  intros x Hx.
  pose proof (qleT_imp_le _ _ Hx) as Hx'.
  assert (Hbx : Id (Qle_bool 0 x) true)
    by exact (tlT_qle_bool_pos x (le_imp_qleT 1 x (ltac:(lra)))).
  apply (tlT_theorem2 tlT_toy2 (fun _ y => tlT_step y) (fun _ y => tlT_step y)
             (fun _ _ => (4 # 5)) (fun _ _ => (4 # 5))).
  - vm_compute. apply id_refl.
  - vm_compute. apply id_refl.
  - intros K K' y HK. apply qleT_of.
    apply (proj2 (Qle_bool_iff (tlT_step y) (tlT_step y))). apply Qle_refl.
  - intros K K' y HK. apply qleT_of.
    apply (proj2 (Qle_bool_iff (tlT_step y) (tlT_step y))). apply Qle_refl.
  - intros K y Hy.
    assert (Hy12 : (12 <= y)%Q) by exact (qleT_imp_le _ _ Hy).
    assert (Hby : Id (Qle_bool 0 y) true)
      by exact (tlT_qle_bool_pos y (le_imp_qleT 1 y (ltac:(lra)))).
    apply le_imp_qleT.
    cbn [tlT_Aup tlT_I tlT_toy2]. unfold tlT_Tplus. cbn [tlT_sumf].
    unfold tlT_pair_term, tlT_term. cbv beta. cbn [fst snd]. unfold tlT_step.
    rewrite (id_eq_true _ Hby).
    rewrite (id_eq_true _ (tlT_qle_bool_div 3 y (ltac:(apply id_refl)) Hy)).
    rewrite (id_eq_true _ (tlT_qle_bool_div 4 y (ltac:(apply id_refl)) Hy)).
    rewrite (id_eq_true _ (tlT_qle_bool_div 5 y (ltac:(apply id_refl)) Hy)).
    unfold tlT_q. vm_compute. intro Hc. discriminate Hc.
  - intros K y Hy.
    assert (Hy12 : (12 <= y)%Q) by exact (qleT_imp_le _ _ Hy).
    assert (Hby : Id (Qle_bool 0 y) true)
      by exact (tlT_qle_bool_pos y (le_imp_qleT 1 y (ltac:(lra)))).
    apply le_imp_qleT.
    cbn [tlT_Alo tlT_J tlT_toy2]. unfold tlT_Tminus. cbn [tlT_sumf].
    unfold tlT_pair_term, tlT_term. cbv beta. unfold tlT_step.
    rewrite (id_eq_true _ Hby).
    rewrite (id_eq_true _ (tlT_qle_bool_div 3 y (ltac:(apply id_refl)) Hy)).
    unfold tlT_q. vm_compute. intro Hc. discriminate Hc.
  - intros y Hy. exists 0%nat. intros K HK.
    split; apply qlt_imp_qltT; cbv beta;
      cbv [tlT_om_plus tlT_om_minus tlT_toy2]; lra.
  - intros p q Hpq Hq. split; apply id_refl.
  - intros y Hy Hly.
    assert (Hy5 : ((12 # 5) <= y)%Q) by exact (qleT_imp_le _ _ Hy).
    assert (Hby : Id (Qle_bool 0 y) true)
      by exact (tlT_qle_bool_pos y (le_imp_qleT 1 y (ltac:(lra)))).
    split.
    + exists 0%nat. intros K HK. apply le_imp_qleT. cbv beta. unfold tlT_step.
      rewrite (id_eq_true _ Hby). vm_compute. intro Hc. discriminate Hc.
    + exists 0%nat. intros K HK. apply le_imp_qleT. cbv beta. unfold tlT_step.
      rewrite (id_eq_true _ Hby). vm_compute. intro Hc. discriminate Hc.
  - exact Hx.
Qed.

(* A third data record, used only to evaluate the two constants, with
   non-empty index lists and non-constant lambda
   bounds: lambda+(y) = y + 10, lambda-(y) = 5 - y, N = 12. The two values
   below are the constants (2.30) and (2.31) on this record, evaluated in
   exact rational arithmetic outside the prover:
   1 + 8 + 14/3 + 99/50 = 2347/150 and -14/3 - 115/98 = -1717/294.
   They pin the reading of the two definitions. *)
Definition tlT_sample : tlT_data :=
  tlT_mkData 12%nat 7%nat 1 0 (fun y : Q => y + 10) (fun y : Q => 5 - y)
    (2%nat :: 3%nat :: @nil nat) (3%nat :: @nil nat)
    ((4%nat, 5%nat) :: @nil (nat * nat)) ((6%nat, 7%nat) :: @nil (nat * nat)).

Lemma tlT_L_plus_sample :
  Id (Qeq_bool (Qred (tlT_L_plus tlT_sample)) (Qred (2347 # 150))) true.
Proof. vm_compute. apply id_refl. Qed.

Lemma tlT_L_minus_sample :
  Id (Qeq_bool (Qred (tlT_L_minus tlT_sample)) (Qred (-1717 # 294))) true.
Proof. vm_compute. apply id_refl. Qed.

(* ==================== closure of every face ==================== *)

Print Assumptions tlT_NatLeT_trans.
Print Assumptions tlT_NatLeT_max_l.
Print Assumptions tlT_NatLeT_max_r.
Print Assumptions tlT_NatLeT_one_of_two.
Print Assumptions tlT_NatLeT_add_r.
Print Assumptions tlT_andb_left.
Print Assumptions tlT_andb_right.
Print Assumptions tlT_andb_intro.
Print Assumptions tlT_q_pos.
Print Assumptions tlT_q_nonneg.
Print Assumptions tlT_q_mono.
Print Assumptions tlT_q_lt_inv.
Print Assumptions tlT_natlt_succ_le.
Print Assumptions tlT_q_mul.
Print Assumptions tlT_qinv_le.
Print Assumptions tlT_div_lt.
Print Assumptions tlT_div_mono_l.
Print Assumptions tlT_seg_lo.
Print Assumptions tlT_floor_le.
Print Assumptions tlT_floor_lt.
Print Assumptions tlT_InT_app_l.
Print Assumptions tlT_InT_app_r.
Print Assumptions tlT_InT_map_pair.
Print Assumptions tlT_forallb_InT_nat.
Print Assumptions tlT_forallb_InT_pair.
Print Assumptions tlT_forallb_app_l.
Print Assumptions tlT_forallb_app_r.
Print Assumptions tlT_sumf_zero_pair.
Print Assumptions tlT_sumf_minus_pair.
Print Assumptions tlT_sumf_eventually_nat.
Print Assumptions tlT_sumf_eventually_pair.
Print Assumptions tlT_compat_Aup.
Print Assumptions tlT_compat_Alo.
Print Assumptions tlT_compat_pair.
Print Assumptions tlT_N_ge_two.
Print Assumptions tlT_denoms_bound.
Print Assumptions tlT_denoms_Aup.
Print Assumptions tlT_denoms_Alo.
Print Assumptions tlT_denoms_fst_I.
Print Assumptions tlT_denoms_snd_I.
Print Assumptions tlT_denoms_fst_J.
Print Assumptions tlT_denoms_snd_J.
Print Assumptions tlT_den_hi.
Print Assumptions tlT_den_lo.
Print Assumptions tlT_den_hi_share.
Print Assumptions tlT_den_lo_share.
Print Assumptions tlT_pair_slack.
Print Assumptions tlT_step_hi.
Print Assumptions tlT_step_lo.
Print Assumptions tlT_induction_step.
Print Assumptions tlT_run.
Print Assumptions tlT_theorem2.
Print Assumptions tlT_inputs_consistent.
Print Assumptions tlT_qle_bool_pos.
Print Assumptions tlT_qle_bool_div.
Print Assumptions tlT_toy2_L_plus_value.
Print Assumptions tlT_toy2_L_minus_value.
Print Assumptions tlT_step_witness.
Print Assumptions tlT_L_plus_sample.
Print Assumptions tlT_L_minus_sample.
