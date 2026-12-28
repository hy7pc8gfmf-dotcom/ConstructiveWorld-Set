(* Mission. atg_sawin_lemma module (pi-norm statement-face batch SETCI-RSI-W2-001).
   Dependencies. the standard library.
   References. pi-norm statement-face reference set (batch SETCI-RSI-W2-001).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* Provenance block: facts preserved, wording normalized to the         *)
(* SETCI-RSI-W2-001 batch comment standard:                             *)
(* ==================================================================== *)
(* Title  : ATG-1 Set statement face, Sawin Z-lemma discrete form       *)
(*          (MO 519908 head answer, Will Sawin, score 49)               *)
(* Status : proven core transplanted and compiled rc0 (det congruence,  *)
(*          factorial bound, sawin_rank_lower, rank counting chain,     *)
(*          vpow_count_divides, congr_check_true); Smith NF existence,  *)
(*          Hadamard squared form and F_q[T] analogs carried as tagged  *)
(*          statement faces, no proof claimed in this batch             *)
(* Layer  : proven core = MO 519908 head answer, verbatim from the      *)
(*          batch atg001 cert-volume.md section 1; claim-layer content  *)
(*          (ATG paper Theorem A.1, GRH/abc/BSD mentions) enters no     *)
(*          proof                                                       *)
(* Route  : SHARED-BRIEF-PI-NORM.md (md5 1108b0d6e4675a74efda  *)
(*          13dc1c24270d) + cert-volume.md sections 1.1, 1.2, 1.2.3, 5; *)
(*          write domain atg001/cast only, zero push                    *)
(* Scope  : pure Set, no Coq.Reals, no classical logic; bounds in Z/N;  *)
(*          comparators Z.leb/Z.ltb family; rank = nonzero-minor form   *)
(* ==================================================================== *)

Require Import ZArith List Lia.
Import ListNotations.
Open Scope Z_scope.

(* ================================================================= *)
(* §A congruence carrier (zcongr = exists-form, fully constructive)   *)
(* ================================================================= *)

Definition zcongr (m a b : Z) : Prop := exists q, a - b = m * q.

Lemma zcongr_refl : forall m a, zcongr m a a.
Proof. intros m a. exists 0%Z. ring. Qed.

Lemma zcongr_add : forall m a a' b b',
  zcongr m a a' -> zcongr m b b' -> zcongr m (a + b) (a' + b').
Proof.
  intros m a a' b b' [q1 H1] [q2 H2]. exists (q1 + q2)%Z.
  replace (a + b - (a' + b')) with ((a - a') + (b - b')) by ring.
  rewrite H1, H2. ring.
Qed.

Lemma zcongr_mul : forall m a a' b b',
  zcongr m a a' -> zcongr m b b' -> zcongr m (a * b) (a' * b').
Proof.
  intros m a a' b b' [q1 H1] [q2 H2]. exists (a * q2 + q1 * b')%Z.
  replace (a * b - a' * b') with ((a - a') * b' + a * (b - b')) by ring.
  rewrite H1, H2. ring.
Qed.

Lemma zmul_nonneg : forall a b, 0 <= a -> 0 <= b -> 0 <= a * b.
Proof.
  intros a b Ha Hb.
  destruct (Z.eq_dec a 0) as [Ha0 | Ha0].
  - rewrite Ha0, Z.mul_0_l. apply Z.le_refl.
  - destruct (Z.eq_dec b 0) as [Hb0 | Hb0].
    + rewrite Hb0, Z.mul_0_r. apply Z.le_refl.
    + apply (Z.le_trans 0%Z (1 * 1)%Z).
      * lia.
      * apply (Z.mul_le_mono_nonneg 1%Z a 1%Z b); lia.
Qed.

Lemma zpow_nonneg : forall (x : Z) (k : nat), 0 <= x -> 0 <= x ^ Z.of_nat k.
Proof. intros x k Hx. apply Z.pow_nonneg. exact Hx. Qed.

Lemma mul_le_mono_4 : forall a b c d,
  0 <= a -> a <= b -> 0 <= c -> c <= d -> a * c <= b * d.
Proof.
  intros a b c d Ha Hc Hab Hcd.
  apply Z.le_trans with (b * c).
  - apply Z.mul_le_mono_nonneg_r; lia.
  - apply Z.mul_le_mono_nonneg_l; lia.
Qed.

Lemma zpow_ge1 : forall (p k : Z), 1 <= p -> 0 <= k -> 1 <= p ^ k.
Proof.
  intros p k Hp Hk.
  assert (H0 : 0 < p ^ k) by (apply Z.pow_pos_nonneg; lia).
  lia.
Qed.

(* ================================================================= *)
(* §B list helpers: remove_nth and its nth equations                 *)
(* ================================================================= *)

Fixpoint remove_nth {A : Type} (j : nat) (l : list A) : list A :=
  match j with
  | 0%nat => match l with [] => [] | _ :: t => t end
  | S j'%nat => match l with [] => [] | x :: t => x :: remove_nth j' t end
  end.

Lemma remove_nth_id : forall (A : Type) (j : nat) (l : list A),
  (length l <= j)%nat -> remove_nth j l = l.
Proof.
  induction j as [|j IH]; intros l Hlen.
  - destruct l as [|x t]; simpl in *; [reflexivity | lia].
  - destruct l as [|x t]; simpl in *; [reflexivity |].
    simpl. f_equal. apply IH. lia.
Qed.

Lemma remove_nth_length_pred : forall (A : Type) (j : nat) (l : list A),
  (j < length l)%nat -> length (remove_nth j l) = pred (length l).
Proof.
  induction j as [|j IH]; intros [|x t] Hlt; simpl in *; try lia.
  - simpl. assert (H1 : length (remove_nth j t) = pred (length t)) by (apply IH; lia). lia.
Qed.

Lemma nth_remove_nth_lt : forall (A : Type) j jj (l : list A) d,
  (jj < j)%nat -> nth jj (remove_nth j l) d = nth jj l d.
Proof.
  induction j as [|j IH]; intros jj l d Hlt.
  - lia.
  - destruct l as [|x t].
    + destruct jj; reflexivity.
    + destruct jj as [|jj].
      * cbn [remove_nth nth]. reflexivity.
      * cbn [remove_nth nth]. rewrite IH by lia. reflexivity.
Qed.

Lemma nth_remove_nth_ge : forall (A : Type) j jj (l : list A) d,
  (j <= jj)%nat -> nth jj (remove_nth j l) d = nth (S jj) l d.
Proof.
  induction j as [|j IH]; intros jj l d Hle.
  - destruct l as [|x t]; [destruct jj; reflexivity | reflexivity].
  - destruct l as [|x t].
    + destruct jj; reflexivity.
    + destruct jj as [|jj].
      * lia.
      * cbn [remove_nth nth]. rewrite IH by lia. reflexivity.
Qed.

Lemma remove_nth_map : forall (A B : Type) (f : A -> B) (l : list A) j,
  remove_nth j (map f l) = map f (remove_nth j l).
Proof.
  intros A B f l. induction l as [|x t IH]; intros j.
  - destruct j; reflexivity.
  - destruct j as [|j']; cbn [remove_nth map]; [reflexivity |].
    cbn [remove_nth]. rewrite IH. reflexivity.
Qed.

Lemma nth_map_in : forall (A B : Type) (f : A -> B) (l : list A) j (da : A) (db : B),
  (j < length l)%nat -> nth j (map f l) db = f (nth j l da).
Proof.
  intros A B f l. induction l as [|x t IH]; intros j da db Hlt.
  - cbn [length] in Hlt. lia.
  - destruct j as [|j]; cbn [map nth]; [reflexivity |].
    apply IH. cbn [length] in Hlt. lia.
Qed.

Lemma nth_map_default : forall (A B : Type) (f : A -> B) (da : A) (db : B)
                              (i : nat) (l : list A),
  f da = db -> nth i (map f l) db = f (nth i l da).
Proof.
  intros A B f da db i l. revert i l. induction i as [|i IH]; intros l Hdef.
  - destruct l as [|a t]; simpl; [symmetry; exact Hdef | reflexivity].
  - destruct l as [|a t]; simpl; [symmetry; exact Hdef | exact (IH t Hdef)].
Qed.

(* ================================================================= *)
(* §C matrix carrier, access, submatrix, determinant (fuel form)     *)
(* ================================================================= *)

Definition matrix := list (list Z).

Definition row_at (M : matrix) (i : nat) : list Z := nth i M (@nil Z).
Definition val_at (M : matrix) (i j : nat) : Z := nth j (row_at M i) 0%Z.
Definition row_len (M : matrix) : nat := length (row_at M 0).

Definition pick_cols (row : list Z) (cs : list nat) : list Z :=
  map (fun c => nth c row 0%Z) cs.
Definition pick_rows (M : matrix) (rs : list nat) : matrix := map (row_at M) rs.
Definition submatrix (M : matrix) (rs cs : list nat) : matrix :=
  map (fun row => pick_cols row cs) (pick_rows M rs).

Definition square_m (M : matrix) : Prop := Forall (fun row => length row = length M) M.

Fixpoint fact (n : nat) : Z :=
  match n with
  | 0%nat => 1%Z
  | S k%nat => Z.of_nat (S k) * fact k
  end.

Definition zsign (j : nat) : Z := if Nat.even j then 1%Z else (-1)%Z.

Definition zsum (l : list Z) : Z := fold_right Z.add 0 l.

Fixpoint det_aux (n : nat) (M : matrix) : Z :=
  match n with
  | 0%nat => 1%Z
  | S n' =>
      match M with
      | [] => 1%Z
      | r0 :: t =>
          zsum (map (fun j => zsign j * nth j r0 0%Z * det_aux n' (map (remove_nth j) t))
                    (seq 0 (length r0)))
      end
  end.

Definition det (M : matrix) : Z := det_aux (length M) M.

Lemma det_eq_cons : forall (r0 : list Z) (t : matrix),
  det (r0 :: t) =
  zsum (map (fun j => zsign j * nth j r0 0%Z * det (map (remove_nth j) t))
            (seq 0 (length r0))).
Proof.
  intros r0 t. unfold det. cbn [det_aux length]. unfold zsum.
  f_equal. apply map_ext. intros j.
  f_equal. rewrite map_length. reflexivity.
Qed.

(* ================================================================= *)
(* §D determinant congruence under elementwise congruence            *)
(*    (congruence leg of the MO 519908 head-answer proof core;       *)
(*    [proven core = MO 519908 head answer] transplant, certified    *)
(*    in this file)                                                  *)
(* ================================================================= *)

Definition row_congr (m : Z) (r1 r2 : list Z) : Prop :=
  length r1 = length r2 /\ (forall j, zcongr m (nth j r1 0%Z) (nth j r2 0%Z)).

Definition zcongr_mat (m : Z) (M1 M2 : matrix) : Prop :=
  length M1 = length M2 /\ (forall i, row_congr m (nth i M1 (@nil Z)) (nth i M2 (@nil Z))).

Lemma row_congr_remove_nth : forall m j r1 r2,
  row_congr m r1 r2 -> row_congr m (remove_nth j r1) (remove_nth j r2).
Proof.
  intros m j r1 r2 [Hlen Hcong]. split.
  - destruct (Nat.le_gt_cases (length r1) j) as [Hge | Hlt].
    + assert (Hge2 : (length r2 <= j)%nat) by lia.
      rewrite (remove_nth_id _ j r1 Hge), (remove_nth_id _ j r2 Hge2).
      rewrite Hlen. reflexivity.
    + assert (Hlt2 : (j < length r2)%nat) by lia.
      rewrite (remove_nth_length_pred _ j r1 Hlt).
      rewrite (remove_nth_length_pred _ j r2 Hlt2).
      rewrite Hlen. reflexivity.
  - intros jj. destruct (Nat.le_gt_cases j jj) as [Hle | Hlt].
    + rewrite (nth_remove_nth_ge _ _ _ _ _ Hle), (nth_remove_nth_ge _ _ _ _ _ Hle).
      apply Hcong.
    + rewrite (nth_remove_nth_lt _ _ _ _ _ Hlt) by lia.
      rewrite (nth_remove_nth_lt _ _ _ _ _ Hlt) by lia.
      apply Hcong.
Qed.

Lemma zcongr_mat_remove_map : forall m j M1 M2,
  zcongr_mat m M1 M2 -> zcongr_mat m (map (remove_nth j) M1) (map (remove_nth j) M2).
Proof.
  intros m j M1 M2 [Hlen Hrows]. split.
  - rewrite !map_length, Hlen. reflexivity.
  - intros i.
    assert (Hid : forall r : list Z, remove_nth j (@nil Z) = (@nil Z))
      by (destruct j; reflexivity).
    rewrite (nth_map_default _ _ (remove_nth j) (@nil Z) (@nil Z) i M1 (Hid [])).
    rewrite (nth_map_default _ _ (remove_nth j) (@nil Z) (@nil Z) i M2 (Hid [])).
    exact (row_congr_remove_nth m j _ _ (Hrows i)).
Qed.

Lemma zsum_congr : forall m l1 l2,
  length l1 = length l2 ->
  (forall j, zcongr m (nth j l1 0%Z) (nth j l2 0%Z)) ->
  zcongr m (zsum l1) (zsum l2).
Proof.
  intros m l1. induction l1 as [|x1 t1 IH]; intros l2 Hlen Hcong.
  - destruct l2 as [|x2 t2]; [unfold zcongr; exists 0%Z; ring | simpl in Hlen; lia].
  - destruct l2 as [|x2 t2]; simpl in Hlen; [lia |].
    assert (Hx : zcongr m x1 x2) by exact (Hcong 0%nat).
    assert (Ht : zcongr m (zsum t1) (zsum t2)).
    { apply IH. lia. intros j. exact (Hcong (S j)). }
    cbn [zsum]. apply zcongr_add; assumption.
Qed.

Lemma zsum_congr_map : forall m (f1 f2 : nat -> Z) (L : list nat),
  (forall j, In j L -> zcongr m (f1 j) (f2 j)) ->
  zcongr m (zsum (map f1 L)) (zsum (map f2 L)).
Proof.
  intros m f1 f2 L H. apply zsum_congr.
  - rewrite !map_length. reflexivity.
  - intros j. destruct (Nat.lt_ge_cases j (length L)) as [Hlt | Hge].
    + rewrite (nth_map_in _ _ _ _ _ 0%nat _ Hlt), (nth_map_in _ _ _ _ _ 0%nat _ Hlt).
      apply H. apply nth_In. exact Hlt.
    + rewrite (nth_overflow (map f1 L) 0%Z (eq_ind_r (fun n => (n <= j)%nat) Hge (map_length f1 L))), (nth_overflow (map f2 L) 0%Z (eq_ind_r (fun n => (n <= j)%nat) Hge (map_length f2 L))).
      apply zcongr_refl.
Qed.

Lemma det_congr : forall n M1 M2 m,
  length M1 = n -> length M2 = n -> zcongr_mat m M1 M2 ->
  zcongr m (det M1) (det M2).
Proof.
  induction n as [|n IH]; intros M1 M2 m H1 H2 Hc.
  - destruct M1 as [|r1 t1]; destruct M2 as [|r2 t2];
      try (simpl in H1; discriminate); try (simpl in H2; discriminate).
    cbn [det det_aux length]. unfold zcongr. exists 0%Z. ring.
  - destruct M1 as [|r1 t1]; destruct M2 as [|r2 t2];
      try (simpl in H1; discriminate); try (simpl in H2; discriminate).
    assert (Ht1 : length t1 = n) by (simpl in H1; lia).
    assert (Ht2 : length t2 = n) by (simpl in H2; lia).
    rewrite (det_eq_cons r1 t1), (det_eq_cons r2 t2).
    assert (Hr : length r1 = length r2) by exact (proj1 (proj2 Hc 0%nat)).
    rewrite <- Hr.
    apply zsum_congr_map. intros j Hj.
    apply zcongr_mul; [apply zcongr_mul; [apply zcongr_refl |] |].
    * exact (proj2 (proj2 Hc 0%nat) j).
    * assert (Hmin1 : length (map (remove_nth j) t1) = n) by (rewrite map_length; exact Ht1).
      assert (Hmin2 : length (map (remove_nth j) t2) = n) by (rewrite map_length; exact Ht2).
      assert (Hmc : zcongr_mat m (map (remove_nth j) t1) (map (remove_nth j) t2)).
      { apply zcongr_mat_remove_map. split.
        - simpl in H1, H2. lia.
        - intros i. exact (proj2 Hc (S i)). }
      exact (IH _ _ m Hmin1 Hmin2 Hmc).
Qed.

(* ================================================================= *)
(* §E determinant absolute bound: |det| <= fact n * x^n on square    *)
(*    matrices with entries bounded by x (the Z-carriable factorial  *)
(*    form standing in for Hadamard per the cert-volume section      *)
(*    1.2.3 downgrade clause)                                        *)
(* ================================================================= *)

Lemma zsign_abs1 : forall j, Z.abs (zsign j) = 1%Z.
Proof. intros j. unfold zsign. destruct (Nat.even j); reflexivity. Qed.

Lemma fact_pos : forall n, 0 < fact n.
Proof.
  induction n as [|n IH]; cbn [fact]; [lia |].
  assert (Ha : 0 <= Z.of_nat n) by (apply Nat2Z.is_nonneg).
  assert (Ha1 : 1 <= Z.of_nat (S n)) by (rewrite Nat2Z.inj_succ; lia).
  assert (Hb : 1 <= fact n) by lia.
  assert (Hle : 1 * 1 <= Z.of_nat (S n) * fact n)
    by (apply (Z.mul_le_mono_nonneg 1%Z (Z.of_nat (S n)) 1%Z (fact n)); lia).
  apply (Z.lt_le_trans 0%Z 1%Z); [lia | exact Hle].
Qed.

Lemma zsum_abs_bound : forall (ts : list Z) (B : Z),
  (forall t, In t ts -> Z.abs t <= B) -> 0 <= B ->
  Z.abs (zsum ts) <= Z.of_nat (length ts) * B.
Proof.
  induction ts as [|x t IH]; intros B Hall HB.
  - cbn. apply Z.le_refl.
  - assert (HxB : Z.abs x <= B) by (apply Hall; left; reflexivity).
    assert (HtB : Z.abs (zsum t) <= Z.of_nat (length t) * B).
    { apply IH. intros y Hy. apply Hall. right. exact Hy. exact HB. }
    change (zsum (x :: t)) with (x + zsum t).
    cbn [length].
    rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat (length t)) * B)
      with (Z.of_nat (length t) * B + B) by ring.
    apply Z.le_trans with (Z.abs x + Z.abs (zsum t)).
    + apply Z.abs_triangle.
    + lia.
Qed.

Lemma zsum_abs_bound_map : forall (f : nat -> Z) (L : list nat) (B : Z),
  (forall j, In j L -> Z.abs (f j) <= B) -> 0 <= B ->
  Z.abs (zsum (map f L)) <= Z.of_nat (length L) * B.
Proof.
  intros f L B Hall HB. apply Z.le_trans with (Z.of_nat (length (map f L)) * B).
  - apply zsum_abs_bound; [ | exact HB].
    intros t Ht. apply in_map_iff in Ht. destruct Ht as [j [Hjt Hin]].
    rewrite <- Hjt. apply Hall. exact Hin.
  - rewrite map_length. apply Z.le_refl.
Qed.

Lemma abs_val_remove_le : forall (r0 : list Z) (t : matrix) (x : Z) j0 i jj,
  (forall i j, Z.abs (val_at (r0 :: t) i j) <= x) ->
  Z.abs (val_at (map (remove_nth j0) t) i jj) <= x.
Proof.
  intros r0 t x j0 i jj Hb. unfold val_at, row_at.
  assert (Hid : forall rr : list Z, remove_nth j0 (@nil Z) = (@nil Z))
    by (destruct j0; reflexivity).
  rewrite (nth_map_default _ _ (remove_nth j0) (@nil Z) (@nil Z) i t (Hid [])).
  destruct (Nat.le_gt_cases j0 jj) as [Hle | Hlt].
  - rewrite (nth_remove_nth_ge _ _ _ _ _ Hle).
    change (nth (S jj) (nth i t (@nil Z)) 0%Z) with (val_at (r0 :: t) (S i) (S jj)).
    apply Hb.
  - rewrite (nth_remove_nth_lt _ _ _ _ _ Hlt) by lia.
    change (nth jj (nth i t (@nil Z)) 0%Z) with (val_at (r0 :: t) (S i) jj).
    apply Hb.
Qed.

Lemma det_abs_bound_square : forall n (M : matrix) (x : Z),
  length M = n -> square_m M -> 0 <= x ->
  (forall i j, Z.abs (val_at M i j) <= x) ->
  Z.abs (det M) <= fact n * x ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; intros M x Hlen Hsq Hx Hb.
  - destruct M as [|r0' t'] eqn:HM; [cbn [det det_aux fact length] | simpl in Hlen; discriminate].
    rewrite Z.pow_0_r, Z.mul_1_l. change (Z.abs 1%Z) with 1%Z. apply Z.le_refl.
  - destruct M as [|r0 t]; [simpl in Hlen; discriminate |].
    assert (Ht : length t = n) by (simpl in Hlen; lia).
    inversion Hsq as [|? ? Hr0len Htail].
    assert (Hr0 : length r0 = S n).
    { cbn [length] in Hr0len, Hlen. lia. }
    assert (Hfp : 0 < fact n) by (apply fact_pos).
    rewrite det_eq_cons.
    assert (HB0 : 0 <= x * (fact n * x ^ Z.of_nat n)).
    { apply zmul_nonneg; [exact Hx |].
      apply zmul_nonneg; [lia | apply zpow_nonneg; exact Hx]. }
    assert (Hterm : forall j, In j (seq 0 (length r0)) ->
              Z.abs (zsign j * nth j r0 0%Z * det (map (remove_nth j) t))
              <= x * (fact n * x ^ Z.of_nat n)).
    { intros j Hj. rewrite Z.abs_mul, Z.abs_mul, zsign_abs1.
      apply Z.le_trans with (Z.abs (nth j r0 0%Z) * Z.abs (det (map (remove_nth j) t))).
      - rewrite Z.mul_1_l. apply Z.le_refl.
      - assert (Hjt : (j < length r0)%nat) by (apply in_seq in Hj; lia).
        apply (Z.mul_le_mono_nonneg (Z.abs (nth j r0 0%Z)) x
                 (Z.abs (det (map (remove_nth j) t))) (fact n * x ^ Z.of_nat n));
          [apply Z.abs_nonneg | change (nth j r0 0%Z) with (val_at (r0 :: t) 0%nat j);
             apply Hb | apply Z.abs_nonneg |].
        apply IH with (x := x).
        + rewrite map_length. exact Ht.
        + apply Forall_forall. intros row Hin. apply in_map_iff in Hin.
          destruct Hin as [src [Heq Hin']]. rewrite <- Heq.
          assert (Hsl0 : length src = length (r0 :: t))
            by exact (proj1 (Forall_forall _ _) Htail src Hin').
          assert (Hsl : (length src = S n)%nat).
          { cbn [length] in Hlen, Hsl0. lia. }
          assert (Hjs : (j < length src)%nat) by lia.
          rewrite (remove_nth_length_pred _ j src Hjs), map_length, Ht.
          lia.
        + exact Hx.
        + intros i jj. exact (abs_val_remove_le r0 t x j i jj Hb). }
    apply Z.le_trans with (Z.of_nat (length (seq 0 (length r0)))
                             * (x * (fact n * x ^ Z.of_nat n))).
    { apply zsum_abs_bound_map; [exact Hterm | exact HB0]. }
    rewrite seq_length, Hr0.
    change (fact (S n)) with (Z.of_nat (S n) * fact n).
    replace (x ^ Z.of_nat (S n)) with (x * x ^ Z.of_nat n)
      by (rewrite Nat2Z.inj_succ; symmetry; apply Z.pow_succ_r; apply Nat2Z.is_nonneg).
    replace (Z.of_nat (S n) * (x * (fact n * x ^ Z.of_nat n)))
      with ((Z.of_nat (S n) * fact n) * (x * x ^ Z.of_nat n)) by ring.
    apply Z.le_refl.
Qed.

(* ================================================================= *)
(* §F submatrix access lemmas and rank machinery: rank via nonzero   *)
(*    minors, counting chain, computable has_rank witness (the       *)
(*    downgraded discrete rank-counting path sanctioned by the       *)
(*    casting work order)                                            *)
(* ================================================================= *)

Lemma pick_cols_length : forall row cs, length (pick_cols row cs) = length cs.
Proof. intros. unfold pick_cols. apply map_length. Qed.

Lemma square_row_len : forall M, square_m M -> row_len M = length M.
Proof.
  intros [|r0 t] H; [reflexivity |].
  inversion H as [|? ? Hx Hxs]; subst. cbn [row_len nth]. exact Hx.
Qed.
Lemma submatrix_length : forall M rs cs, length (submatrix M rs cs) = length rs.
Proof. intros. unfold submatrix, pick_rows. rewrite !map_length. reflexivity. Qed.

Lemma submatrix_square : forall M rs cs,
  length rs = length cs -> square_m (submatrix M rs cs).
Proof.
  intros M rs cs H. unfold square_m. apply Forall_forall. intros row Hin.
  apply in_map_iff in Hin. destruct Hin as [src [Heq _]]. rewrite <- Heq.
  rewrite pick_cols_length, (submatrix_length M rs cs), H. reflexivity.
Qed.

Lemma row_at_submatrix_in : forall M rs cs i, (i < length rs)%nat ->
  nth i (submatrix M rs cs) (@nil Z) =
  pick_cols (nth (nth i rs 0%nat) M (@nil Z)) cs.
Proof.
  intros M rs cs i Hi. unfold submatrix, pick_rows.
  assert (HiM : (i < length (map (row_at M) rs))%nat) by (rewrite length_map; exact Hi).
  rewrite (nth_map_in _ _ (fun row => pick_cols row cs)
             (map (row_at M) rs) i (@nil Z) (@nil Z) HiM).
  rewrite (nth_map_in _ _ (row_at M) rs i 0%nat (@nil Z) Hi).
  unfold row_at. reflexivity.
Qed.

Lemma row_at_submatrix_out : forall M rs cs i, (length rs <= i)%nat ->
  row_at (submatrix M rs cs) i = (@nil Z).
Proof.
  intros M rs cs i Hi. unfold row_at.
  assert (H1 : (length (submatrix M rs cs) <= i)%nat)
    by (rewrite submatrix_length; exact Hi).
  rewrite (nth_overflow (submatrix M rs cs) (@nil Z) H1).
  reflexivity.
Qed.

Lemma pick_cols_nth_in : forall cs row j, (j < length cs)%nat ->
  nth j (pick_cols row cs) 0%Z = nth (nth j cs 0%nat) row 0%Z.
Proof.
  intros cs row j Hj. unfold pick_cols.
  rewrite (nth_map_in _ _ _ _ _ 0%nat _ Hj). reflexivity.
Qed.

Lemma pick_cols_nth_out : forall cs row j, (length cs <= j)%nat ->
  nth j (pick_cols row cs) 0%Z = 0%Z.
Proof.
  intros cs row j Hj. unfold pick_cols.
  apply nth_overflow. rewrite map_length. exact Hj.
Qed.

Lemma val_at_submatrix_in : forall M rs cs i j,
  (i < length rs)%nat -> (j < length cs)%nat ->
  val_at (submatrix M rs cs) i j = val_at M (nth i rs 0%nat) (nth j cs 0%nat).
Proof.
  intros M rs cs i j Hi Hj.
  unfold val_at, row_at.
  unfold submatrix, pick_rows.
  assert (HiM : (i < length (map (row_at M) rs))%nat) by (rewrite length_map; exact Hi).
  rewrite (nth_map_in _ _ (fun row => pick_cols row cs)
             (map (row_at M) rs) i (@nil Z) (@nil Z) HiM).
  rewrite (nth_map_in _ _ (row_at M) rs i 0%nat (@nil Z) Hi).
  cbv beta.
  rewrite (pick_cols_nth_in cs (row_at M (nth i rs 0%nat)) j Hj).
  reflexivity.
Qed.

Lemma val_at_submatrix_out : forall M rs cs i j,
  ((length rs <= i)%nat \/ (length cs <= j)%nat) ->
  val_at (submatrix M rs cs) i j = 0%Z.
Proof.
  intros M rs cs i j Hout. unfold val_at, row_at.
  destruct (Nat.lt_ge_cases i (length rs)) as [Hin | Hinout].
  - rewrite (row_at_submatrix_in M rs cs i Hin).
    destruct Hout as [Hle0 | Hjle].
    + exfalso. lia.
    + apply pick_cols_nth_out. exact Hjle.
  - unfold row_at.
    assert (H1 : (length (submatrix M rs cs) <= i)%nat)
      by (rewrite submatrix_length; exact Hinout).
    rewrite (nth_overflow (submatrix M rs cs) (@nil Z) H1).
    exact (nth_overflow (@nil Z) 0%Z (Nat.le_0_l j)).
Qed.

Lemma abs_val_at_submatrix_le : forall x B rs cs i j,
  0 <= x -> (forall i j, Z.abs (val_at B i j) <= x) ->
  Z.abs (val_at (submatrix B rs cs) i j) <= x.
Proof.
  intros x B rs cs i j Hx Hb.
  destruct (Nat.lt_ge_cases i (length rs)) as [Hi | Hi];
  destruct (Nat.lt_ge_cases j (length cs)) as [Hj | Hj].
  - rewrite (val_at_submatrix_in B rs cs i j Hi Hj). apply Hb.
  - rewrite (val_at_submatrix_out B rs cs i j (or_intror Hj)).
    rewrite Z.abs_0. lia.
  - rewrite (val_at_submatrix_out B rs cs i j (or_introl Hi)).
    rewrite Z.abs_0. lia.
  - rewrite (val_at_submatrix_out B rs cs i j (or_introl Hi)).
    rewrite Z.abs_0. lia.
Qed.

Lemma zcongr_mat_submatrix : forall m M1 M2 rs cs,
  zcongr_mat m M1 M2 -> zcongr_mat m (submatrix M1 rs cs) (submatrix M2 rs cs).
Proof.
  intros m M1 M2 rs cs [Hlen Hrows]. split.
  - rewrite !submatrix_length. reflexivity.
  - intros i. unfold row_congr, row_at.
    destruct (Nat.lt_ge_cases i (length rs)) as [Hi | Hi].
    + unfold submatrix, pick_rows.
      assert (HiM1 : (i < length (map (row_at M1) rs))%nat)
        by (rewrite length_map; exact Hi).
      assert (HiM2 : (i < length (map (row_at M2) rs))%nat)
        by (rewrite length_map; exact Hi).
      rewrite (nth_map_in _ _ (fun row => pick_cols row cs)
                 (map (row_at M1) rs) i (@nil Z) (@nil Z) HiM1).
      rewrite (nth_map_in _ _ (row_at M1) rs i 0%nat (@nil Z) Hi).
      rewrite (nth_map_in _ _ (fun row => pick_cols row cs)
                 (map (row_at M2) rs) i (@nil Z) (@nil Z) HiM2).
      rewrite (nth_map_in _ _ (row_at M2) rs i 0%nat (@nil Z) Hi).
      cbv beta.
      split.
      * rewrite !pick_cols_length. reflexivity.
      * intros j. destruct (Nat.lt_ge_cases j (length cs)) as [Hj | Hj].
        -- rewrite (pick_cols_nth_in cs _ j Hj), (pick_cols_nth_in cs _ j Hj).
           apply (proj2 (Hrows (nth i rs 0%nat))).
        -- rewrite (pick_cols_nth_out cs _ j Hj), (pick_cols_nth_out cs _ j Hj).
           apply zcongr_refl.
    + assert (H1 : (length (submatrix M1 rs cs) <= i)%nat)
        by (rewrite submatrix_length; exact Hi).
      assert (H2 : (length (submatrix M2 rs cs) <= i)%nat)
        by (rewrite submatrix_length; exact Hi).
      rewrite (nth_overflow (submatrix M1 rs cs) (@nil Z) H1).
      rewrite (nth_overflow (submatrix M2 rs cs) (@nil Z) H2).
      split.
      * reflexivity.
      * intros j. rewrite !(nth_overflow (@nil Z) 0%Z (Nat.le_0_l j)).
        apply zcongr_refl.
Qed.

Definition in_range_rows (M : matrix) (rs : list nat) : Prop :=
  Forall (fun i => (i < length M)%nat) rs.
Definition in_range_cols (M : matrix) (cs : list nat) : Prop :=
  Forall (fun j => (j < row_len M)%nat) cs.

Definition rank_ge (M : matrix) (r : nat) : Prop :=
  exists rs cs, length rs = r /\ length cs = r /\
    in_range_rows M rs /\ in_range_cols M cs /\
    det (submatrix M rs cs) <> 0%Z.

Lemma Forall_remove_nth : forall (A : Type) (P : A -> Prop) (l : list A) j,
  Forall P l -> Forall P (remove_nth j l).
Proof.
  intros A P l. induction l as [|x t IH]; intros j H.
  - destruct j; constructor.
  - inversion H as [|? ? Hx Ht]; subst. destruct j as [|j]; cbn [remove_nth].
    + exact Ht.
    + constructor; [exact Hx | apply IH; exact Ht].
Qed.

Lemma zsum_all_zero : forall ts, (forall t, In t ts -> t = 0%Z) -> zsum ts = 0%Z.
Proof.
  induction ts as [|x t IH]; intros H; [reflexivity |].
  cbn [zsum]. rewrite (H x) by (left; reflexivity).
  apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma existsb_false_forall : forall (f : nat -> bool) (l : list nat),
  existsb f l = false -> forall x, In x l -> f x = false.
Proof.
  induction l as [|a t IH]; intros H x Hin; [destruct Hin |].
  cbn [existsb] in H. destruct (f a) eqn:Hfa; [discriminate |].
  destruct Hin as [Heq | Hin'].
  - rewrite <- Heq. exact Hfa.
  - apply (IH H x). exact Hin'.
Qed.

Definition minor_nonzero_pos (r0 : list Z) (t : matrix) : bool :=
  existsb (fun j => negb (Z.eqb (det (map (remove_nth j) t)) 0%Z))
          (seq 0 (length r0)).

Lemma det_all_minors_zero : forall r0 t,
  minor_nonzero_pos r0 t = false -> det (r0 :: t) = 0%Z.
Proof.
  intros r0 t H. rewrite det_eq_cons. apply zsum_all_zero.
  intros x Hx. apply in_map_iff in Hx. destruct Hx as [j [Hjx Hin]].
  rewrite <- Hjx. clear Hjx x.
  assert (Hd : det (map (remove_nth j) t) = 0%Z).
  { assert (Hf := existsb_false_forall
                    (fun j => negb (Z.eqb (det (map (remove_nth j) t)) 0%Z))
                    (seq 0 (length r0)) H j Hin).
    destruct (Z.eqb_spec (det (map (remove_nth j) t)) 0%Z) as [Hz | Hnz].
    - exact Hz.
    - assert (Heq : (det (map (remove_nth j) t) =? 0%Z) = false)
      by (apply Z.eqb_neq; exact Hnz).
    cbv beta in Hf. rewrite Heq in Hf. cbn in Hf. discriminate. }
  rewrite Hd. ring.
Qed.

Lemma submatrix_tl_remove_eq : forall M rs cs j,
  submatrix M (tl rs) (remove_nth j cs) = map (remove_nth j) (tl (submatrix M rs cs)).
Proof.
  intros M rs cs j. destruct rs as [|i0 rest].
  - unfold submatrix, pick_rows. cbn [map]. reflexivity.
  - unfold submatrix, pick_rows. cbn [tl map].
    rewrite !map_map. apply map_ext. intros row.
    cbv beta. unfold pick_cols. rewrite remove_nth_map. reflexivity.
Qed.

Lemma rank_ge_S_down : forall M r, rank_ge M (S r) -> rank_ge M r.
Proof.
  intros M r [rs [cs [Hlr [Hlc [Hrow [Hcol Hd]]]]]].
  assert (Hsl : length (submatrix M rs cs) = S r) by (rewrite submatrix_length; exact Hlr).
  assert (Hsq : square_m (submatrix M rs cs)) by (apply submatrix_square; lia).
  remember (submatrix M rs cs) as N eqn:HN.
  destruct N as [|r0 tn]; [simpl in Hsl; discriminate |].
  assert (Hr0 : length r0 = S r).
  { inversion Hsq as [|? ? Hx Hxs]; subst. cbn [length] in Hx, Hsl. lia. }
  assert (Hscan : minor_nonzero_pos r0 tn = true).
  { destruct (minor_nonzero_pos r0 tn) eqn:E; [reflexivity |].
    exfalso. rewrite (det_all_minors_zero r0 tn E) in Hd. exact (Hd eq_refl). }
  apply existsb_exists in Hscan. destruct Hscan as [j [Hin Hnb]].
  cbv beta in Hnb.
  destruct (Z.eqb_spec (det (map (remove_nth j) tn)) 0%Z) as [Hz | Hnz].
  - cbn in Hnb. discriminate.
  - destruct rs as [|i0 rest]; [simpl in Hlr; discriminate |].
    assert (Hrcs : length cs = S r) by lia.
    assert (Hjcs : (j < length cs)%nat).
    { apply in_seq in Hin. lia. }
    exists (tl (i0 :: rest)), (remove_nth j cs).
    split; [cbn [tl]; cbn [length] in Hlr; lia |].
    split.
    { rewrite (remove_nth_length_pred _ j cs Hjcs), Hlc. lia. }
    split.
    { unfold in_range_rows in Hrow. apply Forall_forall. intros a Ha.
      cbn [tl] in Ha.
      apply (proj1 (Forall_forall _ _) Hrow a).
      cbn [In]. right. exact Ha. }
    split.
    { apply Forall_remove_nth. exact Hcol. }
    rewrite submatrix_tl_remove_eq. rewrite <- HN. cbn [tl].
    exact Hnz.
Qed.

Fixpoint tuples (r n : nat) : list (list nat) :=
  match r with
  | 0%nat => [[]]
  | S r'%nat => flat_map (fun i => map (fun l => i :: l) (tuples r' n)) (seq 0 n)
  end.

Lemma tuples_in : forall r n rs,
  length rs = r -> Forall (fun i => (i < n)%nat) rs -> In rs (tuples r n).
Proof.
  induction r as [|r IH]; intros n rs Hlen Hf.
  - destruct rs as [|x t]; [simpl; left; reflexivity | simpl in Hlen; lia].
  - destruct rs as [|x t]; [simpl in Hlen; lia |].
    inversion Hf as [|? ? Hx Ht]; subst.
    cbn [tuples]. apply in_flat_map. exists x. split.
    + apply (proj2 (in_seq _ _ _)). lia.
    + apply in_map_iff. exists t. split; [reflexivity |].
      apply IH; [simpl in Hlen; lia | exact Ht].
Qed.

Lemma tuples_length : forall r n l, In l (tuples r n) -> length l = r.
Proof.
  induction r as [|r IH]; intros n l Hin; cbn [tuples] in Hin.
  - destruct l as [|x t]; [reflexivity | cbn [In] in Hin; destruct Hin as [Heq | HF]; [discriminate Heq | destruct HF]].
  - apply in_flat_map in Hin. destruct Hin as [src [Hsrc Hinm]].
    apply in_map_iff in Hinm. destruct Hinm as [l0 [Heq Hinl]].
    destruct l as [|x t]; [discriminate |].
    injection Heq as Hx Ht; subst.
    cbn [length]. rewrite (IH n t Hinl). reflexivity.
Qed.

Lemma tuples_lt : forall r n l, In l (tuples r n) -> Forall (fun i => (i < n)%nat) l.
Proof.
  induction r as [|r IH]; intros n l Hin; cbn [tuples] in Hin.
  - destruct l as [|x t]; [constructor | cbn [In] in Hin; destruct Hin as [Heq | HF]; [discriminate Heq | destruct HF]].
  - apply in_flat_map in Hin. destruct Hin as [src [Hsrc Hinm]].
    apply in_map_iff in Hinm. destruct Hinm as [l0 [Heq Hinl]].
    destruct l as [|x t]; [discriminate |].
    injection Heq as Hx Ht; subst.
    constructor.
    + apply in_seq in Hsrc. lia.
    + apply IH. exact Hinl.
Qed.

Definition has_rank (M : matrix) (r : nat) : bool :=
  existsb (fun rs => existsb (fun cs => negb (Z.eqb (det (submatrix M rs cs)) 0%Z))
                             (tuples r (row_len M)))
          (tuples r (length M)).

Lemma has_rank_true_rank_ge : forall M r, has_rank M r = true -> rank_ge M r.
Proof.
  intros M r H. unfold has_rank in H. apply existsb_exists in H.
  destruct H as [rs [Hinr Hnb]]. apply existsb_exists in Hnb.
  destruct Hnb as [cs [Hinc Hzero]].
  exists rs, cs.
  split; [exact (tuples_length r _ _ Hinr) |].
  split; [exact (tuples_length r _ _ Hinc) |].
  split; [exact (tuples_lt r _ _ Hinr) |].
  split; [exact (tuples_lt r _ _ Hinc) |].
  destruct (Z.eqb_spec (det (submatrix M rs cs)) 0%Z) as [Hz | Hnz].
  - cbn in Hzero. discriminate.
  - exact Hnz.
Qed.

Lemma rank_ge_true_has_rank : forall M r, rank_ge M r -> has_rank M r = true.
Proof.
  intros M r [rs [cs [Hlr [Hlc [Hrow [Hcol Hd]]]]]].
  unfold has_rank. apply existsb_exists. exists rs. split.
  - apply tuples_in; assumption.
  - apply existsb_exists. exists cs. split.
    + apply tuples_in; assumption.
    + rewrite (proj2 (Z.eqb_neq _ _) Hd). reflexivity.
Qed.

Lemma rank_ge_iff : forall M r, rank_ge M r <-> has_rank M r = true.
Proof.
  intros M r. split.
  - apply rank_ge_true_has_rank.
  - apply has_rank_true_rank_ge.
Qed.

(* ================================================================= *)
(* §G main lemma: the Sawin Z-lemma discrete form (statement three   *)
(*    of MO 519908 head answer, power form per cert-volume           *)
(*    section 1.2.3; the log/sqrt faces are not castable in pure Z   *)
(*    and stay documented, not stated)                               *)
(* ================================================================= *)

Lemma sawin_rank_lower : forall (A B : matrix) (p k x : Z) (r : nat),
  2 <= p -> 1 <= k -> 0 <= k -> 0 <= x ->
  square_m A -> square_m B -> length A = length B ->
  zcongr_mat (p ^ k) A B ->
  (forall i j, Z.abs (val_at B i j) <= x) ->
  rank_ge B r ->
  (fact r * x ^ Z.of_nat r <? p ^ k) = true ->
  rank_ge A r.
Proof.
  intros A B p k x r Hp Hk Hk0 Hx HsA HsB HlenAB Hc Hb Hrank Hcond.
  destruct Hrank as [rs [cs [Hlr [Hlc [Hrow [Hcol HBd]]]]]].
  assert (HrlAB : row_len A = row_len B)
    by (rewrite (square_row_len A HsA), (square_row_len B HsB), HlenAB; reflexivity).
  exists rs, cs.
  split; [exact Hlr |]. split; [exact Hlc |].
  unfold in_range_rows, in_range_cols in Hrow, Hcol.
  rewrite <- HlenAB in Hrow. rewrite <- HrlAB in Hcol.
  split; [exact Hrow |]. split; [exact Hcol |].
  intro HdA0.
  assert (Hdc : zcongr (p ^ k) (det (submatrix A rs cs)) (det (submatrix B rs cs))).
  { apply (det_congr r _ _ (p ^ k)).
    - rewrite !submatrix_length. exact Hlr.
    - rewrite !submatrix_length. exact Hlr.
    - apply zcongr_mat_submatrix. exact Hc. }
  unfold zcongr in Hdc. rewrite HdA0 in Hdc. destruct Hdc as [q Hq].
  assert (HBdeq : det (submatrix B rs cs) = p ^ k * (- q)).
  { replace (p ^ k * (- q)) with (- (p ^ k * q)) by ring.
    rewrite <- Hq. ring. }
  assert (Hq0 : q <> 0%Z).
  { intro Hqz. rewrite HBdeq, Hqz, Z.mul_0_r in HBd. exact (HBd eq_refl). }
  assert (Hbound : Z.abs (det (submatrix B rs cs)) <= fact r * x ^ Z.of_nat r).
  { apply det_abs_bound_square.
    - rewrite submatrix_length. exact Hlr.
    - apply submatrix_square. lia.
    - exact Hx.
    - intros i j. apply abs_val_at_submatrix_le; assumption. }
  assert (Hpk1 : 1 <= p ^ k) by (apply (zpow_ge1 p k); [lia | lia]).
  assert (Hge : p ^ k <= Z.abs (det (submatrix B rs cs))).
  { rewrite HBdeq, Z.abs_mul.
    rewrite (Z.abs_eq (p ^ k)) by lia.
    apply (Z.le_trans (p ^ k) (p ^ k * 1%Z)); [lia |].
    apply (Z.mul_le_mono_nonneg (p ^ k) (p ^ k) 1%Z (Z.abs (- q)));
      [lia | lia | lia |].
    rewrite Z.abs_opp.
    assert (Hpos : 0 < Z.abs (- q)) by (apply (proj2 (Z.abs_pos (- q))); lia).
    lia. }
  apply Z.ltb_lt in Hcond. lia.
Qed.

(* ================================================================= *)
(* §H squared-Hadamard conditional face: the cert-volume section     *)
(*    1.2.3 sanctioned power form p^(2k(n-r)) > x^(2n) n^n           *)
(*    instantiated at the minor size. The squared Hadamard bound     *)
(*    itself is NOT proven in this batch; it is carried as a Section *)
(*    premise (the repo-sanctioned Hypothesis carrier, brief         *)
(*    section 3). The discharged corollary is closed and axiom-free. *)
(*    [conditional carrier] face, no unconditional claim.            *)
(* ================================================================= *)

Section WithHadamardSq.

Hypothesis hadamard_sq : forall (N : matrix) (xx : Z),
  square_m N -> 0 <= xx ->
  (forall i j, Z.abs (val_at N i j) <= xx) ->
  Z.abs (det N) * Z.abs (det N)
    <= xx ^ (2 * Z.of_nat (length N)) * Z.of_nat (length N) ^ Z.of_nat (length N).

Lemma sawin_sq_lower_cond : forall (A B : matrix) (p k x : Z) (r : nat),
  2 <= p -> 1 <= k -> 0 <= k -> 0 <= x ->
  square_m A -> square_m B -> length A = length B ->
  zcongr_mat (p ^ k) A B ->
  (forall i j, Z.abs (val_at B i j) <= x) ->
  rank_ge B r ->
  (x ^ (2 * Z.of_nat r) * Z.of_nat r ^ Z.of_nat r <? p ^ k * p ^ k) = true ->
  rank_ge A r.
Proof.
  intros A B p k x r Hp Hk Hk0 Hx HsA HsB HlenAB Hc Hb Hrank Hcond.
  destruct Hrank as [rs [cs [Hlr [Hlc [Hrow [Hcol HBd]]]]]].
  assert (HrlAB : row_len A = row_len B)
    by (rewrite (square_row_len A HsA), (square_row_len B HsB), HlenAB; reflexivity).
  exists rs, cs.
  split; [exact Hlr |]. split; [exact Hlc |].
  unfold in_range_rows, in_range_cols in Hrow, Hcol.
  rewrite <- HlenAB in Hrow. rewrite <- HrlAB in Hcol.
  split; [exact Hrow |]. split; [exact Hcol |].
  intro HdA0.
  assert (Hdc : zcongr (p ^ k) (det (submatrix A rs cs)) (det (submatrix B rs cs))).
  { apply (det_congr r _ _ (p ^ k)).
    - rewrite !submatrix_length. exact Hlr.
    - rewrite !submatrix_length. exact Hlr.
    - apply zcongr_mat_submatrix. exact Hc. }
  unfold zcongr in Hdc. rewrite HdA0 in Hdc. destruct Hdc as [q Hq].
  assert (HBdeq : det (submatrix B rs cs) = p ^ k * (- q)).
  { replace (p ^ k * (- q)) with (- (p ^ k * q)) by ring.
    rewrite <- Hq. ring. }
  assert (Hq0 : q <> 0%Z).
  { intro Hqz. rewrite HBdeq, Hqz, Z.mul_0_r in HBd. exact (HBd eq_refl). }
  assert (Hsl : length (submatrix B rs cs) = r)
    by (rewrite submatrix_length; exact Hlr).
  assert (Hsq : square_m (submatrix B rs cs)) by (apply submatrix_square; lia).
  assert (Hhad : Z.abs (det (submatrix B rs cs)) * Z.abs (det (submatrix B rs cs))
           <= x ^ (2 * Z.of_nat r) * Z.of_nat r ^ Z.of_nat r).
  { specialize (hadamard_sq (submatrix B rs cs) x Hsq Hx
                  (fun i j => abs_val_at_submatrix_le x _ _ _ _ _ Hx Hb)).
    rewrite Hsl in hadamard_sq. exact hadamard_sq. }
  assert (Hpk1 : 1 <= p ^ k) by (apply zpow_ge1; lia).
  assert (Hge : p ^ k <= Z.abs (det (submatrix B rs cs))).
  { rewrite HBdeq, Z.abs_mul.
    rewrite (Z.abs_eq (p ^ k)) by lia.
    apply (Z.le_trans (p ^ k) (p ^ k * 1%Z)); [lia |].
    apply (Z.mul_le_mono_nonneg (p ^ k) (p ^ k) 1%Z (Z.abs (- q)));
      [lia | lia | lia |].
    rewrite Z.abs_opp.
    assert (Hpos : 0 < Z.abs (- q)) by (apply (proj2 (Z.abs_pos (- q))); lia).
    lia. }
  assert (Hge2 : p ^ k * p ^ k
           <= Z.abs (det (submatrix B rs cs)) * Z.abs (det (submatrix B rs cs))).
  { apply mul_le_mono_4; [lia | lia | lia | exact Hge]. }
  apply Z.ltb_lt in Hcond. lia.
Qed.

End WithHadamardSq.

(* ================================================================= *)
(* §I Smith NF statement faces. Existence and the rank-equals-       *)
(*    invariant-factor-count equivalence are NOT transplanted in     *)
(*    this batch (heavy constructive Smith algorithm downgraded to   *)
(*    the discrete rank-counting path of section F, per the casting  *)
(*    work order). These are Definitions of Prop: statement faces    *)
(*    only, zero proof claimed.                                      *)
(*    [statement face, unproved] they stay out of the proof chain.   *)
(* ================================================================= *)

Definition diag (M : matrix) : list Z :=
  map (fun i => nth i (row_at M i) 0%Z) (seq 0 (length M)).
Definition nz_diag_count (M : matrix) : nat :=
  length (filter (fun d => negb (Z.eqb d 0%Z)) (diag M)).
Definition mat_mul (A B : matrix) : matrix :=
  map (fun rowA =>
        map (fun j =>
              zsum (map (fun kk => nth kk rowA 0%Z * val_at B kk j)
                        (seq 0 (length B))))
            (seq 0 (row_len B)))
      A.
Definition is_diagonal (D : matrix) : Prop :=
  forall i j, i <> j -> val_at D i j = 0%Z.
Definition unimodular_pair (U V : matrix) : Prop :=
  square_m U /\ square_m V /\ det U * det V = 1%Z.

Definition smith_nf_existence_claim : Prop :=
  forall M, square_m M ->
    exists U V D,
      unimodular_pair U V /\ mat_mul (mat_mul U M) V = D /\ is_diagonal D /\
      (forall i, Z.divide (nth i (diag D) 0%Z) (nth (S i) (diag D) 0%Z)).

Definition smith_nf_rank_claim : Prop :=
  forall M, square_m M ->
    exists U V D,
      unimodular_pair U V /\ mat_mul (mat_mul U M) V = D /\ is_diagonal D /\
      (forall r, rank_ge M r <->
                 (Z.of_nat r <=? Z.of_nat (nz_diag_count D))%Z = true).

(* ================================================================= *)
(* §J F_q[T] analog statement faces (cert-volume section 1.1         *)
(*    verbatim statements F1 and F2, with the work-order correction: *)
(*    the gap assumption is A_(d+1)..A_(d+e-1) = 0, that is e-1 zero *)
(*    coefficient matrices, giving congruence modulo T^(d+e); the    *)
(*    conclusions are cross-multiplied into Z/N so no rational       *)
(*    carrier appears). Ranks are abstract Section parameters:       *)
(*    rankFqT A = rank of the polynomial matrix sum_i A_i T^i over   *)
(*    F_q(T), rankFq M = rank of the F_q-coefficient matrix.         *)
(*    [statement face, unproved] statement faces only, zero proof    *)
(*    claimed. F1 is the e = 1 specialization of F2 (cert-volume     *)
(*    section 1.1.4 quantifier note).                                *)
(* ================================================================= *)

Section FqTStatementFace.

Variable rankFqT : (nat -> matrix) -> nat.
Variable rankFq : matrix -> nat.

Definition mat_zero (M : matrix) : Prop := forall i j, val_at M i j = 0%Z.

Definition sawin_F1_claim : Prop :=
  forall (d : nat) (A : nat -> matrix),
    (Z.of_nat (d + 1) * Z.of_nat (rankFqT A)
       >= Z.of_nat 1 * Z.of_nat (rankFq (A d)))%Z.

Definition sawin_F2_claim : Prop :=
  forall (d e : nat) (A : nat -> matrix),
    (forall i, (d < i)%nat -> (i < d + e)%nat -> mat_zero (A i)) ->
    (Z.of_nat (d + e) * Z.of_nat (rankFqT A)
       >= Z.of_nat e * Z.of_nat (rankFq (A d)))%Z.

End FqTStatementFace.

(* ================================================================= *)
(* §K computable witness symbols. congr_check m A B tests the        *)
(*    residues (val_at A i j - val_at B i j) mod m for zero;         *)
(*    congr_check_true derives zcongr_mat m A B for square,          *)
(*    equal-length A and B with m <> 0. vpow_count returns an        *)
(*    exponent k with p^k dividing d (fuel-bounded count; needs      *)
(*    2 <= p and d <> 0), witnessing the p^(k(n-r)) divisibility     *)
(*    core of cert-volume section 5.                                 *)
(* ================================================================= *)

Definition rect_check (M : matrix) : bool :=
  forallb (fun row => Nat.eqb (length row) (length M)) M.

Lemma rect_check_true : forall M, rect_check M = true -> square_m M.
Proof.
  intros M H. unfold square_m.
  apply Forall_forall. intros row Hin.
  apply Nat.eqb_eq.
  exact (proj1 (forallb_forall _ _) H row Hin).
Qed.

Definition congr_check (m : Z) (A B : matrix) : bool :=
  forallb (fun i => forallb (fun j =>
              Z.eqb ((val_at A i j - val_at B i j) mod m) 0%Z)
            (seq 0 (Nat.max (row_len A) (row_len B))))
          (seq 0 (Nat.max (length A) (length B))).


Lemma mod_0_zcongr2 : forall m x y,
  m <> 0%Z -> (x - y) mod m = 0%Z -> zcongr m x y.
Proof.
  intros m x y Hm H. unfold zcongr. exists ((x - y) / m)%Z.
  rewrite (Z.div_mod (x - y) m Hm) at 1. rewrite H. lia.
Qed.

Lemma congr_check_true : forall m A B,
  square_m A -> square_m B -> length A = length B -> m <> 0%Z ->
  congr_check m A B = true -> zcongr_mat m A B.
Proof.
  intros m A B HA HB HlenAB Hm Hc.
  assert (HsA : row_len A = length A) by (apply square_row_len; exact HA).
  assert (HsB : row_len B = length B) by (apply square_row_len; exact HB).
  unfold congr_check in Hc.
  assert (Hscan : forall i j, (val_at A i j - val_at B i j) mod m = 0%Z).
  { intros i j. unfold val_at, row_at.
    destruct (Nat.lt_ge_cases i (Nat.max (length A) (length B))) as [Hi | Hi].
    - assert (HiA : (i < length A)%nat) by lia.
      assert (HiB : (i < length B)%nat) by lia.
      assert (Hci : forallb (fun j => Z.eqb ((val_at A i j - val_at B i j) mod m) 0%Z)
                      (seq 0 (Nat.max (row_len A) (row_len B))) = true).
      { apply (proj1 (forallb_forall _ _) Hc). apply (proj2 (in_seq _ _ _)). lia. }
      destruct (Nat.lt_ge_cases j (Nat.max (row_len A) (row_len B))) as [Hj | Hj].
      + apply Z.eqb_eq.
        exact (proj1 (forallb_forall _ _) Hci j (proj2 (in_seq _ 0 _) (conj (Nat.le_0_l j) Hj))).
      + assert (HlenA : length (nth i A (@nil Z)) = length A)
          by (apply (proj1 (Forall_forall _ _) HA); apply nth_In; lia).
        assert (HlenB : length (nth i B (@nil Z)) = length B)
          by (apply (proj1 (Forall_forall _ _) HB); apply nth_In; lia).
        rewrite (nth_overflow (nth i A (@nil Z)) 0%Z) by lia.
        rewrite (nth_overflow (nth i B (@nil Z)) 0%Z) by lia.
        simpl. apply (Zmod_0_l m).
    - rewrite (nth_overflow A (@nil Z)) by lia.
      rewrite (nth_overflow B (@nil Z)) by lia.
      rewrite (nth_overflow (@nil Z) 0%Z (Nat.le_0_l j)). apply (Zmod_0_l m). }
  split; [exact HlenAB |].
  intros i. split.
  - destruct (Nat.lt_ge_cases i (length A)) as [Hi | Hi].
    + assert (HlA : length (nth i A (@nil Z)) = length A)
        by (apply (proj1 (Forall_forall _ _) HA); apply nth_In; lia).
      assert (HlB : length (nth i B (@nil Z)) = length B)
        by (apply (proj1 (Forall_forall _ _) HB); apply nth_In; lia).
      lia.
    + rewrite !nth_overflow by lia. reflexivity.
  - intros j. apply mod_0_zcongr2; [exact Hm | apply Hscan].
Qed.

Fixpoint vpow_count (p d : Z) (fuel : nat) : nat :=
  match fuel with
  | 0%nat => 0%nat
  | S f%nat => if Z.eqb (d mod p) 0%Z then S (vpow_count p (d / p) f) else 0%nat
  end.

Lemma vpow_count_divides : forall p d fuel,
  2 <= p -> d <> 0%Z ->
  Z.divide (p ^ Z.of_nat (vpow_count p d fuel)) d.
Proof.
  intros p d fuel Hp. revert d. induction fuel as [|f IH]; intros d Hd.
  - cbn [vpow_count]. rewrite Z.pow_0_r. apply Z.divide_1_l.
  - cbn [vpow_count]. destruct (Z.eqb_spec (d mod p) 0%Z) as [Hm | Hm].
    + assert (Hdp : d = p * (d / p)).
      { rewrite (Z.div_mod d p) at 1 by lia. rewrite Hm. lia. }
      assert (Hdp0 : d / p <> 0%Z).
      { intro H0. rewrite H0, Z.mul_0_r in Hdp. congruence. }
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by (apply Nat2Z.is_nonneg).
      destruct (IH (d / p) Hdp0) as [t Ht].
      unfold Z.divide. exists t.
      replace (t * (p * p ^ Z.of_nat (vpow_count p (d / p) f)))
        with ((t * p ^ Z.of_nat (vpow_count p (d / p) f)) * p) by ring.
      rewrite <- Ht. rewrite (Z.mul_comm (d / p) p). exact Hdp.
    + rewrite Z.pow_0_r. apply Z.divide_1_l.
Qed.

(* ================================================================= *)
(* §L layer ledger of this face (ATG two-layer iron law)             *)
(* ================================================================= *)
(*  proven in this file (certification chain, closed under global    *)
(*  context): det_congr, det_abs_bound_square, rank_ge_S_down,       *)
(*  rank_ge_iff, sawin_rank_lower, sawin_sq_lower_cond (conditional  *)
(*  premise discharged as an explicit assumption), congr_check_true, *)
(*  vpow_count_divides.                                              *)
(*  statement faces only (no proof): smith_nf_existence_claim,       *)
(*  smith_nf_rank_claim, sawin_F1_claim, sawin_F2_claim.             *)
(*  claim layer (ATG paper, GRH/abc/BSD): zero entry into this file. *)
(* ================================================================= *)

Print Assumptions det_congr.
Print Assumptions det_abs_bound_square.
Print Assumptions rank_ge_S_down.
Print Assumptions rank_ge_iff.
Print Assumptions sawin_rank_lower.
Print Assumptions sawin_sq_lower_cond.
Print Assumptions congr_check_true.
Print Assumptions vpow_count_divides.
