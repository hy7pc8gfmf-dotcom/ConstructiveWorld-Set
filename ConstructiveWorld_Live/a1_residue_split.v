(* ========================================================================= *)
(* Mission:        Clock leaf 4 (f1, ticket NMATH-EXEC-20261206, d1          *)
(*                 recipe): the residue split of the rational head layer.    *)
(*                 I_n reads as its residue sum modulo one:                  *)
(*                 QeqS (Qfrac (In16 n)) (Qfrac (headQ n)) where headQ n is  *)
(*                 the Q-sum of rho(k,n)/D(k) with                           *)
(*                 rho(k,n) = (16^(n-k) * P(k)) mod D(k).  The rho form is   *)
(*                 the recommended multiply-half-step no-mod-inverse form    *)
(*                 (d1 SS1.2 step 6): no modular inverse appears anywhere.   *)
(* Dependencies:   Rocq Stdlib (Bool, PeanoNat, NArith, ZArith, QArith,      *)
(*                 Qround, Lia, List), C0_SetOrderQ (Qfrac, Qfrac_add_int,   *)
(*                 QeqS carrier), pn0_carrier_toolbox (ctb bridges).         *)
(* References:     d1-clock-structure.md SS1.2 steps 2-3 and step 6, SS3     *)
(*                 draft (a1_residue_split, a1_term_split); pn10 SS1 pinned  *)
(*                 notation P(k) = 120k^2+151k+47, D(k) the four odd factors;*)
(*                 SHARED SS4 canonical name a1_residue_split.               *)
(* Constructivity: Zero assumption imports, zero Admitted, zero Coq.Reals.  Canonical    *)
(*                 statement faces are Set-carried QeqS and end Defined.     *)
(*                 Supporting lemmas are Qeq-level congruences or Prop-face  *)
(*                 bridges and end Qed with this inline registration (pn0    *)
(*                 convention).                                              *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" a1_residue_split.v                   *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qround Lia List.
Require Import C0_SetOrderQ.
Require Import pn0_carrier_toolbox.

Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Section 1.  Pinned arithmetic and the two Q sums                    *)
(* ------------------------------------------------------------------ *)

Definition a1P (k : nat) : nat := (120 * (k * k) + 151 * k + 47)%nat.
Definition a1D (k : nat) : nat :=
  ((8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3))%nat.
Definition rho (k n : nat) : nat := ((Nat.pow 16 (n - k) * a1P k) mod (a1D k))%nat.

Definition qsumr (l : list Q) : Q := fold_right Qplus 0%Q l.
Definition termQ (n k : nat) : Q :=
  Qmake (Z.of_nat ((Nat.pow 16 (n - k) * a1P k)%nat)) (Pos.of_nat (a1D k)).
Definition quotQ (n k : nat) : Q :=
  inject_Z (Z.of_nat (((Nat.pow 16 (n - k) * a1P k) / a1D k)%nat)).
Definition headTQ (n k : nat) : Q :=
  Qmake (Z.of_nat (rho k n)) (Pos.of_nat (a1D k)).

Definition In16 (n : nat) : Q := qsumr (map (termQ n) (seq 0 (S n))).
Definition headQ (n : nat) : Q := qsumr (map (headTQ n) (seq 0 (S n))).
Definition intQ (n : nat) : Q :=
  qsumr (map (fun k => inject_Z (Z.of_nat ((Nat.pow 16 (n - k) * a1P k) / a1D k)))
             (seq 0 (S n))).
Definition intSum (n : nat) : nat :=
  fold_right Nat.add 0%nat
    (map (fun k => ((Nat.pow 16 (n - k) * a1P k) / a1D k)%nat) (seq 0 (S n))).

Lemma a1D_nz : forall k : nat, (a1D k <> 0)%nat.
Proof.
  intros k. unfold a1D.
  assert (nH1 : (0 < 8 * k + 1)%nat) by lia.
  assert (nH2 : (0 < 2 * k + 1)%nat) by lia.
  assert (nH3 : (0 < 8 * k + 5)%nat) by lia.
  assert (nH4 : (0 < 4 * k + 3)%nat) by lia.
  assert (nH12 : (0 < (8 * k + 1) * (2 * k + 1))%nat) by (apply Nat.lt_0_mul; lia).
  assert (nH34 : (0 < (8 * k + 5) * (4 * k + 3))%nat) by (apply Nat.lt_0_mul; lia).
  assert (nH13 : (0 < (8 * k + 1) * (8 * k + 5))%nat) by (apply Nat.lt_0_mul; lia).
  assert (nH24 : (0 < (2 * k + 1) * (4 * k + 3))%nat) by (apply Nat.lt_0_mul; lia).
  lia.
Qed.

Lemma pos_id : forall m : nat, Z.pos (Pos.of_nat (S m)) = Z.of_nat (S m).
Proof.
  induction m as [|m IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ.
    change (Pos.of_nat (S (S m))) with (Pos.succ (Pos.of_nat (S m))).
    rewrite Pos2Z.inj_succ. rewrite IH. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 2.  Sum machinery (Qed bridges: Qeq-level congruences)      *)
(* ------------------------------------------------------------------ *)

Lemma qsumr_app : forall l1 l2 : list Q,
  (qsumr ((l1 ++ l2)%list) == qsumr l1 + qsumr l2)%Q.
Proof.
  intros l1 l2. induction l1 as [|x l1 IH].
  - simpl. rewrite Qplus_0_l. reflexivity.
  - simpl. rewrite IH. rewrite Qplus_assoc. reflexivity.
Qed.

Lemma fold_add_app_single : forall (l : list nat) (a x : nat),
  fold_right Nat.add a ((l ++ (x :: nil))%list) = (fold_right Nat.add a l + x)%nat.
Proof.
  intros l a x. induction l as [|y l IH].
  - simpl. lia.
  - simpl. rewrite IH. lia.
Qed.

Lemma natsum_S : forall (f : nat -> nat) (N : nat),
  fold_right Nat.add 0%nat (map f (seq 0 (S N)))
  = (fold_right Nat.add 0%nat (map f (seq 0 N)) + f N)%nat.
Proof.
  intros f N.
  rewrite seq_S, map_app, Nat.add_0_l.
  simpl (map f (N :: nil)).
  rewrite fold_add_app_single.
  reflexivity.
Qed.

Lemma qsumr_app_single : forall (l : list Q) (x : Q),
  (qsumr ((l ++ (x :: nil))%list) == qsumr l + x)%Q.
Proof.
  intros l x. induction l as [|y l IH].
  - simpl. rewrite Qplus_0_r, Qplus_0_l. reflexivity.
  - simpl. rewrite IH, Qplus_assoc. reflexivity.
Qed.

Lemma injZ_sum : forall (f : nat -> nat) (N : nat),
  (qsumr (map (fun k => inject_Z (Z.of_nat (f k))) (seq 0 N))
   == inject_Z (Z.of_nat (fold_right Nat.add 0%nat (map f (seq 0 N)))))%Q.
Proof.
  intros f N. induction N as [|N IHN].
  - reflexivity.
  - rewrite seq_S, Nat.add_0_l, !map_app.
    simpl (map (fun k : nat => inject_Z (Z.of_nat (f k))) (N :: nil)).
    simpl (map f (N :: nil)).
    rewrite qsumr_app_single.
    rewrite fold_add_app_single, Nat2Z.inj_add.
    rewrite IHN.
    rewrite <- inject_Z_plus.
    reflexivity.
Qed.

Lemma qsumr_split_add : forall (f g h : nat -> Q) (N : nat),
  (forall k : nat, (k < N)%nat -> (f k == h k + g k)%Q) ->
  (qsumr (map f (seq 0 N)) == qsumr (map h (seq 0 N)) + qsumr (map g (seq 0 N)))%Q.
Proof.
  intros f g h N Hpt. induction N as [|N IHN].
  - simpl. rewrite Qplus_0_l. reflexivity.
  - rewrite seq_S, Nat.add_0_l, !map_app.
    simpl (map f (N :: nil)). simpl (map h (N :: nil)). simpl (map g (N :: nil)).
    rewrite !qsumr_app_single.
    rewrite (Hpt N (Nat.lt_succ_diag_r N)).
    rewrite (IHN (fun k Hk => Hpt k (Nat.lt_trans _ _ _ Hk (Nat.lt_succ_diag_r N)))).
    ring.
Qed.

Lemma Qfrac_congr : forall x y : Q, (x == y)%Q -> (Qfrac x == Qfrac y)%Q.
Proof.
  intros x y H. unfold Qfrac.
  rewrite (Qfloor_comp x y H), H.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 3.  The term split and the canonical face                   *)
(* ------------------------------------------------------------------ *)

Lemma term_split : forall n k : nat,
  (termQ n k == quotQ n k + headTQ n k)%Q.
Proof.
  intros n k.
  assert (Hdm : (Nat.pow 16 (n - k) * a1P k
              = a1D k * ((Nat.pow 16 (n - k) * a1P k) / a1D k) + rho k n)%nat).
  { pose proof (Nat.div_mod (Nat.pow 16 (n - k) * a1P k) (a1D k)
      ltac:(apply a1D_nz)) as H.
    unfold rho in *. exact H. }
  unfold termQ, quotQ, headTQ, Qeq, Qplus, inject_Z. simpl.
  assert (Hdnz : (a1D k <> 0)%nat) by apply a1D_nz.
  replace (Z.pos (Pos.of_nat (a1D k))) with (Z.of_nat (a1D k))
    by (destruct (a1D k) as [|m] eqn:EdA;
        [exfalso; exact (a1D_nz k EdA) | symmetry; apply pos_id]).
  rewrite Z.mul_1_r.
  repeat first [rewrite <- Nat2Z.inj_mul | rewrite <- Nat2Z.inj_add].
  lia.
Qed.

Theorem a1_residue_split : forall n : nat, QeqS (Qfrac (In16 n)) (Qfrac (headQ n)).
Proof.
  intros n.
  assert (Hpt : forall k : nat, (k < S n)%nat -> (termQ n k == quotQ n k + headTQ n k)%Q)
    by (intros k Hk; apply term_split).
  assert (Hsplit : (In16 n == intQ n + headQ n)%Q).
  { unfold In16, intQ, headQ.
    apply (qsumr_split_add (termQ n) (headTQ n) (quotQ n) (S n) Hpt). }
  assert (Hinj : (intQ n == inject_Z (Z.of_nat (intSum n)))%Q)
    by (unfold intQ, intSum; apply (injZ_sum
         (fun k => ((Nat.pow 16 (n - k) * a1P k) / a1D k)%nat))).
  assert (Hfrac1 : (Qfrac (In16 n) == Qfrac (inject_Z (Z.of_nat (intSum n)) + headQ n))%Q)
    by (apply Qfrac_congr; rewrite Hsplit, Hinj; reflexivity).
  apply QeqS_trans with (y := Qfrac (inject_Z (Z.of_nat (intSum n)) + headQ n)).
  - apply ctb_eqb_true_qeqs.
    apply ctb_Qeq_eqb.
    exact Hfrac1.
  - apply QeqS_trans with (y := Qfrac (headQ n + inject_Z (Z.of_nat (intSum n)))).
    + apply ctb_eqb_true_qeqs.
      apply ctb_Qeq_eqb.
      apply Qfrac_congr. apply Qplus_comm.
    + apply Qfrac_add_int.
Defined.
