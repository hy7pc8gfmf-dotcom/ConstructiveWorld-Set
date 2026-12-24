(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith List Lia.

Require Import cp89c_s1_leaf_table.

(* Every entry of the support divides 30030, so F has the period 30030.   *)

Definition cp89_Ffold (l : list N) (x : N) : Z :=
  fold_right (fun k acc => Z.add (Z.mul (cp89_v k) (Z.of_N (N.div x k))) acc)
             (0 : Z) l.

Definition cp89_F (x : N) : Z := cp89_Ffold cp89_R17 x.

Lemma cp89_mod_of_divide : forall k t : N,
  k <> 0%N -> (k | t)%N -> N.modulo t k = (0 : N)%N.
Proof.
  intros k t Hk [w Hw].
  assert (Hdm := N.div_mod t k Hk).
  rewrite Hw in Hdm.
  rewrite (N.div_mul w k Hk) in Hdm.
  rewrite Hw.
  lia.
Qed.

Lemma cp89_Ndiv_shift : forall x k t : N,
  k <> 0%N -> N.modulo t k = (0 : N)%N ->
  N.div (N.add x t) k = N.add (N.div x k) (N.div t k).
Proof.
  intros x k t Hk Hmod.
  assert (Hdm := N.div_mod t k Hk).
  rewrite Hmod in Hdm.
  rewrite N.add_0_r in Hdm.
  rewrite N.mul_comm in Hdm.
  rewrite Hdm at 1.
  rewrite (N.div_add x (N.div t k) k Hk).
  reflexivity.
Qed.

Lemma cp89_R17_pos : forall k, In k cp89_R17 -> (0 < k)%N.
Proof.
  intros k Hk. unfold cp89_R17 in Hk.
  destruct Hk as
    [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|Hf]]]]]]]]]]]]]]].
  all: try reflexivity.
  contradiction.
Qed.

Lemma cp89_R17_divide_tau : forall k, In k cp89_R17 -> (k | 30030)%N.
Proof.
  intros k Hk. unfold cp89_R17 in Hk.
  destruct Hk as
    [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|Hf]]]]]]]]]]]]]]].
  all: unfold N.divide.
  - exists (30030 : N). ring.
  - exists (15015 : N). ring.
  - exists (10010 : N). ring.
  - exists (6006 : N). ring.
  - exists (5005 : N). ring.
  - exists (4290 : N). ring.
  - exists (3003 : N). ring.
  - exists (2730 : N). ring.
  - exists (2310 : N). ring.
  - exists (2145 : N). ring.
  - exists (2002 : N). ring.
  - exists (1001 : N). ring.
  - exists (715 : N). ring.
  - exists (273 : N). ring.
  - exists (165 : N). ring.
  - contradiction.
Qed.

Lemma cp89_Ffold_shift_aux : forall (l : list N) (x t : N),
  (forall k, In k l -> (0 < k)%N /\ (k | t)%N) ->
  fold_right (fun k acc => Z.add (Z.mul (cp89_v k) (Z.of_N (N.div (N.add x t) k))) acc) (0 : Z) l
  = Z.add (fold_right (fun k acc => Z.add (Z.mul (cp89_v k) (Z.of_N (N.div x k))) acc) (0 : Z) l)
          (fold_right (fun k acc => Z.add (Z.mul (cp89_v k) (Z.of_N (N.div t k))) acc) (0 : Z) l).
Proof.
  intros l x t. induction l as [|a l IH]; intros Hdiv.
  - reflexivity.
  - cbn [fold_right].
    rewrite IH by (intros k0 Hk0; apply Hdiv; right; exact Hk0).
    destruct (Hdiv a (or_introl eq_refl)) as [Hpos Hdv].
    assert (Hna : a <> 0%N) by (intro Hc; rewrite Hc in Hpos; discriminate).
    rewrite (cp89_Ndiv_shift x a t Hna (cp89_mod_of_divide a t Hna Hdv)).
    rewrite (N2Z.inj_add (N.div x a) (N.div t a)).
    ring.
Qed.

Lemma cp89_Ffold_shift : forall (l : list N) (x t : N),
  (forall k, In k l -> (0 < k)%N /\ (k | t)%N) ->
  cp89_Ffold l (N.add x t) = Z.add (cp89_Ffold l x) (cp89_Ffold l t).
Proof.
  intros l x t Hdiv. unfold cp89_Ffold. apply cp89_Ffold_shift_aux. exact Hdiv.
Qed.

Lemma cp89_F_shift_tau_zero : cp89_Ffold cp89_R17 (30030 : N) = (0 : Z).
Proof. vm_compute. reflexivity. Qed.

Lemma cp89_F_period : forall x, cp89_F (x + 30030)%N = cp89_F x.
Proof.
  intros x. unfold cp89_F.
  rewrite cp89_Ffold_shift
    by (intros k Hk; split; [apply cp89_R17_pos; exact Hk | apply cp89_R17_divide_tau; exact Hk]).
  rewrite cp89_F_shift_tau_zero.
  apply Z.add_0_r.
Qed.

Lemma cp89_F_period_mul : forall (q : nat) x, cp89_F (x + 30030 * N.of_nat q)%N = cp89_F x.
Proof.
  induction q as [|q IH]; intros x.
  - replace (N.of_nat 0)%N with (0 : N) by lia.
    rewrite N.mul_0_r, N.add_0_r. reflexivity.
  - replace (N.of_nat (S q))%N with (N.succ (N.of_nat q)) by lia.
    rewrite N.mul_succ_r, N.add_assoc.
    rewrite cp89_F_period.
    apply IH.
Qed.

Lemma cp89_F_mod : forall x, cp89_F x = cp89_F (x mod 30030)%N.
Proof.
  intro x.
  assert (Hnz : (30030 <> 0)%N) by discriminate.
  transitivity (cp89_F (30030 * (x / 30030) + x mod 30030)%N).
  - f_equal. apply N.div_mod. exact Hnz.
  - rewrite N.add_comm, <- (N2Nat.id (x / 30030)). apply cp89_F_period_mul.
Qed.

(* The points 0 <= x < 30030 as a list over N.  The list is built by     *)
(* successive binary increments from a start value; the fuel counts the   *)
(* points.  No unary numeral of the size of the period is formed.         *)

Fixpoint cp89_seqN (fuel : nat) (start : N) : list N :=
  match fuel with
  | O => nil
  | S fuel' => start :: cp89_seqN fuel' (N.succ start)
  end.

Definition cp89_F_tau_window : list N := cp89_seqN (N.to_nat (30030 : N)) (0 : N).

Lemma cp89_seqN_in : forall (fuel : nat) (start r : N),
  (start <= r)%N -> (r < start + N.of_nat fuel)%N -> In r (cp89_seqN fuel start).
Proof.
  induction fuel as [|fuel IH]; intros start r Hle Hlt.
  - assert (Hz : N.of_nat 0%nat = (0 : N)) by reflexivity.
    rewrite Hz, N.add_0_r in Hlt. lia.
  - simpl. rewrite Nat2N.inj_succ, N.add_succ_r, <- N.add_succ_l in Hlt.
    destruct (N.eq_dec r start) as [Heq|Hne].
    + rewrite Heq. left. reflexivity.
    + right. apply IH; [lia | exact Hlt].
Qed.

Lemma cp89_F_tau_window_in : forall r, (r < 30030)%N -> In r cp89_F_tau_window.
Proof.
  intros r Hr.
  apply (cp89_seqN_in (N.to_nat (30030 : N)) (0 : N) r).
  - apply N.le_0_l.
  - rewrite N.add_0_l, N2Nat.id. exact Hr.
Qed.
