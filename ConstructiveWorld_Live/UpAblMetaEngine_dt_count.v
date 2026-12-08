(* ==================================================================== *)
(* Leaf: UpAblMetaEngine_dt_count                                       *)
(* Mission. Binary decision tree inductive infrastructure: dtree,       *)
(*   leaf/internal counts, depth, leaf values, route-run value, and     *)
(*   the counting lower bound log2(#leaves) <= depth.                   *)
(* Dependencies. none (Stdlib only: Arith, PeanoNat, List, Lia).        *)
(* References. UpAblMetaEngine.v L5196-L5351 (verbatim, all fixes).     *)
(* Constructivity. axiom-free: six Print Assumptions closed under the   *)
(*   global context; extraction probe magic=0 names=13.                 *)
(* Build. cpu_guard.sh -- rocq c -native-compiler no -q -Q CW_LIVE "".  *)
(* Gate status: tier=0; anchors dtree dt_leaves dt_internal dt_depth    *)
(*   dt_leafvals dt_run_val dt_leaves_pos dt_leaves_eq                  *)
(*   dt_depth_ge_log2 dt_leafvals_len dt_leaves_ge_distinct dt_lb_count *)
(* Custodian: kernel-row-algebra leaf seat, December 2026.              *)
(* ==================================================================== *)

(* ---- binary decision tree inductive infrastructure: leaf, internal and depth counts, and the counting lower bound ---- *)
From Stdlib Require Import Arith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Inductive dtree : Type :=
| dt_leaf : nat -> dtree              
| dt_node : dtree -> dtree -> dtree.  

Fixpoint dt_leaves (t : dtree) : nat :=
  match t with
  | dt_leaf _ => 1
  | dt_node l r => dt_leaves l + dt_leaves r
  end.

Fixpoint dt_internal (t : dtree) : nat :=
  match t with
  | dt_leaf _ => 0
  | dt_node l r => Datatypes.S (dt_internal l + dt_internal r)
  end.

Fixpoint dt_depth (t : dtree) : nat :=
  match t with
  | dt_leaf _ => 0
  | dt_node l r => Datatypes.S (Nat.max (dt_depth l) (dt_depth r))
  end.

Fixpoint dt_leafvals (t : dtree) : list nat :=
  match t with
  | dt_leaf a => [a]
  | dt_node l r => dt_leafvals l ++ dt_leafvals r
  end.

Fixpoint dt_run_val (route : dtree -> bool) (t : dtree) : nat :=
  match t with
  | dt_leaf a => a
  | dt_node l r => if route (dt_node l r)
                   then dt_run_val route l
                   else dt_run_val route r
  end.

Lemma dt_leaves_pos : forall t, (1 <= dt_leaves t)%nat.
Proof.
  induction t as [a | l IHl r IHr]; simpl; lia.
Qed.

Lemma dt_leaves_eq : forall t, dt_leaves t = (dt_internal t + 1)%nat.
Proof.
  induction t as [a | l IHl r IHr]; simpl.
  - reflexivity.
  - simpl in IHl, IHr. lia.
Qed.

Lemma dt_depth_ge_log2 : forall t,
  (1 <= dt_leaves t)%nat -> (Nat.log2 (dt_leaves t) <= dt_depth t)%nat.
Proof.
  induction t as [a | l IHl r IHr]; intros Hle.
  - cbn [dt_leaves dt_depth]. rewrite Nat.log2_1. lia.
  - assert (Hpl : (1 <= dt_leaves l)%nat) by apply dt_leaves_pos.
    assert (Hpr : (1 <= dt_leaves r)%nat) by apply dt_leaves_pos.
    specialize (IHl Hpl). specialize (IHr Hpr).
    cbn [dt_leaves dt_depth].
    set (m := Nat.max (dt_depth l) (dt_depth r)) in *.
    assert (Hml : (Nat.log2 (dt_leaves l) <= m)%nat) by (unfold m; lia).
    assert (Hmr : (Nat.log2 (dt_leaves r) <= m)%nat) by (unfold m; lia).
    
    destruct (Nat.log2_spec (dt_leaves l) Hpl) as [A1 B1].
    destruct (Nat.log2_spec (dt_leaves r) Hpr) as [A2 B2].
    assert (P1 : (2 ^ (Datatypes.S (Nat.log2 (dt_leaves l))) <= 2 ^ (Datatypes.S m))%nat)
      by (apply Nat.pow_le_mono_r; lia).
    assert (P2 : (2 ^ (Datatypes.S (Nat.log2 (dt_leaves r))) <= 2 ^ (Datatypes.S m))%nat)
      by (apply Nat.pow_le_mono_r; lia).
    assert (Hlt : (dt_leaves l + dt_leaves r
                   < 2 ^ (Datatypes.S (Datatypes.S m)))%nat).
    { rewrite !Nat.pow_succ_r'.
      rewrite !Nat.pow_succ_r' in B1. rewrite !Nat.pow_succ_r' in B2.
      rewrite !Nat.pow_succ_r' in P1. rewrite !Nat.pow_succ_r' in P2.
      lia. }
    
    assert (Hpos : (0 < dt_leaves l + dt_leaves r)%nat) by lia.
    assert (Hlog := proj1
      (Nat.log2_lt_pow2 (dt_leaves l + dt_leaves r) (Datatypes.S (Datatypes.S m)) Hpos) Hlt).
    lia.
Qed.

Lemma dt_run_val_leaf : forall (route : dtree -> bool) (t : dtree),
  In (dt_run_val route t) (dt_leafvals t).
Proof.
  intros route. induction t as [a | l IHl r IHr].
  - simpl. left. reflexivity.
  - simpl. destruct (route (dt_node l r)).
    + apply in_or_app. left. exact IHl.
    + apply in_or_app. right. exact IHr.
Qed.

Lemma dt_leafvals_len : forall t, length (dt_leafvals t) = dt_leaves t.
Proof.
  induction t as [a | l IHl r IHr]; simpl.
  - reflexivity.
  - rewrite length_app, IHl, IHr. reflexivity.
Qed.

Lemma nodup_map_inj_range : forall (f : nat -> nat) (len start : nat),
  (forall i j, (i < start + len)%nat -> (j < start + len)%nat ->
               f i = f j -> i = j) ->
  NoDup (map f (seq start len)).
Proof.
  intros f len. induction len as [| len IHlen]; intros start Hinj.
  - simpl. constructor.
  - simpl. constructor.
    + intros HIn. apply in_map_iff in HIn. destruct HIn as [j [Hf Hj]].
      apply in_seq in Hj.
      assert (Hjs : j = start) by (apply Hinj; lia).
      lia.
    + apply IHlen. intros i j Hi Hj Hf. apply Hinj; lia.
Qed.

Lemma dt_leaves_ge_distinct : forall (t : dtree) (f : nat -> nat) (K : nat),
  (forall i, (i <= K)%nat -> In (f i) (dt_leafvals t)) ->
  (forall i j, (i <= K)%nat -> (j <= K)%nat -> f i = f j -> i = j) ->
  (Datatypes.S K <= dt_leaves t)%nat.
Proof.
  intros t f K Hcov Hinj.
  assert (Hnd : NoDup (map f (seq 0 (Datatypes.S K)))).
  { apply nodup_map_inj_range. intros i j Hi Hj Hf. apply Hinj; lia. }
  assert (Hincl : incl (map f (seq 0 (Datatypes.S K))) (dt_leafvals t)).
  { intros y Hy. apply in_map_iff in Hy. destruct Hy as [i [Heq Hi]].
    apply in_seq in Hi. subst y. apply Hcov. lia. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hlen.
  rewrite length_map, length_seq in Hlen.
  rewrite <- dt_leafvals_len. exact Hlen.
Qed.

Theorem dt_lb_count : forall (t : dtree) (f : nat -> nat) (K : nat),
  (forall i, (i <= K)%nat -> In (f i) (dt_leafvals t)) ->
  (forall i j, (i <= K)%nat -> (j <= K)%nat -> f i = f j -> i = j) ->
  (Nat.log2 (Datatypes.S K) <= dt_depth t)%nat.
Proof.
  intros t f K Hcov Hinj.
  assert (Hge : (Datatypes.S K <= dt_leaves t)%nat)
    by (apply (dt_leaves_ge_distinct t f K); assumption).
  assert (Hp : (1 <= dt_leaves t)%nat) by apply dt_leaves_pos.
  pose proof (dt_depth_ge_log2 t Hp) as H0.
  assert (Hmono : (Nat.log2 (Datatypes.S K) <= Nat.log2 (dt_leaves t))%nat)
    by (apply Nat.log2_le_mono; exact Hge).
  lia.
Qed.

Print Assumptions dt_leaves_eq.
Print Assumptions dt_depth_ge_log2.
Print Assumptions dt_run_val_leaf.
Print Assumptions dt_leafvals_len.
Print Assumptions dt_leaves_ge_distinct.
Print Assumptions dt_lb_count.
