(* ===================================================================== *)
(* File.         qwall_cp89_bandscan_kit.v                              *)
(* Mission.    Machinery of the finite band scan over [121, 3000]: the  *)
(*               remainder-reduced lcm step kit (qw_gcd_mod_small,      *)
(*               qw_lcm_step_cheap, qw_lcm_step, qw_lcm_step_is_lcm),   *)
(*               the seed builder qw_lcm_build with its kit-equality    *)
(*               face qw_lcm_build_eq, the running scan qw_bandscan,    *)
(*               the four-factor step lemma qw_band_step4 and the scan  *)
(*               spec qw_bandscan_spec. No kernel pins in this leaf.    *)
(* Source.     Lines 34-155 of the retired monolith                     *)
(*   qwall_cp89_bandscan.v (264 lines, 22 statements), split into six   *)
(*   leaves; statement faces migrate verbatim; the Local markers of     *)
(*   qw_lcm_build_eq and qw_bandscan_spec are dropped because both      *)
(*   names cross leaf boundaries (mechanical file-attribution change).  *)
(* Dependencies. Stdlib PeanoNat, Arith, Lia, NArith, ZArith, List;     *)
(*   qwall_cp89_pins (leaf order only, no name used);                   *)
(*   cp89_lcm_kit_leaf_lcm (lcm_upto, lcm_upto_succ). No leaf deps.     *)
(* Constructivity. Pure constructive; nat and N; the comparison is      *)
(*   carried by the boolean N.leb; no Reals and no classical            *)
(*   principles; kernel-closed (Print Assumptions clean); registered    *)
(*   in order.txt (custodian: wall9 landing line).                      *)
(* Build. coqc 9.3.0 with -native-compiler no -q and the -Q tree        *)
(*   mapping; rc=0 gate, vo magic 436f7121 000160bc, .vo newer than     *)
(*   source (comment-only edits since build).                           *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Arith Lia NArith ZArith.
From Stdlib Require Import List.

Require Import qwall_cp89_pins.
Require Import cp89_lcm_kit_leaf_lcm.

Local Open Scope nat_scope.

(* ===================================================================== *)
(* Section 2. The finite band [121, 3000], premise-free.  The scan       *)
(* carries the running lcm as one shared N accumulator: a single         *)
(* fold_left step per grid point adds the four new factors 4n+1..4n+4    *)
(* exactly once, so no quantity is recomputed per point.  Each fold      *)
(* step multiplies by j / gcd (a mod j) j (the remainder-reduced gcd,    *)
(* N.gcd_mod), so the per-step gcd cost is O(bits j) instead of the      *)
(* O(bits acc) binary-gcd iteration bound of Pos.gcdn.                   *)
(* ===================================================================== *)

(* The binary gcd reduced through the remainder first: gcd (a mod j) j   *)
(* equals gcd a j whenever j is positive.                                *)
Local Lemma qw_gcd_mod_small : forall a j : N, (0 < j)%N ->
  N.gcd (N.modulo a j) j = N.gcd a j.
Proof.
  intros a j Hj.
  rewrite (N.gcd_comm a j).
  apply N.gcd_mod. lia.
Qed.

(* The lcm step in its definitional mul-div form with the reduced gcd.   *)
Local Lemma qw_lcm_step_cheap : forall a j : N, (0 < j)%N ->
  N.lcm a j = N.mul a (N.div j (N.gcd (N.modulo a j) j)).
Proof.
  intros a j Hj.
  unfold N.lcm.
  f_equal. f_equal. symmetry. apply qw_gcd_mod_small. exact Hj.
Qed.

(* The fold step shared by the scan and its spec.                        *)
Definition qw_lcm_step (a : N) (j : nat) : N :=
  N.mul a (N.div (N.of_nat j)
                 (N.gcd (N.modulo a (N.of_nat j)) (N.of_nat j))).

Local Lemma qw_lcm_step_is_lcm : forall (a : N) (j : nat), (0 < j)%nat ->
  qw_lcm_step a j = N.lcm a (N.of_nat j).
Proof.
  intros a j Hj.
  destruct j as [| j']. lia.
  unfold qw_lcm_step. cbn [N.of_nat].
  symmetry. apply qw_lcm_step_cheap. lia.
Qed.

(* The seed builder mirrors the lcm_upto fold structure with the         *)
(* remainder-reduced step, so the vm_compute chunk certificates never    *)
(* evaluate the kit's binary-gcd fold at the 3364..9124 seeds.           *)
Fixpoint qw_lcm_build (m : nat) : N :=
  match m with
  | 0 => 1%N
  | S k => qw_lcm_step (qw_lcm_build k) (S k)
  end.

Lemma qw_lcm_build_eq : forall m : nat,
  qw_lcm_build m = lcm_upto (N.of_nat m).
Proof.
  induction m as [| k IH].
  - reflexivity.
  - cbn [qw_lcm_build].
    rewrite IH.
    rewrite (qw_lcm_step_is_lcm (lcm_upto (N.of_nat k)) (S k) ltac:(lia)).
    replace (N.of_nat (S k)) with (N.succ (N.of_nat k)) by lia.
    rewrite lcm_upto_succ. reflexivity.
Qed.

Fixpoint qw_bandscan (k n : nat) (acc : N) : bool :=
  match k with
  | 0 => true
  | S k' =>
      andb (N.leb acc (N.pow 65 (N.of_nat n)))
           (qw_bandscan k' (S n)
              (fold_left qw_lcm_step
                         ((4 * n + 1) :: (4 * n + 2) :: (4 * n + 3)
                                     :: (4 * n + 4) :: nil) acc))
  end.

Local Lemma qw_band_step4 : forall (n : nat) (acc : N),
  acc = lcm_upto (N.of_nat (4 * n)) ->
  fold_left qw_lcm_step
            ((4 * n + 1) :: (4 * n + 2) :: (4 * n + 3) :: (4 * n + 4) :: nil)
            acc
  = lcm_upto (N.of_nat (4 * S n)).
Proof.
  intros n acc Hacc.
  replace (4 * S n) with (4 * n + 4) by lia.
  cbn [fold_left].
  rewrite !qw_lcm_step_is_lcm by lia.
  rewrite Hacc.
  (* successor-peeling chain: each replaced pattern is syntactically unique *)
  replace (N.of_nat (4 * n + 4)) with (N.succ (N.of_nat (4 * n + 3))) by lia.
  rewrite lcm_upto_succ.
  apply (f_equal2 N.lcm); [ | reflexivity ].
  replace (N.of_nat (4 * n + 3)) with (N.succ (N.of_nat (4 * n + 2))) by lia.
  rewrite lcm_upto_succ.
  apply (f_equal2 N.lcm); [ | reflexivity ].
  replace (N.of_nat (4 * n + 2)) with (N.succ (N.of_nat (4 * n + 1))) by lia.
  rewrite lcm_upto_succ.
  apply (f_equal2 N.lcm); [ | reflexivity ].
  replace (N.of_nat (4 * n + 1)) with (N.succ (N.of_nat (4 * n))) by lia.
  rewrite lcm_upto_succ.
  reflexivity.
Qed.

Lemma qw_bandscan_spec :
  forall (k n : nat) (acc : N),
  acc = lcm_upto (N.of_nat (4 * n)) ->
  qw_bandscan k n acc
  = forallb (fun j : nat => N.leb (lcm_upto (N.of_nat (4 * j)))
                                  (N.pow 65 (N.of_nat j)))
            (seq n k).
Proof.
  induction k as [| k IH]; intros n acc Hacc.
  - reflexivity.
  - cbn [qw_bandscan seq forallb].
    rewrite <- Hacc.
    f_equal.
    rewrite (IH (S n)
               (fold_left qw_lcm_step
                          ((4 * n + 1) :: (4 * n + 2) :: (4 * n + 3)
                                      :: (4 * n + 4) :: nil) acc)
               (qw_band_step4 n acc Hacc)).
    reflexivity.
Qed.
