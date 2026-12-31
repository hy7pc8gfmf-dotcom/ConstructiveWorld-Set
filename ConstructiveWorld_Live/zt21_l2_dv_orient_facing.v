(* zt21_l2_dv_orient_facing.v - the consumption-face sandwich proving   *)
(* that the Hexit directed bridge feeds the Hexit slot, sandbox-minted  *)
(* for batch R1WIRE-landing-batch-01.                                        *)
(* Mission.  Face off against the consumption side: convert a           *)
(*   dv b (- a)-oriented QleT' supply into (1) the slot type            *)
(*   zt21_hexit_at xL a b (zt21_hexit_narrowed.v:71-74), (2) the        *)
(*   narrowed supply face zt21_hexit_supply_face_narrowed (:97-98),     *)
(*   and (3) the Door-B end-to-end landing zt21_joint_fourslots_        *)
(*   end_to_end (zt21_doorb_narrow_joint.v:129-140, SLOT-D premise).    *)
(*   This is the compile-verified answer to the ask leg: the bridge     *)
(*   lemma zt21_l2_dv_orient really supplies the Hexit slot; the        *)
(*   orientation transport is the zt21-vocabulary twin of               *)
(*   planb4_l4_hexit_mirror.                                            *)
(* Dependencies.  zt21_hexit_narrowed, zt21_hcoef_narrowed,             *)
(*   zt21_hcage_narrowed, zt21_hesc_narrowed, zt21_doorb_narrow_joint   *)
(*   (Set tree fresh .vo closure copies laid into the sandbox src) and  *)
(*   the mint piece zt21_l2_dv_orient.                                  *)
(* References.  zt21_hexit_narrowed.v:71-74 (slot type), :90-98 (the    *)
(*   reduced point and narrowed supply face), :166-172 (the denom       *)
(*   leg); zt21_doorb_narrow_joint.v:111-115 (SLOT-D), :129-140         *)
(*   (end-to-end); planb4_l4_fourslots.v:116-129 (the mirror use        *)
(*   pattern).                                                          *)
(* Constructivity. Set-carried statements only; zero axioms, zero       *)
(*   admitted, zero premise leakage; certificates Qed-sealed, no        *)
(*   vm_compute, no Defined, no Prop.                                   *)
(* Build. coqc -q -Q <SB>/src '' zt21_l2_dv_orient_facing.v (single     *)
(*   root over the laid sandbox closure).                               *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qreduction.
From Stdlib Require Import ZArith.

Require Import zt21_hexit_narrowed.
Require Import zt21_l2_dv_orient.
Require Import zt21_doorb_narrow_joint.

(* Leg 1: the slot-type facing.                                        *)

Theorem zt21_hexit_at_from_swapped :
  forall (xL : nat -> Q) (a b : Z) (K : nat),
  (forall k : nat, (K <= k)%nat ->
    zt21_QleT' (zt21_l2_dv b (- a)%Z)
      (Qabs (inject_Z b * xL k - inject_Z a)%Q)) ->
  zt21_hexit_at xL a b.
Proof.
  intros xL a b K Hsup.
  exists K. intros k Hk.
  apply (zt21_hexit_orient_wiring xL a b k).
  exact (Hsup k Hk).
Qed.

(* Leg 2: the face conversion into the narrowed supply face.           *)

Definition zt21_swapped_supply_face (xL : nat -> Q) : Set :=
  forall (a b : Z) (K : nat), (1 <= b)%Z ->
    (forall k : nat, (K <= k)%nat ->
      zt21_QleT' (zt21_l2_dv b (- a)%Z)
        (Qabs (inject_Z b * xL k - inject_Z a)%Q)).

Theorem zt21_swapped_to_narrowed :
  forall xL : nat -> Q,
  zt21_swapped_supply_face xL -> zt21_hexit_supply_face_narrowed xL.
Proof.
  intros xL Hsw q Hq.
  apply (zt21_hexit_at_from_swapped xL (Qnum (Qred q))
    (Z.of_nat (Pos.to_nat (Qden (Qred q)))) 0%nat).
  intros k Hk.
  apply (Hsw (Qnum (Qred q)) (Z.of_nat (Pos.to_nat (Qden (Qred q))))
    0%nat).
  apply zt21_reduced_denom_ge1.
  exact Hk.
Qed.

(* Leg 3: the Door-B end-to-end landing (SLOT-D wired).                *)

Theorem zt21_swapped_to_doorb_end_to_end :
  forall (xL : nat -> Q) (A B : nat -> Z),
  zt21_l4_hcoef_slot17 A B ->
  zt21_l4_hesc_slot17 A B ->
  zt21_l4_hcage_slot A B ->
  zt21_swapped_supply_face xL ->
  forall q : Q, (0 < q)%Q -> zt21_mu_exit_demand xL q.
Proof.
  intros xL A B Hc He Hg Hsw.
  apply (zt21_doorb_narrow_joint.zt21_joint_fourslots_end_to_end
    xL A B Hc He Hg).
  exact (zt21_swapped_to_narrowed xL Hsw).
Qed.

(* The assumption audit (per statement, tail).                         *)

Print Assumptions zt21_hexit_at_from_swapped.
Print Assumptions zt21_swapped_to_narrowed.
Print Assumptions zt21_swapped_to_doorb_end_to_end.
