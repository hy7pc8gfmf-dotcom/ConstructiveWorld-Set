(* zt21_l2_dv_orient.v - the Hexit directed bridge in the zt21         *)
(* vocabulary, sandbox-minted for batch R1WIRE-landing-batch-01.            *)
(* Mission.  The Hexit slot face consumes zt21_l2_dv (- a) b           *)
(*   (zt21_hexit_narrowed.v:71-74) while the Set-chain limbs are       *)
(*   stated in the dv b (- a) orientation; the carrier                 *)
(*   zt21_l2_dv a b = Qabs (inject_Z a + inject_Z b) is Qabs of a      *)
(*   sum, symmetric under swap.  This file casts the swap pin as a     *)
(*   Set-carried zt21_Id lemma and one wiring theorem showing the      *)
(*   pin really feeds the slot: a QleT' supply in the dv b (- a)       *)
(*   orientation converts into the slot's (- a) b orientation at the   *)
(*   fixed k consumption point.  Zero premises, zero new mathematics:  *)
(*   the core is unfold + cbn + f_equal + lia on the Z layer, the      *)
(*   canonical twin discipline of planb4_l4_dv_comm.                   *)
(* Dependencies.  zt21_hexit_narrowed (Set tree fresh .vo copied into  *)
(*   the sandbox src; its own dependencies are Stdlib only,            *)
(*   zt21_hexit_narrowed.v:39-43) and Stdlib QArith/ZArith.            *)
(* References.  zt21_hexit_narrowed.v:47-49 (zt21_Id), :61             *)
(*   (zt21_QleT'), :64 (zt21_l2_dv), :71-74 (zt21_hexit_at slot        *)
(*   face), :97-98 (the narrowed supply face);                         *)
(*   planb4_l4_fourslots.v:94-99 (planb4_l4_dv_comm, the ask literal   *)
(*   form at a := -a), :116-129 (planb4_l4_hexit_mirror, the           *)
(*   orientation-transport use pattern); zt21_doorb_narrow_joint.v     *)
(*   :129-140 (the end-to-end consumer); supply3_assault3_hexit.v      *)
(*   :689-707 (per-pair witness datum supply; universal face           *)
(*   honestly unproven, NO claim).                                     *)
(* Constructivity. Set-carried statements only; zero axioms, zero      *)
(*   admitted, zero premise leakage; certificates Qed-sealed, no       *)
(*   vm_compute, no Defined, no Prop.                                  *)
(* Build. coqc -q -Q <SB>/src '' zt21_l2_dv_orient.v (single root;     *)
(*   the zt21_hexit_narrowed.vo closure copy is laid into <SB>/src     *)
(*   before this compile).                                             *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qreduction.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Require Import zt21_hexit_narrowed.

(* The directed bridge: the main target form, zt21 vocabulary,         *)
(* Set-borne.                                                          *)

Lemma zt21_l2_dv_orient :
  forall a b : Z, zt21_Id (zt21_l2_dv (- a)%Z b) (zt21_l2_dv b (- a)%Z).
Proof.
  intros a b.
  assert (Heq : zt21_l2_dv (- a)%Z b = zt21_l2_dv b (- a)%Z).
  { unfold zt21_l2_dv, inject_Z, Qplus, Qabs. cbn. f_equal; lia. }
  rewrite Heq. apply zt21_id_refl.
Qed.

(* The zt21_Id eliminator faces (constructive transport pair).         *)

Lemma zt21_id_transport :
  forall (S : Set) (P : S -> Set) (x y : S),
  zt21_Id x y -> P x -> P y.
Proof.
  intros S P x y Hid Hpx.
  destruct Hid.
  exact Hpx.
Qed.

Lemma zt21_id_sym :
  forall (S : Set) (x y : S), zt21_Id x y -> zt21_Id y x.
Proof.
  intros S x y Hid.
  destruct Hid.
  apply zt21_id_refl.
Qed.

(* The wiring pin: the bridge feeds the Hexit slot at its fixed        *)
(* consumption point k (the zt21_hexit_at body shape,                  *)
(* zt21_hexit_narrowed.v:71-74).                                       *)

Theorem zt21_hexit_orient_wiring :
  forall (xL : nat -> Q) (a b : Z) (k : nat),
  zt21_QleT' (zt21_l2_dv b (- a)%Z)
    (Qabs (inject_Z b * xL k - inject_Z a)%Q) ->
  zt21_QleT' (zt21_l2_dv (- a)%Z b)
    (Qabs (inject_Z b * xL k - inject_Z a)%Q).
Proof.
  intros xL a b k Hsup.
  unfold zt21_QleT'.
  apply (zt21_id_transport Q
    (fun u : Q => zt21_Id (zt21_Qle_bool u
      (Qabs (inject_Z b * xL k - inject_Z a)%Q)) true)
    (zt21_l2_dv b (- a)%Z) (zt21_l2_dv (- a)%Z b)
    (zt21_id_sym Q (zt21_l2_dv (- a)%Z b) (zt21_l2_dv b (- a)%Z)
      (zt21_l2_dv_orient a b))).
  exact Hsup.
Qed.

(* The assumption audit (per statement, tail).                         *)

Print Assumptions zt21_l2_dv_orient.
Print Assumptions zt21_id_transport.
Print Assumptions zt21_id_sym.
Print Assumptions zt21_hexit_orient_wiring.
