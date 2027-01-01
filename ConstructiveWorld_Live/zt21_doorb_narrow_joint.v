(* zt21_doorb_narrow_joint.v - Door-B joint assembly v2 (ZT-21 ticket 1;   *)
(* batch R1WIRE2-landing-batch-01, E4 seat sigma=18 re-pin wave).               *)
(* Mission. Require-merge the four narrowed Door-B faces (Hcoef, Hcage,    *)
(*   Hesc, Hexit) as four per-slot wiring bridges plus the end-to-end      *)
(*   landing (five declared theorems / five closed proofs).  v2 re-pins    *)
(*   the joint to the sigma=18 supply wave: SLOT-A now pins the Hcoef      *)
(*   slot instance zt21_l4_hcoef_slot18 (the E1 rename; compile-forced     *)
(*   coupling, proof body still a single application with zero new         *)
(*   mathematics), SLOT-B keeps its statement face verbatim and lets the   *)
(*   sigma=18 re-pin flow through the zt21_ec_sigma symbol, and SLOT-D     *)
(*   is re-hooked from the founding-refuted dead forall face to the live   *)
(*   narrowed supply face (direct-supply wire).  Premise-carrying slots,   *)
(*   named one by one: SLOT-B carries Hd :                                 *)
(*   zt21_hesc_narrowed.zt21_hesc_delta_nz_premise (the forall-n           *)
(*   Delta<>0 debt, born-unproven, kept as a named Set carrier premise);   *)
(*   SLOT-D v2 carries H :                                                 *)
(*   zt21_hexit_narrowed.zt21_hexit_supply_face_narrowed xL (the narrowed  *)
(*   consumer face); end_to_end carries Hc :                               *)
(*   zt21_hexit_narrowed.zt21_l4_hcoef_slot17 A B, He :                    *)
(*   zt21_hexit_narrowed.zt21_l4_hesc_slot17 A B, Hg :                     *)
(*   zt21_hexit_narrowed.zt21_l4_hcage_slot A B, Hx :                      *)
(*   zt21_hexit_narrowed.zt21_hexit_supply_face_narrowed xL.               *)
(*   GAP-PI-SUPPLY-1: the Hexit global forall-n supply body is honestly    *)
(*   unproven, NO claim (supply3_assault3_hexit.v:699-700); SLOT-D v2 and  *)
(*   end_to_end consume the narrowed consumer face as carrier and do NOT   *)
(*   close that supply body; no unconditional-closure wording is claimed   *)
(*   anywhere in this file.                                                *)
(*   The end_to_end signature is kept shape-stable on purpose: the         *)
(*   registered facing piece zt21_l2_dv_orient_facing (in-tree orders      *)
(*   注册行 935/注册行 936) applies it at exactly the hexit mirror slot17 slots, so    *)
(*   re-pinning the end_to_end slots to slot18 would break that in-tree    *)
(*   consumer; the sigma=18 live landing face is carried by the SLOT-A/B/D *)
(*   bridges above, and end_to_end stays conditionally true at sigma=17    *)
(*   (the sigma=18 supply fact cannot feed a sigma=17 slot: at the frozen  *)
(*   channel the sigma=17 A-column demand at n=5 is machine-false, the     *)
(*   registered tension bite zt21_sigma17_tension_n5_A).                   *)
(* Dependencies. zt21_hcoef_narrowed / zt21_hcage_narrowed /               *)
(*   zt21_hesc_narrowed / zt21_hexit_narrowed (this work world; the Hcoef  *)
(*   and Hesc modules are the sigma=18 re-pins landed by the E1/E2 seats   *)
(*   of this batch, compiled before this joint per the forced order        *)
(*   E1 -> E2 -> E4; stdlib beneath).                                      *)
(* References. planb4_l4_fourslots.v (twin band and slot shapes; current   *)
(*   tree md5 c3fb90d128dc9d83750ee15c0d46edc3, slot definition lines      *)
(*   :52-84); supply3_assault3_hexit.v:699-700 (PI-SUPPLY-1 GAP record);   *)
(*   zt21_l2_dv_orient_facing.v:75-87 (end-to-end consumer, shape kept);   *)
(*   zt21_hexit_narrowed.v:83-84 (dead forall face), :97-98 (narrowed      *)
(*   supply face), :177-184 (narrowing soundness, kept in module),         *)
(*   :211-253 (mirror band and fourslots bridge); UPDATE double-row        *)
(*   proposal batch R1WIRE2-landing-batch-01 (v1 row kept, v2 row added).       *)
(*   zt21_hesc_narrowed.v:313-326 (zt21_delta_zero_row_pin: at the         *)
(*   carrier O-default A 0 = B 0 = 0 the delta computes 0 = 0 true,        *)
(*   the forall-n Delta<>0 premise is machine-refuted at n = 0 as a        *)
(*   total forall).  GAP-HESC-DELTA-N0 conduction: that registered         *)
(*   GAP rides the named premise carried by SLOT-B here, still             *)
(*   born-unproven, readings kept at n >= 1 (batch R1WIRE2-landing-batch-01).   *)
(* Constructivity. Set-carried statements only; zero axioms, zero          *)
(*   admitted, zero premise leakage; every premise rides as an explicit    *)
(*   named Set carrier binder (no Hypothesis/Parameter/Conjecture, no      *)
(*   local premise); the minted-here wiring pins keep their archived       *)
(*   Defined seals; PA audit tail per statement rides the compile log.     *)
(* Build. coqc -q -Q <SB>/src '' zt21_doorb_narrow_joint.v (form-B single  *)
(*   root over the laid sandbox closure; the wave thermal guard wraps the  *)
(*   actual command line).                                                 *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qreduction.
From Stdlib Require Import ZArith.

Require Import zt21_hcoef_narrowed.
Require Import zt21_hcage_narrowed.
Require Import zt21_hesc_narrowed.
Require Import zt21_hexit_narrowed.

(* Section 1: SLOT-A wiring (Hcoef, sigma=18 pin).                      *)
(*                                                                      *)
(* The landed supply face is premise-free and its body coincides        *)
(* definitionally with the sigma=18 slot landing at the frozen columns  *)
(* in its own vocabulary (face qwall_doorB_hcoef_supply_face vs the     *)
(* renamed slot18 zt21_l4_hcoef_slot18 of zt21_hcoef_narrowed.v, the    *)
(* E1 sigma=18 re-pin); the bridge is the wiring pin, a single          *)
(* application with zero new mathematics.                               *)

Theorem zt21_joint_bridge_hcoef :
  zt21_hcoef_narrowed.qwall_doorB_hcoef_supply_face ->
  zt21_hcoef_narrowed.zt21_l4_hcoef_slot18
    zt21_hcoef_narrowed.planb4_g1_A zt21_hcoef_narrowed.planb4_g1_B.
Proof. intro H. exact H. Defined.

(* Section 2: SLOT-C wiring (Hcage).                                    *)
(*                                                                      *)
(* The landed ticket keeps the carrier dv explicit; the bridge delivers *)
(* the twin Hcage slot body at the frozen columns                       *)
(* (planb4_l4_fourslots.v:117-120 shape) in the same vocabulary. The    *)
(* registered stand-in name rides GAP-[ZT-21]-[1]: the leaf              *)
(* qwall_doorB_hcage_sub2.v (:127) is absent, so the verbatim name and  *)
(* text are not claimed here.                                           *)

Theorem zt21_joint_bridge_hcage :
  forall dv : Z -> Z -> Q,
  zt21_hcage_narrowed.zt21_hcage_narrowed dv ->
  forall n : nat,
    zt21_hcage_narrowed.zt21_QleT'
      (dv (zt21_hcage_narrowed.zt21_g1_A n)
          (zt21_hcage_narrowed.zt21_g1_B n))
      ((13 # 400) ^ Z.of_nat n).
Proof. intros dv H. exact H. Defined.

(* Section 3: SLOT-B wiring (Hesc, arity reconciled).                   *)
(*                                                                      *)
(* The landed face carries its named delta-nz premise as an explicit    *)
(* binder (the Hesc receipt records the premise-carrying arity); the    *)
(* bridge carries the premise through and delivers the twin Hesc slot   *)
(* body at the frozen channels in the same vocabulary (:105-113 shape,  *)
(* sigma=18).  The v2 statement face is byte-identical to v1: every     *)
(* sigma reference is the symbolic zt21_ec_sigma, so the E2 re-pin to   *)
(* 18 flows through without touching this slot.                         *)

Theorem zt21_joint_bridge_hesc :
  forall Hd : zt21_hesc_narrowed.zt21_hesc_delta_nz_premise,
  zt21_hesc_narrowed.qwall_doorB_hesc_supply_face Hd ->
  forall (p : Z) (q : nat), (1 <= q)%nat ->
    sigT (fun n : nat =>
      zt21_hesc_narrowed.zt21_mu_and3
        (zt21_hesc_narrowed.zt21_mu_QleT
           (inject_Z (Z.of_nat (2 * q)))
           (zt21_hesc_narrowed.zt21_mu_epos
              (zt21_hesc_narrowed.zt21_ec_tau * n)))
        (zt21_hesc_narrowed.zt21_mu_ZleT 1
           (Z.abs (zt21_hesc_narrowed.zt21_g1_A n * Z.of_nat q
                   + zt21_hesc_narrowed.zt21_g1_B n * p)))
        (zt21_hesc_narrowed.zt21_mu_QleT
           (zt21_hesc_narrowed.zt21_mu_epos
              (zt21_hesc_narrowed.zt21_ec_sigma * n)
              ^ Z.of_nat zt21_hesc_narrowed.zt21_ec_tau)
           (zt21_hesc_narrowed.zt21_ec_kappa
              ^ Z.of_nat zt21_hesc_narrowed.zt21_ec_tau
              * inject_Z (Z.of_nat q)
                ^ Z.of_nat (zt21_hesc_narrowed.zt21_ec_sigma
                            + zt21_hesc_narrowed.zt21_ec_tau)))).
Proof. intros Hd H. exact H. Defined.

(* Section 4: SLOT-D wiring (Hexit, direct supply, v2).                 *)
(*                                                                      *)
(* v1 hooked this slot to the forall face, the founding-refuted dead    *)
(* premise (zt21_hexit_narrowed.v:83-84; the converse direction is      *)
(* exactly what the founding refutation kills at the current carrier),  *)
(* so the slot could never be fed by a live supply.  v2 re-hooks the    *)
(* slot to the live narrowed supply face                                *)
(* zt21_hexit_supply_face_narrowed (zt21_hexit_narrowed.v:97-98): the   *)
(* bridge is the direct-supply identity, zero new mathematics.  The     *)
(* narrowing theorem zt21_narrowing_sound (:177-184) stays in the       *)
(* Hexit module untouched.  GAP-PI-SUPPLY-1 still applies: consuming    *)
(* the narrowed face is a carrier-level wire, not a closure of the      *)
(* Hexit global forall-n supply body (supply3_assault3_hexit.v:699-700).*)

Theorem zt21_joint_bridge_hexit :
  forall xL : nat -> Q,
  zt21_hexit_narrowed.zt21_hexit_supply_face_narrowed xL ->
  zt21_hexit_narrowed.zt21_hexit_supply_face_narrowed xL.
Proof. intros xL H. exact H. Defined.

(* Section 5: End-to-end, local landing (signature kept, v2).           *)
(*                                                                      *)
(* The twin conclusion (the twin band through planb4_l4_fourslots) is   *)
(* not statementable in this work world: the twin-side Require pool is  *)
(* absent from this wave world (GAP-[ZT-21]-[14] stands).  The local    *)
(* landing is the twin landing shape carried by the Hexit module's      *)
(* mirror band (slot17 mirrors over its own vocabulary,                 *)
(* zt21_hexit_narrowed.v:211-253): the three sigma=17 slots ride as     *)
(* the named-premise signature, the exit slot is the narrowed consumer  *)
(* face, and the body is a single application with zero new mathematics *)
(* - the canonical twin discipline.  v2 keeps this signature and body   *)
(* byte-stable on purpose: the registered facing consumer               *)
(* zt21_l2_dv_orient_facing.v:75-87 applies it at exactly these slots,  *)
(* so a slot re-pin here would break an in-tree registered piece.       *)
(* The sigma=18 live landing face is carried by the SLOT-A/B/D bridges  *)
(* above; the sigma=18 supply fact cannot feed these slot17 premise     *)
(* slots (at the frozen channel the sigma=17 A-column demand at n=5 is  *)
(* machine-false, the registered tension bite                           *)
(* zt21_sigma17_tension_n5_A), so this theorem stays conditionally true *)
(* at sigma=17 with the PI-SUPPLY-1 gap riding on its exit slot.        *)

Theorem zt21_joint_fourslots_end_to_end :
  forall (xL : nat -> Q) (A B : nat -> Z),
  zt21_hexit_narrowed.zt21_l4_hcoef_slot17 A B ->
  zt21_hexit_narrowed.zt21_l4_hesc_slot17 A B ->
  zt21_hexit_narrowed.zt21_l4_hcage_slot A B ->
  zt21_hexit_narrowed.zt21_hexit_supply_face_narrowed xL ->
  forall q : Q, (0 < q)%Q ->
    zt21_hexit_narrowed.zt21_mu_exit_demand xL q.
Proof.
  intros xL A B Hc He Hg Hx.
  exact (zt21_hexit_narrowed.zt21_fourslots_bridge xL A B Hc He Hg Hx).
Defined.

(* Section 6: Assumption audit (per statement, tail).                   *)
(*                                                                      *)

Print Assumptions zt21_joint_bridge_hcoef.
Print Assumptions zt21_joint_bridge_hcage.
Print Assumptions zt21_joint_bridge_hesc.
Print Assumptions zt21_joint_bridge_hexit.
Print Assumptions zt21_joint_fourslots_end_to_end.
