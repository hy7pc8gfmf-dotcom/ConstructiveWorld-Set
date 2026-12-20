(* ==================================================================== *)
(* zt21_doorb_narrow_joint.v - Door-B joint assembly (ZT21 ticket 1).  *)
(*                                                                     *)
(* Mission. Require-merge the four narrowed Door-B faces (Hcoef,       *)
(*   Hcage, Hesc, Hexit) and carry the bridge skeleton reconciled to   *)
(*   the local work world: four per-slot wiring bridges + landing       *)
(*   (five declared theorems / five closed proofs).                     *)
(* Source routing. zt21_hcoef_narrowed / zt21_hcage_narrowed /         *)
(*   zt21_hesc_narrowed / zt21_hexit_narrowed (this work world);       *)
(*   skeleton = zt21_fourslots_bridge.v draft; twin canonical          *)
(*   planb4_l4_fourslots.v md5 464781d306e0403017e38af485349758        *)
(*   (:97/:105/:117/:125 slots, :138-151 twin band).                   *)
(* Depends. The four narrowed-face modules only (stdlib beneath). The  *)
(*   twin-side Require pool (S01_BaseRing .. planb4_l4_fourslots,      *)
(*   planb4_g1_ab_def) is absent from this work world and the twin     *)
(*   has no .vo anywhere (dispatcher debt), so the twin-conclusion leg *)
(*   is not statementable here (GAP-[ZT21]-[14]). The per-face         *)
(*   verbatim identity assertion vs the route1 leaves (sub1:101 /      *)
(*   sub2:127 / sub3:96 / sub4:85) is not executable on this machine:  *)
(*   the leaves are absent (GAP-[ZT21]-[1] root; joint leg registered  *)
(*   as GAP-[ZT21]-[15], no drift measurable, none fabricated).        *)
(* Compile. coqc -Q <LiveTree> "" -Q <TierA> "" zt21_doorb_narrow_joint.v *)
(* Linked registrations. GAP-[ZT21]-[1]/[14]/[15]; FUSE roll row 25,    *)
(*   chain CERT (fused-inventory-20261220.md:166).                      *)
(* Gate status. Compiled green against the local work world only with  *)
(*   the literal loop; per-face three-legged verdicts are inherited    *)
(*   from the narrow-seat receipts, not re-claimed here.               *)
(* Custodian. ZT21 Door-B joint assembly seat 20261212.                *)
(* ==================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qreduction.
From Stdlib Require Import ZArith.

Require Import zt21_hcoef_narrowed.
Require Import zt21_hcage_narrowed.
Require Import zt21_hesc_narrowed.
Require Import zt21_hexit_narrowed.

(* ==================================================================== *)
(* Section 1: SLOT-A wiring (Hcoef).                                    *)
(*                                                                      *)
(* The landed supply face is parameter-free and its body coincides      *)
(* definitionally with the sigma=17 slot landing at the frozen columns  *)
(* in its own vocabulary (face :371-375 vs slot :419-423 of             *)
(* zt21_hcoef_narrowed.v); the bridge is the wiring pin, a single       *)
(* application with zero new mathematics.                               *)
(* ==================================================================== *)

Theorem zt21_joint_bridge_hcoef :
  zt21_hcoef_narrowed.qwall_doorB_hcoef_supply_face ->
  zt21_hcoef_narrowed.zt21_l4_hcoef_slot17
    zt21_hcoef_narrowed.planb4_g1_A zt21_hcoef_narrowed.planb4_g1_B.
Proof. intro H. exact H. Defined.

(* ==================================================================== *)
(* Section 2: SLOT-C wiring (Hcage).                                    *)
(*                                                                      *)
(* The landed ticket keeps the carrier dv explicit; the bridge delivers *)
(* the twin Hcage slot body at the frozen columns                       *)
(* (planb4_l4_fourslots.v:117-120 shape) in the same vocabulary. The    *)
(* registered stand-in name rides GAP-[ZT21]-[1]: the leaf              *)
(* qwall_doorB_hcage_sub2.v (:127) is absent, so the verbatim name and  *)
(* text are not claimed here.                                           *)
(* ==================================================================== *)

Theorem zt21_joint_bridge_hcage :
  forall dv : Z -> Z -> Q,
  zt21_hcage_narrowed.zt21_hcage_narrowed dv ->
  forall n : nat,
    zt21_hcage_narrowed.zt21_QleT'
      (dv (zt21_hcage_narrowed.zt21_g1_A n)
          (zt21_hcage_narrowed.zt21_g1_B n))
      ((13 # 400) ^ Z.of_nat n).
Proof. intros dv H. exact H. Defined.

(* ==================================================================== *)
(* Section 3: SLOT-B wiring (Hesc, arity reconciled).                   *)
(*                                                                      *)
(* The landed face carries its named delta-nz premise as an explicit    *)
(* binder (the Hesc receipt records the premise-carrying arity); the    *)
(* bridge carries the premise through and delivers the twin Hesc slot   *)
(* body at the frozen channels in the same vocabulary (:105-113 shape,  *)
(* sigma=17).                                                           *)
(* ==================================================================== *)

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

(* ==================================================================== *)
(* Section 4: SLOT-D wiring (Hexit).                                    *)
(*                                                                      *)
(* The exit leg lands the NARROWED consumer face, not the refuted       *)
(* forall face: the converse direction is exactly what the founding     *)
(* refutation kills at the current carrier. The sound direction (forall *)
(* face, if inhabited, implies the narrowed face) is the narrowing      *)
(* theorem of the Hexit module, restated.                               *)
(* ==================================================================== *)

Theorem zt21_joint_bridge_hexit :
  forall xL : nat -> Q,
  zt21_hexit_narrowed.zt21_hexit_forall_face xL ->
  zt21_hexit_narrowed.zt21_hexit_supply_face_narrowed xL.
Proof. intro xL. exact (zt21_hexit_narrowed.zt21_narrowing_sound xL). Defined.

(* ==================================================================== *)
(* Section 5: End-to-end, local landing.                                *)
(*                                                                      *)
(* The twin conclusion (the twin band :138-151 through                  *)
(* planb4_l4_fourslots) is not statementable in this work world: the    *)
(* twin-side Require pool is absent and the twin has no .vo anywhere    *)
(* (dispatcher debt, GAP-[ZT21]-[14]). The local landing is the twin    *)
(* landing shape carried by the Hexit module's mirror band (slot17      *)
(* mirrors over its own vocabulary): the three sigma=17 slots ride as   *)
(* the named-premise signature, the exit slot is the narrowed consumer  *)
(* face, and the body is a single application with zero new mathematics *)
(* - the canonical twin discipline.                                     *)
(* ==================================================================== *)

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

(* ==================================================================== *)
(* Section 6: Assumption audit (per statement, tail).                   *)
(*                                                                      *)
(* ==================================================================== *)

Print Assumptions zt21_joint_bridge_hcoef.
Print Assumptions zt21_joint_bridge_hcage.
Print Assumptions zt21_joint_bridge_hesc.
Print Assumptions zt21_joint_bridge_hexit.
Print Assumptions zt21_joint_fourslots_end_to_end.
