(* ===================================================================== *)
(* Module   : u5c_ln2_s6_confluence                                       *)
(* Mission. Confluence face of the ln 2 companion series: the Hbint       *)
(*   supply leg wires into the six-leg rewiring slot. The B companion     *)
(*   carrier s6_Bz := projT1 (s5e_hbint n) has zero free parameters and   *)
(*   matches the Lambda-cleared denominator pointwise (s6_Bz_spec); the   *)
(*   conditional five-layer inhabited face upgrades to strong form        *)
(*   s6_supply_inhabited_strong at the canonical instance X := ri_real,   *)
(*   A := s5d_lna, B := s6_Bz, all six legs reusing registered faces;     *)
(*   anchors s6_runalive_Bz3/Bz4 pin the Z witnesses at 4192/85440.       *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete (QeqT/QltT/real_le),    *)
(*   S03_QExp (q_pow), BeukersLists, RealIdentity (ri_real),              *)
(*   u5c_ln2_gap2_bridge (u5c_gap2_slot/bridge), u5c_ln2_assembly         *)
(*   (u5c_ln2b_line, u5c_lns_Ibreal), u5c_ln2_s4fill (s4f_rho/content),   *)
(*   u5c_ln2_s5c_supply (s5c_clo_lt_carrier), u5c_ln2_witness,            *)
(*   u5c_ln2_theta_slot (u5c_ln2_theta_slot_face_of_budget),              *)
(*   abl_ln2_reorder, abl_ln2_reorder_assembly, abl_ln2_bsum_cauchy       *)
(*   (lnb2_cauchy), u5c_ln2_s5d_shape (s5d_lna/s5d_bq), u5c_ln2_s5e_hbint;*)
(*   Stdlib QArith.QArith QArith.Qabs ZArith.ZArith Arith.Arith.          *)
(* References. NsepBudgetVerify.v (landing form); u5c_ln2_s5c_supply.v    *)
(*   (leg-5 inl pattern); u5c_ln2_gap2_bridge.v (slot/bridge faces).      *)
(* Constructivity. Statement faces are all Set-carried: decidable QeqT    *)
(*   /QltT leaves, sigT witnesses over Z/nat, real_le as the Set-level    *)
(*   two-branch Or of real_lt/real_eq, u5c_ln2i_pade_supply : Set; no     *)
(*   Prop statement face and no pure-Prop bridge needing Qed, so every    *)
(*   face ends Defined; Prop appears only inside proof bodies; zero       *)
(*   axioms/admits/classical logic/vm_compute (anchors ride QeqT chains). *)
(* Build. rocq c -native-compiler no -q -Q <world root> ""                *)
(*   u5c_ln2_s6_confluence.v (single shot, same-world .vo chain).         *)
(* ===================================================================== *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import BeukersLists.
Require Import RealIdentity.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_assembly.
Require Import u5c_ln2_s4fill.
Require Import u5c_ln2_s5c_supply.
Require Import u5c_ln2_witness.
Require Import u5c_ln2_theta_slot.
Require Import abl_ln2_reorder.
Require Import abl_ln2_reorder_assembly.
Require Import abl_ln2_bsum_cauchy.
Require Import u5c_ln2_s5d_shape.
Require Import u5c_ln2_s5e_hbint.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0. The B companion carrier: the Z witness family of the  *)
(* Hbint supply leg (constructive projection, zero premises).       *)
(* ============================================================ *)

(* The Z witness of the rescaled companion: the first projection of the *)
(* Hbint supply witness at n (constructive, zero premises). *)
Definition s6_Bz (n : nat) : Z := projT1 (s5e_hbint n).

(* Witness specification: s6_Bz n matches the Lambda-cleared denominator *)
(* B companion pointwise, on the decidable Q equality carrier. *)
Theorem s6_Bz_spec : forall n : nat, QeqT (s5d_bq n) ((s6_Bz n # 1)%Q).
Proof. intro n. unfold s6_Bz. exact (projT2 (s5e_hbint n)). Defined.

(* ============================================================ *)
(* Section 1. The strong confluence face: all six legs at the       *)
(* canonical ln 2 instance (conditional inhabited upgraded).        *)
(* ============================================================ *)

Theorem s6_supply_inhabited_strong :
  (forall (n : nat) (eps : Q), QltT 0 eps ->
     sigT (fun N : nat => forall k : nat, NatLe N k ->
             QltT (Qabs (s4f_rho ri_real s5d_lna s6_Bz n k)) eps)) ->
  (forall n : nat,
     real_le (u5c_ln2b_line ri_real s5d_lna s6_Bz n)
             (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))) ->
  u5c_ln2i_pade_supply ri_real.
Proof.
  intros Hrho Hbudget.
  apply (u5c_gap2_bridge ri_real s5d_lna s6_Bz u5c_ln2_clo_witness (4 # 5)%Q
           (u5c_lns_Ibreal lns_bsum lnb2_cauchy)).
  unfold u5c_gap2_slot.
  split.
  - (* leg 1: theta = 4/5 < 1 (registered pin). *)
    exact gap2_theta_45_lt1.
  - split.
    + (* leg 2: 0 < |A'_n| at the Lambda-cleared denominator position. *)
      intro n. apply s5d_canA_abs_pos.
    + split.
      * (* leg 3: 0 < clo_n (registered pin). *)
        intro n. apply u5c_ln2_witness_pos.
      * split.
        -- (* leg 4: the seam, the true-family carrier matches the canonical *)
           (* line reading (generic s4fill content at the canonical instance). *)
           intro n. exact (s4f_content ri_real s5d_lna s6_Bz n (Hrho n)).
        -- split.
           ++ (* leg 5: lower leg, clo_n < true-family carrier (registered). *)
              intro n. exact (inl (s5c_clo_lt_carrier n)).
           ++ (* leg 6: upper leg, the budget face substituted once. *)
              intro n.
              exact (u5c_ln2_theta_slot_face_of_budget ri_real s5d_lna s6_Bz
                       (u5c_lns_Ibreal lns_bsum lnb2_cauchy)
                       (fun n0 : nat => s4f_content ri_real s5d_lna s6_Bz n0 (Hrho n0))
                       Hbudget n).
Defined.

(* ============================================================ *)
(* Section 2. Numeric anchors: the abstract Z witnesses pinned      *)
(* at n = 3 and n = 4 (QeqT transfer chains).                       *)
(* ============================================================ *)

(* n = 3: projT1 (s5e_hbint 3) = 4192. *)
Theorem s6_runalive_Bz3 : QeqT ((s6_Bz 3 # 1)%Q) ((4192 # 1)%Q).
Proof.
  apply (gap2_qeqT_trans _ (s5d_bq 3)).
  - apply qeq_imp_qeqT. exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (s6_Bz_spec 3))).
  - exact s5e_runalive_z3.
Defined.

(* n = 4: projT1 (s5e_hbint 4) = 85440. *)
Theorem s6_runalive_Bz4 : QeqT ((s6_Bz 4 # 1)%Q) ((85440 # 1)%Q).
Proof.
  apply (gap2_qeqT_trans _ (s5d_bq 4)).
  - apply qeq_imp_qeqT. exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (s6_Bz_spec 4))).
  - exact s5e_runalive_z4.
Defined.

(* ============================================================ *)
(* Section 3. Extraction and assumption audit.                      *)
(* ============================================================ *)

Separate Extraction s6_Bz.

Print Assumptions s6_Bz_spec.
Print Assumptions s6_supply_inhabited_strong.
Print Assumptions s6_runalive_Bz3.
Print Assumptions s6_runalive_Bz4.
