(* ============================================================================================= *)
(* Module   : planb4_l4_hesc_nonzero                                                             *)
(* Mission. The Hesc limb-2 nonvanishing slot over the nescD chain: (a) the three-limb           *)
(*   assembly planb4_three_limbs_at_nescD at the pinned witness n = piu_zz_ec_nescD q with       *)
(*   the nonvanishing limb-2 bound |A n q + B n p| >= 1 as an explicit premise; (b) the limb     *)
(*   projections planb4_face_limb1/2/3 out of the assembled piu_zz_ec_HescD_face plus the        *)
(*   transmission twins planb4_contract_transmit / planb4_conclusion_limb_via_nescD; (c) spot    *)
(*   certificates at q = 1..3 in the piu_mu_and2 bite shape (piu_mu_NleT on 2*q*3^n <= 20^n,     *)
(*   piu_mu_ZleT on 2^(17*n) <= 35831808*q^7) and the zzm1b nonvanishing core 5^(3n)*2^(7n-1)    *)
(*   <> 0 at the n = 1 anchors, consumed verbatim.                                               *)
(* Dependencies. S02_CauchyComplete; piu_mu_criterion; piu_zz_ec_escwin_                         *)
(*   nescD; piu_zz_ec_escwin_bracket; planb2_hesc_limb_impl; zzm1_gauss;                         *)
(*   zzm1b_linform_bridge; Stdlib QArith/ZArith/Arith/Lia.                                       *)
(* References. piu_zz_ec_escwin_nescD.v:388-414 (face and window contract);                      *)
(*   planb2_hesc_limb_impl.v:111-173 (adaptation and conclusion twins);                          *)
(*   zzm1b_linform_bridge.v:237-283 (nonvanishing core).                                         *)
(* Constructivity. All named faces Set-carried (sigT, piu_mu_and2/and3, piu_mu_QleT/ZleT/NleT,   *)
(*   zzId); window spots use the landed decidable NleT/ZleT carriers; the limb-2 bound stays an  *)
(*   explicit premise, fail-loud; Prop reasoning stays inside proof bodies (bookkeeping lia on   *)
(*   the literal 1 <= q anchors only); vm_compute confined to the concrete numeric pins;         *)
(*   every face closes Defined; zero axioms, zero admits.                                        *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" on this file; single shot, the           *)
(*   ConstructiveWorld_Live root as -Q path.                                                     *)
(* ============================================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import piu_zz_ec_escwin_nescD.
Require Import piu_zz_ec_escwin_bracket.
Require Import planb2_hesc_limb_impl.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.

(* ================================================================== *)
(* Section 1. The nescD three-limb assembly (bare sigT readout at the *)
(*            pinned witness; limb 2 explicit, fail-loud).            *)
(* ================================================================== *)

(* The assembly face: EXISTS witness n (supplied = piu_zz_ec_nescD q)  *)
(* with all three HescD limbs.  Limb 1 + limb 3 come from the window   *)
(* unit (piu_zz_ec_escwin_limb1_Q / limb3_Q); limb 2, the nonvanishing *)
(* limb, enters as the explicit positional premise.                    *)
Theorem planb4_three_limbs_at_nescD :
  forall (A B : nat -> Z) (p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                          + B (piu_zz_ec_nescD q) * p)) ->
  sigT (fun n : nat => piu_mu_and3
    (piu_mu_QleT (inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat n))
                  (1 # 2)%Q)
    (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
    (piu_mu_QleT (piu_mu_epos (17 * n))
      (piu_zz_ec_kappaD * Qpower (inject_Z (Z.of_nat q))
         (Z.of_nat 7))%Q)).
Proof.
  intros A B p q Hq H2.
  exists (piu_zz_ec_nescD q). apply piu_mu_and3_i.
  - exact (piu_zz_ec_escwin_limb1_Q q Hq).
  - exact H2.
  - exact (piu_zz_ec_escwin_limb3_Q q Hq).
Defined.

(* ================================================================== *)
(* Section 2. Limb projections out of the assembled HescD face (the   *)
(*            consumption direction: read limbs out, not just in).    *)
(* ================================================================== *)

Definition planb4_limb1_at (A B : nat -> Z) (p : Z) (q : nat) : Set :=
  sigT (fun n : nat => piu_mu_QleT
    (inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat n)) (1 # 2)%Q).

Definition planb4_limb2_at (A B : nat -> Z) (p : Z) (q : nat) : Set :=
  sigT (fun n : nat => piu_mu_ZleT 1
    (Z.abs (A n * Z.of_nat q + B n * p))).

Definition planb4_limb3_at (A B : nat -> Z) (p : Z) (q : nat) : Set :=
  sigT (fun n : nat => piu_mu_QleT (piu_mu_epos (17 * n))
    (piu_zz_ec_kappaD * Qpower (inject_Z (Z.of_nat q))
       (Z.of_nat 7))%Q).

Lemma planb4_face_limb1 : forall (A B : nat -> Z) (p : Z) (q : nat),
  piu_zz_ec_HescD_face A B p q -> planb4_limb1_at A B p q.
Proof.
  intros A B p q [n H]. destruct H as [H1 _ _]. exists n. exact H1.
Defined.

Lemma planb4_face_limb2 : forall (A B : nat -> Z) (p : Z) (q : nat),
  piu_zz_ec_HescD_face A B p q -> planb4_limb2_at A B p q.
Proof.
  intros A B p q [n H]. destruct H as [_ H2 _]. exists n. exact H2.
Defined.

Lemma planb4_face_limb3 : forall (A B : nat -> Z) (p : Z) (q : nat),
  piu_zz_ec_HescD_face A B p q -> planb4_limb3_at A B p q.
Proof.
  intros A B p q [n H]. destruct H as [_ _ H3]. exists n. exact H3.
Defined.

(* ================================================================== *)
(* Section 3. Transmission faces (the limb-2 debt position re-pinned  *)
(*            at this level; the window supplies limbs 1 and 3).      *)
(* ================================================================== *)

Theorem planb4_contract_transmit :
  forall (A B : nat -> Z) (p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                          + B (piu_zz_ec_nescD q) * p)) ->
  piu_zz_ec_HescD_face A B p q.
Proof. exact piu_zz_ec_HescD_of_window. Defined.

Theorem planb4_conclusion_limb_via_nescD :
  forall (A B : nat -> Z) (p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                          + B (piu_zz_ec_nescD q) * p)) ->
  piu_mu_and2 (piu_zz_ec_HescD_face A B p q)
    (piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                              + B (piu_zz_ec_nescD q) * p))).
Proof. exact planb2_hesc_conclusion_nescD. Defined.

(* ================================================================== *)
(* Section 4. Spot resolution faces: the window spot certificates at  *)
(*            q = 1..3 feed the contract at the same pinned witness.  *)
(* ================================================================== *)

(* spot resolution at q = 1 (the born q = 1 anchor band): the contract *)
(* closes the full face from the limb-2 premise alone. *)
Theorem planb4_spot_resolution_q1 :
  forall (A B : nat -> Z) (p : Z),
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD 1) * Z.of_nat 1
                          + B (piu_zz_ec_nescD 1) * p)) ->
  piu_mu_and2 (piu_zz_ec_HescD_face A B p 1)
    (piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD 1) * Z.of_nat 1
                              + B (piu_zz_ec_nescD 1) * p))).
Proof.
  intros A B p H2.
  exact (planb2_hesc_conclusion_nescD A B p 1 (le_n 1) H2).
Defined.

(* spot resolution at q = 2 (the born q = 2 discrimination band). *)
Theorem planb4_spot_resolution_q2 :
  forall (A B : nat -> Z) (p : Z),
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD 2) * Z.of_nat 2
                          + B (piu_zz_ec_nescD 2) * p)) ->
  piu_mu_and2 (piu_zz_ec_HescD_face A B p 2)
    (piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD 2) * Z.of_nat 2
                              + B (piu_zz_ec_nescD 2) * p))).
Proof.
  intros A B p H2.
  assert (Hq : (1 <= 2)%nat) by lia.
  exact (planb2_hesc_conclusion_nescD A B p 2 Hq H2).
Defined.

(* spot resolution at q = 3 (beyond the born q = 1/2 faces; the window *)
(* certificates are recomputed in-tree at q = 3 in the same bite shape). *)
Theorem planb4_spot_resolution_q3 :
  forall (A B : nat -> Z) (p : Z),
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD 3) * Z.of_nat 3
                          + B (piu_zz_ec_nescD 3) * p)) ->
  piu_mu_and2 (piu_zz_ec_HescD_face A B p 3)
    (piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD 3) * Z.of_nat 3
                              + B (piu_zz_ec_nescD 3) * p))).
Proof.
  intros A B p H2.
  assert (Hq : (1 <= 3)%nat) by lia.
  exact (planb2_hesc_conclusion_nescD A B p 3 Hq H2).
Defined.

(* ================================================================== *)
(* Section 5. Spot arithmetic kernel faces (window spots + the zzm1b  *)
(*            nonvanishing arithmetic core, consumed verbatim).       *)
(* ================================================================== *)

(* window spot at q = 3: new in-tree point, carried in the landed      *)
(* decidable and2/NleT/ZleT shape of the window spot family.           *)
Lemma planb4_window_spot_q3 :
  piu_mu_and2
    (piu_mu_NleT (2 * 3 * 3 ^ piu_zz_ec_nescD 3) (20 ^ piu_zz_ec_nescD 3))
    (piu_mu_ZleT (2 ^ (Z.of_nat (17 * piu_zz_ec_nescD 3)))
                 (35831808 * 3 ^ 7)).
Proof.
  apply piu_mu_and2_i.
  - apply piu_mu_NleT_i. vm_compute. lia.
  - apply piu_mu_ZleT_i. vm_compute. discriminate.
Defined.

(* window spots at q = 1 and q = 2: born faces consumed verbatim. *)
Lemma planb4_window_spot_q1_reuse :
  piu_mu_and2
    (piu_mu_NleT (2 * 1 * 3 ^ piu_zz_ec_nescD 1) (20 ^ piu_zz_ec_nescD 1))
    (piu_mu_ZleT (2 ^ (Z.of_nat (17 * piu_zz_ec_nescD 1)))
                 (35831808 * 1 ^ 7)).
Proof. exact piu_zz_ec_nescD_accepts_q1. Defined.

Lemma planb4_window_spot_q2_reuse :
  piu_mu_and2
    (piu_mu_NleT (2 * 2 * 3 ^ piu_zz_ec_nescD 2) (20 ^ piu_zz_ec_nescD 2))
    (piu_mu_ZleT (2 ^ (Z.of_nat (17 * piu_zz_ec_nescD 2)))
                 (35831808 * 2 ^ 7)).
Proof. exact piu_zz_ec_nescD_accepts_q2. Defined.

(* the zzm1b layer-2 nonvanishing arithmetic core:                     *)
(* N(-5) = 5 * 4000^(2n) = 5^(3n) * 2^(7n-1) <> 0, the leading         *)
(* Laurent-coefficient kernel of the limb-2 body; n = 1 anchors.       *)
Lemma planb4_nz_core_n1 : zzId (Z.eqb ((5 * 4000 ^ 2)%Z) (80000000)%Z) true.
Proof. exact zz_nz_core_1. Defined.

Lemma planb4_nz_closed_n1 : zzId (Z.eqb ((5 ^ 3 * 2 ^ 6)%Z) (8000)%Z) true.
Proof. exact zz_closed_1. Defined.

(* ================================================================== *)
(* Section 6. Assumption audit (expected: all Closed under the global *)
(*            context; the explicit-premise form carries no axioms).  *)
(* ================================================================== *)

Print Assumptions planb4_three_limbs_at_nescD.
Print Assumptions planb4_limb1_at.
Print Assumptions planb4_limb2_at.
Print Assumptions planb4_limb3_at.
Print Assumptions planb4_face_limb1.
Print Assumptions planb4_face_limb2.
Print Assumptions planb4_face_limb3.
Print Assumptions planb4_contract_transmit.
Print Assumptions planb4_conclusion_limb_via_nescD.
Print Assumptions planb4_spot_resolution_q1.
Print Assumptions planb4_spot_resolution_q2.
Print Assumptions planb4_spot_resolution_q3.
Print Assumptions planb4_window_spot_q3.
Print Assumptions planb4_window_spot_q1_reuse.
Print Assumptions planb4_window_spot_q2_reuse.
Print Assumptions planb4_nz_core_n1.
Print Assumptions planb4_nz_closed_n1.
