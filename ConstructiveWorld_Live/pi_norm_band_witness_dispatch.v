(* Mission. pi_norm_band_witness_dispatch module (Zeng-side pi-normality return
   batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: S01_BaseRing
     pi_norm_limb2_twopoint_bridge pi_norm_nlo_band_le39 piu_mu_criterion
     planb1_hcage_zerotouch_prescription planb4_g1_ab_def
     planb4_sl4_delta_anchor.
   References. pi-norm formalization return packs (batch
     SETCI-RSI-MINT2-PI-ZENG); provenance: the Zeng-side archive directory for
     that batch.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ===================================================================== *)
(* Module   : pi_norm_band_witness_dispatch                              *)
(* Mission. The band-witness dispatch interface: bundles the 39 literal  *)
(*            nonzero anchors into one table-domain face, dispatches the *)
(*            forced-band witness (planb_b_nlo q) into that domain, and  *)
(*            composes with the two-point bridge into the limb-2         *)
(*            consumption face on the band.  The composed face is        *)
(*            the SUM disjunction over {nlo q, nlo q + 1}: unpinned by   *)
(*            construction (anti-mix carried explicitly; the pinned      *)
(*            single-point body stays the p-adic clearing gap).          *)
(* Dependencies. S01_BaseRing (Id/NatLe); piu_mu_criterion (ZleT);       *)
(*            planb1_hcage_zerotouch_prescription (planb_b_nlo);         *)
(*            planb4_g1_ab_def (planb4_g1_A/B);                          *)
(*            planb4_sl4_delta_anchor (the 39 literal nz theorems);       *)
(*            pi_norm_nlo_band_le39 (band bound);                        *)
(*            pi_norm_limb2_twopoint_bridge (consumption lemma).         *)
(* References. planb5_hesc18_assembly.v (forced band 1 <= q <= 558240);  *)
(*            piu_zz_e_carrier.v:655-664 (the three-limb Hesc face);     *)
(*            planb4_sl4_delta_anchor.v:785-792 (window-slot twins, the  *)
(*            nlo-parameterized faces this dispatch feeds).              *)
(* Constructivity. Statement faces Set-carried (Id / NatLe / piu_mu_ZleT *)
(*            / S01_BaseRing.Or sum); zero axioms, zero admits; the 39   *)
(*            case splits are literal dispatches into the anchor         *)
(*            theorems, each out-of-domain branch closed by lia against  *)
(*            the dropped band hypotheses.  All proofs close Defined.    *)
(* Build. rocq c -native-compiler no -q -Q . "" -Q <Live tree> ""        *)
(*            pi_norm_band_witness_dispatch.v (Rocq 9.3.0).              *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.ZArith Lia.
Require Import S01_BaseRing.
Require Import piu_mu_criterion.
Require Import planb1_hcage_zerotouch_prescription.
Require Import planb4_g1_ab_def.
Require Import planb4_sl4_delta_anchor.
Require Import pi_norm_nlo_band_le39.
Require Import pi_norm_limb2_twopoint_bridge.

Local Open Scope Z_scope.

(* ============================================================ *)
(* Section 1. The bundled table-domain face: the 39 literal      *)
(* anchors, dispatched by nat case analysis.  Out-of-domain      *)
(* branches (n = 0, n >= 40) fail on the dropped band bounds.     *)
(* ============================================================ *)

Theorem pi_norm_delta_nz_bundled : forall n : nat,
  S01_BaseRing.NatLe 1 n ->
  S01_BaseRing.NatLe n 39 ->
  S01_BaseRing.Id (Z.eqb (planb4_sl4_delta n) 0) false.
Proof.
  intros n H1 H2.
  assert (Hn1 : (1 <= n)%nat) by exact (S01_BaseRing.NatLe_drop 1 n H1).
  assert (Hn2 : (n <= 39)%nat) by exact (S01_BaseRing.NatLe_drop n 39 H2).
  destruct n as [|[|n1]].
  - exfalso. lia.
  - exact planb4_sl4_delta_nz_1.
  - destruct n1 as [|[|n2]]; [exact planb4_sl4_delta_nz_2
                             | exact planb4_sl4_delta_nz_3
                             | idtac].
    destruct n2 as [|[|n3]]; [exact planb4_sl4_delta_nz_4
                             | exact planb4_sl4_delta_nz_5
                             | idtac].
    destruct n3 as [|[|n4]]; [exact planb4_sl4_delta_nz_6
                             | exact planb4_sl4_delta_nz_7
                             | idtac].
    destruct n4 as [|[|n5]]; [exact planb4_sl4_delta_nz_8
                             | exact planb4_sl4_delta_nz_9
                             | idtac].
    destruct n5 as [|[|n6]]; [exact planb4_sl4_delta_nz_10
                             | exact planb4_sl4_delta_nz_11
                             | idtac].
    destruct n6 as [|[|n7]]; [exact planb4_sl4_delta_nz_12
                             | exact planb4_sl4_delta_nz_13
                             | idtac].
    destruct n7 as [|[|n8]]; [exact planb4_sl4_delta_nz_14
                             | exact planb4_sl4_delta_nz_15
                             | idtac].
    destruct n8 as [|[|n9]]; [exact planb4_sl4_delta_nz_16
                             | exact planb4_sl4_delta_nz_17
                             | idtac].
    destruct n9 as [|[|n10]]; [exact planb4_sl4_delta_nz_18
                              | exact planb4_sl4_delta_nz_19
                              | idtac].
    destruct n10 as [|[|n11]]; [exact planb4_sl4_delta_nz_20
                               | exact planb4_sl4_delta_nz_21
                               | idtac].
    destruct n11 as [|[|n12]]; [exact planb4_sl4_delta_nz_22
                               | exact planb4_sl4_delta_nz_23
                               | idtac].
    destruct n12 as [|[|n13]]; [exact planb4_sl4_delta_nz_24
                               | exact planb4_sl4_delta_nz_25
                               | idtac].
    destruct n13 as [|[|n14]]; [exact planb4_sl4_delta_nz_26
                               | exact planb4_sl4_delta_nz_27
                               | idtac].
    destruct n14 as [|[|n15]]; [exact planb4_sl4_delta_nz_28
                               | exact planb4_sl4_delta_nz_29
                               | idtac].
    destruct n15 as [|[|n16]]; [exact planb4_sl4_delta_nz_30
                               | exact planb4_sl4_delta_nz_31
                               | idtac].
    destruct n16 as [|[|n17]]; [exact planb4_sl4_delta_nz_32
                               | exact planb4_sl4_delta_nz_33
                               | idtac].
    destruct n17 as [|[|n18]]; [exact planb4_sl4_delta_nz_34
                               | exact planb4_sl4_delta_nz_35
                               | idtac].
    destruct n18 as [|[|n19]]; [exact planb4_sl4_delta_nz_36
                               | exact planb4_sl4_delta_nz_37
                               | idtac].
    destruct n19 as [|[|n20]]; [exact planb4_sl4_delta_nz_38
                               | exact planb4_sl4_delta_nz_39
                               | (exfalso; lia)].
Defined.

(* ============================================================ *)
(* Section 2. The witness lower bound: nlo q >= 1 on the band    *)
(* (companion of pi_norm_nlo_band_le_39).                        *)
(* ============================================================ *)

Theorem pi_norm_nlo_band_ge_1 : forall q : nat,
  S01_BaseRing.NatLe 1 q ->
  S01_BaseRing.NatLe 1 (planb_b_nlo q).
Proof.
  intros q H1.
  apply S01_BaseRing.NatLe_lift.
  assert (Hq1 : (1 <= q)%nat) by exact (S01_BaseRing.NatLe_drop 1 q H1).
  assert (Hm : (1 <= Nat.div2 (Nat.log2 q + 2))%nat).
  { assert (H2 : (2 <= Nat.log2 q + 2)%nat) by lia.
    assert (Hd2 : Nat.div2 2 = 1%nat) by reflexivity.
    rewrite <- Hd2.
    apply Nat.div2_le_mono.
    exact H2. }
  unfold planb_b_nlo.
  destruct (Nat.ltb (2 ^ (2 * Nat.div2 (Nat.log2 q + 2))) (2 * q)) eqn:Ec;
    cbn; lia.
Defined.

(* ============================================================ *)
(* Section 3. The band-witness dispatch: the forced-band witness *)
(* falls inside the 39-anchor table domain, so the bundled face  *)
(* applies at planb_b_nlo q.                                     *)
(* ============================================================ *)

Theorem pi_norm_band_witness_nz : forall q : nat,
  S01_BaseRing.NatLe 1 q ->
  S01_BaseRing.NatLe q 558240 ->
  S01_BaseRing.Id (Z.eqb (planb4_sl4_delta (planb_b_nlo q)) 0) false.
Proof.
  intros q H1 Hb.
  apply pi_norm_delta_nz_bundled.
  - apply pi_norm_nlo_band_ge_1.
    exact H1.
  - apply pi_norm_nlo_band_le_39.
    exact Hb.
Defined.

(* ============================================================ *)
(* Section 4. The composed band face: for every band q and every *)
(* p, the limb-2 consumption face (1 <= |A n q + B n p|) holds   *)
(* at planb_b_nlo q OR at planb_b_nlo q + 1 (sum disjunction,    *)
(* UNPINNED; the pinned body stays the p-adic clearing gap).     *)
(* ============================================================ *)

Theorem pi_norm_band_limb2_twopoint : forall (q : nat) (p : Z),
  S01_BaseRing.NatLe 1 q ->
  S01_BaseRing.NatLe q 558240 ->
  S01_BaseRing.Or
    (piu_mu_ZleT 1
       (Z.abs (planb4_g1_A (planb_b_nlo q) * Z.of_nat q
               + planb4_g1_B (planb_b_nlo q) * p)))
    (piu_mu_ZleT 1
       (Z.abs (planb4_g1_A (S (planb_b_nlo q)) * Z.of_nat q
               + planb4_g1_B (S (planb_b_nlo q)) * p))).
Proof.
  intros q p H1 Hb.
  assert (Hq1 : (1 <= q)%nat) by exact (S01_BaseRing.NatLe_drop 1 q H1).
  assert (Hq0 : (0 < Z.of_nat q)%Z) by lia.
  assert (Hne : planb4_sl4_delta (planb_b_nlo q) * Z.of_nat q <> 0).
  { apply Z.mul_nonzero.
    - apply (proj1 (Z.eqb_neq _ _)).
      exact (S01_BaseRing.id_eq_SI _ _ _ (pi_norm_band_witness_nz q H1 Hb)).
    - lia. }
  apply (limb2_twopoint_consumption_sl4 (planb_b_nlo q) p (Z.of_nat q)).
  apply planb4_sl4_eq_id.
  apply (proj2 (Z.eqb_neq _ _)).
  exact Hne.
Defined.

(* ============================================================ *)
(* Section 5. Assumption audit (tail, one line per face).        *)
(* ============================================================ *)

Print Assumptions pi_norm_delta_nz_bundled.
Print Assumptions pi_norm_nlo_band_ge_1.
Print Assumptions pi_norm_band_witness_nz.
Print Assumptions pi_norm_band_limb2_twopoint.
