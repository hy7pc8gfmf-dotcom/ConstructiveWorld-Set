(* Mission. pi_norm_nlo_band_le39 module (pi-normality batch
   SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules:
     S01_BaseRing planb1_hcage_zerotouch_prescription.
   References. pi-normality supply packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: the delivery folder of the same batch.
   Constructivity. admission-free and postulate-free; statements carried on
     Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ===================================================================== *)
(* Module   : pi_norm_nlo_band_le39                                      *)
(* Mission. The forced-band witness bound: on the band 1 <= q <= 558240  *)
(*            (the planb5 forced-band route band), the lower-edge window *)
(*            witness planb_b_nlo q stays at or below 39, so every band  *)
(*            witness lies inside the 39-anchor table domain             *)
(*            (planb4_sl4_delta_nz_1..39).  Pure nat arithmetic on       *)
(*            log2/div2 monotonicity.                                    *)
(* Dependencies. S01_BaseRing (NatLe Set-carrier);                       *)
(*            planb1_hcage_zerotouch_prescription (planb_b_nlo, .vo      *)
(*            present).  Stdlib Arith/Lia.                               *)
(* References. planb5_hesc18_assembly.v (forced-band route band          *)
(*            1 <= q <= 558240); planb1_hcage_zerotouch_prescription.v   *)
(*            :223-225 (planb_b_nlo definition face);                    *)
(*            planb4_sl4_delta_anchor.v:797-810 (domain-exit twin        *)
(*            planb4_sl4_nlo_ge_40, the same proof shape mirrored at     *)
(*            the far edge).                                             *)
(* Constructivity. Statement face Set-carried on S01_BaseRing.NatLe;     *)
(*            zero axioms, zero admits; proof closes Defined; no Qed.    *)
(* Build. rocq c -native-compiler no -q -Q . "" -Q <Live tree> ""        *)
(*            pi_norm_nlo_band_le39.v (Rocq 9.3.0).                      *)
(* ===================================================================== *)

From Stdlib Require Import Arith.Arith Lia.
Require Import S01_BaseRing.
Require Import planb1_hcage_zerotouch_prescription.

(* The forced-band witness bound: 1 <= q <= 558240 forces               *)
(* planb_b_nlo q <= 39 (log2 q < 20 on the band, div2(log2 q + 2) <= 10, *)
(* the ltb step adds at most one).                                       *)
Theorem pi_norm_nlo_band_le_39 : forall q : nat,
  S01_BaseRing.NatLe 1 q ->
  S01_BaseRing.NatLe q 558240 ->
  S01_BaseRing.NatLe (planb_b_nlo q) 39.
Proof.
  intros q H1 Hb.
  apply S01_BaseRing.NatLe_lift.
  assert (Hq1 : (1 <= q)%nat).
  { exact (S01_BaseRing.NatLe_drop 1 q H1). }
  assert (Hqb : (q <= 558240)%nat).
  { exact (S01_BaseRing.NatLe_drop q 558240 Hb). }
  assert (H520 : (558240 < 2 ^ 20)%nat) by (vm_compute; lia).
  assert (Hl : (Nat.log2 q < 20)%nat).
  { assert (Hq0 : (0 < q)%nat) by lia.
    apply (proj1 (Nat.log2_lt_pow2 q 20 Hq0)).
    lia. }
  assert (Hm : (Nat.div2 (Nat.log2 q + 2) <= 10)%nat).
  { assert (H21 : (Nat.log2 q + 2 <= 21)%nat) by lia.
    assert (Hd21 : Nat.div2 21 = 10%nat) by reflexivity.
    rewrite <- Hd21.
    apply Nat.div2_le_mono.
    exact H21. }
  unfold planb_b_nlo.
  destruct (Nat.ltb (2 ^ (2 * Nat.div2 (Nat.log2 q + 2))) (2 * q)) eqn:Ec;
    cbn; lia.
Defined.

(* ============================================================ *)
(* Assumption audit (tail, one line per face).                   *)
(* ============================================================ *)

Print Assumptions pi_norm_nlo_band_le_39.
