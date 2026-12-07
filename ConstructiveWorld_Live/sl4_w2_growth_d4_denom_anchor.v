(* ========================================================================= *)
(* Module   : sl4_w2_growth_d4_denom_anchor                                 *)
(* Mission. Reduced-denominator window extension: point anchors n = 13..18 *)
(*            of 2^((5n-1)/2) <= d(n) := |B n| / gcd(|A n|, |B n|); the     *)
(*            full direct window table 1 <= n <= 18 (levels 1..12 by name   *)
(*            from sl4_d4_denom_anchors); the reduction gcd account         *)
(*            gcd(|A n|,|B n|) <= 2^((7n-11)/2) with machine overshoot      *)
(*            pins at n = 3, 4 in decidable form; and the via-accounts      *)
(*            table 5 <= n <= 18 threading growth plus gcd through          *)
(*            planb4_sl4_d4_denom_transfer.  The forall-n face              *)
(*            planb4_sl4_denom_bound stays honestly unproven here.          *)
(* Dependencies. planb3_g1_calib, planb4_g1_ab_def, planb4_sl4_skeleton     *)
(*            (sl4_Id/sl4_ZleT/sl4_NatLeT, denom_reduced, denom_transfer),  *)
(*            planb4_g1_calibwin_b1/b2, sl4_d3_growth_anchor,               *)
(*            sl4_d4_denom_anchors, sl4_d4_denom_skeleton,                  *)
(*            sl4_w2_growth_anchor, S01_BaseRing; Stdlib QArith/ZArith.     *)
(* References. Zeilberger and Zudilin (2020), MJCT 9, 407-419; the          *)
(*            M1:329 criterion pin 2^((5n-1)/2) = 2^(ceil(5n/2)-1).         *)
(* Constructivity. All statement faces Set-carried (sl4_ZleT / Id-of-bool); *)
(*            no Prop statement face, no embedded Prop component; every     *)
(*            item ends transparently Defined; Prop reasoning confined to   *)
(*            proof bodies (Z.eqb_eq read-out of bite certificates, lia on  *)
(*            dead slices); the one generic bridge idT_leib is a            *)
(*            transparent Definition applied at concrete use sites;         *)
(*            vm_compute confined to concrete numeral pins.                 *)
(* Build.   coqc -native-compiler no -q -Q <tree root> ""                   *)
(*            sl4_w2_growth_d4_denom_anchor.v (Rocq 9.3.0).                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
Require Import S01_BaseRing.
Require Import planb3_g1_calib.
Require Import planb4_g1_ab_def.
Require Import planb4_sl4_skeleton.
Require Import planb4_g1_calibwin_b1.
Require Import planb4_g1_calibwin_b2.
Require Import sl4_d3_growth_anchor.
Require Import sl4_d4_denom_anchors.
Require Import sl4_d4_denom_skeleton.
Require Import sl4_w2_growth_anchor.

Open Scope Z_scope.

(* ============================================================ *)
(* Section 0. Carrier bridge: the truth-carrying identity face  *)
(*            Id (of S01_BaseRing) read out into the skeleton   *)
(*            face sl4_Id, by the single-constructor match;     *)
(*            consumed only at concrete use sites below.        *)
(* ============================================================ *)

Definition idT_leib {A : Set} {x y : A} (p : Id x y) : sl4_Id x y :=
  match p in Id _ y' return sl4_Id x y' with
  | id_refl => sl4_id_refl
  end.

(* ============================================================ *)
(* Section 1. Point anchors n = 13..18 for the reduced          *)
(*            denominator bound (Set-carried sl4_ZleT form;     *)
(*            bite transfer through pb4win_leib, the ab_def     *)
(*            Qred chains never evaluated).                     *)
(* ============================================================ *)

Example planb4_sl4_d4_denom_anchor_13 :
  sl4_ZleT (2 ^ ((Z.of_nat 13 * 5 - 1) / 2))
           (planb4_sl4_denom_reduced 13).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_13)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_13)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_denom_anchor_14 :
  sl4_ZleT (2 ^ ((Z.of_nat 14 * 5 - 1) / 2))
           (planb4_sl4_denom_reduced 14).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_14)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_14)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_denom_anchor_15 :
  sl4_ZleT (2 ^ ((Z.of_nat 15 * 5 - 1) / 2))
           (planb4_sl4_denom_reduced 15).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_15)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_15)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_denom_anchor_16 :
  sl4_ZleT (2 ^ ((Z.of_nat 16 * 5 - 1) / 2))
           (planb4_sl4_denom_reduced 16).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_16)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_16)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_denom_anchor_17 :
  sl4_ZleT (2 ^ ((Z.of_nat 17 * 5 - 1) / 2))
           (planb4_sl4_denom_reduced 17).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_17)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_17)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_denom_anchor_18 :
  sl4_ZleT (2 ^ ((Z.of_nat 18 * 5 - 1) / 2))
           (planb4_sl4_denom_reduced 18).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_18)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_18)).
  vm_compute.
  exact sl4_id_refl.
Defined.

(* ============================================================ *)
(* Section 2. The full direct window table over 1 <= n <= 18:   *)
(*            levels 1..12 consume the twelve anchors of        *)
(*            sl4_d4_denom_anchors by name; levels 13..18       *)
(*            consume Section 1; the window bounds sit on the   *)
(*            Set carrier NatLe and the two out-of-window       *)
(*            slices are arithmetic contradictions.             *)
(* ============================================================ *)

Example planb4_sl4_d4_denom_table_18 :
  forall n : nat, NatLe 1 n -> NatLe n 18 ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2))
             (planb4_sl4_denom_reduced n).
Proof.
  intros n H1 H2.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|]]]]]]]]]]]]]]]]]]].
  - exfalso. pose proof (NatLe_drop_le _ _ H1). lia.
  - apply planb4_sl4_d4_denom_anchor_1.
  - apply planb4_sl4_d4_denom_anchor_2.
  - apply planb4_sl4_d4_denom_anchor_3.
  - apply planb4_sl4_d4_denom_anchor_4.
  - apply planb4_sl4_d4_denom_anchor_5.
  - apply planb4_sl4_d4_denom_anchor_6.
  - apply planb4_sl4_d4_denom_anchor_7.
  - apply planb4_sl4_d4_denom_anchor_8.
  - apply planb4_sl4_d4_denom_anchor_9.
  - apply planb4_sl4_d4_denom_anchor_10.
  - apply planb4_sl4_d4_denom_anchor_11.
  - apply planb4_sl4_d4_denom_anchor_12.
  - apply planb4_sl4_d4_denom_anchor_13.
  - apply planb4_sl4_d4_denom_anchor_14.
  - apply planb4_sl4_d4_denom_anchor_15.
  - apply planb4_sl4_d4_denom_anchor_16.
  - apply planb4_sl4_d4_denom_anchor_17.
  - apply planb4_sl4_d4_denom_anchor_18.
  - exfalso. pose proof (NatLe_drop_le _ _ H2). lia.
Defined.

(* ============================================================ *)
(* Section 3. The reduction gcd account on the certified        *)
(*            domain.  The d4 reduction transfer needs, per n,  *)
(*            gcd(|A n|, |B n|) <= 2^((7n-11)/2).  Machine     *)
(*            truth over the frozen table: the pin holds for    *)
(*            n = 5..40 with growing margin and is overshoot    *)
(*            at n = 3 (gcd 2240 vs 32) and n = 4 (gcd 352 vs   *)
(*            256); both overshoot facts are minted below on    *)
(*            the decidable Id-of-boolean carrier, so the       *)
(*            via-accounts table starts at n = 5 and the n =    *)
(*            1..4 slices stay covered by the direct anchors.   *)
(* ============================================================ *)

(* pin overshoot at n = 3 (machine fact, decidable carrier). *)
Example planb4_sl4_d4_gcdub_3_pin_over :
  Id (Z.leb (Z.gcd (Z.abs (planb4_g1_A 3)) (Z.abs (planb4_g1_B 3)))
            (2 ^ ((Z.of_nat 3 * 7 - 11) / 2))) false.
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_3).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_3).
  vm_compute.
  exact id_refl.
Defined.

(* pin overshoot at n = 4 (machine fact, decidable carrier). *)
Example planb4_sl4_d4_gcdub_4_pin_over :
  Id (Z.leb (Z.gcd (Z.abs (planb4_g1_A 4)) (Z.abs (planb4_g1_B 4)))
            (2 ^ ((Z.of_nat 4 * 7 - 11) / 2))) false.
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_4).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_4).
  vm_compute.
  exact id_refl.
Defined.

Example planb4_sl4_d4_gcdub_5 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 5)) (Z.abs (planb4_g1_B 5)))
           (2 ^ ((Z.of_nat 5 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_5).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_5).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_6 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 6)) (Z.abs (planb4_g1_B 6)))
           (2 ^ ((Z.of_nat 6 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_6).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_6).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_7 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 7)) (Z.abs (planb4_g1_B 7)))
           (2 ^ ((Z.of_nat 7 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumA_7), (sl4_d4_qnumB_7).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_8 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 8)) (Z.abs (planb4_g1_B 8)))
           (2 ^ ((Z.of_nat 8 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumA_8), (sl4_d4_qnumB_8).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_9 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 9)) (Z.abs (planb4_g1_B 9)))
           (2 ^ ((Z.of_nat 9 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumA_9), (sl4_d4_qnumB_9).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_10 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 10)) (Z.abs (planb4_g1_B 10)))
           (2 ^ ((Z.of_nat 10 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumA_10), (sl4_d4_qnumB_10).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_11 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 11)) (Z.abs (planb4_g1_B 11)))
           (2 ^ ((Z.of_nat 11 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumA_11), (sl4_d4_qnumB_11).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_12 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 12)) (Z.abs (planb4_g1_B 12)))
           (2 ^ ((Z.of_nat 12 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumA_12), (sl4_d4_qnumB_12).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_13 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 13)) (Z.abs (planb4_g1_B 13)))
           (2 ^ ((Z.of_nat 13 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_13)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_13)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_14 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 14)) (Z.abs (planb4_g1_B 14)))
           (2 ^ ((Z.of_nat 14 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_14)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_14)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_15 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 15)) (Z.abs (planb4_g1_B 15)))
           (2 ^ ((Z.of_nat 15 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_15)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_15)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_16 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 16)) (Z.abs (planb4_g1_B 16)))
           (2 ^ ((Z.of_nat 16 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_16)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_16)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_17 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 17)) (Z.abs (planb4_g1_B 17)))
           (2 ^ ((Z.of_nat 17 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_17)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_17)).
  vm_compute.
  exact sl4_id_refl.
Defined.

Example planb4_sl4_d4_gcdub_18 :
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A 18)) (Z.abs (planb4_g1_B 18)))
           (2 ^ ((Z.of_nat 18 * 7 - 11) / 2)).
Proof.
  unfold planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Acal_18)).
  rewrite (proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_18)).
  vm_compute.
  exact sl4_id_refl.
Defined.

(* ============================================================ *)
(* Section 4. The via-accounts window table over 5 <= n <= 18:  *)
(*            the reduction skeleton route, with both per-n     *)
(*            accounts discharged (growth from the twelve       *)
(*            anchors of sl4_d3_growth_anchor and the six       *)
(*            anchors of sl4_w2_growth_anchor through the       *)
(*            Section 0 bridge; gcd from Section 3).  This      *)
(*            cross-checks the direct window table of Section 2 *)
(*            through the reduction machinery on the whole      *)
(*            shared domain.                                    *)
(* ============================================================ *)

Example planb4_sl4_d4_denom_via_accounts_table :
  forall n : nat, NatLe 5 n -> NatLe n 18 ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2))
             (planb4_sl4_denom_reduced n).
Proof.
  intros n H5 Hhi.
  assert (Hlow : (5 <= n)%nat) by (pose proof (NatLe_drop_le _ _ H5); lia).
  assert (Hn3 : sl4_NatLeT 3 n).
  { unfold sl4_NatLeT.
    assert (H32 : (3 <= n)%nat) by lia.
    exact (idT_leib (NatLe_lift 3 n H32)). }
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|]]]]]]]]]]]]]]]]]]].
  - exfalso. pose proof (NatLe_drop_le _ _ H5). lia.
  - exfalso. pose proof (NatLe_drop_le _ _ H5). lia.
  - exfalso. pose proof (NatLe_drop_le _ _ H5). lia.
  - exfalso. pose proof (NatLe_drop_le _ _ H5). lia.
  - exfalso. pose proof (NatLe_drop_le _ _ H5). lia.
  - exact (planb4_sl4_d4_denom_transfer 5 Hn3
             (idT_leib planb4_sl4_bgrow_5) planb4_sl4_d4_gcdub_5).
  - exact (planb4_sl4_d4_denom_transfer 6 Hn3
             (idT_leib planb4_sl4_bgrow_6) planb4_sl4_d4_gcdub_6).
  - exact (planb4_sl4_d4_denom_transfer 7 Hn3
             (idT_leib planb4_sl4_bgrow_7) planb4_sl4_d4_gcdub_7).
  - exact (planb4_sl4_d4_denom_transfer 8 Hn3
             (idT_leib planb4_sl4_bgrow_8) planb4_sl4_d4_gcdub_8).
  - exact (planb4_sl4_d4_denom_transfer 9 Hn3
             (idT_leib planb4_sl4_bgrow_9) planb4_sl4_d4_gcdub_9).
  - exact (planb4_sl4_d4_denom_transfer 10 Hn3
             (idT_leib planb4_sl4_bgrow_10) planb4_sl4_d4_gcdub_10).
  - exact (planb4_sl4_d4_denom_transfer 11 Hn3
             (idT_leib planb4_sl4_bgrow_11) planb4_sl4_d4_gcdub_11).
  - exact (planb4_sl4_d4_denom_transfer 12 Hn3
             (idT_leib planb4_sl4_bgrow_12) planb4_sl4_d4_gcdub_12).
  - exact (planb4_sl4_d4_denom_transfer 13 Hn3
             (idT_leib planb4_sl4_bgrow_13) planb4_sl4_d4_gcdub_13).
  - exact (planb4_sl4_d4_denom_transfer 14 Hn3
             (idT_leib planb4_sl4_bgrow_14) planb4_sl4_d4_gcdub_14).
  - exact (planb4_sl4_d4_denom_transfer 15 Hn3
             (idT_leib planb4_sl4_bgrow_15) planb4_sl4_d4_gcdub_15).
  - exact (planb4_sl4_d4_denom_transfer 16 Hn3
             (idT_leib planb4_sl4_bgrow_16) planb4_sl4_d4_gcdub_16).
  - exact (planb4_sl4_d4_denom_transfer 17 Hn3
             (idT_leib planb4_sl4_bgrow_17) planb4_sl4_d4_gcdub_17).
  - exact (planb4_sl4_d4_denom_transfer 18 Hn3
             (idT_leib planb4_sl4_bgrow_18) planb4_sl4_d4_gcdub_18).
  - exfalso. pose proof (NatLe_drop_le _ _ Hhi). lia.
Defined.

(* ============================================================ *)
(* Section 5. Born-face consumption, honest scope.  The         *)
(*            forall-n body is NOT claimed here.  The born face *)
(*            below is re-typechecked by name (skeleton         *)
(*            section 4); the machine-certified domain is the   *)
(*            window 1..18 (direct) plus the reduction route on *)
(*            5..18; the forall-n proof needs the general-n     *)
(*            growth account and a forall-n gcd upper bound     *)
(*            over the N2c chain, both outside this file's      *)
(*            reach.                                            *)
(* ============================================================ *)

Check planb4_sl4_denom_bound.

(* ============================================================ *)
(* Section 6. Assumption audit: one line per statement face.    *)
(* ============================================================ *)

Print Assumptions planb4_sl4_d4_denom_anchor_13.
Print Assumptions planb4_sl4_d4_denom_anchor_14.
Print Assumptions planb4_sl4_d4_denom_anchor_15.
Print Assumptions planb4_sl4_d4_denom_anchor_16.
Print Assumptions planb4_sl4_d4_denom_anchor_17.
Print Assumptions planb4_sl4_d4_denom_anchor_18.
Print Assumptions planb4_sl4_d4_denom_table_18.
Print Assumptions planb4_sl4_d4_gcdub_3_pin_over.
Print Assumptions planb4_sl4_d4_gcdub_4_pin_over.
Print Assumptions planb4_sl4_d4_gcdub_5.
Print Assumptions planb4_sl4_d4_gcdub_6.
Print Assumptions planb4_sl4_d4_gcdub_7.
Print Assumptions planb4_sl4_d4_gcdub_8.
Print Assumptions planb4_sl4_d4_gcdub_9.
Print Assumptions planb4_sl4_d4_gcdub_10.
Print Assumptions planb4_sl4_d4_gcdub_11.
Print Assumptions planb4_sl4_d4_gcdub_12.
Print Assumptions planb4_sl4_d4_gcdub_13.
Print Assumptions planb4_sl4_d4_gcdub_14.
Print Assumptions planb4_sl4_d4_gcdub_15.
Print Assumptions planb4_sl4_d4_gcdub_16.
Print Assumptions planb4_sl4_d4_gcdub_17.
Print Assumptions planb4_sl4_d4_gcdub_18.
Print Assumptions planb4_sl4_d4_denom_via_accounts_table.
Print Assumptions idT_leib.

(* ===== end of the denominator window extension and gcd account ===== *)
