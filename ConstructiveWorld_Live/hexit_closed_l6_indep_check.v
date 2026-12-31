(* ========================================================================= *)
(* Module   : M1 exit-seat cast: the founding refutation machine-pin for the *)
(*            Hexit bridge under the canonical carrier.                      *)
(* Mission. The Hexit bridge obligation under the canonical carrier is dead, *)
(*            and this file pins the death in the kernel.  The verbatim exit *)
(*            slot face planb4_l4_hexit_slot (planb4_l4_fourslots.v:80-84)   *)
(*            is refuted at the coordinate (a, b) = (3, 1) for every k, and  *)
(*            the narrowed consumer face zt21_hexit_supply_face_narrowed is  *)
(*            refuted at the reduced point q = 3/1 under the same carrier    *)
(*            lw0m_xL = lp_four * lp_odd (LW0MLicBridge.v:64).  The squeeze  *)
(*            bounds 8/3 <= lw0m_xL k and lw0m_xL k < 4 hold for all k from  *)
(*            in-tree Leibniz faces (sc_lp_odd_chain, sc_lp_odd_le_s2,       *)
(*            sc_lp_s2_margin), so the distance |lw0m_xL k - 3| stays below  *)
(*            1 while the carrier value l2_dv (-3) 1 equals 2; the slot      *)
(*            instance at (3, 1) is therefore empty for all k.  The positive *)
(*            bridge under a rebound carrier and rebound anchor stays open:  *)
(*            GAP-[M1]-[1] rebind, GAP-[M1]-[2] general-N bracket face,      *)
(*            GAP-[M1]-[3] exitpin 13a full wall; GAP-[M1]-[4] comparator    *)
(*            migration is partially delivered here (Section 4).            *)
(* Dependencies. Stdlib QArith.QArith, QArith.Qabs, QArith.Qreduction,       *)
(*            ZArith, Arith.Arith, Lia, Lqa; S02_CauchyComplete (Qle_bool,   *)
(*            QleT', QltT, QeqT and the two-way converter lemmas);           *)
(*            S10_KVQuantTrig (lp_odd, sc_lp_odd_chain, sc_lp_odd_le_s2,     *)
(*            sc_lp_s2_margin); LW0MLicBridge (lw0m_xL); zt21_hexit_narrowed *)
(*            (narrowed exit faces and mirror comparators);                  *)
(*            planb4_l2_dv_cast (l2_dv); planb3_g1_g2_design (planb3_dv,     *)
(*            the carrier map behind l2_dv, imported for the Section-4       *)
(*            unfold); planb4_l4_fourslots (the verbatim                     *)
(*            exit slot face).                                              *)
(* Constructivity. Zero axioms, zero admits, zero parameters, zero Print     *)
(*            blocks.  Statement faces are Set-carried (QleT', QltT, QeqT,   *)
(*            bool bites).  The two arrow-to-False theorems carry the        *)
(*            registered founding-refutation shape (slot -> False, the      *)
(*            named prior recorded at zt21_hexit_narrowed.v:19-21, prior     *)
(*            file registered absent), and the boolean redness bites carry  *)
(*            the landed-mirror shape of uncond_close.v:86-97 and            *)
(*            zt21_hexit_narrowed.v:149-156; these are the two declared      *)
(*            landed-mirror Prop faces of this file.  Every proof ends in   *)
(*            Qed.                                                          *)
(* Build. No compile in this seat: the file lands in the M1 clean lane and   *)
(*            the P2 battery compiles it (coqc 9.3, -Q <sandbox> "", dep    *)
(*            closure staged from the Live tree, per-piece cap 900 s) with  *)
(*            the grouped coqchk audit.  Compile status at cast time: not   *)
(*            run, reported honestly.                                       *)
(* References. planb4_l4_fourslots.v:80-84 (verbatim slot face) and :94-129  *)
(*            (carrier-swap mirror precedents); piu_zz_e_carrier.v:669-672  *)
(*            (EC Hexit premise) and :730 (the single consumption site);    *)
(*            planb3_g1_g2_design.v:45 (planb3_dv = |a + b|) and :139-143   *)
(*            (anchor-parametric rebind target face); planb4_l2_dv_cast.v:39*)
(*            (cast) and :77-83 (exit-mirror debt face); zt21_hexit_narrowed*)
(*            .v:71-98 (narrowed faces), :19-21 and :85-88 (founding        *)
(*            refutation prior, registered absent), :265-279 (bite          *)
(*            precedent); LW0MLicBridge.v:64 (carrier binding), :73 and :97 *)
(*            (convergence-only supply faces); S10_KVQuantTrig.v:2703-2709  *)
(*            (lp_odd definition), :2750 (monotone chain), :2864 (13/15     *)
(*            cap), :2897 (4 * 13/15 < 4); uncond_close.v:47-60 (six-seat  *)
(*            assembly), :86-97 (redness bite precedent);                   *)
(*            planb1_hcage_zerotouch_prescription.v:47-58 and :80-81        *)
(*            (sigma = 18 pin, referenced only); piu_zz_n2c_sigma_assembly  *)
(*            .v:163-215 (kappa and c0 anchors, referenced only); batch     *)
(*            SETCI-RSI-M1-HCOEFHEXIT-001.                                  *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qreduction.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Lqa.
Require Import S02_CauchyComplete.
Require Import S10_KVQuantTrig.
Require Import LW0MLicBridge.
Require Import zt21_hexit_narrowed.
Require Import planb4_l2_dv_cast.
Require Import planb3_g1_g2_design.
Require Import planb4_l4_fourslots.

(* ================================================================== *)
(* Section 1. The all-k squeeze bounds on the canonical carrier.       *)
(*   lw0m_xL k = lp_four * lp_odd k; lp_odd is monotone from the       *)
(*   concrete head 2/3 and capped at 13/15 for every index, so the     *)
(*   carrier stays inside [8/3, 4) for all k.                          *)
(* ================================================================== *)

Lemma hexit_lp_odd_zero : lp_odd 0%nat == (2 # 3)%Q.
Proof.
  unfold lp_odd, lp_pair, lp_a. unfold Qeq. simpl. lia.
Qed.

Lemma hexit_lw0m_lower : forall k : nat, QleT' (8 # 3)%Q (lw0m_xL k).
Proof.
  intro k. apply Qle_to_QleT'.
  unfold lw0m_xL.
  pose proof (QleT'_to_Qle _ _ (sc_lp_odd_chain 0%nat k (Nat.le_0_l k))) as Hc.
  rewrite hexit_lp_odd_zero in Hc.
  unfold lp_four. lra.
Qed.

Lemma hexit_lw0m_upper : forall k : nat, QltT (lw0m_xL k) 4.
Proof.
  intro k. apply Qlt_to_QltT.
  pose proof (QltT_to_Qlt _ _ sc_lp_s2_margin) as H2.
  pose proof (QleT'_to_Qle _ _ (sc_lp_odd_le_s2 k)) as H1.
  unfold lw0m_xL, lp_four in *. lra.
Qed.

(* ================================================================== *)
(* Section 2. The all-k distance bound against the slot carrier value. *)
(*   The slot compares l2_dv (-3) 1 = |(-3) + 1| = 2 against           *)
(*   |1 * lw0m_xL k - 3|; the squeeze above keeps that distance below  *)
(*   1, hence below 2, for every k.  Set-carried QltT face.            *)
(* ================================================================== *)

Lemma hexit_lw0m_dist_ltT : forall k : nat,
  QltT (Qabs (inject_Z 1 * lw0m_xL k - inject_Z 3)) (2 # 1)%Q.
Proof.
  intro k. apply Qlt_to_QltT.
  rewrite Qabs_diff_Qlt_condition.
  unfold inject_Z.
  pose proof (QleT'_to_Qle _ _ (hexit_lw0m_lower k)) as H1.
  pose proof (QltT_to_Qlt _ _ (hexit_lw0m_upper k)) as H2.
  lra.
Qed.

(* ================================================================== *)
(* Section 3. The boolean bite probes at the death coordinate.         *)
(*   The bite is the bool face of the slot comparison at (a, b) =      *)
(*   (3, 1) (precedent zt21_exit_point_bite, zt21_hexit_narrowed.v:    *)
(*   265-279).  It computes to false at k = 0 already: the carrier     *)
(*   head is 8/3, the distance is 1/3, the bound is 2.                 *)
(* ================================================================== *)

Definition hexit_lw0m_bite (k : nat) : bool :=
  Qle_bool (l2_dv (-3)%Z 1%Z)
    (Qabs (inject_Z 1 * lw0m_xL k - inject_Z 3)).

Example hexit_lw0m_bite_0 : hexit_lw0m_bite 0%nat = false.
Proof. vm_compute. reflexivity. Qed.

Example hexit_lw0m_bite_1 : hexit_lw0m_bite 1%nat = false.
Proof. vm_compute. reflexivity. Qed.

Example hexit_lw0m_bite_3 : hexit_lw0m_bite 3%nat = false.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 4. Comparator migration (GAP-[M1]-[4], partial delivery).   *)
(*   The zt21 mirrored comparator converts to the Prop order exactly   *)
(*   the way the S02 comparator does; the two concrete carrier         *)
(*   evaluations at the death coordinate close as QeqT faces.          *)
(* ================================================================== *)

Lemma hexit_zt21_QleT'_to_Qle : forall x y : Q, zt21_QleT' x y -> Qle x y.
Proof.
  intros x y H.
  unfold zt21_QleT' in H.
  unfold zt21_Qle_bool, Qcompare in H.
  unfold Qle.
  change ((Qnum x * QDen y ?= Qnum y * QDen x)%Z <> Gt).
  destruct (Qnum x * QDen y ?= Qnum y * QDen x)%Z eqn:E; simpl in H;
    try (inversion H); try (intro Hc; inversion Hc).
Qed.

Lemma hexit_l2_dv_3_1 : QeqT (l2_dv (-3)%Z 1%Z) (2 # 1)%Q.
Proof.
  apply qeq_imp_qeqT.
  unfold l2_dv, planb3_dv, inject_Z, Qplus, Qabs, Qeq.
  cbn. f_equal; f_equal; lia.
Qed.

Lemma hexit_zt21_l2_dv_3_1 : QeqT (zt21_l2_dv (-3)%Z 1%Z) (2 # 1)%Q.
Proof.
  apply qeq_imp_qeqT.
  unfold zt21_l2_dv, inject_Z, Qplus, Qabs, Qeq.
  cbn. f_equal; f_equal; lia.
Qed.

(* ================================================================== *)
(* Section 5. The obligation face and the death theorems.              *)
(*   The obligation statement of this seat is the narrowed consumer    *)
(*   bridge over the rebound-candidate carrier parameter xL (Set-      *)
(*   carried, GAP-[M1]-[1] target).  Under the canonical carrier it is *)
(*   refuted below.                                                   *)
(*   Sigma note: the exit slot face is sigma-free; the downstream      *)
(*   exponent chain moves with the pinning.  Three pinnings coexist:   *)
(*   sigma = 12 (piu_zz_e_carrier.v:56, canonical, witness-dead at     *)
(*   n = 1), sigma = 17 (zt21_hexit_narrowed.v:107, reconciliation),  *)
(*   sigma = 18 (planb1_hcage_zerotouch_prescription.v:48 and :58,    *)
(*   the ask pinning).  This file pins none of them; the death        *)
(*   theorems are independent of the pinning.                         *)
(* ================================================================== *)

Definition hexit_obligation_face (xL : nat -> Q) : Set :=
  zt21_hexit_supply_face_narrowed xL.

(* The founding refutation, machine-pinned: the verbatim slot face at  *)
(* planb4_l4_fourslots.v:80-84 carries lw0m_xL inside its body, and    *)
(* the instance at (3, 1) is empty for every witness K.  This closes   *)
(* the registered-absent prior in its own arrow-to-False shape.        *)
Theorem planb4_l4_hexit_slot_refuted : planb4_l4_hexit_slot -> False.
Proof.
  intros Hslot.
  destruct (Hslot 3%Z 1%Z (Z.le_refl 1)) as [K HK].
  pose proof (HK K%nat (Nat.le_refl K)) as Hbite.
  apply QleT'_to_Qle in Hbite.
  rewrite (qeqT_imp_qeq _ _ hexit_l2_dv_3_1) in Hbite.
  pose proof (QltT_to_Qlt _ _ (hexit_lw0m_dist_ltT K)) as Hd.
  lra.
Qed.

(* The mirrored comparator face dies at the same coordinate.          *)
Theorem zt21_hexit_at_lw0m_3_1_refuted : zt21_hexit_at lw0m_xL 3 1 -> False.
Proof.
  intros [K HK].
  pose proof (HK K%nat (Nat.le_refl K)) as Hbite.
  apply hexit_zt21_QleT'_to_Qle in Hbite.
  rewrite (qeqT_imp_qeq _ _ hexit_zt21_l2_dv_3_1) in Hbite.
  pose proof (QltT_to_Qlt _ _ (hexit_lw0m_dist_ltT K)) as Hd.
  lra.
Qed.

(* The reduced consumption point q = 3/1 reduces to the death          *)
(* coordinate (Qnum (Qred q) = 3, denominator one), so the narrowed    *)
(* consumer face is refuted at that point.                            *)
Theorem zt21_hexit_reduced_point_lw0m_3_refuted :
  zt21_hexit_reduced_point lw0m_xL (3 # 1)%Q -> False.
Proof.
  intro H.
  exact (zt21_hexit_at_lw0m_3_1_refuted H).
Qed.

(* The narrowed supply face under the canonical carrier is dead: one   *)
(* reduced point witness suffices.                                    *)
Theorem zt21_hexit_supply_face_narrowed_lw0m_refuted :
  zt21_hexit_supply_face_narrowed lw0m_xL -> False.
Proof.
  intros Hsup.
  apply zt21_hexit_reduced_point_lw0m_3_refuted.
  apply Hsup.
  unfold Qlt. simpl. lia.
Qed.

(* ================================================================== *)
(* Section 6. Explicit gap ledger (GAP-[M1]-[n]).                      *)
(* ================================================================== *)
(* GAP-[M1]-[1] (open; blocks every positive bridge face): the L6      *)
(*   rebind must move BOTH the carrier xL and the anchor.  The death   *)
(*   theorems above pin why the canonical carrier cannot serve at all: *)
(*   the slot instance at (3, 1) is empty for every k, and q = 3 is a  *)
(*   reduced consumption point of the mu-chain.  Rebind target face:   *)
(*   planb3_g2_hexit_face (planb3_g1_g2_design.v:139-143, anchor xpi   *)
(*   free); the debt markers sit at planb4_l2_dv_cast.v:66-81 and      *)
(*   zt21_hexit_narrowed.v:78-81 (marked and unclaimed).              *)
(* GAP-[M1]-[2] (open): the general-N odd/even bracket formula face    *)
(*   over the partial sums, the lower-bound engine.  The in-tree       *)
(*   supply is convergence-only (lw0m_tail_bounded_pi at               *)
(*   LW0MLicBridge.v:73 and lw0m_vanish_pi at :97); no rational        *)
(*   separation lower bound exists on the ladder side today.          *)
(* GAP-[M1]-[3] (open, T grade): the exitpin 13a full face, the open   *)
(*   main wall (GAP-[PI-NORM]-[13a]); only five half-face coordinates  *)
(*   are inhabited on the ladder side.  The universal bridge is at     *)
(*   least as hard as this wall; the route is coordinate-by-coordinate *)
(*   first, then universal.                                           *)
(* GAP-[M1]-[4] (partially delivered in Section 4): the zt21-to-S02    *)
(*   comparator migration lemma hexit_zt21_QleT'_to_Qle plus the two   *)
(*   concrete carrier evaluations; the ladder-side Z/nat/bool leg      *)
(*   stays open (the wave-5 ladder modules carry no Q-face words, so   *)
(*   nothing on that side consumes the slot comparators today).        *)
(* ================================================================== *)
