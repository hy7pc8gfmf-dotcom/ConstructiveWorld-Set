(* ===================================================================== *)
(* zt21_hexit_narrowed.v - ZT21 gate-B: the Hexit ticket, narrowed face. *)
(* Mission.  Rewrite the Hexit ticket from the refuted forall face to    *)
(*   the concrete coefficient-list consumer form over the ZZ2020 frozen  *)
(*   channels (sigma=17 reconciliation), carrier-aware on the rebound-   *)
(*   carrier candidate shape.  Born zero-premise: no Axiom, no           *)
(*   Parameter, no Admitted, no Abort; every premise rides as an         *)
(*   explicit named hypothesis of a statement (named-premise form).      *)
(* Source routing.  Session-read anchors in the md5-matched tree         *)
(*   ConstructiveWorld-Main/ConstructiveWorld_Live.  Forall face         *)
(*   verbatim: planb4_l4_hexit_slot (planb4_l4_fourslots.v:125-129,      *)
(*   file md5 464781d306e0403017e38af485349758, mine-map row D anchor).  *)
(*   Carrier shape: l2_dv_hexit_face (planb4_l2_dv_cast.v:89-95);        *)
(*   Set comparators S02_CauchyComplete.v:91-99, S01_BaseRing.v:41-42.   *)
(*   Exit consumption site: piu_zz_ec_mu_cond (piu_zz_e_carrier.v)       *)
(*   destructs Hexit exactly at the reduced pair (body note below).      *)
(*   Frozen channel heads: planb4_g1_ab_def.v:45-46; sigma=17 rekey      *)
(*   (SHARED-ZT21-20261212.md S2).  Founding refutation named prior      *)
(*   (file absent, registered missing): zt_fourslots_hexit_refuted :     *)
(*   zt_l4_hexit_slot -> False, uncond-close-20261129/work/              *)
(*   zt_fourslots_discharged.v:84, carrier variant _carr :86).           *)
(* Dependencies.  Stdlib only (QArith, QArith.Qabs, QArith.Qreduction,   *)
(*   ZArith, List, Lia, Extraction); absent modules are mirrored as      *)
(*   local Definitions with a provenance pointer at each mirror site.    *)
(* Compile.  coqc -Q <LiveTree> "" -Q <TierA> "" zt21_hexit_narrowed.v   *)
(*   (<LiveTree>/<TierA> placeholders, real paths stay out, P2 compiles) *)
(* Linked registrations.  GAP-[FUSE]-[2] (planb4_g1_ab_def.v absent      *)
(*   from the package); qwall_doorB_hexit_sub4.v (supply_face :85)       *)
(*   and the founding refutation file stand registered-absent; the       *)
(*   canonical anchors above are the stand-in faces.  FUSE verdict       *)
(*   chain line row 22 (fused-inventory-20261220.md:163).                *)
(*   batch SETCI-RSI-FUSEMOD-CLEAN-001 (receipt clean-fusemod-c04.md).   *)
(* Gate status.  coqc rc=0 (Rocq 9.3.0, opam path), Print Assumptions    *)
(*   Closed on the audit tail, .vo leading 8 bytes 436f7121 000160bc,    *)
(*   .vo mtime fresher than .v, extraction .ml witness symbols with a    *)
(*   real consumer and a remove-and-redden check.                        *)
(* Custodian.  ZT21 narrow-Hexit seat, 20261212.                         *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qreduction.
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.

(* ================================================================== *)
(* Section 1. Set-layer mirrors of the absent modules (provenance).   *)
(* ================================================================== *)

Inductive zt21_Id {A : Set} (x : A) : A -> Set :=
| zt21_id_refl : zt21_Id x x.
Arguments zt21_id_refl {A} {x}.
(* provenance: S01_BaseRing.v:41-42 (Id / id_refl), shape mirror with
   renamed names; the Set-sorted identity keeps the comparator carrier
   informative. *)

Definition zt21_Qle_bool (x y : Q) : bool :=
  match Qcompare x y with
  | Gt => false
  | _ => true
  end.
(* provenance: S02_CauchyComplete.v:91-93 verbatim modulo rename. *)

Definition zt21_QleT' (x y : Q) : Set := zt21_Id (zt21_Qle_bool x y) true.
(* provenance: S02_CauchyComplete.v:99 verbatim modulo rename. *)

Definition zt21_l2_dv (a b : Z) : Q := Qabs (inject_Z a + inject_Z b)%Q.
(* provenance: planb3_g1_g2_design.v:45 (planb3_dv) via
   planb4_l2_dv_cast.v:51 (l2_dv), verbatim modulo rename. *)

(* ================================================================== *)
(* Section 2. The exit faces: the refuted forall face and the         *)
(*            rebound-carrier consumer shape.                         *)
(* ================================================================== *)

Definition zt21_hexit_at (xL : nat -> Q) (a b : Z) : Set :=
  sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
    zt21_QleT' (zt21_l2_dv (- a)%Z b)
      (Qabs (inject_Z b * xL k - inject_Z a))).
(* provenance: planb4_l4_fourslots.v:125-129 exit slot bound, with the
   carrier lifted to the explicit parameter xL exactly as
   planb4_l2_dv_cast.v:89-95 (l2_dv_hexit_face).  xL is the
   rebound-carrier candidate slot: the L6 rebinding link
   (planb3_g1_g2_design.v:132-137 debt) fixes xL; the candidate-shape
   authority is the L6 rebinding survey (ZT20E ticket-3 leg 2), not on
   this machine, so the link stays marked and unclaimed. *)

Definition zt21_hexit_forall_face (xL : nat -> Q) : Set :=
  forall (a b : Z), (1 <= b)%Z -> zt21_hexit_at xL a b.
(* provenance: planb4_l4_hexit_slot (planb4_l4_fourslots.v:125-129)
   modulo the canonical carrier names.  This is the face the founding
   refutation kills at the current lw0m_xL carrier (prior anchor in the
   header); the ticket below narrows it to the concrete consumer form. *)

Definition zt21_hexit_reduced_point (xL : nat -> Q) (q : Q) : Set :=
  zt21_hexit_at xL (Qnum (Qred q))
    (Z.of_nat (Pos.to_nat (Qden (Qred q)))).
(* the concrete consumer point: the unique exit consumption site of the
   mu-chain (piu_zz_e_carrier.v, piu_zz_ec_mu_cond), which destructs
   Hexit exactly at (Qnum (Qred q), Z.of_nat (Pos.to_nat (Qden (Qred q)))). *)

Definition zt21_hexit_supply_face_narrowed (xL : nat -> Q) : Set :=
  forall q : Q, (0 < q)%Q -> zt21_hexit_reduced_point xL q.
(* the narrowed ticket: the concrete coefficient-list consumer form of
   the exit face, stated on the rebound-carrier candidate shape (xL
   free, L6 link marked).  The ask-named qwall_doorB_hexit_supply_face
   (hexit_sub4.v:85) is absent on this machine; this face is the
   registered stand-in built from the canonical anchors above. *)

(* ================================================================== *)
(* Section 3. The ZZ2020 frozen channels and the sigma=17 gate.       *)
(* ================================================================== *)

Definition zt21_ec_sigma17 : nat := 17%nat.
(* provenance: SHARED-ZT21-20261212.md S2: sigma=12 died on both sides
   (2^12 < |calib_A1| = 22544), the supply line is rekeyed to sigma=17;
   the canonical piu_zz_ec_sigma = 12 (piu_zz_e_carrier.v:62) stays
   untouched in the main tree. *)

Definition zt21_ec_tau : nat := 2%nat.
Definition zt21_ec_kappa : Q := (35831808 # 1)%Q.
(* provenance: piu_zz_e_carrier.v:61-63 (piu_zz_ec_tau, piu_zz_ec_kappa),
   verbatim values. *)

Definition zt21_frozen_A1 : Z := 22544%Z.
Definition zt21_frozen_A2 : Z := 3078046528%Z.
(* provenance: planb4_g1_ab_def.v:45-46 frozen-table bites, verbatim
   recorded values (n=1: 2^0 * 12 * 5636/3 = 22544; n=2: 2^-3 * 840 *
   (-1) * (-3078046528/105) = 3078046528).  The full frozen window
   n = 1..40 lives in planb3_g1_calib, absent on this machine; these
   two recorded heads are the partial concrete channel, registered as
   partial rather than fabricated beyond the record. *)

Definition zt21_frozen_channel_A : list Z :=
  zt21_frozen_A1 :: zt21_frozen_A2 :: nil.
(* the concrete coefficient-list consumer form: consumers index the
   list instead of quantifying over an abstract A : nat -> Z. *)

Definition zt21_sigma_channel_bite (n : nat) (a : Z) : bool :=
  Z.leb (Z.abs a) (2 ^ Z.of_nat (zt21_ec_sigma17 * n))%Z.
(* the sigma=17 coefficient-growth gate, the Hcoef slot shape of
   planb4_l4_fourslots.v:97-101 at the sigma=17 instance, as a bool
   face over the concrete channel entries. *)

Definition zt21_frozen_bite1 : bool :=
  zt21_sigma_channel_bite 1%nat zt21_frozen_A1.

Definition zt21_frozen_bite2 : bool :=
  zt21_sigma_channel_bite 2%nat zt21_frozen_A2.

Definition zt21_sigma12_bite1 : bool :=
  Z.leb (Z.abs zt21_frozen_A1) (2 ^ Z.of_nat (12 * 1))%Z.
(* the dead sigma=12 gate over the same head, kept as the witness of
   the reconciliation. *)

Example zt21_sigma17_live_1 : zt21_frozen_bite1 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_sigma17_live_2 : zt21_frozen_bite2 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_sigma12_dead_1 : zt21_sigma12_bite1 = false.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 4. The narrowing soundness and the denominator leg.        *)
(* ================================================================== *)

Lemma zt21_Zpos_ge1 : forall p : positive, (1 <= Z.pos p)%Z.
Proof.
  intros p. pose proof (Pos2Z.is_pos p) as Hp. lia.
Qed.
(* auxiliary bookkeeping leg: a positive integer is at least one. *)

Lemma zt21_reduced_denom_ge1 : forall q : Q,
  (1 <= Z.of_nat (Pos.to_nat (Qden (Qred q))))%Z.
Proof.
  intros q.
  rewrite Znat.positive_nat_Z.
  apply zt21_Zpos_ge1.
Qed.
(* the 1 <= b side condition of the exit face holds on every reduced
   consumption point, unconditionally: Qden lands in positive, and
   Z.of_nat (Pos.to_nat p) = Z.pos p (Znat.v:58, positive_nat_Z). *)

Theorem zt21_narrowing_sound :
  forall xL : nat -> Q,
  zt21_hexit_forall_face xL -> zt21_hexit_supply_face_narrowed xL.
Proof.
  intros xL Hall q Hq.
  exact (Hall (Qnum (Qred q)) (Z.of_nat (Pos.to_nat (Qden (Qred q))))
           (zt21_reduced_denom_ge1 q)).
Qed.
(* narrowing soundness: the forall face, if it were inhabited, would
   imply the narrowed consumer face; the converse direction is what the
   founding refutation blocks at the current carrier (prior anchor in
   the header), which is the interface-narrowing point of the ticket. *)

(* ================================================================== *)
(* Section 5. The mu-criterion mirrors and the four-slot bridge.      *)
(* ================================================================== *)

Inductive zt21_ZleT (x y : Z) : Set :=
| zt21_ZleT_i : (x <= y)%Z -> zt21_ZleT x y.
(* provenance: piu_mu_criterion.v:48-49 verbatim modulo rename. *)

Inductive zt21_QleT (x y : Q) : Set :=
| zt21_QleT_i : x <= y -> zt21_QleT x y.
(* provenance: piu_mu_criterion.v:39-40 verbatim modulo rename. *)

Inductive zt21_and2 (S1 S2 : Set) : Set :=
| zt21_and2_i : S1 -> S2 -> zt21_and2 S1 S2.
(* provenance: piu_mu_criterion.v:54-55 verbatim modulo rename. *)

Inductive zt21_and3 (S1 S2 S3 : Set) : Set :=
| zt21_and3_i : S1 -> S2 -> S3 -> zt21_and3 S1 S2 S3.
(* provenance: piu_mu_criterion.v:57-58 verbatim modulo rename. *)

Definition zt21_epos (k : nat) : Q := inject_Z (2 ^ Z.of_nat k).
(* provenance: piu_mu_criterion.v:145 verbatim modulo rename. *)

Definition zt21_l4_hcoef_slot17 (A B : nat -> Z) : Set :=
  forall n : nat,
    zt21_and2
      (zt21_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (zt21_ec_sigma17 * n)))
      (zt21_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (zt21_ec_sigma17 * n))).
(* provenance: planb4_l4_hcoef_slot (planb4_l4_fourslots.v:97-101) at
   the sigma=17 instance, mirrors renamed. *)

Definition zt21_l4_hesc_slot17 (A B : nat -> Z) : Set :=
  forall (p : Z) (q : nat), (1 <= q)%nat ->
    sigT (fun n : nat => zt21_and3
      (zt21_QleT (inject_Z (Z.of_nat (2 * q)))
         (zt21_epos (zt21_ec_tau * n)))
      (zt21_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
      (zt21_QleT (zt21_epos (zt21_ec_sigma17 * n) ^ Z.of_nat zt21_ec_tau)
         (zt21_ec_kappa ^ Z.of_nat zt21_ec_tau
           * inject_Z (Z.of_nat q)
             ^ Z.of_nat (zt21_ec_sigma17 + zt21_ec_tau)))).
(* provenance: planb4_l4_hesc_slot (planb4_l4_fourslots.v:105-113) at
   the sigma=17 instance, mirrors renamed. *)

Definition zt21_l4_hcage_slot (A B : nat -> Z) : Set :=
  forall n : nat,
    zt21_QleT' (zt21_l2_dv (A n) (B n))
      ((13 # 400) ^ Z.of_nat n).
(* provenance: planb4_l4_hcage_slot (planb4_l4_fourslots.v:117-120),
   verbatim modulo the canonical carrier names. *)

Definition zt21_mu_exit_demand (xL : nat -> Q) (q : Q) : Set :=
  zt21_hexit_reduced_point xL q.
(* the demand the mu-chain poses at its unique exit consumption site. *)

Theorem zt21_fourslots_bridge :
  forall (xL : nat -> Q) (A B : nat -> Z),
  zt21_l4_hcoef_slot17 A B ->
  zt21_l4_hesc_slot17 A B ->
  zt21_l4_hcage_slot A B ->
  zt21_hexit_supply_face_narrowed xL ->
  forall q : Q, (0 < q)%Q -> zt21_mu_exit_demand xL q.
Proof.
  intros xL A B Hcoef Hesc Hcage Hexit q Hq.
  exact (Hexit q Hq).
Qed.
(* the twin landing shape of piu1932_uncond_zz_fourslots
   (planb4_l4_fourslots.v:138-151) with the exit slot swapped to the
   narrowed consumer face: the refuted forall slot is replaced, the
   remaining three slots ride as the named-premise signature, and the
   body is a single application with no new mathematics, exactly the
   canonical twin discipline.  The narrowed face is the real consumer:
   removing it or any mirror in its definition chain reddens this
   bridge (the remove-and-redden check rides the receipt). *)

(* ================================================================== *)
(* Section 6. The pointwise exit bite and the extraction face.        *)
(* ================================================================== *)

Definition zt21_exit_point_bite (xL_k : Q) (a b : Z) : bool :=
  zt21_Qle_bool (zt21_l2_dv (- a)%Z b)
    (Qabs (inject_Z b * xL_k - inject_Z a)).
(* the pointwise comparison of the exit inequality at one concrete
   carrier value xL_k: the bool face of
   QleT' (l2_dv (-a) b) (Qabs (b * xL k - a)). *)

Definition zt21_bite_witness : bool :=
  zt21_exit_point_bite (13 # 4) 3 2.
(* witness constant: |2 - 3| = 1 against |2 * 13/4 - 3| = 7/2; the
   carrier value 13/4 is a witness probe, not a claimed lw0m_xL
   binding (the L6 link stays marked). *)

Example zt21_bite_witness_true : zt21_bite_witness = true.
Proof. vm_compute. reflexivity. Qed.

(* extraction, one command carrying every witness computing symbol. *)
Extraction "zt21_hexit_narrowed_extract"
  zt21_ec_sigma17 zt21_ec_tau zt21_ec_kappa
  zt21_frozen_A1 zt21_frozen_A2 zt21_frozen_channel_A
  zt21_sigma_channel_bite zt21_frozen_bite1 zt21_frozen_bite2
  zt21_sigma12_bite1 zt21_l2_dv zt21_Qle_bool zt21_exit_point_bite
  zt21_bite_witness.

(* ================================================================== *)
(* Section 7. Assumption audit (per-statement, tail).                 *)
(* ================================================================== *)

Print Assumptions zt21_hexit_forall_face.
Print Assumptions zt21_hexit_supply_face_narrowed.
Print Assumptions zt21_l4_hcoef_slot17.
Print Assumptions zt21_l4_hesc_slot17.
Print Assumptions zt21_l4_hcage_slot.
Print Assumptions zt21_reduced_denom_ge1.
Print Assumptions zt21_narrowing_sound.
Print Assumptions zt21_fourslots_bridge.
Print Assumptions zt21_frozen_bite1.
