(* ========================================================================= *)
(* Module   : piu_zz_hcoef18_supply_face                                     *)
(* Batch    : SETCI-RSI-M5-ASSEMBLE-001, assembly seat 3 of 6 (Hcoef).       *)
(* Mission. Hcoef slot supply face for the M5 assembly twin: the unified    *)
(*          pin sigma = 18 (M4 casting piu_zz_sigma18_unified_pin) plus the *)
(*          bcoef parity exit (M4 casting piu_zz_bcoef_zz) supply the       *)
(*          coefficient-growth seat. Two legs, exactly as the M4 assembly   *)
(*          spec ordered. READY leg: the Z-typing half - the bcoef sequence *)
(*          carried as total Z faces piu_zz_bcoef_Z / piu_zz_bcoef_Zch,     *)
(*          aligned to piu_zz_bcoef for n >= 1 via the sigT witness of      *)
(*          piu_zz_bcoef_is_Z, with the n = 0 value 0 carried as the        *)
(*          namespace decision and the raw b_0 = 1/4 excluded from the      *)
(*          integers (no fallback). OPEN leg: the band body forall n,       *)
(*          |A n|, |B n| <= 2^(18 n) is supplied only as the explicit       *)
(*          premise face piu_zz_hcoef18_band - no closed form exists in    *)
(*          any casting; the supply theorem piu_zz_hcoef18_supply passes    *)
(*          the band premise into the consumption slot face                 *)
(*          piu_zz_hcoef18_slot pointwise, zero claim beyond the premise.   *)
(*          Upward-only band arithmetic at the unified pin: a pointwise     *)
(*          transfer from any smaller-exponent band (s <= t), the           *)
(*          canonical-slot 12 band and the zerotouch-template 17 band       *)
(*          feed the 18 slot, and no bridge feeds backward; the depth-2     *)
(*          shells (2^24+1 <= 37324672 <= 2^36) machine-bite the witness    *)
(*          that sits inside the 18 band and outside the 12 band.           *)
(* Build. coqc -q -Q <M5 clean> "" -Q <M4 casting sandbox> "" -Q <Live      *)
(*          root> "" piu_zz_hcoef18_supply_face.v (Rocq 9.3.0, cpu_guard    *)
(*          wrapped slow lane); battery_m5.py stages clean/ with the two    *)
(*          M4 castings and the Live-tree dependency fallback.              *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia; piu_mu_criterion           *)
(*          (piu_mu_ZleT/piu_mu_and2); planb1_hcage_zerotouch_prescription  *)
(*          (planb_b_hcoef17 template); piu_zz_sigma18_unified_pin          *)
(*          (unified pin, canonical-slot 12 census, upward-only band,       *)
(*          depth-2 shells); piu_zz_bcoef_zz (piu_zz_bcoef_is_Z sigT        *)
(*          witness, n0 pin and n0 non-Z gate). The two M4 castings are     *)
(*          staged from D:/M4casting-20270101/clean into the M5 clean       *)
(*          landing batch so the sandbox closure resolves them.             *)
(* References. planb4_l4_fourslots.v:52-56 (the verbatim Hcoef slot shape   *)
(*          re-pinned here from the canonical slot exponent to the unified  *)
(*          18; the fourslots slot stays where it stands, no direct         *)
(*          insertion); piu_zz_e_carrier.v:55-60 (canonical slot 12,        *)
(*          e-carrier side, not imported - value-level tie only);           *)
(*          sl3_d1_sigma_lift.v:103-105 (no downward bridge cast or         *)
(*          claimed); piu_zz_sigma_decay.v:87-91 (the pipe-A-2-0 = 37324672 *)
(*          tree pin the depth-2 shells cite; the tie stays at that tree    *)
(*          face); VERDICT-M4-20270101.md sections 5 and 7 (GAP key table,  *)
(*          M5 preconditions); ledger EXP-20270101-0024 (assembly spec,     *)
(*          seat 3 verdict: Z-typing READY, band body OPEN);                *)
(*          EXP-20261231-0074/0076, EXP-20270101-0004/0010/0017 (M4 batch). *)
(* Gap keys. GAP-[M5]-[2] (band body forall-n, the Hcoef body) is OPEN,     *)
(* carried as the explicit band premise; GAP-[M5]-[1] (M5 twin) and         *)
(* GAP-[M5]-[3] (Hesc) are sibling seats. Inherited open keys declared,     *)
(* not closed: GAP-[M4]-[2] (b-limb identity), GAP-[M4]-[3] (clearing       *)
(* closed form - without it the M4 ZZ pair has no cast integer instance     *)
(* to instantiate this slot at), GAP-[M4]-[7] (cd_clearing battery          *)
(* record), GAP-[M3C]-[8] (Hval forall-n), GAP-[M2C]-[3] (planb1 re-pin     *)
(* edit), and the n = 0 gate single-value adjudication: this face pins      *)
(* the decision value 0, the frozen-table choice, not the raw b_0.          *)
(* Constructivity. Every statement face is Set-carried (piu_mu_ZleT,        *)
(*          piu_mu_and2, sigT, qeqT, Empty_set); zero axioms, zero          *)
(*          hypotheses, zero admissions; every proof face ends in Qed;      *)
(*          vm_compute is confined to concrete numeric pins (n = 0 and      *)
(*          n = 1 band samples); no Reals, no classical logic.              *)
(* ========================================================================= *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.
Require Import piu_mu_criterion.
Require Import piu_zz_gauss_pair.
Require Import piu_zz_kernel_face_gd2p01.
Require Import planb1_hcage_zerotouch_prescription.
Require Import piu_zz_sigma18_unified_pin.
Require Import piu_zz_bcoef_zz.

(* ================================================================== *)
(* Section 1. The twin consumption face: the Hcoef slot at the        *)
(*            unified pin sigma = 18. Verbatim planb4_l4_hcoef_slot   *)
(*            shape (planb4_l4_fourslots.v:52-56) re-pinned from the  *)
(*            canonical slot exponent to piu_zz_sigma18_unified; the  *)
(*            12 slot stays where it stands - no direct insertion     *)
(*            (downward band ban, Section 3).                         *)
(* ================================================================== *)

Definition piu_zz_hcoef18_slot (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (piu_zz_sigma18_unified * n)))
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (piu_zz_sigma18_unified * n))).

(* The supply premise face: what seat 3 must be GIVEN. Its body is    *)
(* GAP-[M5]-[2], open - no casting carries the forall-n band; the     *)
(* 14.2bit/n growth readings of the M4 batch are pilot scan readings, *)
(* not proof steps, and never enter this file.                        *)
Definition piu_zz_hcoef18_band (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (piu_zz_sigma18_unified * n)))
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (piu_zz_sigma18_unified * n))).

(* ================================================================== *)
(* Section 2. The READY half: the bcoef Z-channel (the Z-typing leg). *)
(* ================================================================== *)

(* The sigT witness of the M4 integrality exit, projected to a Z face. *)
Definition piu_zz_bcoef_Z (n : nat) (Hn : (1 <= n)%nat) : Z :=
  match piu_zz_bcoef_is_Z n Hn with
  | existT _ z _ => z
  end.

Lemma piu_zz_bcoef_Z_spec : forall (n : nat) (Hn : (1 <= n)%nat),
  qeqT (piu_zz_bcoef n) ((piu_zz_bcoef_Z n Hn # 1)%Q).
Proof.
  intros n Hn. unfold piu_zz_bcoef_Z.
  destruct (piu_zz_bcoef_is_Z n Hn) as [z Hz].
  exact Hz.
Qed.

(* The one-helper nat face (lia-carried; no lemma-name dependency). *)
Lemma piu_zz_hc18_le_1_S : forall n' : nat, (1 <= S n')%nat.
Proof. intros n'. lia. Qed.

(* The total channel face: n = 0 carries the namespace decision 0     *)
(* (frozen-table fork of the n = 0 gate, M4 verdict section 7.7);     *)
(* n >= 1 rides the M4 sigT witness.                                  *)
Definition piu_zz_bcoef_Zch (n : nat) : Z :=
  match n with
  | O => 0%Z
  | S n' => piu_zz_bcoef_Z (S n') (piu_zz_hc18_le_1_S n')
  end.

Lemma piu_zz_hcoef18_channel_aligned : forall n : nat, (1 <= n)%nat ->
  qeqT (piu_zz_bcoef n) ((piu_zz_bcoef_Zch n # 1)%Q).
Proof.
  intros [|n'] Hn.
  - exfalso. lia.
  - exact (piu_zz_bcoef_Z_spec (S n') (piu_zz_hc18_le_1_S n')).
Qed.

Lemma piu_zz_hcoef18_channel_n0_value : piu_zz_bcoef_Zch 0 = 0%Z.
Proof. reflexivity. Qed.

(* The no-fallback gate, carried into the channel: the channel value  *)
(* at n = 0 is a decision, not the raw sequence value - the raw b_0   *)
(* is not any integer (M4 face piu_zz_bcoef_n0_notZ).                 *)
Lemma piu_zz_hcoef18_channel_n0_decision : forall z : Z,
  qeqT (piu_zz_bcoef 0) ((piu_zz_bcoef_Zch 0 # 1)%Q) -> Empty_set.
Proof.
  intros z H. exact (piu_zz_bcoef_n0_notZ (piu_zz_bcoef_Zch 0) H).
Qed.

(* The decision value fills the n = 0 point of the 18-band on the     *)
(* channel limb (concrete vm pin: the value is 0, the bound is 2^0).  *)
Lemma piu_zz_hcoef18_channel_n0_band0 :
  piu_mu_ZleT (Z.abs (piu_zz_bcoef_Zch 0))
              (2 ^ Z.of_nat (piu_zz_sigma18_unified * 0)).
Proof. apply piu_mu_ZleT_i. vm_compute. discriminate. Qed.

(* The n = 1 sample of the M4 casting (b_1 = 1196, machine anchor     *)
(* piu_zz_bcoef_sample_n1) sits inside the 18-band at n = 1. The      *)
(* n = 1 point does not separate the 12 and 18 bands (1196 is below   *)
(* both); the separation witness is the depth-2 shell of Section 3.   *)
Lemma piu_zz_hcoef18_band_alive_n1 :
  piu_mu_ZleT 1196 (2 ^ Z.of_nat (piu_zz_sigma18_unified * 1)).
Proof. apply piu_mu_ZleT_i. vm_compute. discriminate. Qed.

(* ================================================================== *)
(* Section 3. Upward-only band arithmetic at the unified pin.         *)
(* ================================================================== *)

Lemma piu_zz_s12_le_18 :
  (piu_zz_canonical_slot_sigma <= piu_zz_sigma18_unified)%nat.
Proof. unfold piu_zz_canonical_slot_sigma, piu_zz_sigma18_unified. lia. Qed.

Lemma piu_zz_s17_le_18 : (17 <= piu_zz_sigma18_unified)%nat.
Proof. unfold piu_zz_sigma18_unified. lia. Qed.

(* Pointwise band transfer along the exponent: the smaller band is    *)
(* the stronger face; the transfer is upward only.                    *)
Lemma piu_zz_hcoef18_upward_transfer :
  forall (a : Z) (s t n : nat), (s <= t)%nat ->
  piu_mu_ZleT (Z.abs a) (2 ^ Z.of_nat (s * n)) ->
  piu_mu_ZleT (Z.abs a) (2 ^ Z.of_nat (t * n)).
Proof.
  intros a s t n Hst H. destruct H as [H0].
  apply piu_mu_ZleT_i.
  apply (Z.le_trans _ (2 ^ Z.of_nat (s * n))).
  - exact H0.
  - apply Z.pow_le_mono_r.
    + lia.
    + exact (proj1 (Nat2Z.inj_le (s * n) (t * n))
                   (Nat.mul_le_mono_r s t n Hst)).
Qed.

(* The ban, as arithmetic: the 12-band is pointwise below the 18-band *)
(* (re-export of the M4 unified-pin face, converted to the pin        *)
(* declarations). An 18 supply never reaches the 12 slot.             *)
Lemma piu_zz_hcoef18_upward_only : forall n : nat,
  piu_mu_ZleT (2 ^ (Z.of_nat piu_zz_canonical_slot_sigma * Z.of_nat n)%Z)
              (2 ^ (Z.of_nat piu_zz_sigma18_unified * Z.of_nat n)%Z).
Proof. intros n. exact (piu_zz_sigma_upward_only_band n). Qed.

(* Depth-2 shells at the unified pin: the canonical witness 37324672  *)
(* (tree pin of the A-2-0 magnitude, piu_zz_sigma_decay.v:87-91; the  *)
(* tie stays at that tree face) sits outside the 12-band and inside   *)
(* the 18-band at n = 2 - machine-bitten, band arithmetic only.       *)
Lemma piu_zz_hcoef18_refugee_depth2 :
  piu_mu_and2
    (piu_mu_ZleT (Z.succ (2 ^ Z.of_nat (piu_zz_canonical_slot_sigma * 2)))
                 37324672%Z)
    (piu_mu_ZleT 37324672%Z
                 (2 ^ Z.of_nat (piu_zz_sigma18_unified * 2))).
Proof.
  apply piu_mu_and2_i.
  - exact piu_zz_slot12_refute_shell.
  - exact piu_zz_sigma18_band_alive_shell.
Qed.

(* ================================================================== *)
(* Section 4. The supply theorem and the face-wise upward transfers.  *)
(* ================================================================== *)

(* The seat-3 supply: the band premise (GAP-[M5]-[2], open body) is   *)
(* passed pointwise into the consumption slot - zero packaging loss,  *)
(* zero claim beyond the premise.                                     *)
Theorem piu_zz_hcoef18_supply :
  forall A B : nat -> Z,
  piu_zz_hcoef18_band A B -> piu_zz_hcoef18_slot A B.
Proof.
  intros A B Hp. unfold piu_zz_hcoef18_slot.
  intros n. destruct (Hp n) as [Ha Hb].
  apply piu_mu_and2_i; [exact Ha | exact Hb].
Qed.

(* The canonical-slot 12 band face (ban-side reference; the e-carrier *)
(* slot itself lives in the fourslots twin at the same value 12 -     *)
(* value-level tie only, e_carrier not imported here).                *)
Definition piu_zz_hcoef12_band (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (piu_zz_canonical_slot_sigma * n)))
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (piu_zz_canonical_slot_sigma * n))).

(* Any face satisfying the 12-band feeds the 18 slot (upward); the    *)
(* converse is refused by the depth-2 shell above - the 18 supply     *)
(* does not discharge the 12 slot, and nothing here claims it.        *)
Theorem piu_zz_hcoef12_band_upward :
  forall A B : nat -> Z,
  piu_zz_hcoef12_band A B -> piu_zz_hcoef18_slot A B.
Proof.
  intros A B H12 n. destruct (H12 n) as [Ha Hb].
  apply piu_mu_and2_i.
  - exact (piu_zz_hcoef18_upward_transfer (A n) piu_zz_canonical_slot_sigma
             piu_zz_sigma18_unified n piu_zz_s12_le_18 Ha).
  - exact (piu_zz_hcoef18_upward_transfer (B n) piu_zz_canonical_slot_sigma
             piu_zz_sigma18_unified n piu_zz_s12_le_18 Hb).
Qed.

(* The zerotouch consumption template (17, planb1 verbatim) feeds the *)
(* unified slot upward; GAP-[M2C]-[3] (re-pin 17 to planb_b_sigma)    *)
(* stays open - one edit, untouched by this face.                     *)
Theorem piu_zz_hcoef17_template_upward :
  forall A B : nat -> Z,
  planb_b_hcoef17 A B -> piu_zz_hcoef18_slot A B.
Proof.
  intros A B H17 n. destruct (H17 n) as [Ha Hb].
  apply piu_mu_and2_i.
  - exact (piu_zz_hcoef18_upward_transfer (A n) 17%nat piu_zz_sigma18_unified
             n piu_zz_s17_le_18 Ha).
  - exact (piu_zz_hcoef18_upward_transfer (B n) 17%nat piu_zz_sigma18_unified
             n piu_zz_s17_le_18 Hb).
Qed.

(* ================================================================== *)
(* Section 5. Gap-key declaration (comment face; ledger identifiers,  *)
(*            not Rocq objects).                                      *)
(* ================================================================== *)

(* GAP-[M5]-[2] (band body forall-n supply, the Hcoef body): OPEN,    *)
(* carried as the explicit premise face piu_zz_hcoef18_band; this     *)
(* file supplies the slot machinery around it, not the body.          *)
(* GAP-[M5]-[1] (M5 twin not yet cast) and GAP-[M5]-[3] (Hesc         *)
(* assembly): sibling seats, untouched here.                          *)
(* Inherited open keys, declared not closed: GAP-[M4]-[2] (b-limb     *)
(* identity forall-n), GAP-[M4]-[3] (clearing closed form - without   *)
(* it the ZZ pair of the M4 channel has no cast integer instance to   *)
(* instantiate this slot at), GAP-[M4]-[7] (cd_clearing battery       *)
(* record), GAP-[M3C]-[8] (Hval forall-n), GAP-[M2C]-[3] (planb1      *)
(* re-pin edit), n = 0 gate single-value adjudication (decision 0     *)
(* pinned here for the channel leg only).                             *)

(* Assumption audit: one Print Assumptions per proof face. *)
Print Assumptions piu_zz_hc18_le_1_S.
Print Assumptions piu_zz_bcoef_Z_spec.
Print Assumptions piu_zz_hcoef18_channel_aligned.
Print Assumptions piu_zz_hcoef18_channel_n0_value.
Print Assumptions piu_zz_hcoef18_channel_n0_decision.
Print Assumptions piu_zz_hcoef18_channel_n0_band0.
Print Assumptions piu_zz_hcoef18_band_alive_n1.
Print Assumptions piu_zz_s12_le_18.
Print Assumptions piu_zz_s17_le_18.
Print Assumptions piu_zz_hcoef18_upward_transfer.
Print Assumptions piu_zz_hcoef18_upward_only.
Print Assumptions piu_zz_hcoef18_refugee_depth2.
Print Assumptions piu_zz_hcoef18_supply.
Print Assumptions piu_zz_hcoef12_band_upward.
Print Assumptions piu_zz_hcoef17_template_upward.
