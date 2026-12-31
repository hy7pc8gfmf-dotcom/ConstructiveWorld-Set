(* ========================================================================= *)
(* Module   : planb_bridge_hcoef18_indep_check (cast under the ask-pinned    *)
(*            name; the CJK-named twin file carries the identical bytes)     *)
(* Fields    : Mission. Dependencies. Constructivity. Build. References.     *)
(*             (five-field index line -- the header outgrew the gate        *)
(*             head-60 window; full fields follow below, unchanged)         *)
(* Mission. Independent verification bridge for the coefficient-growth      *)
(*           obligation at band 18 on the ZZ2020 witness channels, re-pinned *)
(*           from the band-17 template of planb1. Four legs, born proofs    *)
(*           only. (a) The re-pinned Set carrier planb_bridge_hcoef18 (the  *)
(*           planb_b_hcoef17 template spelled at the value pin planb_b_sigma *)
(*           = 18), its literal-band twin, and the pin conversion between   *)
(*           them; the pin itself re-derived by the Id carrier. (b) The     *)
(*           limb-level conversion between the Z-order dialect (piu_mu_ZleT *)
(*           at the binary band) and the injected Q-band dialect of the sl3 *)
(*           slot face, lifted to whole-face twin bridges; the band-18 Q-   *)
(*           band twin of the witness channels follows. (c) The n = 0       *)
(*           decision gate (GAP-[M1]-[2]): the n = 0 limbs reduce to two    *)
(*           boolean flags and back, with the refutation direction, so the  *)
(*           statement shape at n = 0 is a one-step flag evaluation; no     *)
(*           n = 0 value is claimed. (d) Machine bites over the born window *)
(*           n = 1..6: band-18 fit for both channels, pipeline-vs-table     *)
(*           value agreement, the frozen values, the band-17 tension at     *)
(*           n = 5 on both the pipeline and the table twin, the 2^86 fence, *)
(*           and the band-12 redness at n = 1; every vm_compute block       *)
(*           computes one equation over one pre-bound constant, a single    *)
(*           binding per computed value. Not attempted here, declared open: *)
(*           the general-n decomposition (the Qred numerator face, the lcm  *)
(*           growth lemma, the linear-form assembly; GAP-[M1]-[3..5]), and  *)
(*           the band-12 consumption-chain re-pin (GAP-[M1]-[6]; the 18     *)
(*           supply cannot discharge the 12 slot, the downward band is      *)
(*           false by the sl3 honesty note). This file verifies the pin,    *)
(*           the dialect migration, the n = 0 gate shape and the born       *)
(*           window, and nothing more.                                      *)
(* Dependencies. Stdlib QArith/ZArith/Lia (auxiliary Z algebra only);       *)
(*           S01_BaseRing (Id); S02_CauchyComplete (QleT', Qle_to_QleT',    *)
(*           QleT'_to_Qle); piu_mu_criterion (piu_mu_ZleT, piu_mu_and2);    *)
(*           planb1_hcage_zerotouch_prescription (planb_b_sigma, read-only, *)
(*           the band-17 template); piu_zz_e_carrier (piu_zz_ec_sigma, the  *)
(*           contrasting band-12 pin); sl3_d1_sigma_lift (sl3_hcoef_slot_   *)
(*           face, the Q-band dialect, the downward-band honesty note);     *)
(*           planb3_g1_calib (the frozen tables); planb4_g1_ab_def          *)
(*           (planb4_g1_A, planb4_g1_B).                                    *)
(* References. piu_zz_e_carrier.v:56 (band-12 pin), :637-652 (the EC        *)
(*           premise block, the Hcoef premise, the obligation mother        *)
(*           shape); uncond_close.v *)
(*           :47-60 (the four explicit slots, Hcoef first), :83-89 (the     *)
(*           band-12 redness bite this file re-derives); planb4_l4_         *)
(*           fourslots.v:52-56 (the slot face at piu_zz_ec_sigma);          *)
(*           planb1_hcage_zerotouch_prescription.v:47-59 (the value pin     *)
(*           block), :404-408 (the band-17 template re-pinned here);        *)
(*           planb3_g1_calib.v:36-125 (the frozen tables); planb3_g1_       *)
(*           calib_cert.v:27-33 (the band-17 tension and the B-side fit);   *)
(*           sl3_d1_sigma_lift.v:46-52 (the Q-band slot face), :103-105     *)
(*           (the downward-band honesty note), :174-212 (the 17-to-18       *)
(*           lift, no 17 supply); piu_zz_n2c_sigma_assembly.v:74-122 (the  *)
(*           sharp obligation and the n = 1, 2 certificates); planb4_g1_    *)
(*           ab_def.v:44-74 (the witness assembly), :107-181 (the born      *)
(*           window anchors this file re-derives). Batch                    *)
(*           SETCI-RSI-M1-HCOEFHEXIT-001.                                   *)
(* Constructivity. Every obligation face Set-carried end to end (piu_mu_    *)
(*           and2, piu_mu_ZleT, QleT', Id, nat); bite examples ride bool    *)
(*           equations per the planb4_g1_ab_def precedent; zero axioms,     *)
(*           zero admits, zero postulates, zero kernel-audit blocks, no     *)
(*           real-number imports, no statement-level Prop declarations,     *)
(*           no Section;     *)
(*           Set-informative constructions end Defined, Prop-sorted         *)
(*           conversions and bites end Qed; proof-body grading: every face  *)
(*           here is mechanical (grade C); the graded M and T material of   *)
(*           the obligation analysis (the Qred numerator lemma, the lcm     *)
(*           growth lemma, the linear-form decomposition, the n >= 41       *)
(*           face) is not minted here and stays registered.                 *)
(* Build. cpu_guard.sh -- coqc -Q D:/M1-20261231/sandbox ""                  *)
(*           planb_bridge_hcoef18_indep_check.v (Rocq 9.3.0, the battery    *)
(*           lane flags; cwd = the staging dir). Round-2 mechanical repair  *)
(*           state: compiled green (vo magic 436f7121 000160bc) after three *)
(*           mechanical fixes, zero math change: (1) the gate/window        *)
(*           transport numerals pinned 0%nat / 1%nat .. 6%nat (the QArith   *)
(*           number-notation scope trap on definition-headed applications); *)
(*           (2) repeat split -> repeat apply conj at the window-check      *)
(*           descent (split closed the leaf flag equalities by computation  *)
(*           and orphaned the bullet block); (3) the five-field index line  *)
(*           added at the header top (the header outgrew the gate head-60   *)
(*           window). Numeric bites pre-verified by exact integer           *)
(*           arithmetic over the frozen table bytes, and the born-window    *)
(*           pipeline-table identities ride the Qed anchors of              *)
(*           planb4_g1_ab_def.v:157-181.                                    *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import planb1_hcage_zerotouch_prescription.
Require Import piu_zz_e_carrier.
Require Import sl3_d1_sigma_lift.
Require Import planb3_g1_calib.
Require Import planb4_g1_ab_def.

(* ================================================================== *)
(* Section 1. The value pins and the re-pinned obligation carrier.    *)
(* ================================================================== *)

(* The two pins of the band fork, on the Id carrier: the ask pin      *)
(* planb_b_sigma = 18 (the obligation band) and the carrier canon     *)
(* piu_zz_ec_sigma = 12 (the consumption-chain band, red at n = 1).   *)
Lemma planb_bridge_sigma_ask18 : S01_BaseRing.Id planb_b_sigma 18%nat.
Proof. change planb_b_sigma with 18%nat. apply S01_BaseRing.id_refl. Defined.

Lemma planb_bridge_sigma_canon12 : S01_BaseRing.Id piu_zz_ec_sigma 12%nat.
Proof. change piu_zz_ec_sigma with 12%nat. apply S01_BaseRing.id_refl. Defined.

(* The band-18 obligation face: the planb_b_hcoef17 template of       *)
(* planb1 (lines 404-408) re-pinned at the value pin planb_b_sigma.   *)
(* Bridge spelling: the canonical names of the main mint stay         *)
(* reserved and are not taken here.                                   *)
Definition planb_bridge_hcoef18 (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (planb_b_sigma * n))%Z)
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (planb_b_sigma * n))%Z).

Definition planb_bridge_hcoef18_zz : Set :=
  planb_bridge_hcoef18 planb4_g1_A planb4_g1_B.

(* The literal-band twin: the same face with the pin spelled as the   *)
(* literal 18 (the template style of the band-17 face).               *)
Definition planb_bridge_hcoef18lit (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (18 * n))%Z)
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (18 * n))%Z).

(* The pin conversions in both directions: each limb transport closes *)
(* by conversion against the transparent pin planb_b_sigma = 18, so   *)
(* the conversion is itself a re-check of the pin.                    *)
Lemma planb_bridge_hcoef18_of_lit :
  forall A B : nat -> Z,
  planb_bridge_hcoef18lit A B -> planb_bridge_hcoef18 A B.
Proof.
  intros A B H n. destruct (H n) as [H1 H2].
  apply piu_mu_and2_i; [exact H1 | exact H2].
Defined.

Lemma planb_bridge_hcoef18_to_lit :
  forall A B : nat -> Z,
  planb_bridge_hcoef18 A B -> planb_bridge_hcoef18lit A B.
Proof.
  intros A B H n. destruct (H n) as [H1 H2].
  apply piu_mu_and2_i; [exact H1 | exact H2].
Defined.

(* Conjunction projections over the Set carrier. *)
Lemma planb_bridge_and2_left :
  forall (S1 S2 : Set), piu_mu_and2 S1 S2 -> S1.
Proof. intros S1 S2 H. destruct H as [H1 _]. exact H1. Defined.

Lemma planb_bridge_and2_right :
  forall (S1 S2 : Set), piu_mu_and2 S1 S2 -> S2.
Proof. intros S1 S2 H. destruct H as [_ H2]. exact H2. Defined.

(* ================================================================== *)
(* Section 2. The limb conversion between the two slot dialects.      *)
(* ================================================================== *)

(* One Z-order limb (piu_mu_ZleT at the binary band 2^(s*n)) converts *)
(* to the injected Q-band limb of the sl3 dialect (QleT' at inject_Z  *)
(* of the very same binary band), and back. Both sides name the same  *)
(* binary band term, so no symbolic nat-to-Z power conversion is      *)
(* claimed (the concrete-depth form check of piu_zz_n2c_sigma_        *)
(* assembly.v:65-68 stays the recorded boundary).                     *)
Lemma planb_bridge_limb_Z_to_Q :
  forall (x : Z) (s n : nat),
  piu_mu_ZleT x (2 ^ Z.of_nat (s * n))%Z ->
  S02_CauchyComplete.QleT'
    (inject_Z x) (inject_Z (2 ^ Z.of_nat (s * n))%Z).
Proof.
  intros x s n H. destruct H as [Hle].
  apply Qle_to_QleT'. unfold Qle, inject_Z. cbn. lia.
Defined.

Lemma planb_bridge_limb_Q_to_Z :
  forall (x : Z) (s n : nat),
  S02_CauchyComplete.QleT'
    (inject_Z x) (inject_Z (2 ^ Z.of_nat (s * n))%Z) ->
  piu_mu_ZleT x (2 ^ Z.of_nat (s * n))%Z.
Proof.
  intros x s n H. apply piu_mu_ZleT_i.
  pose proof (S02_CauchyComplete.QleT'_to_Qle
                (inject_Z x) (inject_Z (2 ^ Z.of_nat (s * n))%Z) H) as HQ.
  unfold Qle, inject_Z in HQ. cbn in HQ. lia.
Defined.

(* The whole-face twin bridges at the band argument s. *)
Lemma planb_bridge_face_Z_to_Qband :
  forall (A B : nat -> Z) (s : nat),
  (forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (s * n))%Z)
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (s * n))%Z)) ->
  sl3_hcoef_slot_face A B s.
Proof.
  intros A B s H. unfold sl3_hcoef_slot_face. intros n.
  destruct (H n) as [HA HB]. apply piu_mu_and2_i.
  - exact (planb_bridge_limb_Z_to_Q (Z.abs (A n)) s n HA).
  - exact (planb_bridge_limb_Z_to_Q (Z.abs (B n)) s n HB).
Defined.

Lemma planb_bridge_face_Qband_to_Z :
  forall (A B : nat -> Z) (s : nat),
  sl3_hcoef_slot_face A B s ->
  (forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (s * n))%Z)
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (s * n))%Z)).
Proof.
  intros A B s H n. unfold sl3_hcoef_slot_face in H.
  destruct (H n) as [HA HB]. apply piu_mu_and2_i.
  - exact (planb_bridge_limb_Q_to_Z (Z.abs (A n)) s n HA).
  - exact (planb_bridge_limb_Q_to_Z (Z.abs (B n)) s n HB).
Defined.

(* The band-18 Q-band twin of the witness channels: the re-pinned Z   *)
(* face transports to the sl3 slot face at s = 18, the dialect the    *)
(* Q-side consumers read.                                             *)
Lemma planb_bridge_hcoef18_zz_qband :
  planb_bridge_hcoef18_zz ->
  sl3_hcoef_slot_face planb4_g1_A planb4_g1_B 18%nat.
Proof.
  intros H.
  exact (planb_bridge_face_Z_to_Qband planb4_g1_A planb4_g1_B 18%nat
          (planb_bridge_hcoef18_to_lit planb4_g1_A planb4_g1_B H)).
Defined.

(* Band-direction honesty (the sl3 note applies verbatim): the upward *)
(* re-pin is monotone (a supply at 12 lifts to 18), the downward band *)
(* is false in general and no downward bridge is cast here, so the    *)
(* band-18 face does not discharge the band-12 slot face of the       *)
(* consumption chain; that re-pin is a separate registered obligation. *)

(* ================================================================== *)
(* Section 3. The n = 0 decision gate (the first computation owed).   *)
(* ================================================================== *)

(* The born window of the witness pipeline carries n = 1..6 (the      *)
(* anchor block of planb4_g1_ab_def); the n = 0 point walks the       *)
(* general pipeline (the empty lcm fold, the empty sum family) and    *)
(* its band is 2^(18*0) = 1. The value at n = 0 is NOT claimed here:  *)
(* the decision is carried as two boolean flags plus the reductions   *)
(* between the flags and the n = 0 limbs, so one flag evaluation      *)
(* settles the statement shape: both flags true keeps the bare        *)
(* forall-n shape; a false flag refutes the face over the witness     *)
(* channels and forces the (1 <= n)-prefixed shape on the consumer    *)
(* side. This is the registered first-computation debt GAP-[M1]-[2].  *)
Definition planb_bridge_n0_band : Z := (2 ^ Z.of_nat (18 * 0))%Z.

Definition planb_bridge_n0_flagA : bool :=
  let a := planb4_g1_A 0 in
  Z.leb (Z.abs a) planb_bridge_n0_band.

Definition planb_bridge_n0_flagB : bool :=
  let b := planb4_g1_B 0 in
  Z.leb (Z.abs b) planb_bridge_n0_band.

(* Gate, direction one: the n = 0 limb yields the flag. *)
Lemma planb_bridge_n0_gateA :
  piu_mu_ZleT (Z.abs (planb4_g1_A 0)) planb_bridge_n0_band ->
  planb_bridge_n0_flagA = true.
Proof.
  intros H. destruct H as [Hle].
  unfold planb_bridge_n0_flagA, planb_bridge_n0_band. cbv zeta.
  apply Z.leb_le. exact Hle.
Qed.

Lemma planb_bridge_n0_gateB :
  piu_mu_ZleT (Z.abs (planb4_g1_B 0)) planb_bridge_n0_band ->
  planb_bridge_n0_flagB = true.
Proof.
  intros H. destruct H as [Hle].
  unfold planb_bridge_n0_flagB, planb_bridge_n0_band. cbv zeta.
  apply Z.leb_le. exact Hle.
Qed.

(* Gate, direction two: the flag yields the n = 0 limb (the consumer  *)
(* decision procedure: evaluate the flag by one machine step, then    *)
(* transport). *)
Lemma planb_bridge_n0_limbA_of_flag :
  planb_bridge_n0_flagA = true ->
  piu_mu_ZleT (Z.abs (planb4_g1_A 0)) planb_bridge_n0_band.
Proof.
  intros Hb. apply piu_mu_ZleT_i.
  unfold planb_bridge_n0_flagA, planb_bridge_n0_band in Hb. cbv zeta in Hb.
  apply Z.leb_le. exact Hb.
Defined.

Lemma planb_bridge_n0_limbB_of_flag :
  planb_bridge_n0_flagB = true ->
  piu_mu_ZleT (Z.abs (planb4_g1_B 0)) planb_bridge_n0_band.
Proof.
  intros Hb. apply piu_mu_ZleT_i.
  unfold planb_bridge_n0_flagB, planb_bridge_n0_band in Hb. cbv zeta in Hb.
  apply Z.leb_le. exact Hb.
Defined.

(* The whole-face n = 0 gate: the face over the witness channels      *)
(* yields both flags. *)
Lemma planb_bridge_n0_gate_full :
  planb_bridge_hcoef18 planb4_g1_A planb4_g1_B ->
  planb_bridge_n0_flagA = true /\ planb_bridge_n0_flagB = true.
Proof.
  intros H. split.
  - apply planb_bridge_n0_gateA.
    exact (planb_bridge_and2_left _ _ (H 0%nat)).
  - apply planb_bridge_n0_gateB.
    exact (planb_bridge_and2_right _ _ (H 0%nat)).
Qed.

(* The refutation direction: a false flag kills the face outright. *)
Lemma planb_bridge_n0_flagA_false_refutes :
  planb_bridge_n0_flagA = false ->
  planb_bridge_hcoef18 planb4_g1_A planb4_g1_B -> False.
Proof.
  intros Hf H. destruct (planb_bridge_n0_gate_full H) as [HA _].
  rewrite Hf in HA. discriminate HA.
Qed.

Lemma planb_bridge_n0_flagB_false_refutes :
  planb_bridge_n0_flagB = false ->
  planb_bridge_hcoef18 planb4_g1_A planb4_g1_B -> False.
Proof.
  intros Hf H. destruct (planb_bridge_n0_gate_full H) as [_ HB].
  rewrite Hf in HB. discriminate HB.
Qed.

(* ================================================================== *)
(* Section 4. The born-window flag faces and their gates.             *)
(* ================================================================== *)

(* Band-18 fit flags over the witness channels: one let binding per   *)
(* face, the machine bites below compute one equation over one such   *)
(* binding each. *)
Definition planb_bridge_fitA_flag (n : nat) : bool :=
  let a := planb4_g1_A n in
  Z.leb (Z.abs a) (2 ^ Z.of_nat (18 * n))%Z.

Definition planb_bridge_fitB_flag (n : nat) : bool :=
  let b := planb4_g1_B n in
  Z.leb (Z.abs b) (2 ^ Z.of_nat (18 * n))%Z.

(* Pipeline-vs-table agreement flags (the born-window identity the    *)
(* tree anchors carry as Qed proofs; re-derived here as booleans).    *)
Definition planb_bridge_eqA_flag (n : nat) : bool :=
  let a := planb4_g1_A n in
  Z.eqb a (planb3_g1_A n).

Definition planb_bridge_eqB_flag (n : nat) : bool :=
  let b := planb4_g1_B n in
  Z.eqb b (planb3_g1_B n).

(* Gate, limb to flag, both channels. *)
Lemma planb_bridge_fitA_gate : forall n : nat,
  piu_mu_ZleT (Z.abs (planb4_g1_A n)) (2 ^ Z.of_nat (18 * n))%Z ->
  planb_bridge_fitA_flag n = true.
Proof.
  intros n H. destruct H as [Hle].
  unfold planb_bridge_fitA_flag. cbv zeta.
  apply Z.leb_le. exact Hle.
Qed.

Lemma planb_bridge_fitB_gate : forall n : nat,
  piu_mu_ZleT (Z.abs (planb4_g1_B n)) (2 ^ Z.of_nat (18 * n))%Z ->
  planb_bridge_fitB_flag n = true.
Proof.
  intros n H. destruct H as [Hle].
  unfold planb_bridge_fitB_flag. cbv zeta.
  apply Z.leb_le. exact Hle.
Qed.

(* Gate, flag to limb (the transport a consumer needs to assemble     *)
(* limbs from evaluated flags). *)
Lemma planb_bridge_fitA_limb_of_flag : forall n : nat,
  planb_bridge_fitA_flag n = true ->
  piu_mu_ZleT (Z.abs (planb4_g1_A n)) (2 ^ Z.of_nat (18 * n))%Z.
Proof.
  intros n Hb. apply piu_mu_ZleT_i.
  unfold planb_bridge_fitA_flag in Hb. cbv zeta in Hb.
  apply Z.leb_le. exact Hb.
Defined.

Lemma planb_bridge_fitB_limb_of_flag : forall n : nat,
  planb_bridge_fitB_flag n = true ->
  piu_mu_ZleT (Z.abs (planb4_g1_B n)) (2 ^ Z.of_nat (18 * n))%Z.
Proof.
  intros n Hb. apply piu_mu_ZleT_i.
  unfold planb_bridge_fitB_flag in Hb. cbv zeta in Hb.
  apply Z.leb_le. exact Hb.
Defined.

(* Window refutation: a false fit flag kills the face. *)
Lemma planb_bridge_fitA_false_refutes : forall n : nat,
  planb_bridge_fitA_flag n = false ->
  planb_bridge_hcoef18lit planb4_g1_A planb4_g1_B -> False.
Proof.
  intros n Hf H. destruct (H n) as [HA _].
  pose proof (planb_bridge_fitA_gate n HA) as Ht.
  rewrite Hf in Ht. discriminate Ht.
Qed.

Lemma planb_bridge_fitB_false_refutes : forall n : nat,
  planb_bridge_fitB_flag n = false ->
  planb_bridge_hcoef18lit planb4_g1_A planb4_g1_B -> False.
Proof.
  intros n Hf H. destruct (H n) as [_ HB].
  pose proof (planb_bridge_fitB_gate n HB) as Ht.
  rewrite Hf in Ht. discriminate Ht.
Qed.

(* The whole-face window gate: the face yields both n = 0 flags and   *)
(* both fit flags at every born point n = 1..6. *)
Lemma planb_bridge_hcoef18_zz_window_checks :
  planb_bridge_hcoef18 planb4_g1_A planb4_g1_B ->
  planb_bridge_n0_flagA = true /\
  planb_bridge_n0_flagB = true /\
  planb_bridge_fitA_flag 1 = true /\ planb_bridge_fitB_flag 1 = true /\
  planb_bridge_fitA_flag 2 = true /\ planb_bridge_fitB_flag 2 = true /\
  planb_bridge_fitA_flag 3 = true /\ planb_bridge_fitB_flag 3 = true /\
  planb_bridge_fitA_flag 4 = true /\ planb_bridge_fitB_flag 4 = true /\
  planb_bridge_fitA_flag 5 = true /\ planb_bridge_fitB_flag 5 = true /\
  planb_bridge_fitA_flag 6 = true /\ planb_bridge_fitB_flag 6 = true.
Proof.
  intros H.
  destruct (planb_bridge_n0_gate_full H) as [HA0 HB0].
  assert (Hlit : planb_bridge_hcoef18lit planb4_g1_A planb4_g1_B)
    by exact (planb_bridge_hcoef18_to_lit planb4_g1_A planb4_g1_B H).
  repeat apply conj.
  - exact HA0.
  - exact HB0.
  - apply planb_bridge_fitA_gate.
    exact (planb_bridge_and2_left _ _ (Hlit 1%nat)).
  - apply planb_bridge_fitB_gate.
    exact (planb_bridge_and2_right _ _ (Hlit 1%nat)).
  - apply planb_bridge_fitA_gate.
    exact (planb_bridge_and2_left _ _ (Hlit 2%nat)).
  - apply planb_bridge_fitB_gate.
    exact (planb_bridge_and2_right _ _ (Hlit 2%nat)).
  - apply planb_bridge_fitA_gate.
    exact (planb_bridge_and2_left _ _ (Hlit 3%nat)).
  - apply planb_bridge_fitB_gate.
    exact (planb_bridge_and2_right _ _ (Hlit 3%nat)).
  - apply planb_bridge_fitA_gate.
    exact (planb_bridge_and2_left _ _ (Hlit 4%nat)).
  - apply planb_bridge_fitB_gate.
    exact (planb_bridge_and2_right _ _ (Hlit 4%nat)).
  - apply planb_bridge_fitA_gate.
    exact (planb_bridge_and2_left _ _ (Hlit 5%nat)).
  - apply planb_bridge_fitB_gate.
    exact (planb_bridge_and2_right _ _ (Hlit 5%nat)).
  - apply planb_bridge_fitA_gate.
    exact (planb_bridge_and2_left _ _ (Hlit 6%nat)).
  - apply planb_bridge_fitB_gate.
    exact (planb_bridge_and2_right _ _ (Hlit 6%nat)).
Qed.

(* ================================================================== *)
(* Section 5. Machine bites over the born window and the band fork.   *)
(*            Every vm_compute block computes one equation over one   *)
(*            pre-bound constant; the constants below are the single  *)
(*            bindings.                                               *)
(* ================================================================== *)

(* Pre-bound anchor constants (one binding per computed value). *)
Definition planb_bridge_anchor_A1 : Z := planb4_g1_A 1.
Definition planb_bridge_anchor_A2 : Z := planb4_g1_A 2.
Definition planb_bridge_anchor_A5 : Z := planb4_g1_A 5.
Definition planb_bridge_anchor_B1 : Z := planb4_g1_B 1.
Definition planb_bridge_anchor_B5 : Z := planb4_g1_B 5.
Definition planb_bridge_anchor_table_A5 : Z := planb3_g1_A 5.

(* Frozen-value bites: the pipeline anchors recover the frozen        *)
(* integers (the tree anchors of planb4_g1_ab_def.v:157-181 carry the *)
(* same identities as Qed proofs; re-derived here). *)
Example planb_bridge_anchor_A1_val : planb_bridge_anchor_A1 = 22544%Z.
Proof. vm_compute. reflexivity. Qed.

Example planb_bridge_anchor_A2_val : planb_bridge_anchor_A2 = 3078046528%Z.
Proof. vm_compute. reflexivity. Qed.

Example planb_bridge_anchor_B1_abs : planb_bridge_anchor_B1 = (-7176)%Z.
Proof. vm_compute. reflexivity. Qed.

(* Band-18 fit bites, born window n = 1..6, both channels. *)
Example planb_bridge_fitA_1 : planb_bridge_fitA_flag 1 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitA_2 : planb_bridge_fitA_flag 2 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitA_3 : planb_bridge_fitA_flag 3 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitA_4 : planb_bridge_fitA_flag 4 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitA_5 : planb_bridge_fitA_flag 5 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitA_6 : planb_bridge_fitA_flag 6 = true.
Proof. vm_compute. reflexivity. Qed.

Example planb_bridge_fitB_1 : planb_bridge_fitB_flag 1 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitB_2 : planb_bridge_fitB_flag 2 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitB_3 : planb_bridge_fitB_flag 3 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitB_4 : planb_bridge_fitB_flag 4 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitB_5 : planb_bridge_fitB_flag 5 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_fitB_6 : planb_bridge_fitB_flag 6 = true.
Proof. vm_compute. reflexivity. Qed.

(* Pipeline-vs-table agreement bites, born window n = 1..6. *)
Example planb_bridge_eqA_1 : planb_bridge_eqA_flag 1 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqA_2 : planb_bridge_eqA_flag 2 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqA_3 : planb_bridge_eqA_flag 3 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqA_4 : planb_bridge_eqA_flag 4 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqA_5 : planb_bridge_eqA_flag 5 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqA_6 : planb_bridge_eqA_flag 6 = true.
Proof. vm_compute. reflexivity. Qed.

Example planb_bridge_eqB_1 : planb_bridge_eqB_flag 1 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqB_2 : planb_bridge_eqB_flag 2 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqB_3 : planb_bridge_eqB_flag 3 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqB_4 : planb_bridge_eqB_flag 4 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqB_5 : planb_bridge_eqB_flag 5 = true.
Proof. vm_compute. reflexivity. Qed.
Example planb_bridge_eqB_6 : planb_bridge_eqB_flag 6 = true.
Proof. vm_compute. reflexivity. Qed.

(* Band-fork bites at n = 5. The pipeline channel exceeds 2^85 (17*5) *)
(* but fits 2^90 (18*5), with the 2^86 upper fence: the one-bit       *)
(* band-17 explosion that fixes 18 as the minimal feasible band. The  *)
(* table twin re-derives the registered tension face of               *)
(* planb3_g1_calib_cert.v:27-28. *)
Example planb_bridge_s17_A5_explodes :
  Z.ltb (2 ^ 85)%Z (Z.abs planb_bridge_anchor_A5) = true.
Proof. vm_compute. reflexivity. Qed.

Example planb_bridge_s17_table_A5_explodes :
  Z.ltb (2 ^ 85)%Z (Z.abs planb_bridge_anchor_table_A5) = true.
Proof. vm_compute. reflexivity. Qed.

Example planb_bridge_A5_fence86 :
  Z.leb (Z.abs planb_bridge_anchor_A5) (2 ^ 86)%Z = true.
Proof. vm_compute. reflexivity. Qed.

Example planb_bridge_s17_B5_fits :
  Z.leb (Z.abs planb_bridge_anchor_B5) (2 ^ 85)%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* The band-12 redness bite at n = 1, re-derived from this file: the  *)
(* witness channel exceeds 2^(12*1), mirroring the pinned redness of  *)
(* uncond_close.v:83-89 at the consumption-chain pin. *)
Example planb_bridge_s12_seat_red_A1 :
  Z.ltb (2 ^ Z.of_nat (piu_zz_ec_sigma * 1))%Z
        (Z.abs planb_bridge_anchor_A1) = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 6. Assumption honesty tail.                                *)
(* ================================================================== *)

(* No kernel-audit block is cast in this file per the work-item      *)
(* kernel audit rides the driver compile (every lemma above is        *)
(* admission-free by construction: the proofs use only conversion,    *)
(* destruct on single-constructor Set carriers, the boolean order     *)
(* reflection Z.leb_le, the two Qle transports of S02, and lia over   *)
(* unfolded inject pairs). *)
