(* ===================================================================== *)
(* uncond_witness.v - the unconditional witness face for the Hcage slot. *)
(* ===================================================================== *)
(* Mission. The ZZ-line witness for the Hcage slot of                    *)
(*   piu1932_uncond_zz.v:81-82 (Section EC bound form): Definitions      *)
(*   uncond_A uncond_B : nat -> Z (the closed-form ZZ2020 assembly,      *)
(*   frozen-table consistent on the born window n = 1..40) and           *)
(*   uncond_dv : Z -> Z -> Q (the dual-pairing residual at the pinned    *)
(*   rational pi-bracket anchor), with the pointwise cage face           *)
(*   (13/400)^n and its born-window verdicts: machine-dead 40/40 here   *)
(*   (the x = 1 census agrees), so the forall-n cage face is            *)
(*   statement-only and NOT supplied (route debt: the SL2 carrier swap  *)
(*   off Q); the wall faces registered, their flips deferred            *)
(*   (Section 5). *)
(* Dependencies. planb4_g1_witness; planb4_g1_rs_channel;                *)
(*   planb3_g1_calib; planb4_g1_ab_def; planb4_calib_chain_build_n7/     *)
(*   n20/n40; zzm1_gauss; sl2_anchor_carrier; S02_CauchyComplete;        *)
(*   piu_mu_criterion; cwb_wall_cp89; cwb_wall_rs12; Stdlib QArith,      *)
(*   ZArith, List, Lia, Extraction. *)
(* References. piu1932_uncond_zz.v:81-82; piu_zz_e_carrier.v:637-672;    *)
(*   zt21_hcage_narrowed.v; sl2_rint_recast.v; sl2_anchor_carrier.v;     *)
(*   planb4_calib_chain hosts; cwb_wall_cp89_closed.v; planb1 zerotouch. *)
(* Constructivity. Set-carried faces only; postulate-free,              *)
(*   proof-abandonment-free; closed faces transparent Defined machine    *)
(*   marks; statement-only faces carry no claim; PA Closed at tail. *)
(* Build. coqc -q -native-compiler no -Q ConstructiveWorld_Live ""       *)
(*   uncond_witness.v (Rocq 9.3.0; thermal-guard wrapped single lane).   *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qcanon.
From Stdlib Require Import Qpower.
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import planb4_g1_witness.
Require Import planb4_g1_rs_channel.
Require Import planb3_g1_calib.
Require Import planb4_g1_ab_def.
Require Import zzm1_gauss.
Require Import planb4_calib_chain_build_n7.
Require Import planb4_calib_chain_build_n20.
Require Import planb4_calib_chain_build_n40.
Require Import sl2_anchor_carrier.
Require Import cwb_wall_cp89.
Require Import cwb_wall_rs12.

(* ================================================================== *)
(* Section 1. The ZZ-line witness columns (the total assembly,        *)
(*            verbatim twin of planb4_g1_ab_def modulo rename).       *)
(* ================================================================== *)

(* the scale factor 2^(-floor(5n/2)+2): the witness scale doubled     *)
(* (provenance: planb4_g1_ab_def.v:47, the +2 exponent pinned by the  *)
(* frozen tables there). *)
Definition uncond_ab_exp (n : nat) : Q := (planb4_scale n * 2)%Q.

(* (-1)^(n+1): +1 on odd n, -1 on even n (planb4_g1_ab_def.v:50-51). *)
Definition uncond_ab_sign (n : nat) : Z :=
  if Nat.even n then (-1)%Z else 1%Z.

(* the ZZ2020 clearing integer L_n = lcm(1..4n) / Phi_n               *)
(* (planb4_g1_ab_def.v:54; the witness lcm/Pn-window quotient). *)
Definition uncond_ab_L (n : nat) : Z := planb4_LZn n.

(* the r-channel assembly: 2^(-floor(5n/2)+2) L_n (-1)^(n+1) r_n,     *)
(* Qred-canonicalized before the Qnum projection                      *)
(* (planb4_g1_ab_def.v:60-62 verbatim modulo rename). *)
Definition uncond_abqA (n : nat) : Q :=
  Qred (uncond_ab_exp n * inject_Z (uncond_ab_L n)
        * inject_Z (uncond_ab_sign n) * planb4_rs n).

(* the s-channel twin (planb4_g1_ab_def.v:65-67 verbatim modulo       *)
(* rename). *)
Definition uncond_abqB (n : nat) : Q :=
  Qred (uncond_ab_exp n * inject_Z (uncond_ab_L n)
        * inject_Z (uncond_ab_sign n) * planb4_ss n).

(* the witness columns: total nat -> Z, the closed-form assembly body *)
(* one delta away; on the born window n = 1..40 the assembly lands on *)
(* the frozen calibration rows (Section 2), beyond it the same        *)
(* closed form computes (no table fallback is introduced here). *)
Definition uncond_A : nat -> Z := fun n => Qnum (uncond_abqA n).
Definition uncond_B : nat -> Z := fun n => Qnum (uncond_abqB n).

(* the conversion twin: the witness assembly is the tree assembly     *)
(* (conversion closes it; no computation of the Laurent chain is      *)
(* triggered by this lemma). *)
Lemma uncond_abqA_transfer : forall n : nat, uncond_abqA n = planb4_abqA n.
Proof. intro n. reflexivity. Defined.

Lemma uncond_abqB_transfer : forall n : nat, uncond_abqB n = planb4_abqB n.
Proof. intro n. reflexivity. Defined.

(* ================================================================== *)
(* Section 2. The frozen-table consistency belt (born window         *)
(*            n = 1..40): direct bites through the witness assembly   *)
(*            at n = 1..6, chain-tail re-casts at n = 7/20/40.       *)
(* ================================================================== *)

Example uncond_belt_calA_1 : Z.eqb (Qnum (uncond_abqA 1)) (planb3_g1_A 1) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calA_2 : Z.eqb (Qnum (uncond_abqA 2)) (planb3_g1_A 2) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calA_3 : Z.eqb (Qnum (uncond_abqA 3)) (planb3_g1_A 3) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calA_4 : Z.eqb (Qnum (uncond_abqA 4)) (planb3_g1_A 4) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calA_5 : Z.eqb (Qnum (uncond_abqA 5)) (planb3_g1_A 5) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calA_6 : Z.eqb (Qnum (uncond_abqA 6)) (planb3_g1_A 6) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calB_1 : Z.eqb (Qnum (uncond_abqB 1)) (planb3_g1_B 1) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calB_2 : Z.eqb (Qnum (uncond_abqB 2)) (planb3_g1_B 2) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calB_3 : Z.eqb (Qnum (uncond_abqB 3)) (planb3_g1_B 3) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calB_4 : Z.eqb (Qnum (uncond_abqB 4)) (planb3_g1_B 4) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calB_5 : Z.eqb (Qnum (uncond_abqB 5)) (planb3_g1_B 5) = true.
Proof. vm_compute. reflexivity. Qed.

Example uncond_belt_calB_6 : Z.eqb (Qnum (uncond_abqB 6)) (planb3_g1_B 6) = true.
Proof. vm_compute. reflexivity. Qed.

(* the chain-tail re-casts: the tail carrier certificate replaces the *)
(* assembly value by its frozen literal and one small integer bite    *)
(* closes the row (the host file discipline,                          *)
(* planb4_calib_chain_host_n40.v); the n = 7..39 rows ride the same   *)
(* chain in-tree (host/step/build per index) and are not re-bitten    *)
(* here. *)
Example uncond_belt_calA_7 : Z.eqb (Qnum (uncond_abqA 7)) (planb3_g1_A 7) = true.
Proof.
  rewrite (uncond_abqA_transfer 7).
  rewrite (match pb4cwin_abqAeq_n7 in zzId _ y'
           return planb4_abqA 7 = y' with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example uncond_belt_calB_7 : Z.eqb (Qnum (uncond_abqB 7)) (planb3_g1_B 7) = true.
Proof.
  rewrite (uncond_abqB_transfer 7).
  rewrite (match pb4cwin_abqBeq_n7 in zzId _ y'
           return planb4_abqB 7 = y' with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example uncond_belt_calA_20 : Z.eqb (Qnum (uncond_abqA 20)) (planb3_g1_A 20) = true.
Proof.
  rewrite (uncond_abqA_transfer 20).
  rewrite (match pb4cwin_abqAeq_n20 in zzId _ y'
           return planb4_abqA 20 = y' with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example uncond_belt_calB_20 : Z.eqb (Qnum (uncond_abqB 20)) (planb3_g1_B 20) = true.
Proof.
  rewrite (uncond_abqB_transfer 20).
  rewrite (match pb4cwin_abqBeq_n20 in zzId _ y'
           return planb4_abqB 20 = y' with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example uncond_belt_calA_40 : Z.eqb (Qnum (uncond_abqA 40)) (planb3_g1_A 40) = true.
Proof.
  rewrite (uncond_abqA_transfer 40).
  rewrite (match pb4cwin_abqAeq_n40 in zzId _ y'
           return planb4_abqA 40 = y' with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example uncond_belt_calB_40 : Z.eqb (Qnum (uncond_abqB 40)) (planb3_g1_B 40) = true.
Proof.
  rewrite (uncond_abqB_transfer 40).
  rewrite (match pb4cwin_abqBeq_n40 in zzId _ y'
           return planb4_abqB 40 = y' with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

(* ================================================================== *)
(* Section 3. The witness carrier (the dual-pairing residual at the   *)
(*            pinned rational pi-bracket anchor).                     *)
(* ================================================================== *)

(* the pinned rational anchor: the pi-bracket midpoint slot of the    *)
(* SL2 line (sl2_anchor_carrier.v:256; the certified window           *)
(* membership faces sl12_xpi_above_lb/below_ub live there). *)
(* the carrier: |a + b * xpi| at the pinned anchor (the anchor-       *)
(* parametric dual-pairing residual, the planb3_g1_g2_design.v:118-120 *)
(* shape, cast at the pinned slot exactly as sl2_anchor_carrier.v:68- *)
(* 69 casts it). *)
Definition uncond_dv (a b : Z) : Q :=
  Qabs (inject_Z a + inject_Z b * sl12_xpi_pi_bracket)%Q.

(* the Hp positivity limb at the witness carrier: the born proof the  *)
(* consumption slot needs (the sum-of-nonneg shape of                 *)
(* sl12_env_hp at sl2_rint_recast.v:349-362, one limb here). *)
Lemma uncond_dv_pos : forall a b : Z, piu_mu_QleT 0 (uncond_dv a b).
Proof.
  intros a b. apply piu_mu_QleT_i. unfold uncond_dv.
  apply Qabs_nonneg.
Defined.

(* ================================================================== *)
(* Section 4. The pointwise cage face and the born-belt verdicts at   *)
(*            the (13/400) rate.                                      *)
(* ================================================================== *)

(* THE cage face at the witness columns, in the Section EC bound form *)
(* (piu_zz_e_carrier.v:666-667) and the fourth-slot consumption shape *)
(* (piu1932_uncond_zz.v:81-82).  Statement-only: the face is NOT      *)
(* supplied - the belt verdicts below pin it machine-dead on the      *)
(* whole born window at this carrier, and the registered supply route *)
(* is the SL2 carrier swap off the Q layer (sl2_rint_recast.v:323-345, *)
(* route debt there). *)
Definition uncond_hcage_face : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT' (uncond_dv (uncond_A n) (uncond_B n))
      (Qpower (13 # 400)%Q (Z.of_nat n)).

(* the born-window belt evaluated at the frozen columns (which are   *)
(* the witness columns on n = 1..40 by Section 2; the frozen rows    *)
(* keep the belt inside table lookup - the live assembly chain is    *)
(* not re-triggered per belt row). *)
Definition uncond_cage_belt : list bool :=
  map (fun n => Qle_bool (uncond_dv (planb3_g1_A n) (planb3_g1_B n))
                         (Qpower (13 # 400)%Q (Z.of_nat n))) (seq 1 40).

(* THE belt verdict: the pointwise cage bound (13/400)^n is dead at   *)
(* every one of the forty born indices at the pinned witness carrier  *)
(* (first-hand exact rational computation; the exact-arithmetic       *)
(* mirror rerun reproduces the in-tree 3/20 band row first, so the    *)
(* instrument is validated against the certified survey row). *)
Example uncond_cage_belt_dead_40 : uncond_cage_belt = repeat false 40.
Proof. vm_compute. reflexivity. Qed.

(* the endpoint marks in the in-tree refutation shape: the strict    *)
(* fail pin at the belt ends, the n = 1 leg through the live witness *)
(* assembly columns, the n = 40 leg at the frozen twin row. *)
Example uncond_cage_dead_1 :
  piu_mu_QltT (Qpower (13 # 400)%Q (Z.of_nat 1%nat))
    (uncond_dv (uncond_A 1) (uncond_B 1)).
Proof. apply piu_mu_QltT_i. vm_compute. reflexivity. Defined.

Example uncond_cage_dead_40 :
  piu_mu_QltT (Qpower (13 # 400)%Q (Z.of_nat 40%nat))
    (uncond_dv (planb3_g1_A 40) (planb3_g1_B 40)).
Proof. apply piu_mu_QltT_i. vm_compute. reflexivity. Defined.

(* ================================================================== *)
(* Section 5. The n >= 3001 lcm double wall faces (statement-only     *)
(*            at the witness namespace; the exact-form flips to the   *)
(*            closed donors are deferred with coordinates).           *)
(* ================================================================== *)

(* the two wall faces, aliased verbatim so the witness namespace owns *)
(* the statements with zero content loss. *)
Definition uncond_wall_rs12_face : Set := wall_S_rs12_form.

Definition uncond_wall_cp89_face : Set := wall_S_cp89_form.

(* deferred wiring (the exact-form flip discipline of                 *)
(* cwb_wall_cp89_closed.v:24-27: Theorem uncond_wall_X :              *)
(* uncond_wall_X_face := exact <closed donor>).  First-hand status on *)
(* this machine: cwb_wall_cp89_closed.vo is present but does not      *)
(* load (its dependency cwb_wall_rs12_closed.vo is absent); the       *)
(* rebuild attempt of cwb_wall_rs12_closed stops because              *)
(* cwb_wall_hstep_closed.vo is stale over the reworked                *)
(* cwb_wall_hstep_strip_basez.vo; the rebuild attempt of              *)
(* cwb_wall_hstep_closed stops because it requires                    *)
(* cwb_wall_hstep_strip_applypin whose source is absent while its     *)
(* stale .vo remains.  The zone carries a same-day rework by another  *)
(* seat (strip_basez.v reworked and rebuilt, hstep_closed.v edited),  *)
(* so the repair belongs to that lane and is not forced from here.    *)
(* Gap coordinates: cwb_wall_rs12_closed.vo missing;                  *)
(* cwb_wall_hstep_closed.vo stale over cwb_wall_hstep_strip_basez;    *)
(* cwb_wall_hstep_strip_applypin orphaned (.vo present, .v absent).   *)
(* The alternative R-line donor rcarrier_wall_closed.v is likewise    *)
(* without a loadable .vo in this tree state. *)

(* gap registration, independent of the tear: the wall closes lcm     *)
(* growth (n >= 3001), not the cage.  No bridge exists in this tree   *)
(* from the wall chain to the cage face (the L_n growth face          *)
(* sl12_lzn_pow_bound_face at sl2_anchor_carrier.v:46-50 is           *)
(* statement-only), and the wall window starts at 3001, so the        *)
(* n > 40 cage leg of the group plan has no in-tree exact route; it   *)
(* rides the same carrier-swap route debt as the born window. *)

(* ================================================================== *)
(* Section 6. Extraction face (the witness symbols).                  *)
(* ================================================================== *)

Extraction "uncond_witness_extract"
  uncond_A uncond_B uncond_dv uncond_cage_belt.

(* ================================================================== *)
(* Section 7. Assumption audit (per named face, tail).                *)
(* ================================================================== *)

Print Assumptions uncond_abqA_transfer.
Print Assumptions uncond_abqB_transfer.
Print Assumptions uncond_dv_pos.
Print Assumptions uncond_belt_calA_1.
Print Assumptions uncond_belt_calA_2.
Print Assumptions uncond_belt_calA_3.
Print Assumptions uncond_belt_calA_4.
Print Assumptions uncond_belt_calA_5.
Print Assumptions uncond_belt_calA_6.
Print Assumptions uncond_belt_calB_1.
Print Assumptions uncond_belt_calB_2.
Print Assumptions uncond_belt_calB_3.
Print Assumptions uncond_belt_calB_4.
Print Assumptions uncond_belt_calB_5.
Print Assumptions uncond_belt_calB_6.
Print Assumptions uncond_belt_calA_7.
Print Assumptions uncond_belt_calB_7.
Print Assumptions uncond_belt_calA_20.
Print Assumptions uncond_belt_calB_20.
Print Assumptions uncond_belt_calA_40.
Print Assumptions uncond_belt_calB_40.
Print Assumptions uncond_cage_belt_dead_40.
Print Assumptions uncond_cage_dead_1.
Print Assumptions uncond_cage_dead_40.
Print Assumptions uncond_wall_rs12_face.
Print Assumptions uncond_wall_cp89_face.
Print Assumptions uncond_hcage_face.
Print Assumptions uncond_cage_belt.
