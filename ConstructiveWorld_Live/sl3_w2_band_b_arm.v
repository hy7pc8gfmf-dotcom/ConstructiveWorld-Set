(* ========================================================================= *)
(* Mission. The standalone B-arm band-swap interface unit: the two Set       *)
(* contract faces at a carried band argument (the ZleT dialect arm and the   *)
(* QleT' dialect arm), the two agreement bites, the two upward band lifts,   *)
(* the two named band-17-to-18 instances, the B-arm projection out of the    *)
(* joint slot face, and the table-domain fit census of the B channel with    *)
(* its anchors.                                                              *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia/Qpower; S01_BaseRing (Id,    *)
(* NatLe, NatLe_lift/NatLe_drop); S02_CauchyComplete (QleT', QltT,           *)
(* Qle_to_QleT'/QleT'_to_Qle); piu_mu_criterion (ZleT order carrier, and2    *)
(* conjunction carrier); piu_zz_sigma_decay (piu_zz_hcoef17_B);              *)
(* planb1_hcage_zerotouch_prescription (planb_b_hcoef17); planb3_g1_calib    *)
(* (planb3_g1_B); sl3_d1_sigma_lift (joint slot face, Q-power engine).       *)
(* References. The upstream b1 slot faces and their specialized isomorphs;   *)
(* the joint slot face of the upstream lift unit; the P4-era joint face; the *)
(* calibration table and its fit certificate.                                *)
(* Constructivity. All thirteen named faces are Set-carried and free of      *)
(* assumptions: nat order premises ride on NatLe, Q order atoms on the       *)
(* decidable QleT'/QltT reflection, Z order atoms on the ZleT carrier; the   *)
(* two agreement bites are two-way transports on the and2 carrier and the    *)
(* three census anchors are Id / QltT certificates; every proof closes       *)
(* Defined; vm_compute is confined to the three concrete numeric anchors;    *)
(* Prop arithmetic stays inside proofs.                                      *)
(* Build. rocq c -native-compiler no -q -Q <live root> "" sl3_w2_band_b_arm.v *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Qpower.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import piu_zz_sigma_decay.
Require Import planb1_hcage_zerotouch_prescription.
Require Import planb3_g1_calib.
Require Import sl3_d1_sigma_lift.

(* ================================================================ *)
(* Section 1. The contract faces (sigma-specialized).               *)
(* ================================================================ *)

(* The standalone B arm of the slot dialect at the band argument s:  *)
(* the carried contract for the B-side growth account alone.  This   *)
(* is the interface the B-only reduction consumes (the upstream       *)
(* criterion binds its B premise through this arm shape after its     *)
(* A-arm premise drops at the sole destruct position).  Contract      *)
(* face, declared and not discharged here: its universal supply is   *)
(* the N5/N6' construction product registered in the upstream decay  *)
(* unit.                                                             *)
Definition sl3_w2_band_b_slot_arm (B : nat -> Z) (s : nat) : Set :=
  forall n : nat,
    piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (s * n))%Z.

(* The QleT'-dialect B arm at the band argument s: the isomorph of   *)
(* the upstream b1 B-face with the band carried as an explicit       *)
(* argument.  Contract face, declared and not discharged here for    *)
(* the same supply reason.                                           *)
Definition sl3_w2_band_b_qpow_arm (B : nat -> Z) (s : nat) : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT' (inject_Z (Z.abs (B n)))
      (Qpower (inject_Z 2) (Z.of_nat (s * n))).

(* ================================================================ *)
(* Section 2. Agreement bites.                                      *)
(* ================================================================ *)

(* At band 17 the specialized QleT' B arm unfolds exactly to the     *)
(* upstream b1 B-face applied at its own carrier (piu_zz_hcoef17_B): *)
(* the two types are convertible, so the agreement is a two-way      *)
(* transport on the Set conjunction carrier whose legs are the       *)
(* identity function.                                                *)
Lemma sl3_w2_band_b17_qpow_agrees_tree :
  forall B : nat -> Z,
    piu_mu_and2
      (piu_zz_hcoef17_B B -> sl3_w2_band_b_qpow_arm B 17)
      (sl3_w2_band_b_qpow_arm B 17 -> piu_zz_hcoef17_B B).
Proof.
  intros B.
  apply piu_mu_and2_i.
  - intros H. exact H.
  - intros H. exact H.
Defined.

(* The P4-era joint face at 17 agrees with the band-17 instance of    *)
(* the specialized joint slot face: the two faces are inter-derivable *)
(* supply predicates.  The carried slot face is seated on the QleT'   *)
(* dialect while the joint face is seated on the ZleT dialect, so the *)
(* agreement is a two-way transport through the inject_Z order       *)
(* reflection.  The projection below consumes the carried form.       *)
Lemma sl3_w2_band_planb17_agrees_slot17 :
  forall (A B : nat -> Z),
    piu_mu_and2
      (planb_b_hcoef17 A B -> sl3_hcoef_slot_face A B 17)
      (sl3_hcoef_slot_face A B 17 -> planb_b_hcoef17 A B).
Proof.
  intros A B.
  assert (Hfwd : forall x y : Z, (x <= y)%Z -> inject_Z x <= inject_Z y).
  { intros x y Hxy. unfold Qle, inject_Z. cbn. lia. }
  assert (Hrev : forall x y : Z, inject_Z x <= inject_Z y -> (x <= y)%Z).
  { intros x y Hxy. unfold Qle, inject_Z in Hxy. cbn in Hxy. lia. }
  apply piu_mu_and2_i.
  - intros H n.
    destruct (H n) as [HA HB].
    apply piu_mu_and2_i.
    + apply Qle_to_QleT'.
      destruct HA as [HA].
      exact (Hfwd _ _ HA).
    + apply Qle_to_QleT'.
      destruct HB as [HB].
      exact (Hfwd _ _ HB).
  - intros H n.
    destruct (H n) as [HA HB].
    apply piu_mu_and2_i.
    + apply piu_mu_ZleT_i.
      exact (Hrev _ _ (QleT'_to_Qle _ _ HA)).
    + apply piu_mu_ZleT_i.
      exact (Hrev _ _ (QleT'_to_Qle _ _ HB)).
Defined.

(* ================================================================ *)
(* Section 3. The upward band lifts and the named instances.        *)
(* ================================================================ *)

(* Band-direction honesty: only the upward band (s <= s') is cast    *)
(* here.  The downward band (a supply at s' > s against a contract   *)
(* at s) is false in general - no downward bridge is cast or         *)
(* claimed.  No full-table band-17 A-arm face is cast either: the    *)
(* machine-checked tension certificate at n = 5 refutes that form    *)
(* upstream and stays an asset.                                      *)
(* The ZleT-dialect upward lift: a B-arm supply at s discharges the  *)
(* B arm at s' >= s.  Engine: s <= s' gives s * n <= s' * n, hence   *)
(* 2^(s*n) <= 2^(s'*n) by the Z exponent monotonicity, and the arm   *)
(* re-seats under its constructor over the transitivity chain.  The  *)
(* nat order premise rides the NatLe carrier.                        *)
Theorem sl3_w2_band_b_slot_arm_lift :
  forall (B : nat -> Z) (s s' : nat), NatLe s s' ->
    sl3_w2_band_b_slot_arm B s -> sl3_w2_band_b_slot_arm B s'.
Proof.
  intros B s s' Hs H.
  apply NatLe_drop in Hs.
  unfold sl3_w2_band_b_slot_arm in H |- *.
  intros n.
  destruct (H n) as [HB].
  assert (Hmono : (2 ^ Z.of_nat (s * n) <= 2 ^ Z.of_nat (s' * n))%Z).
  { apply (Z.pow_le_mono_r 2%Z (Z.of_nat (s * n)) (Z.of_nat (s' * n))).
    - lia.
    - apply (proj1 (Nat2Z.inj_le (s * n) (s' * n))).
      apply Nat.mul_le_mono_r. exact Hs. }
  apply piu_mu_ZleT_i.
  exact (Z.le_trans _ _ _ HB Hmono).
Defined.

(* The QleT'-dialect upward lift: a B-arm supply at s discharges the *)
(* B arm at s' >= s.  Engine: unpack the QleT' certificate into Qle,  *)
(* chain the dyadic exponent bound (the upstream engine lemma on the *)
(* NatLe carrier), re-certify with the Qle bridge.                    *)
Theorem sl3_w2_band_b_qpow_arm_lift :
  forall (B : nat -> Z) (s s' : nat), NatLe s s' ->
    sl3_w2_band_b_qpow_arm B s -> sl3_w2_band_b_qpow_arm B s'.
Proof.
  intros B s s' Hs H.
  apply NatLe_drop in Hs.
  unfold sl3_w2_band_b_qpow_arm in H |- *.
  intros n.
  apply Qle_to_QleT'.
  apply (Qle_trans (inject_Z (Z.abs (B n)))
                   (Qpower (inject_Z 2) (Z.of_nat (s * n)))
                   (Qpower (inject_Z 2) (Z.of_nat (s' * n)))).
  - exact (QleT'_to_Qle _ _ (H n)).
  - assert (Hmn : (s * n <= s' * n)%nat)
      by (apply Nat.mul_le_mono_r; exact Hs).
    exact (QleT'_to_Qle _ _
             (sl3_qpow2_le_mono_natT (s * n) (s' * n)
                (NatLe_lift _ _ Hmn))).
Defined.

(* The named ZleT-dialect instance: the B arm lifts from band 17 to  *)
(* band 18 (the successor leg of the upward lift; the pinned values  *)
(* appear only in this named instance shape, mirroring the upstream  *)
(* named-instance pattern).                                          *)
Theorem sl3_w2_band_b_slot_17_to_18 :
  forall B : nat -> Z,
    sl3_w2_band_b_slot_arm B 17 -> sl3_w2_band_b_slot_arm B 18.
Proof.
  intros B H.
  apply (sl3_w2_band_b_slot_arm_lift B 17 18).
  - apply NatLe_lift. apply Nat.le_succ_diag_r.
  - exact H.
Defined.

(* The named QleT'-dialect instance: the B arm lifts from band 17 to *)
(* band 18 through the same upward engine.                           *)
Theorem sl3_w2_band_b_qpow_17_to_18 :
  forall B : nat -> Z,
    sl3_w2_band_b_qpow_arm B 17 -> sl3_w2_band_b_qpow_arm B 18.
Proof.
  intros B H.
  apply (sl3_w2_band_b_qpow_arm_lift B 17 18).
  - apply NatLe_lift. apply Nat.le_succ_diag_r.
  - exact H.
Defined.

(* ================================================================ *)
(* Section 4. The B-arm projection (the B-only route machine face).  *)
(* ================================================================ *)

(* From the joint slot face at any carried band, the B arm alone is  *)
(* recoverable: the joint face is the paired conjunction and its     *)
(* second component, the QleT' certificate of the injected band, is  *)
(* carried back to the ZleT dialect through the inject_Z order       *)
(* reflection.  This is the machine face of the B-only reduction:    *)
(* after the upstream criterion drops its A-arm premise at the sole  *)
(* destruct position, the surviving obligation is the B arm in this  *)
(* shape.  The reverse embedding (a bare B arm into the joint face)  *)
(* is NOT provable without an A-arm supply and is not cast.          *)
Theorem sl3_w2_band_b_of_slot_face :
  forall (A B : nat -> Z) (s : nat),
    sl3_hcoef_slot_face A B s -> sl3_w2_band_b_slot_arm B s.
Proof.
  intros A B s H.
  unfold sl3_hcoef_slot_face in H.
  unfold sl3_w2_band_b_slot_arm.
  intros n.
  destruct (H n) as [_ HB].
  apply piu_mu_ZleT_i.
  assert (Hrev : forall x y : Z, inject_Z x <= inject_Z y -> (x <= y)%Z).
  { intros x y Hxy. unfold Qle, inject_Z in Hxy. cbn in Hxy. lia. }
  exact (Hrev _ _ (QleT'_to_Qle _ _ HB)).
Defined.

(* ================================================================ *)
(* Section 5. The table-domain fit census (machine certificates).    *)
(* ================================================================ *)

(* The B-channel fit census over the calibration table domain: the   *)
(* flag scans n = 1..k and compares the B table magnitude against    *)
(* the dyadic carrier at the carried band.  The flag is a boolean    *)
(* certificate carrier; the anchors below pin it at bands 17 and 18  *)
(* over the full calibration domain n = 1..40, each as a decidable   *)
(* Id certificate of the flag.  These are TABLE-DOMAIN certificates, *)
(* not the universal supply: the B table is a frozen calibration     *)
(* object on n = 1..40 (the out-of-domain value is zero), and the    *)
(* universal B-side account remains the N5/N6' construction product. *)
(* The successor constructor is qualified: the base-ring unit exports  *)
(* a constant of the same short name, which shadows the constructor.  *)
Fixpoint sl3_w2_band_b_fit_flag (s k : nat) : bool :=
  match k with
  | O => true
  | Datatypes.S k' =>
      andb (Z.leb (Z.abs (planb3_g1_B (Datatypes.S k')))
                  (2 ^ Z.of_nat (s * Datatypes.S k')))
           (sl3_w2_band_b_fit_flag s k')
  end.

(* The band-17 whole-table fit census for the B channel: every       *)
(* calibration row satisfies |B n| <= 2^(17 n) on n = 1..40 (the     *)
(* upstream certificate pins only the n = 5 row; this census covers  *)
(* the whole domain machine-side).                                   *)
Example sl3_w2_band_b_fit17_dom40 : Id (sl3_w2_band_b_fit_flag 17 40) true.
Proof. vm_compute. exact id_refl. Defined.

(* The band-18 whole-table fit census for the B channel: every       *)
(* calibration row satisfies |B n| <= 2^(18 n) on n = 1..40 (the     *)
(* head-side certificate for the band-18 target pin's B side).       *)
Example sl3_w2_band_b_fit18_dom40 : Id (sl3_w2_band_b_fit_flag 18 40) true.
Proof. vm_compute. exact id_refl. Defined.

(* The band-12 position is machine-refuted for the B side: the       *)
(* first calibration row already exceeds the carrier, 7176 > 2^12    *)
(* (the upstream A-side refutation precedent, mirrored here for B;   *)
(* the strict order atom rides the decidable QltT reflection of the  *)
(* injected Z values; the supply side can never discharge the        *)
(* band-12 slot).                                                    *)
Example sl3_w2_band_b_sigma12_falsified :
  S02_CauchyComplete.QltT (inject_Z (2 ^ 12)%Z) (inject_Z (Z.abs (planb3_g1_B 1))).
Proof. vm_compute. exact id_refl. Defined.

(* ================================================================ *)
(* Section 6. Assumption audit.                                      *)
(* ================================================================ *)

Print Assumptions sl3_w2_band_b_slot_arm.
Print Assumptions sl3_w2_band_b_qpow_arm.
Print Assumptions sl3_w2_band_b17_qpow_agrees_tree.
Print Assumptions sl3_w2_band_planb17_agrees_slot17.
Print Assumptions sl3_w2_band_b_slot_arm_lift.
Print Assumptions sl3_w2_band_b_qpow_arm_lift.
Print Assumptions sl3_w2_band_b_slot_17_to_18.
Print Assumptions sl3_w2_band_b_qpow_17_to_18.
Print Assumptions sl3_w2_band_b_of_slot_face.
Print Assumptions sl3_w2_band_b_fit_flag.
Print Assumptions sl3_w2_band_b_fit17_dom40.
Print Assumptions sl3_w2_band_b_fit18_dom40.
Print Assumptions sl3_w2_band_b_sigma12_falsified.

(* ================================================================ *)
(* Section 7. Supply-honesty ledger (comment face only - zero        *)
(* statement change).                                                *)
(* ================================================================ *)

(* SUPPLY-HONESTY LEDGER:                                            *)
(*   The two contract faces in Section 1 are declared and not       *)
(*   discharged here: their universal supply is the B-side growth    *)
(*   account of the N5/N6' construction scope, registered in the     *)
(*   upstream decay unit and in the survey volume.                   *)
(*   The delivery is sigma-specialized: the band argument is         *)
(*   carried on both faces and on both lifts; the pinned values 17   *)
(*   and 18 appear only in the named upward instances (Section 3)    *)
(*   and in the table-domain certificates (Section 5) - no pinned-   *)
(*   value universal supply face is cast.                            *)
(*   The two agreement bites (Section 2) are two-way Set transports: *)
(*   the first pairs two convertible types; the second pairs the     *)
(*   ZleT-dialect joint face with the QleT'-dialect carried slot     *)
(*   face through the inject_Z order reflection.                     *)
(*   Band direction: upward only.  The downward direction is false   *)
(*   in general; no downward bridge is cast or claimed in this       *)
(*   file.  The band-12 position is machine-refuted for the B side   *)
(*   (the Section 5 anchor) and is not delivered.                    *)
(*   No full-table band-17 A-arm face exists here or upstream: the   *)
(*   machine-checked tension certificate at n = 5 refutes that form  *)
(*   and is an asset, not bypassed by any statement in this file.    *)
(*   The Section 5 census is table-domain only (n = 1..40 over the   *)
(*   frozen calibration table); it is a head-side certificate, not   *)
(*   a universal claim.                                              *)
(*   Consumption path: the projection (Section 4) plus the           *)
(*   agreement bites (Section 2) wire the P4-era joint face into the *)
(*   standalone B arm; the companion migration unit lifts the B arm  *)
(*   across the dialects and onto the band-18 target pin.            *)
