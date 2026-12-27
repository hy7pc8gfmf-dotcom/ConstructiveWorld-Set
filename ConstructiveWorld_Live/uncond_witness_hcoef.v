(* ===================================================================== *)
(* ConstructiveWorld-Set, ConstructiveWorld_Live - uncond_witness_hcoef:  *)
(* the unconditional witness seat for the Hp and Hcoef premise legs.      *)
(* ===================================================================== *)
(** * uncond_witness_hcoef: the witness (A, B, dv) and its two legs.
    Mission.  The witness seat for Hp (the pointwise nonnegativity of
      the residual mirror dv, piu1932_uncond_zz.v:63) and Hcoef (the
      coefficient bound at the tree pin sigma = 12, the interface face
      piu1932_uncond_zz.v:68-71).  A and B alias the ZZ2020 frozen
      calibration channels; dv is the |q*x - p| face at the rational
      pin x = 355.  Verdicts: Hp holds; Hcoef at sigma = 12 is
      machine-refuted (uwh_hcoef12_refuted); the whole-window supply
      exists at the minimal pin sigma = 18 (uwh_sigma18_supply); the
      sigma = 17 line dies at exactly the n = 5 A column; terminal
      state at sigma = 12: QUALIFY-DEFER (GAP coordinates, Section 6).
    Dependencies.  Stdlib QArith, ZArith, List, Extraction;
      piu_mu_criterion (the carriers :39-55, the bridge :60);
      planb3_g1_calib (the frozen tables); piu_zz_e_carrier (the pin).
    References.  piu1932_uncond_zz.v:61-88; piu_zz_e_carrier.v:637-672;
      zt21_hcoef_narrowed.v; uncond_witness.v (the same-day sibling
      landing: the assembly channel, the SL2-anchor mirror, the Hp leg
      uncond_dv_pos, the born-window belt).
    Constructivity.  All named statements Set-carried; machine bites
      close by kernel computation; zero axioms, zero postulated gaps;
      every Print Assumptions reads Closed under the global context.
    Build.  coqc -native-compiler no -q -Q ConstructiveWorld_Live ""
      ConstructiveWorld_Live/uncond_witness_hcoef.v (Rocq 9.3.0, serial
      single lane under the cpu_guard form, cwd the
      ConstructiveWorld-Set root).
*)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
Import ListNotations.

Require Import piu_mu_criterion.
Require Import planb3_g1_calib.
Require Import piu_zz_e_carrier.

(* ==== Section 1. The witness channels: the ZZ-line frozen table lines. ==== *)

Definition uwh_A : nat -> Z := planb3_g1_A.
Definition uwh_B : nat -> Z := planb3_g1_B.

(* window agreement bites: the witness channels are the frozen table *)
(* channels, kernel-checked over the whole 40-column window.          *)
Example uwh_A_window_agree :
  forallb (fun i => Z.eqb (uwh_A i) (planb3_g1_A i)) (seq 1 40) = true.
Proof. vm_compute. reflexivity. Qed.

Example uwh_B_window_agree :
  forallb (fun i => Z.eqb (uwh_B i) (planb3_g1_B i)) (seq 1 40) = true.
Proof. vm_compute. reflexivity. Qed.

(* window spot columns (the same shape the calibration face carries). *)
Example uwh_A1_spot : uwh_A 1 = 22544%Z.
Proof. reflexivity. Qed.

Example uwh_B1_spot : uwh_B 1 = (-7176)%Z.
Proof. reflexivity. Qed.

(* ==== Section 2. The residual mirror dv and the Hp leg. ==== *)

(* the |q*x - p| residual-mirror face at the rational pin x = 355;       *)
(* Q-valued, informative, nonnegative by construction.  The general      *)
(* irrational carrier face of the sibling landing (the SL2 rational      *)
(* pi-bracket anchor) is the stronger instantiation; this pin keeps the  *)
(* seat self-sufficient and carries no irrationality claim.              *)
Definition uwh_dv (q p : Z) : Q := inject_Z (Z.abs (355 * q - p)).

(* The Hp leg: the L63 interface statement face, supplied unconditionally *)
(* on the witness mirror.                                                 *)
Theorem uwh_Hp : forall q p : Z, piu_mu_QleT 0 (uwh_dv q p).
Proof.
  intros q p. unfold uwh_dv.
  exact (piu_mu_Zle_Qle 0%Z (Z.abs (355 * q - p))
           (Z.abs_nonneg (355 * q - p))).
Qed.

(* ==== Section 3. The tree pin and the Hcoef demand face at sigma 12. ==== *)

Example uwh_sigma12_pin : Nat.eqb piu_zz_ec_sigma 12 = true.
Proof. vm_compute. reflexivity. Qed.

(* the Hcoef demand face: the L68-71 interface statement shape at the    *)
(* tree pin sigma = 12, instantiated at the witness channels.            *)
Definition uwh_hcoef12_face : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (uwh_A n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n))%Z)
      (piu_mu_ZleT (Z.abs (uwh_B n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n))%Z).

(* THE machine verdict at sigma = 12: the demand face is not merely      *)
(* unsupplied here - it is refuted, first-hand and kernel-only.  The     *)
(* discharge computes the witness column at n = 1 down to                *)
(* (22544 <= 4096)%Z, which the kernel reduces to False.                 *)
Theorem uwh_hcoef12_refuted : uwh_hcoef12_face -> False.
Proof.
  intro H. destruct (H 1%nat) as [HA HB].
  destruct HA as [Hle].
  vm_compute in Hle.
  exact (Hle eq_refl).
Qed.

(* the sigma = 18 mark at the founding column (the supply pin of         *)
(* Section 5 covers this column). *)
Example uwh_sigma18_n1 :
  Z.leb (Z.abs (uwh_A 1)) (2 ^ Z.of_nat (18 * 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ==== Section 4. The frozen-window census at the three pins. ==== *)

(* at the tree pin sigma = 12: both alive-column lists are empty - no    *)
(* column of the 40-column window satisfies the demand on either         *)
(* channel. *)
Example uwh_sigma12_A_alive_empty :
  filter (fun n => Z.leb (Z.abs (uwh_A n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n)))
         (seq 1 40) = [].
Proof. vm_compute. reflexivity. Qed.

Example uwh_sigma12_B_alive_empty :
  filter (fun n => Z.leb (Z.abs (uwh_B n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n)))
         (seq 1 40) = [].
Proof. vm_compute. reflexivity. Qed.

(* the sigma = 17 line: the A channel dies at exactly the n = 5 column  *)
(* (the registered narrow-seat tension), the B channel clears already.  *)
Example uwh_sigma17_A_dead_only5 :
  filter (fun n => negb (Z.leb (Z.abs (uwh_A n)) (2 ^ Z.of_nat (17 * n))))
         (seq 1 40) = [5%nat].
Proof. vm_compute. reflexivity. Qed.

Example uwh_sigma17_B_alive_empty :
  filter (fun n => negb (Z.leb (Z.abs (uwh_B n)) (2 ^ Z.of_nat (17 * n))))
         (seq 1 40) = [].
Proof. vm_compute. reflexivity. Qed.

(* the sigma = 18 pin: both dead-column lists are empty, so 18 is the   *)
(* minimal whole-window pin (every pin at most 17 stays dead at the     *)
(* n = 5 A column, since 2^(s*n) grows monotonically in s for n >= 1).  *)
Example uwh_sigma18_A_alive_all :
  filter (fun n => negb (Z.leb (Z.abs (uwh_A n)) (2 ^ Z.of_nat (18 * n))))
         (seq 1 40) = [].
Proof. vm_compute. reflexivity. Qed.

Example uwh_sigma18_B_alive_all :
  filter (fun n => negb (Z.leb (Z.abs (uwh_B n)) (2 ^ Z.of_nat (18 * n))))
         (seq 1 40) = [].
Proof. vm_compute. reflexivity. Qed.

(* ==== Section 5. The whole-window supply at the pin sigma = 18. ==== *)

(* out-of-window columns: both frozen channels fall to the default 0. *)
Lemma uwh_A_out : forall n : nat, uwh_A (41 + n) = 0%Z.
Proof.
  intro n. unfold uwh_A, planb3_g1_A. cbn [planb3_g1_A Nat.add]. reflexivity.
Qed.

Lemma uwh_B_out : forall n : nat, uwh_B (41 + n) = 0%Z.
Proof.
  intro n. unfold uwh_B, planb3_g1_B. cbn [planb3_g1_B Nat.add]. reflexivity.
Qed.

Definition uwh_sigma : nat := 18%nat.

Example uwh_sigma18_pin : Nat.eqb uwh_sigma 18 = true.
Proof. vm_compute. reflexivity. Qed.

(* the whole-window supply: every nat column satisfies the coefficient  *)
(* bound at the pin sigma = 18 on the witness channels - the 41         *)
(* concrete window columns (n = 0..40) close by kernel computation, the *)
(* tail closes at the frozen default 0.                                 *)
Theorem uwh_sigma18_supply : forall n : nat,
  piu_mu_and2
    (piu_mu_ZleT (Z.abs (uwh_A n)) (2 ^ Z.of_nat (uwh_sigma * n))%Z)
    (piu_mu_ZleT (Z.abs (uwh_B n)) (2 ^ Z.of_nat (uwh_sigma * n))%Z).
Proof.
  intro n.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|x]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - (* the tail n = 41 + x: both channels fall to the frozen default 0. *)
    cbn [uwh_A uwh_B planb3_g1_A planb3_g1_B]. rewrite !Z.abs_0.
    apply piu_mu_and2_i; apply piu_mu_ZleT_i;
      exact (Z.pow_nonneg 2 (Z.of_nat (uwh_sigma * (41 + x))) Z.le_0_2).
Qed.

(* ==== Section 6. The GAP coordinates. ==== *)

(* GAP coordinates, recorded for the dispatch layer.                    *)
(* GAP 0 (workspace collision, registered not repaired): the ask-side   *)
(*   artifact name uncond_witness.v is occupied by the same-day         *)
(*   sibling landing (the Hcage-seat artifact: the total closed-form    *)
(*   assembly channels, the SL2-anchor residual mirror, the Hp leg      *)
(*   uncond_dv_pos there, and its born-window consistency belt that     *)
(*   identifies its columns with the frozen rows of this file over the  *)
(*   window).  Its .vo was absent mid-ask (removed by a concurrent      *)
(*   lane while its source stayed in place), so this file is           *)
(*   self-sufficient over the frozen channels and byte-untouched the    *)
(*   sibling; the namespace transfer of the verdicts below rides the    *)
(*   sibling landing and its belt.                                      *)
(* GAP 1 (the Hcoef leg at the tree pin sigma = 12): the demand face    *)
(*   uwh_hcoef12_face is machine-refuted (uwh_hcoef12_refuted) and      *)
(*   both alive-column lists are empty over the window (Section 4).     *)
(*   The supply line that carries the residual gap is the narrow seat   *)
(*   zt21_hcoef_narrowed (its Sections 5-6 name the two premise         *)
(*   interfaces: the n = 5 A-column tension and the tail beyond the     *)
(*   machine-checked columns); the whole-window supply at the minimal   *)
(*   pin sigma = 18 is uwh_sigma18_supply here.                         *)
(* GAP 2 (the general-n channel supply): the closed-form or recurrence  *)
(*   face of the calibration channels beyond the frozen window is the   *)
(*   registered upstream debt of the calibration face                   *)
(*   (planb3_g1_calib.v:1-35); this file carries the frozen default     *)
(*   beyond the window and back no ZZ2020 claim out of the window, so   *)
(*   no recurrence is minted here.                                      *)

(* ==== Section 7. The assumption audit and the extraction payload. ==== *)

Print Assumptions uwh_Hp.
Print Assumptions uwh_hcoef12_refuted.
Print Assumptions uwh_sigma18_supply.
Print Assumptions uwh_sigma12_A_alive_empty.
Print Assumptions uwh_sigma12_B_alive_empty.
Print Assumptions uwh_sigma17_A_dead_only5.
Print Assumptions uwh_sigma17_B_alive_empty.
Print Assumptions uwh_sigma18_A_alive_all.
Print Assumptions uwh_sigma18_B_alive_all.
Print Assumptions uwh_A_window_agree.
Print Assumptions uwh_B_window_agree.
Print Assumptions uwh_A_out.
Print Assumptions uwh_B_out.

Separate Extraction uwh_A uwh_B uwh_dv uwh_sigma.
