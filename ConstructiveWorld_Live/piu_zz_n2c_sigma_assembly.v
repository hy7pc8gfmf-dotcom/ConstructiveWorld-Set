(* ========================================================================= *)
(* Module   : piu_zz_n2c_sigma_assembly                                      *)
(* Mission. Assembly-surface constants face for the coefficient system       *)
(*   A_{n,j} (real part of the j-th summand of the Gaussian-pair kernel at   *)
(*   depth n): lifts the kernel crude envelope |A_{n,j}| <= 2^{37n} (j <=    *)
(*   3n) onto QleT'; fixes the sharp obligation face |A_{n,j}| <= 2^{17n}    *)
(*   with exact finite certificates at n = 1, 2 and the power-form witness   *)
(*   |A_{1,1}|^50 <= 2^847; carries the integer cover 21852^2 * E_up <=      *)
(*   2^39 (Q face of sigma <= 17); value-pins piu_zzc_mu_zz_lower; records   *)
(*   the anchors kappa = 2^14 * 3^7, c0 = 1/(2*kappa), N0 = 1348, the pin    *)
(*   order 13/400 < 373/2500 < 3/20 < 1/2, tau closure (1,2), and the head   *)
(*   constant C(1) = 375^187/(187*373^187) inside simple-fraction brackets.  *)
(* Dependencies. S02_CauchyComplete (QltT :150, QleT' :201, Qle_to_QleT'     *)
(*   :217, QeqT :227); piu_zz_kernel_sum (qleT :44, zz_seq :291,             *)
(*   piu_zz_Aj :609, piu_zz_crude_size :964); piu_zz_sigma_decay (bridge     *)
(*   piu_zz_qleT_to_QleT' :45, face piu_zz_A_allj_le17_face :80);            *)
(*   piu_zz_constants (piu_zzc_mu_zz_lower :129); piu_zz_cage_constants      *)
(*   (piu_zz_c5_21852_sq_Eup_le_2pow39 :291, piu_zz_c7_Casm_bound_v187 :317);*)
(*   stdlib QArith/ZArith/Lia/Setoid/List.                                   *)
(* References. Zeilberger-Zudilin, Moscow J. Comb. Number Theory 9 (2020)    *)
(*   407-419; statement modules piu_zz_kernel_sum/sigma_decay/cage_constants.*)
(* Constructivity. All conclusion faces are Set-carried (QltT/QleT'/QeqT,    *)
(*   decidable boolean identities over Id); no sigT embedding, no Prop       *)
(*   component inside any Set face; the sharp envelope stays a defined       *)
(*   obligation face that no proof consumes; every declaration closes        *)
(*   Defined (zero Qed; this piece hosts no pure-Prop proof bridge);         *)
(*   vm_compute is confined to concrete numeric pins.                        *)
(* Build. rocq c -native-compiler no -q -Q <this tree> "" piu_zz_n2c_sigma_assembly.v *)
(* ========================================================================= *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import Lia.
From Stdlib Require Import Setoid.
From Stdlib Require Import List.
Require Import S02_CauchyComplete.
Require Import piu_zz_kernel_sum.
Require Import piu_zz_constants.
Require Import piu_zz_cage_constants.
Require Import piu_zz_sigma_decay.

(* ================================================================= *)
(* Section 1. The kernel crude envelope |A_{n,j}| <= 2^{37n} for      *)
(* j <= 3n enters the QleT' world through the sigma-decay bridge and  *)
(* the kernel envelope theorem. The bound is stated with the literal  *)
(* 2^(37n) fraction form; a concrete-depth QeqT form check witnesses  *)
(* that the Qpower notation (inject_Z 2) 37 and the fraction          *)
(* (2^37 # 1) agree as Q values (symbolic-n conversion is not         *)
(* claimed and not needed). The exponent powers stay in the binary Z  *)
(* domain: a unary-nat 2^37 is not a feasible computation, Z.pow is.  *)
(* ================================================================= *)

Lemma piu_zz_crude_relay_37 :
  forall n j : nat, (j <= 3 * n)%nat ->
    S02_CauchyComplete.QleT' (Qabs (piu_zz_Aj n j))
      ((Z.of_nat (2 ^ (37 * n)) # 1)%Q).
Proof.
  intros n j Hj.
  apply piu_zz_qleT_to_QleT'.
  apply piu_zz_crude_size.
  exact Hj.
Defined.

Lemma piu_zz_pow_form_check_n1 :
  S02_CauchyComplete.QeqT (Qpower (inject_Z 2) (Z.of_nat 37))
    ((2 ^ 37)%Z # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

(* ================================================================= *)
(* Section 2. The sharp obligation face |A_{n,j}| <= 2^{17n} for all  *)
(* j <= 3n (the acceptance object, A-value semantics) and its exact   *)
(* finite certificates. The face below is syntactically the all-index *)
(* envelope piu_zz_A_allj_le17_face of piu_zz_sigma_decay; it stays   *)
(* an obligation here: depths n >= 3 remain on the obligation face,   *)
(* and the finite certificates cover n = 1, 2 only (the term          *)
(* reduction behind piu_zz_Aj stops yielding a verdict from depth 3   *)
(* on). The universal sharpening 37 -> 17 is the carried obligation   *)
(* of the consumers of this face.                                     *)
(* ================================================================= *)

Definition piu_zz_crude_size_sharp : Set :=
  forall n j : nat, (j <= 3 * n)%nat ->
    S02_CauchyComplete.QleT' (Qabs (piu_zz_Aj n j))
      (Qpower (inject_Z 2) (Z.of_nat (17 * n))).

(* Exact finite certificate at a fixed depth n: a boolean conjunction *)
(* (forallb) over the index list zz_seq (3n+1) = [0, ..., 3n]; the    *)
(* integer threshold 17 needs no power form, the direct exact Q       *)
(* comparison is the certificate.                                     *)
Definition piu_zz_finite_le17_flag (n : nat) : bool :=
  forallb (fun j => Qle_bool (Qabs (piu_zz_Aj n j))
                             (Qpower (inject_Z 2) (Z.of_nat (17 * n))))
          (zz_seq (3 * n + 1)).

(* Spec: a true finite certificate discharges the sharp face on 0..3n. *)
Lemma piu_zz_finite_le17_spec :
  forall n j : nat, (j <= 3 * n)%nat ->
    piu_zz_finite_le17_flag n = true ->
    S02_CauchyComplete.QleT' (Qabs (piu_zz_Aj n j))
      (Qpower (inject_Z 2) (Z.of_nat (17 * n))).
Proof.
  intros n j Hj H. unfold piu_zz_finite_le17_flag in H.
  rewrite forallb_forall in H.
  assert (Hlt : (j < 3 * n + 1)%nat) by lia.
  assert (Hin : forall k j0 : nat, (j0 < k)%nat -> In j0 (zz_seq k)).
  { intros k. induction k as [| k IHk]; intros j0 Hk.
    - exfalso. lia.
    - cbn [zz_seq In]. destruct (Nat.eq_dec j0 k) as [E | Hne].
      + subst. left. reflexivity.
      + right. apply IHk. lia. }
  specialize (H j (Hin (3 * n + 1)%nat j Hlt)).
  unfold S02_CauchyComplete.QleT'.
  rewrite H. reflexivity.
Defined.

(* Depth n = 1 and n = 2 certificates, all j: exact Q comparison. *)
Lemma piu_zz_finite_le17_n1 : piu_zz_finite_le17_flag 1 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_finite_le17_n2 : piu_zz_finite_le17_flag 2 = true.
Proof. vm_compute. reflexivity. Defined.

(* Power-form witness (fractional-threshold shape: the value raised   *)
(* to the denominator power against the base raised to the numerator  *)
(* power): |A_{1,1}|^50 <= 2^847.                                     *)
Lemma piu_zz_power_flag_n1_j1 :
  S02_CauchyComplete.QleT'
    (Qpower (Qabs (piu_zz_Aj 1 1)) 50%Z)
    (Qpower (inject_Z 2) 847%Z).
Proof. vm_compute. reflexivity. Defined.

(* ================================================================= *)
(* Section 3. Integer assembly cover: 21852^2 * E_up <= 2^39, the Q   *)
(* face of the assembly constant bound sigma <= 17; judgment is       *)
(* carried by the cage-constants certificate consumed below.          *)
(* ================================================================= *)

Definition piu_zz_sigma_cover : Set :=
  S02_CauchyComplete.QleT'
    (inject_Z 21852 * inject_Z 21852 * piu_zz_c5_E_up)%Q
    (Qpower (2 # 1)%Q 39%Z).

Lemma piu_zz_sigma_cover_relay : piu_zz_sigma_cover.
Proof. exact piu_zz_c5_21852_sq_Eup_le_2pow39. Defined.

(* ================================================================= *)
(* Section 4. Value pin of the constant piu_zzc_mu_zz_lower (the      *)
(* separation from 7 is owned by a sibling module; this is the exact  *)
(* fraction face only).                                               *)
(* ================================================================= *)

Lemma piu_zz_mu_zz_const_value :
  S02_CauchyComplete.QeqT piu_zzc_mu_zz_lower
    (7103205334137 # 1000000000000)%Q.
Proof. vm_compute. reflexivity. Defined.

(* ================================================================= *)
(* Section 5. Numeric anchor family, re-derived here by vm_compute    *)
(* for an independent cross-check of the landed constants.            *)
(* ================================================================= *)

(* anchor: kappa = 35831808 = 2^14 * 3^7. *)
Lemma piu_zz_anchor_kappa :
  S02_CauchyComplete.QeqT (inject_Z 35831808)%Q
    (inject_Z (2 ^ 14 * 3 ^ 7))%Q.
Proof. vm_compute. reflexivity. Defined.

(* anchor: c0 = 1/(2*kappa) = 1/71663616; 2*kappa*c0 = 1. *)
Lemma piu_zz_anchor_c0 :
  S02_CauchyComplete.QeqT
    ((2 # 1)%Q * (35831808 # 1)%Q * (1 # 71663616)%Q)%Q
    (1 # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

(* anchor: N0 = 1348, last-violation-plus-one type: 375^1347 <        *)
(* 1347 * 373^1347 (violation at 1347) and 1348 * 373^1348 <=         *)
(* 375^1348 (holds at 1348).                                          *)
Lemma piu_zz_anchor_N0_violation_1347 :
  S02_CauchyComplete.QltT (Qpower (375 # 1)%Q 1347%Z)
    (inject_Z 1347 * Qpower (373 # 1)%Q 1347%Z)%Q.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_anchor_N0_hold_1348 :
  S02_CauchyComplete.QleT'
    (inject_Z 1348 * Qpower (373 # 1)%Q 1348%Z)%Q
    (Qpower (375 # 1)%Q 1348%Z).
Proof. vm_compute. reflexivity. Defined.

(* anchor: pin order 13/400 < 373/2500 < 3/20 < 1/2. *)
Lemma piu_zz_anchor_pin_dead_tight :
  S02_CauchyComplete.QltT (13 # 400)%Q (373 # 2500)%Q.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_anchor_pin_tight_main :
  S02_CauchyComplete.QltT (373 # 2500)%Q (3 # 20)%Q.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_anchor_pin_main_half :
  S02_CauchyComplete.QleT' (3 # 20)%Q (1 # 2)%Q.
Proof. vm_compute. reflexivity. Defined.

(* anchor supplement: tau closure (1,2): 2^1*3 = 6 <= 20, 2^2*3 =     *)
(* 12 <= 20, 2^3*3 = 24 > 20 (so tau >= 3 is dead).                   *)
Lemma piu_zz_anchor_tau1_alive :
  S02_CauchyComplete.QleT' (6 # 1)%Q (20 # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_anchor_tau2_alive :
  S02_CauchyComplete.QleT' (12 # 1)%Q (20 # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_anchor_tau3_dead :
  S02_CauchyComplete.QltT (20 # 1)%Q (24 # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

(* anchor: C(1) = 375^187/(187 * 373^187), the head constant of the   *)
(* beta = 1 judgment; simple-fraction brackets on both sides.         *)
Definition piu_zz_anchor_C1 : Q :=
  (Qpower (inject_Z 375) 187%Z
    / (inject_Z 187 * Qpower (inject_Z 373) 187%Z))%Q.

Lemma piu_zz_anchor_C1_bracket_lo :
  S02_CauchyComplete.QltT (1489765 # 102485838)%Q piu_zz_anchor_C1.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_anchor_C1_bracket_hi :
  S02_CauchyComplete.QltT piu_zz_anchor_C1 (6855632 # 471621491)%Q.
Proof. vm_compute. reflexivity. Defined.

(* Set-carrier alias check: the C(1) value face is the cage-constants *)
(* bound piu_zz_c7_Casm_bound_v187, checked on the QeqT carrier.      *)
Lemma piu_zz_anchor_C1_is_c7_constant :
  S02_CauchyComplete.QeqT piu_zz_anchor_C1 piu_zz_c7_Casm_bound_v187.
Proof. vm_compute. reflexivity. Defined.

(* ================================================================= *)
(* Downstream interface: consumers combine piu_zz_crude_size_sharp    *)
(* with the sigma-decay slot faces and the cage-constant certificates *)
(* of Sections 3-5. The L1 aggregate observation face and the         *)
(* floating-point fit values around 16.94 stay deliberately off the   *)
(* statement surface; the fallback envelope tier at 2^{19n} is not    *)
(* consumed in this piece.                                            *)
(* ================================================================= *)

(* Assumption audit: one line per theorem of this piece. *)
Print Assumptions piu_zz_crude_relay_37.
Print Assumptions piu_zz_pow_form_check_n1.
Print Assumptions piu_zz_finite_le17_spec.
Print Assumptions piu_zz_finite_le17_n1.
Print Assumptions piu_zz_finite_le17_n2.
Print Assumptions piu_zz_power_flag_n1_j1.
Print Assumptions piu_zz_sigma_cover_relay.
Print Assumptions piu_zz_mu_zz_const_value.
Print Assumptions piu_zz_anchor_kappa.
Print Assumptions piu_zz_anchor_c0.
Print Assumptions piu_zz_anchor_N0_violation_1347.
Print Assumptions piu_zz_anchor_N0_hold_1348.
Print Assumptions piu_zz_anchor_pin_dead_tight.
Print Assumptions piu_zz_anchor_pin_tight_main.
Print Assumptions piu_zz_anchor_pin_main_half.
Print Assumptions piu_zz_anchor_tau1_alive.
Print Assumptions piu_zz_anchor_tau2_alive.
Print Assumptions piu_zz_anchor_tau3_dead.
Print Assumptions piu_zz_anchor_C1_bracket_lo.
Print Assumptions piu_zz_anchor_C1_bracket_hi.
Print Assumptions piu_zz_anchor_C1_is_c7_constant.
