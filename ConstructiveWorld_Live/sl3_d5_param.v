(* ========================================================================= *)
(* Mission. band-argument supply face |A_{n,j}| <= 2^(s*n) (j <= 3n) over    *)
(*   the kernel-sum coefficients; proven coarse-band instance at s = 37;     *)
(*   upward band lift; band instantiations: band-17 agreement with the       *)
(*   landed acceptance face and both slot arms; band-17 to 18 slot lift.     *)
(*   Only the upward band direction is stated.                               *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Qpower/Qabs; S01_BaseRing        *)
(*   (NatLe, NatLe_lift/NatLe_drop); S02_CauchyComplete (QleT', QeqT,        *)
(*   order/equality bridges); piu_zz_kernel_sum (piu_zz_Aj,                  *)
(*   piu_zz_crude_size); piu_zz_sigma_decay (kernel order bridge, band-17    *)
(*   slot and all-index faces); sl3_d1_sigma_lift (sl3_n2b_hcoefA_at,        *)
(*   sl3_qpow2_le_mono_natT, sl3_n2b_hcoefA_lift); LW0LeibWindow             *)
(*   (leiblw_Id).                                                            *)
(* References. the band-17 slot and all-index faces of the sigma-decay unit  *)
(*   (agreement targets); the crude band-37 size bound; the slot lift engine *)
(*   of the sibling lift unit.                                               *)
(* Constructivity. every statement Set-carried, closes Defined: order atoms  *)
(*   on decidable QleT' reflection, power-form identity on QeqT, band        *)
(*   premise on NatLe, agreement faces on Set-valued identity leiblw_Id;     *)
(*   zero assumption surfaces, zero proof surrender; Prop arithmetic inside  *)
(*   proof bodies; envelope-face index-range premise kept verbatim from the  *)
(*   landed acceptance face, so the two faces are definitionally identical.  *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" sl3_d5_param.v     *)
(*   (single shot, this directory as workdir).                               *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Qpower.
From Stdlib Require Import QArith.Qabs.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import piu_zz_kernel_sum.
Require Import piu_zz_sigma_decay.
Require Import sl3_d1_sigma_lift.

(* ================================================================ *)
(* Section 1. The band-argument supply face.                        *)
(* ================================================================ *)

(* the all-index coefficient envelope of the kernel-sum coefficients     *)
(* at band s: |A_{n,j}| <= 2^(s*n) for j <= 3n, on the decidable QleT'      *)
(* reflection.  At s = 17 it is definitionally the landed acceptance       *)
(* face; at s = 19 it is the retained fallback margin tier.  It is a       *)
(* statement face only: its universal supply at the target bands is the    *)
(* chain obligation and is not claimed here.                               *)
Definition sl3_aj_allj_pow_bound_face (s : nat) : Set :=
  forall n j : nat, (j <= 3 * n)%nat ->
    QleT' (Qabs (piu_zz_Aj n j))
          (Qpower (inject_Z 2) (Z.of_nat (s * n))).

(* ================================================================ *)
(* Section 2. The power-form identity at base two.                  *)
(* ================================================================ *)

(* the dyadic carrier in Qpower form equals the integer-power fraction  *)
(* form at every nat exponent, on the decidable QeqT reflection.  Engine:    *)
(* induction on the exponent; the successor step splits the power by its  *)
(* additivity over Z (the base is nonzero) and multiplies the fraction by  *)
(* the inject_Z image of two, with the nat-side successor law.               *)
Lemma sl3_qpow2_form_natT :
  forall k : nat,
    QeqT (Qpower (inject_Z 2) (Z.of_nat k)) ((Z.of_nat (2 ^ k)) # 1)%Q.
Proof.
  intros k.
  apply qeq_imp_qeqT.
  induction k as [| k IH].
  - reflexivity.
  - rewrite Nat.pow_succ_r'.
    rewrite Nat2Z.inj_succ.
    change (Z.succ (Z.of_nat k)) with (Z.of_nat k + 1)%Z.
    assert (H2nz : ~ (inject_Z 2 == 0)%Q).
    { intros H2. unfold Qeq, inject_Z in H2. cbn in H2. discriminate. }
    rewrite (Qpower_plus (inject_Z 2) (Z.of_nat k) 1%Z H2nz).
    replace (Qpower (inject_Z 2) 1%Z) with (inject_Z 2)%Q by reflexivity.
    rewrite IH.
    rewrite Nat2Z.inj_mul.
    unfold Qeq, inject_Z.
    cbn [Qnum Qden Qmult Z.of_nat].
    rewrite !Z.mul_1_r.
    apply Z.mul_comm.
Defined.

(* ================================================================ *)
(* Section 3. The proven coarse-band instance and the band lift.    *)
(* ================================================================ *)

(* the supply face is inhabited at the coarse band 37: the crude        *)
(* band-37 size bound of the kernel-sum unit enters the QleT' world through  *)
(* the kernel order bridge, and the power-form identity moves the fraction  *)
(* carrier into the Qpower form.  This instance does not step toward the    *)
(* target bands: the downward band direction is false in general.            *)
Theorem sl3_aj_supply_at_37 : sl3_aj_allj_pow_bound_face 37.
Proof.
  unfold sl3_aj_allj_pow_bound_face.
  intros n j Hj.
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (piu_zz_Aj n j))
                   ((Z.of_nat (2 ^ (37 * n)) # 1)%Q)
                   (Qpower (inject_Z 2) (Z.of_nat (37 * n)))).
  - exact (QleT'_to_Qle _ _
            (piu_zz_qleT_to_QleT' _ _ (piu_zz_crude_size n j Hj))).
  - pose proof (qeqT_imp_qeq _ _ (sl3_qpow2_form_natT (37 * n))) as Heq.
    rewrite <- Heq.
    apply Qle_refl.
Defined.

(* the upward band lift: a supply at band s discharges the same face   *)
(* at s' >= s.  Engine: s <= s' gives s * n <= s' * n, the dyadic carrier is  *)
(* monotone in the exponent, and both ends re-certify through the QleT'       *)
(* bridges.  The band premise rides the NatLe carrier; the downward band      *)
(* direction is false in general and is not stated.                           *)
Theorem sl3_aj_allj_pow_bound_lift :
  forall (s s' : nat), NatLe s s' ->
    sl3_aj_allj_pow_bound_face s -> sl3_aj_allj_pow_bound_face s'.
Proof.
  intros s s' Hs H.
  unfold sl3_aj_allj_pow_bound_face in H |- *.
  intros n j Hj.
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (piu_zz_Aj n j))
                   (Qpower (inject_Z 2) (Z.of_nat (s * n)))
                   (Qpower (inject_Z 2) (Z.of_nat (s' * n)))).
  - exact (QleT'_to_Qle _ _ (H n j Hj)).
  - apply NatLe_drop in Hs.
    assert (Hmn : (s * n <= s' * n)%nat)
      by (apply Nat.mul_le_mono_r; exact Hs).
    exact (QleT'_to_Qle _ _
             (sl3_qpow2_le_mono_natT (s * n) (s' * n) (NatLe_lift _ _ Hmn))).
Defined.

(* ================================================================ *)
(* Section 4. The band instantiations.                              *)
(* ================================================================ *)

(* band 17, the tree instance: the band-17 instance of the supply face  *)
(* is definitionally the landed all-index acceptance face, and the slot face  *)
(* at 17 unfolds to each arm statement universally quantified; the second     *)
(* arm statement is read at the first binder.  Each agreement is carried     *)
(* by the Set-valued identity and closes by definitional unfolding.           *)
Lemma sl3_supply17_agrees_allj17 :
  leiblw_Id piu_zz_A_allj_le17_face (sl3_aj_allj_pow_bound_face 17).
Proof. apply leiblw_id_intro. Defined.

Lemma sl3_slot17_agrees_b1_A :
  leiblw_Id (sl3_n2b_hcoefA_at 17) (forall A B : nat -> Z, piu_zz_hcoef17_A A).
Proof. apply leiblw_id_intro. Defined.

Lemma sl3_slot17_agrees_b1_B :
  leiblw_Id (sl3_n2b_hcoefA_at 17) (forall A B : nat -> Z, piu_zz_hcoef17_B A).
Proof. apply leiblw_id_intro. Defined.

(* band 18, the target pin: a supply at band 17 discharges the slot     *)
(* face at band 18 through the upward slot lift of the sibling lift unit.     *)
Theorem sl3_slot18_from_slot17 :
  sl3_n2b_hcoefA_at 17 -> sl3_n2b_hcoefA_at 18.
Proof.
  intro H17.
  exact (sl3_n2b_hcoefA_lift 17 18 (NatLe_lift _ _ (Nat.le_succ_diag_r 17)) H17).
Defined.

(* ================================================================ *)
(* Section 5. Kernel audit prints.                                  *)
(* ================================================================ *)

Print Assumptions sl3_aj_allj_pow_bound_face.
Print Assumptions sl3_qpow2_form_natT.
Print Assumptions sl3_aj_supply_at_37.
Print Assumptions sl3_aj_allj_pow_bound_lift.
Print Assumptions sl3_supply17_agrees_allj17.
Print Assumptions sl3_slot17_agrees_b1_A.
Print Assumptions sl3_slot17_agrees_b1_B.
Print Assumptions sl3_slot18_from_slot17.
