(* ================================================================= *)
(* Mission.: statement unit for the sigma value-decay bands of the     *)
(*   coefficient system A_{n,j} (real part of the j-th term of the     *)
(*   Gaussian-pair kernel at depth n) and of its top sequences A, B:   *)
(*   the slot-17 band |A(n)|,|B(n)| <= 2^{17n}; the all-index          *)
(*   envelope |A_{n,j}| <= 2^{17n} for j <= 3n; the refutation pin     *)
(*   |A_{2,0}| > 2^{24} excluding the slot-12 band; the exact band     *)
(*   2^{14415} <= 21851^{1000}, 21852^{1000} <= 2^{14416}; the sign    *)
(*   brackets of the defining rational function P on the 10^{-8}       *)
(*   grid (m0 = 2185169139621); the root constant piu_zzc_N3 inside    *)
(*   the same brackets; the 4096-th-power landing ((59045,59046)/4096).*)
(* Dependencies.: Stdlib QArith/ZArith/Qabs; S02_CauchyComplete        *)
(*   (QltT :150, QleT' :201, Qle_to_QleT' :217); piu_zz_kernel_sum     *)
(*   (qleT :44, piu_zz_Aj :609, piu_zz_crude_size :964);               *)
(*   piu_zz_constants (piu_zzc_N3 :108); piu_zz_cage_constants         *)
(*   (piu_zz_q_eval_P :83).                                            *)
(* References.: the statement unit piu_zz_sigma_decay.v of             *)
(*   ConstructiveWorld-Main, carried face-for-face; numeric content    *)
(*   is exact integer-power comparison plus a fresh bisection grid.    *)
(* Constructivity.: every carried statement is Set-typed on the        *)
(*   landed boolean-identity carriers QltT/QleT' (Id of a decidable    *)
(*   Q comparison); no sigT embedding, no Prop component in any Set    *)
(*   face. The unique Prop statement is the bridge lemma from the      *)
(*   kernel order inductive to QleT', a pure proof bridge closed       *)
(*   with Qed; all other declarations close Defined. Numeric pins      *)
(*   reduce by genuine vm_compute to boolean identities, no cast       *)
(*   shortcuts; fitted observation values stay off the statement face. *)
(* Build.: rocq c -native-compiler no -q -Q <tree root> ""             *)
(*   piu_zz_sigma_decay.v (single shot, dependency .vo seeded).        *)
(* ================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import QArith.Qabs.
Require Import S02_CauchyComplete.
Require Import piu_zz_kernel_sum.
Require Import piu_zz_constants.
Require Import piu_zz_cage_constants.

(* ---- bridge: the kernel module's local order carrier to QleT' ----- *)
(* The kernel module carries its term-level order as the inductive    *)
(* qleT (introduced by a Q-leaving proof); it exposes no escape port, *)
(* so consumers lift in-term through this bridge. The crude per-term  *)
(* envelope piu_zz_crude_size (:964) reaches the QleT' world only     *)
(* through it.                                                        *)
Lemma piu_zz_qleT_to_QleT' :
  forall x y : Q,
    piu_zz_kernel_sum.qleT x y -> S02_CauchyComplete.QleT' x y.
Proof.
  intros x y H.
  inversion H; subst.
  apply S02_CauchyComplete.Qle_to_QleT'.
  assumption.
Qed.

(* ---- slot-17 band faces for the top coefficient sequences --------- *)
(* |A(n)| and |B(n)| bounded by 2^{17n} at every depth n; the direct   *)
(* transcription below fixes the statement faces, their universal     *)
(* supply is the sharpening chain of the envelope face that follows.  *)
Section SigmaBand.
Context (A B : nat -> Z).

Definition piu_zz_hcoef17_A : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT' (inject_Z (Z.abs (A n)))
      (Qpower (inject_Z 2) (Z.of_nat (17 * n))).

Definition piu_zz_hcoef17_B : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT' (inject_Z (Z.abs (B n)))
      (Qpower (inject_Z 2) (Z.of_nat (17 * n))).
End SigmaBand.

(* ---- all-index envelope face at 2^{17n} --------------------------- *)
(* The kernel's crude bound piu_zz_crude_size gives |A_{n,j}| <=      *)
(* 2^{37n} for j <= 3n (local qleT, lifted by the bridge above);      *)
(* sharpening the exponent 37 -> 17 is the carried obligation of      *)
(* the chain that consumes this face. The L1 aggregate of the same    *)
(* terms has no carrier in the kernel module and is intentionally     *)
(* not carried here.                                                  *)
Definition piu_zz_A_allj_le17_face : Set :=
  forall n j : nat, (j <= 3 * n)%nat ->
    S02_CauchyComplete.QleT' (Qabs (piu_zz_Aj n j))
      (Qpower (inject_Z 2) (Z.of_nat (17 * n))).

(* ---- refutation pin for the slot-12 band -------------------------- *)
(* |A_{2,0}| = 37324672 > 2^{24} = 16777216, exactly: the slot-12     *)
(* band |A(n)| <= 2^{12n} fails at depth 2.                           *)
Lemma piu_zz_A20_gt_2pow24 :
  S02_CauchyComplete.QltT (Qpower (inject_Z 2) 24%Z) (Qabs (piu_zz_Aj 2 0)).
Proof. vm_compute. reflexivity. Defined.

(* ---- exact thousand-power band around the characteristic root ----- *)
(* 2^{14415} <= 21851^{1000} and 21852^{1000} <= 2^{14416}: the root  *)
(* lies in the bin (21851, 21852) of the 2^{1/1000} grid.             *)
Lemma piu_zz_rootband_pow_lo :
  S02_CauchyComplete.QleT' (Qpower (inject_Z 2) 14415%Z)
    (Qpower (inject_Z 21851) 1000%Z).
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_rootband_pow_hi :
  S02_CauchyComplete.QleT' (Qpower (inject_Z 21852) 1000%Z)
    (Qpower (inject_Z 2) 14416%Z).
Proof. vm_compute. reflexivity. Defined.

(* ---- sign brackets of the defining rational function P ------------ *)
(* On the 10^{-8} grid adjacent to the root: P(m0/10^8) < 0 and       *)
(* P((m0+1)/10^8) > 0 with m0 = 2185169139621.                        *)
Lemma piu_zz_P_grid_lo_neg :
  S02_CauchyComplete.QltT
    (piu_zz_q_eval_P (2185169139621 # 100000000)%Q) (0 # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_P_grid_hi_pos :
  S02_CauchyComplete.QltT (0 # 1)%Q
    (piu_zz_q_eval_P (2185169139622 # 100000000)%Q).
Proof. vm_compute. reflexivity. Defined.

(* ---- the landed root constant sits inside the same brackets ------- *)
(* piu_zzc_N3 = 2185169139621956/10^{11} lies strictly between the    *)
(* two grid points above.                                             *)
Lemma piu_zz_N3const_gt_gridlo :
  S02_CauchyComplete.QltT (2185169139621 # 100000000)%Q piu_zzc_N3.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_N3const_lt_gridhi :
  S02_CauchyComplete.QltT piu_zzc_N3 (2185169139622 # 100000000)%Q.
Proof. vm_compute. reflexivity. Defined.

(* ---- 2^{-12}-subgrid landing of the grid endpoints ---------------- *)
(* The same grid points raised to the 4096-th power fall in single    *)
(* 2^{-12} cells: 2^{59045} <= (m0/10^8)^{4096} and                   *)
(* ((m0+1)/10^8)^{4096} <= 2^{59046}; the cell width 2^{-12} is far   *)
(* finer than the thousandth band above.                              *)
Lemma piu_zz_rootband_dyadic4096_lo :
  S02_CauchyComplete.QleT' (Qpower (inject_Z 2) 59045%Z)
    (Qpower (2185169139621 # 100000000)%Q 4096%Z).
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_rootband_dyadic4096_hi :
  S02_CauchyComplete.QleT'
    (Qpower (2185169139622 # 100000000)%Q 4096%Z)
    (Qpower (inject_Z 2) 59046%Z).
Proof. vm_compute. reflexivity. Defined.

(* ---- assumption audit --------------------------------------------- *)
Print Assumptions piu_zz_qleT_to_QleT'.
Print Assumptions piu_zz_A20_gt_2pow24.
Print Assumptions piu_zz_rootband_pow_lo.
Print Assumptions piu_zz_rootband_pow_hi.
Print Assumptions piu_zz_P_grid_lo_neg.
Print Assumptions piu_zz_P_grid_hi_pos.
Print Assumptions piu_zz_N3const_gt_gridlo.
Print Assumptions piu_zz_N3const_lt_gridhi.
Print Assumptions piu_zz_rootband_dyadic4096_lo.
Print Assumptions piu_zz_rootband_dyadic4096_hi.
