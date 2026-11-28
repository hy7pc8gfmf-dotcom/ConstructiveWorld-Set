(* ========================================================================== *)
(* Module   : UpAblP6_S5SlotWire                                             *)
(* Mission. Single-point docking instances for the S5 data slots: unit-point *)
(*            covariance positivity (D := one, H_inv := one), the            *)
(*            fluctuation-dissipation identity at the same point, the        *)
(*            unit-weight entropy-production identity, the nat -> R          *)
(*            embedding triplet with the two-step macro-loss monotonicity    *)
(*            instance, the half-point all-sign decay pin (eta = mu = x0 =   *)
(*            1/2, n = 0, k = 1), and three closed-form rational pins:       *)
(*            kappa(1/2,1/2) = 3/4, grad(1/2) = 1/4, orbit step x1 = 3/8.   *)
(* Dependencies. S01_BaseRing, fa56_id_carrier, fa56c_ext,                   *)
(*            PhysPredAblation, p4a_GradSignQDec, S5SlotWire,                *)
(*            S02_CauchyComplete (the decidable Q carriers QeqT / QleT');    *)
(*            Stdlib QArith_base, Qring, Qabs, Lists.List.                   *)
(* References. The baseline module of the same name whose statement faces    *)
(*            are carried over point-for-point, with every predicate        *)
(*            position lifted to a decidable Set carrier (Qle -> QleT',     *)
(*            Qeq -> QeqT); fa56_id_carrier (covariance := mult),            *)
(*            p4a_GradSignQDec (gsq_grad_decay_full_sign_iter : QleT'),      *)
(*            S5SlotWire (the ssw_ forwarding faces).                        *)
(* Constructivity. Zero Prop statements: every predicate position is a       *)
(*            decidable Set face (lt/le/Id on the ring interface, QeqT /     *)
(*            QleT' on Q); constructive Prop reasoning lives only inside     *)
(*            proof bodies (Z-level discharge of the three Qlt gates of the  *)
(*            decay pin; the zero-branch contradiction of the orbit pin).    *)
(*            No Qed anywhere (no pure-Prop bridge hosted); no vm_compute;  *)
(*            Definitions); record-polymorphic fields get explicitly typed  *)
(*            intermediates; zero classical logic.                          *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" single shot.      *)
(* ========================================================================== *)

Require Import S01_BaseRing.
Require Import fa56_id_carrier.
Require Import fa56c_ext.
Require Import PhysPredAblation.
Require Import p4a_GradSignQDec.
Require Import S5SlotWire.
Require Import S02_CauchyComplete.
From Stdlib Require Import QArith_base Qring Qabs.
From Stdlib Require Import Lists.List.

(* ============ Section UasswFeed: ring-interface unit-point faces ========== *)

Section UasswFeed.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

Let R    := @R RI.
Let zero := @zero RI.
Let one  := @one RI.
Let plus := @plus RI.
Let mult := @mult RI.
Let le   := @le RI.
Let lt   := @lt RI.

(* Explicitly typed carrier pins for the record-polymorphic field faces. *)
Definition uassw_one_pos_unit : lt zero one := one_pos.
Definition uassw_le_refl_zero : le zero zero := le_refl zero.
Definition uassw_le_of_lt_or_id (a b : R) (H : Or (lt a b) (Id a b)) : le a b :=
  lt_le_iff a b H.
Definition uassw_plus_step_pos (a b : R) (Ha : le zero a) (Hb : lt zero b) :
  lt zero (plus a b) := plus_le_lt_pos a b Ha Hb.

(* ---- Instance 1: covariance positivity at the unit point.  The supply   *)
(*      face is pinned on the concrete carrier (D := one, H_inv := one)    *)
(*      with the unit-point certificate supplied twice. ---- *)
Definition uassw_covariance_unit_carrier : lt zero (fa56_covariance one one) :=
  ssw_covariance_pos one one uassw_one_pos_unit uassw_one_pos_unit.

Theorem uassw_covariance_unit_pos : lt zero (fa56_covariance one one).
Proof. exact uassw_covariance_unit_carrier. Defined.

(* ---- Instance 2: fluctuation-dissipation identity at the same point;    *)
(*      fa56_covariance unfolds to mult D H_inv, so the identity closes    *)
(*      on the Id constructor. ---- *)
Theorem uassw_fluctuation_unit_id : Id (fa56_covariance one one) (mult one one).
Proof. exact id_refl. Defined.

(* ---- Instance 3: unit-weight entropy-production identity; the weight    *)
(*      and the potential are the constant-one functions, both carrier     *)
(*      points are the unique element of unit. ---- *)
Definition uassw_entropy_production_unit_carrier :
  Id (fa56c_entropy_production_rate unit unit (fun _ : unit => one)
        (fun _ : unit => one) tt tt)
     (mult one one) :=
  ssw_entropy_production_rate unit unit (fun _ : unit => one)
    (fun _ : unit => one) tt tt.

Theorem uassw_entropy_production_unit :
  Id (fa56c_entropy_production_rate unit unit (fun _ : unit => one)
        (fun _ : unit => one) tt tt)
     (mult one one).
Proof. exact uassw_entropy_production_unit_carrier. Defined.

(* ---- Instance 4: the nat -> R embedding (zero map, successor by plus    *)
(*      one) with its three premise faces built independently. ---- *)
Fixpoint nat_to_R (n : nat) : R :=
  match n with
  | O => zero
  | Datatypes.S m => plus (nat_to_R m) one
  end.

Theorem uassw_nat_to_R_zero_id : Id (nat_to_R O) zero.
Proof. exact id_refl. Defined.

Theorem uassw_nat_to_R_step :
  forall n : nat, Id (nat_to_R (Datatypes.S n)) (plus (nat_to_R n) one).
Proof. intro n. exact (@id_refl _ (plus (nat_to_R n) one)). Defined.

Theorem uassw_nat_to_R_nonneg : forall n : nat, le zero (nat_to_R n).
Proof.
  induction n as [| m IH].
  - exact uassw_le_refl_zero.
  - apply (uassw_le_of_lt_or_id zero (plus (nat_to_R m) one)).
    apply inl.
    exact (uassw_plus_step_pos (nat_to_R m) one IH uassw_one_pos_unit).
Defined.

(* Concrete carrier specialization of the macro-loss monotonicity supply  *)
(* face at embedding := nat_to_R, m0 := zero, t := two steps.             *)
Definition uassw_macro_loss_two_step_carrier :
  le (ppa_macro_loss (iterate ppa_macro_dynamics
        (Datatypes.S (Datatypes.S O)) zero))
     (ppa_macro_loss zero) :=
  ssw_macro_loss_monotone nat_to_R
    uassw_nat_to_R_zero_id uassw_nat_to_R_step uassw_nat_to_R_nonneg
    zero (Datatypes.S (Datatypes.S O)).

Theorem uassw_macro_loss_zero_step2 :
  le (ppa_macro_loss (iterate ppa_macro_dynamics
        (Datatypes.S (Datatypes.S O)) zero))
     (ppa_macro_loss zero).
Proof. exact uassw_macro_loss_two_step_carrier. Defined.

End UasswFeed.

(* ============ Section UasswQFeed: decidable-carrier Q pins =============== *)

Open Scope Q_scope.

(* ---- Instance 5: all-sign decay pin at eta = mu = x0 = 1/2, n = 0,      *)
(*      k = 1; the statement face is QleT' (decidable Set carrier).  The   *)
(*      three Qlt gates discharge inside the body on literal Z terms:      *)
(*      0 < 1#2 twice, and 1#2 * 1#2 = 1#4 < 1. ---- *)
Definition uassw_full_sign_decay_half_carrier :
  QleT' (Qabs (gsq_grad (1#2) (gsq_iter (1#2) (1#2) (O + Datatypes.S O) (1#2))))
        (gsq_pow (gsq_kappa (1#2) (1#2)) (Datatypes.S O)
           * Qabs (gsq_grad (1#2) (gsq_iter (1#2) (1#2) O (1#2)))).
Proof.
  apply (gsq_grad_decay_full_sign_iter (1#2) (1#2) (1#2) O (Datatypes.S O)).
  - exact Z.lt_0_1.
  - exact Z.lt_0_1.
  - exact (Z.lt_le_trans 1 2 4 (Z.lt_succ_diag_r 1)
             (Z.le_le_succ_r 2 3 (Z.le_le_succ_r 2 2 (Z.le_refl 2)))).
Defined.

Theorem uassw_full_sign_decay_half :
  QleT' (Qabs (gsq_grad (1#2) (gsq_iter (1#2) (1#2) (O + Datatypes.S O) (1#2))))
        (gsq_pow (gsq_kappa (1#2) (1#2)) (Datatypes.S O)
           * Qabs (gsq_grad (1#2) (gsq_iter (1#2) (1#2) O (1#2)))).
Proof. exact uassw_full_sign_decay_half_carrier. Defined.

(* ---- Closed-form rational pins, statement face QeqT (decidable Set      *)
(*      carrier): kappa(1/2,1/2) = 3/4 and grad(1/2) = 1/4 close on the    *)
(*      literal terms by definitional evaluation. ---- *)
Definition uassw_kappa_half_pin : QeqT (gsq_kappa (1#2) (1#2)) (3#4)%Q :=
  qeq_imp_qeqT _ _ (Qeq_refl (3#4)).

Theorem uassw_kappa_half_eval : QeqT (gsq_kappa (1#2) (1#2)) (3#4)%Q.
Proof. exact uassw_kappa_half_pin. Defined.

Definition uassw_grad_half_pin : QeqT (gsq_grad (1#2) (1#2)) (1#4)%Q :=
  qeq_imp_qeqT _ _ (Qeq_refl (1#4)).

Theorem uassw_grad_half_eval : QeqT (gsq_grad (1#2) (1#2)) (1#4)%Q.
Proof. exact uassw_grad_half_pin. Defined.

(* ---- One-step orbit pin: x1 = 1/2 - (1/2)*(grad(1/2)) = 3/8.  The       *)
(*      three-branch dispatch of gsq_step is mirrored explicitly: both     *)
(*      descent branches close on the literal 3#8; the zero branch is      *)
(*      contradictory with 1#2 * 1#2 = 1#4 > 0. ---- *)
Definition uassw_iter_half_step_pin :
  QeqT (gsq_iter (1#2) (1#2) (Datatypes.S O) (1#2)) (3#8)%Q.
Proof.
  cbn [gsq_iter]. unfold gsq_step, gsq_grad.
  destruct (Q_dec ((1#2) * (1#2)) 0) as [[Hneg | Hpos] | Hzero].
  - exact (qeq_imp_qeqT _ _ (Qeq_refl (3#8))).
  - exact (qeq_imp_qeqT _ _ (Qeq_refl (3#8))).
  - exfalso. unfold Qeq in Hzero. cbv in Hzero. discriminate Hzero.
Defined.

Theorem uassw_iter_half_step_eval :
  QeqT (gsq_iter (1#2) (1#2) (Datatypes.S O) (1#2)) (3#8)%Q.
Proof. exact uassw_iter_half_step_pin. Defined.

Close Scope Q_scope.

(* ============ Audit section: each named face certified Closed ============ *)

Print Assumptions uassw_covariance_unit_pos.
Print Assumptions uassw_fluctuation_unit_id.
Print Assumptions uassw_entropy_production_unit.
Print Assumptions uassw_nat_to_R_zero_id.
Print Assumptions uassw_nat_to_R_step.
Print Assumptions uassw_nat_to_R_nonneg.
Print Assumptions uassw_macro_loss_zero_step2.
Print Assumptions uassw_full_sign_decay_half.
Print Assumptions uassw_kappa_half_eval.
Print Assumptions uassw_grad_half_eval.
Print Assumptions uassw_iter_half_step_eval.
