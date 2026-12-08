(* ========================================================================= *)
(* Mission. abl_audit_base_v9: washed audit carrier sampling four faces of  *)
(*   the LW0PiIrrational pi tower: (1) the upper-bound machine (factorial   *)
(*   lower bound, even/odd (10/3)^n <= n! families, concrete (10/3)^24 <=   *)
(*   24! by the two-step engine); (2) Hermite endpoint integrality (general *)
(*   + (0,1,4,7)); (3) Niven integral integrality (sum closure, K=F(0)+F(q),*)
(*   K(0,1,4)); (4) main chain (transport, irrationality theorem, 0/1 wing).*)
(* Dependencies. LW0PiIrrational, S01_BaseRing, S02_CauchyComplete,         *)
(*   S03_QExp, S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,  *)
(*   S10_KVQuantTrig, S12_B5RecycleSF, UpReqPadeTailPos, UpReqAltSumPos,    *)
(*   UpReqIrrationalCriterion, UpReqBanachAdd; Stdlib QArith/ZArith/Arith,  *)
(*   Setoid, Morphisms, Extraction.                                         *)
(* References. S02_CauchyComplete (QleT' :201, QeqT :227, qeq_imp_qeqT      *)
(*   :233, qeqT_imp_qeq :249, cauchy :506, real_eq :513, real_lt :582);     *)
(*   LW0PiIrrational (lw0_fact_lower_growth :569, lw0_q_pow_fact_step2      *)
(*   :601, lw0_pi_bound_dominated_even :662 / odd :684, lw0_z_lo_integer    *)
(*   :5288, lw0_qsum_integer :5376, lw0_K_integer :5440,                    *)
(*   lw0_pi_transport_Wb_K :14046, lw0_pi_irrational :14065).               *)
(* Constructivity. All statement faces are Set-sorted: order faces ride     *)
(*   QleT' (Id on Qle_bool); integer witnesses are restated with sigT       *)
(*   fibers in QeqT (Id on the Qcompare boolean) instead of the upstream    *)
(*   Prop Qeq fibers, converted both ways via qeqT_imp_qeq and              *)
(*   qeq_imp_qeqT; real-line faces mirror the upstream existing forms       *)
(*   verbatim (cauchy, real_eq, real_lt, And = prod, the QltT witness       *)
(*   inside sigT as lw0_pi_irrational states it). Zero axioms, zero         *)
(*   admits, zero classical logic; statements close Defined (no Qed: no     *)
(*   pure-Prop bridge); pins reduce by definitional computation alone.      *)
(* Build. rocq c -native-compiler no -q -Q <Set tree root> ""               *)
(*   abl_audit_base_v9.v (Rocq 9.1.0; machine-judged by r237_fastcheck).    *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S12_B5RecycleSF.
Require Import UpReqPadeTailPos.
Require Import UpReqAltSumPos.
Require Import UpReqIrrationalCriterion.
Require Import UpReqBanachAdd.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround.
From Stdlib Require Import Arith.Arith Arith.Factorial ZArith.ZArith.
From Stdlib Require Import Setoid Morphisms.
Import Datatypes.
Require Import LW0PiIrrational.

(* ============================================================ *)
(* Section 0: two numerical pins feeding the concrete chain of    *)
(*   Section 1 (boolean-order witnesses, computed once).          *)
(* ============================================================ *)

Definition abi_one_le_ten_thirds : QleT' 1 (10 # 3) :=
  id_refl.

Definition abi_ten_thirds_le_23 : QleT' (10 # 3) (lw0_q_of_nat 23) :=
  id_refl.

(* ============================================================ *)
(* Section 1: carrier one, the upper-bound machine. Three        *)
(*   general forms quoted verbatim, plus the concrete chain      *)
(*   (10/3)^24 <= 24! resolved by instantiating the two-step     *)
(*   advance engine at c = 10/3, n = 22 with the even-family     *)
(*   base case k = 0 and the two pins above.                     *)
(* ============================================================ *)

Theorem abi_pi_upper_bound_machine :
  (forall n : nat,
     QleT' (q_pow (lw0_q_of_nat (Nat.div2 n)) (Nat.div2 n)) (q_fact n)) *
  ((forall k : nat,
      QleT' (q_pow (10 # 3) (22 + 2 * k)%nat) (q_fact (22 + 2 * k)%nat)) *
   ((forall k : nat,
      QleT' (q_pow (10 # 3) (23 + 2 * k)%nat) (q_fact (23 + 2 * k)%nat)) *
    QleT' (q_pow (10 # 3) (Datatypes.S (Datatypes.S 22)))
          (q_fact (Datatypes.S (Datatypes.S 22))))).
Proof.
  split.
  - exact (lw0_fact_lower_growth).
  - split.
    + exact (lw0_pi_bound_dominated_even).
    + split.
      * exact (lw0_pi_bound_dominated_odd).
      * exact (lw0_q_pow_fact_step2 (10 # 3) 22
                 abi_one_le_ten_thirds abi_ten_thirds_le_23
                 (lw0_pi_bound_dominated_even 0)).
Defined.

(* ============================================================ *)
(* Section 2: carrier two, the Hermite endpoint closed-form      *)
(*   integrality (lo branch). Statement restated born-clean:     *)
(*   the sigT fibers carry the Set-level QeqT instead of the     *)
(*   upstream Prop Qeq; each conversion goes through             *)
(*   qeq_imp_qeqT (S02) after taking the upstream witness.       *)
(* ============================================================ *)

Theorem abi_hermite_endpoint_closed_integer :
  (forall (a b : Z) (n k : nat),
     sigT (fun w : Z => QeqT (lw0_z_lo a b n k) ((w # 1)%Q))) *
  (sigT (fun w : Z => QeqT (lw0_z_lo 0 1 4 7) ((w # 1)%Q))).
Proof.
  split.
  - intros a b n k. destruct (lw0_z_lo_integer a b n k) as [w Hw].
    exists w. exact (qeq_imp_qeqT (lw0_z_lo a b n k) ((w # 1)%Q) Hw).
  - destruct (lw0_z_lo_integer 0 1 4 7) as [w Hw].
    exists w. exact (qeq_imp_qeqT (lw0_z_lo 0 1 4 7) ((w # 1)%Q) Hw).
Defined.

(* ============================================================ *)
(* Section 3: carrier three, the Niven integral integrality      *)
(*   (finite-sum witness closure and the main witness K).        *)
(*   Same born-clean recast as Section 2: QeqT fibers; the       *)
(*   premise is converted back to the upstream Qeq face by       *)
(*   qeqT_imp_qeq before lw0_qsum_integer consumes it.           *)
(* ============================================================ *)

Theorem abi_niven_integral_integer :
  (forall (g : nat -> Q) (m : nat),
     (forall j : nat, sigT (fun w : Z => QeqT (g j) ((w # 1)%Q))) ->
     sigT (fun w : Z => QeqT (lw0_qsum g m) ((w # 1)%Q))) *
  ((forall (a b : Z) (n : nat),
      sigT (fun w : Z => QeqT (lw0_K a b n) ((w # 1)%Q))) *
   (sigT (fun w : Z => QeqT (lw0_K 0 1 4) ((w # 1)%Q)))).
Proof.
  split.
  - intros g m Hg.
    assert (HgQ : forall j : nat,
              sigT (fun w : Z => Qeq (g j) ((w # 1)%Q))).
    { intros j. destruct (Hg j) as [w Hw]. exists w.
      exact (qeqT_imp_qeq (g j) ((w # 1)%Q) Hw). }
    destruct (lw0_qsum_integer g m HgQ) as [w Hw].
    exists w. exact (qeq_imp_qeqT (lw0_qsum g m) ((w # 1)%Q) Hw).
  - split.
    + intros a b n. destruct (lw0_K_integer a b n) as [w Hw].
      exists w. exact (qeq_imp_qeqT (lw0_K a b n) ((w # 1)%Q) Hw).
    + destruct (lw0_K_integer 0 1 4) as [w Hw].
      exists w. exact (qeq_imp_qeqT (lw0_K 0 1 4) ((w # 1)%Q) Hw).
Defined.

(* ============================================================ *)
(* Section 4: carrier four, the main chain at the end of the     *)
(*   irrationality assembly: the Wb-sequence limit transport to  *)
(*   K/n!, the irrationality main theorem (explicit separation   *)
(*   witness), and the a=0,b=1 instance wing where the main      *)
(*   theorem is consumed as a function at concrete arguments.    *)
(*   Statement mirrors the upstream existing Set forms verbatim. *)
(* ============================================================ *)

Theorem abi_pi_main_chain :
  (forall (q : Q) (n : nat)
     (Hc : cauchy (fun m : nat =>
             altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) m)),
     real_eq real_pi_geom (real_const ((Qnum q # Qden q)%Q)) ->
     real_eq (lw0_L_of_seq (lw0_Wb (Zpos (Qden q) # 1)%Q q n) Hc)
             (real_const (lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n))) *
  ((forall a b : Q,
      QltT 0 (Qabs b) ->
      real_eq real_pi_geom (real_const (a / b)) ->
      sigT (fun c : Q => And (QltT 0 c)
              (real_lt (real_const c)
                 (real_metric real_pi_geom (real_const (a / b)))))) *
   (forall (Hb : QltT 0 (Qabs 1))
      (Hpi : real_eq real_pi_geom (real_const (0 / 1))),
      sigT (fun c : Q => And (QltT 0 c)
              (real_lt (real_const c)
                 (real_metric real_pi_geom (real_const (0 / 1))))))).
Proof.
  split.
  - intros q n Hc Hpi. exact (lw0_pi_transport_Wb_K q n Hc Hpi).
  - split.
    + intros a b Hab Hpi. exact (lw0_pi_irrational a b Hab Hpi).
    + intros Hb Hpi. exact (lw0_pi_irrational 0 1 Hb Hpi).
Defined.

(* ============================================================ *)
(* Section 5: assumption audit. The eight consumed upstream      *)
(*   theorems plus the six statements of this piece; every line  *)
(*   must report Closed under the global context.                *)
(* ============================================================ *)

Print Assumptions lw0_fact_lower_growth.
Print Assumptions lw0_pi_bound_dominated_even.
Print Assumptions lw0_pi_bound_dominated_odd.
Print Assumptions lw0_z_lo_integer.
Print Assumptions lw0_qsum_integer.
Print Assumptions lw0_K_integer.
Print Assumptions lw0_pi_transport_Wb_K.
Print Assumptions lw0_pi_irrational.
Print Assumptions abi_one_le_ten_thirds.
Print Assumptions abi_ten_thirds_le_23.
Print Assumptions abi_pi_upper_bound_machine.
Print Assumptions abi_hermite_endpoint_closed_integer.
Print Assumptions abi_niven_integral_integer.
Print Assumptions abi_pi_main_chain.

(* ============================================================ *)
(* Section 6: extraction port. The four carriers are total       *)
(*   Set-valued objects; the extraction emits them with zero     *)
(*   magic numbers.                                              *)
(* ============================================================ *)

From Stdlib Require Import Extraction.
Separate Extraction abi_pi_upper_bound_machine
  abi_hermite_endpoint_closed_integer abi_niven_integral_integer
  abi_pi_main_chain.
