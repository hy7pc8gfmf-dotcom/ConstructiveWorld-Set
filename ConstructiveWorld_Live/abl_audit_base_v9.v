(* ========================================================================= *)
(* Module   : abl_audit_base_v9                                             *)
(* Mission. Four direct-audit carriers re-exercising representative         *)
(*   statements of the LW0PiIrrational pi tower (Niven-type constructive    *)
(*   irrationality of pi, 517 Qed) through real proof-term use, four        *)
(*   carriers with thirteen upstream use sites in total:                    *)
(*   (1) upper-bound machine: (n/2)^(n/2) <= n!, even/odd family bounds     *)
(*   (10/3)^(22+2k),(23+2k) <= factorial, and the chain (10/3)^24 <= 24!;  *)
(*   (2) Hermite kernel face: Z integrality witness for endpoint derivative *)
(*   closed forms, general form and instance (a,b,n,k) = (0,1,4,7);         *)
(*   (3) Niven integral face: Z witnesses for the finite Q sum and for      *)
(*   K = F(0) + F(q), general forms and instance K(0,1,4);                  *)
(*   (4) main chain: Wb-sequence limit transport to K/n!, the pi            *)
(*   irrationality separation witness, and the (a,b) = (0,1) instance.      *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,            *)
(*   S10_KVQuantTrig, S12_B5RecycleSF, UpReqPadeTailPos, UpReqAltSumPos,    *)
(*   UpReqIrrationalCriterion, UpReqBanachAdd, LW0PiIrrational; Stdlib      *)
(*   QArith, ZArith, Arith, Setoid, Morphisms, Extraction.                  *)
(* References. Niven's proof of the irrationality of pi; the Hermite        *)
(*   integral integrality mechanism.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""              *)
(*   abl_audit_base_v9.v                                                    *)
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

(* ======================================================================== *)
(* Section 0. Internal plumbing. Two computed numeric witnesses for the     *)
(* upper-bound chain, plus witness repackaging: the upstream integrality    *)
(* theorems export sigT over the Qeq equality on Q, and the audit face      *)
(* carries the same Z witness over the Set verdict QeqT. Both repackaging   *)
(* directions go through the S02 bridges qeq_imp_qeqT and qeqT_imp_qeq.     *)
(* ======================================================================== *)

(* Numeric witness one: 1 <= 10/3, computed boolean verdict. *)
Lemma abi_one_le_ten_thirds : QleT' 1 (10 # 3).
Proof. vm_compute. exact id_refl. Defined.

(* Numeric witness two: 10/3 <= 23, fills the c <= n+1 slot of the          *)
(* two-step engine.                                                         *)
Lemma abi_ten_thirds_le_23 : QleT' (10 # 3) (lw0_q_of_nat 23).
Proof. vm_compute. exact id_refl. Defined.

(* Repackage a Z witness from the Qeq premise form to the QeqT face. *)
Definition abi_wit_qeq_to_qeqT (P : Q)
    (s : sigT (fun w : Z => Qeq P ((w # 1)%Q)))
  : sigT (fun w : Z => QeqT P ((w # 1)%Q)) :=
  match s with
  | existT _ w h => existT _ w (qeq_imp_qeqT P ((w # 1)%Q) h)
  end.

(* Repackage a Z witness from the QeqT face back to the Qeq premise form. *)
Definition abi_wit_qeqT_to_qeq (P : Q)
    (s : sigT (fun w : Z => QeqT P ((w # 1)%Q)))
  : sigT (fun w : Z => Qeq P ((w # 1)%Q)) :=
  match s with
  | existT _ w h => existT _ w (qeqT_imp_qeq P ((w # 1)%Q) h)
  end.

(* ======================================================================== *)
(* Section 1. Carrier one, upper-bound machine face: three general bounds   *)
(* used directly plus the concrete chain (10/3)^24 <= 24! (the two-step     *)
(* engine consumes the k = 0 even instance and both numeric witnesses).     *)
(* ======================================================================== *)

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
  - intros n. exact (lw0_fact_lower_growth n).
  - split.
    + intros k. exact (lw0_pi_bound_dominated_even k).
    + split.
      * intros k. exact (lw0_pi_bound_dominated_odd k).
      * exact (lw0_q_pow_fact_step2 (10 # 3) 22
                 abi_one_le_ten_thirds abi_ten_thirds_le_23
                 (lw0_pi_bound_dominated_even 0)).
Defined.

(* ======================================================================== *)
(* Section 2. Carrier two, Hermite kernel face: endpoint derivative         *)
(* closed forms carry a Z integrality witness; general form plus the        *)
(* (a,b,n,k) = (0,1,4,7) instance (k > n branch, zero value at the end).    *)
(* ======================================================================== *)

Theorem abi_hermite_endpoint_closed_integer :
  (forall (a b : Z) (n k : nat),
     sigT (fun w : Z => QeqT (lw0_z_lo a b n k) ((w # 1)%Q))) *
  (sigT (fun w : Z => QeqT (lw0_z_lo 0 1 4 7) ((w # 1)%Q))).
Proof.
  split.
  - intros a b n k. exact (abi_wit_qeq_to_qeqT _ (lw0_z_lo_integer a b n k)).
  - exact (abi_wit_qeq_to_qeqT _ (lw0_z_lo_integer 0 1 4 7)).
Defined.

(* ======================================================================== *)
(* Section 3. Carrier three, Niven integral face: the finite Q sum and the  *)
(* K value carry Z witnesses; general forms plus the K(0,1,4) instance.     *)
(* ======================================================================== *)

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
    exact (abi_wit_qeq_to_qeqT _
            (lw0_qsum_integer g m
               (fun j => abi_wit_qeqT_to_qeq (g j) (Hg j)))).
  - split.
    + intros a b n. exact (abi_wit_qeq_to_qeqT _ (lw0_K_integer a b n)).
    + exact (abi_wit_qeq_to_qeqT _ (lw0_K_integer 0 1 4)).
Defined.

(* ======================================================================== *)
(* Section 4. Carrier four, main theorem chain: transport of the Wb         *)
(* sequence limit to K/n!, the pi irrationality separation witness, and     *)
(* the (a,b) = (0,1) instance where the main theorem is applied at          *)
(* concrete interface arguments.                                            *)
(* ======================================================================== *)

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
      sigT (fun c : Q =>
              (QltT 0 c *
               real_lt (real_const c)
                  (real_metric real_pi_geom (real_const (a / b))))%type)) *
   (forall (Hb : QltT 0 (Qabs 1))
      (Hpi : real_eq real_pi_geom (real_const (0 / 1))),
      sigT (fun c : Q =>
              (QltT 0 c *
               real_lt (real_const c)
                  (real_metric real_pi_geom (real_const (0 / 1)))))%type)).
Proof.
  split.
  - intros q n Hc Hpi. exact (lw0_pi_transport_Wb_K q n Hc Hpi).
  - split.
    + intros a b Hab Hpi. exact (lw0_pi_irrational a b Hab Hpi).
    + intros Hb Hpi. exact (lw0_pi_irrational 0 1 Hb Hpi).
Defined.

(* ======================================================================== *)
(* Section 5. Assumption audit: eight audited upstream theorems plus the    *)
(* four carriers of this module, twelve prints in total; each must report   *)
(* Closed under the global context.                                         *)
(* ======================================================================== *)

Print Assumptions lw0_fact_lower_growth.
Print Assumptions lw0_pi_bound_dominated_even.
Print Assumptions lw0_pi_bound_dominated_odd.
Print Assumptions lw0_z_lo_integer.
Print Assumptions lw0_qsum_integer.
Print Assumptions lw0_K_integer.
Print Assumptions lw0_pi_transport_Wb_K.
Print Assumptions lw0_pi_irrational.
Print Assumptions abi_pi_upper_bound_machine.
Print Assumptions abi_hermite_endpoint_closed_integer.
Print Assumptions abi_niven_integral_integer.
Print Assumptions abi_pi_main_chain.

(* ======================================================================== *)
(* Section 6. Extraction port: the four carriers are the extraction         *)
(* entry points (zero Obj.magic on the extracted face).                     *)
(* ======================================================================== *)

From Stdlib Require Import Extraction.
Separate Extraction abi_pi_upper_bound_machine
  abi_hermite_endpoint_closed_integer abi_niven_integral_integer
  abi_pi_main_chain.
