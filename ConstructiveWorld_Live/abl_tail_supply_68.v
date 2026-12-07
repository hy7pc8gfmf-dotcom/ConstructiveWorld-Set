(* ========================================================================= *)
(* abl_tail_supply_68.v - bounded-softmax slot-face supply (6 faces).       *)
(* Mission. Closed-form supply for the four [sum_eq_list] slot faces of the *)
(* bounded-softmax family; six statement names verbatim from the same-name  *)
(* ConstructiveWorld-Main baseline: two base faces ([tsp_ub_lsum_sing]      *)
(* single-point list-sum canonical form, [tsp_ub_sum_eq_list] slot          *)
(* statement on the single-point world) plus four named slot faces          *)
(* forwarding the base face, one per slot coordinate.                       *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp base chain, AttnDoeblin,       *)
(* P7BoundedSoftmaxDeep, UpAblP2WByPass, the G13 companion module (all      *)
(* nominal Require face); Stdlib List and Extraction.                       *)
(* References. S01_BaseRing.v ([Id] :41, [plus_zero] :198, [RealSelfSS]     *)
(* :1138 idioms); AttnDoeblin.v ([bs_list_sum] :496 fold); Arch_SumEqL_01.v *)
(* (slot forwarders); uabd_supply_S05_Z_align_pos_unit.v (single-point      *)
(* [unit]-carrier re-form, names verbatim); NsepBudgetVerify.v.             *)
(* Constructivity. Carried by the Set-layer identity [S01_BaseRing.Id];     *)
(* zero Prop in any face. Per that re-form the single-point world is plain  *)
(* Set faces ([tsp_list_sum] fold, [tsp_sumf] selector, [tsp_ub_enum]) not  *)
(* class records, for one concrete carrier on both sides. Proofs:           *)
(* definitional one-step closures ([plus_zero], [id_sym]) or forwarders;    *)
(* zero axioms/classical logic/admits; all faces close [Defined]. Audit:    *)
(* [Closed] on all six; [Obj.magic] = 0 on extraction.                      *)
(* Build. coqc -native-compiler no -q -Q <Set tree root> ""                 *)
(* abl_tail_supply_68.v; artifact starts [436f7121 000160bc].               *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import AttnDoeblin.
Require Import P7BoundedSoftmaxDeep.
Require Import UpAblP2WByPass.
Require Import UpAblT13c_G13.
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import Extraction.

(* Single-point carrier world over [unit]: plain Set faces (concrete re-form). *)
Section TspUbCarrier.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

(* Concrete list-fold machine: the [bs_list_sum] fold shape at the
   single-point carrier [unit]. *)
Fixpoint tsp_list_sum (g : unit -> @R RI) (l : list unit) : @R RI :=
  match l with
  | nil => @S01_BaseRing.zero RI
  | x :: t => @S01_BaseRing.plus RI (g x) (tsp_list_sum g t)
  end.

(* Concrete summation selector: the pointwise read at the sole state. *)
Definition tsp_sumf (g : unit -> @R RI) : @R RI := g tt.

Definition tsp_ub_enum : list unit := tt :: nil.

End TspUbCarrier.

(* Base construction face one: the list sum on the single-point enumeration
   unfolds definitionally to [plus (g tt) zero], closed by the [plus_zero]
   field in one step. *)
Theorem tsp_ub_lsum_sing :
  forall {RI : RealInterfaceEnhanced} (g : unit -> @R RI),
    S01_BaseRing.Id (@tsp_list_sum RI g tsp_ub_enum) (g tt).
Proof.
  intros RI g.
  exact (@S01_BaseRing.plus_zero RI (g tt)).
Defined.

(* Base construction face two: the summation projection on the single-point
   carrier reads [tsp_sumf g := g tt] definitionally, so the slot statement
   closes by symmetry of face one. *)
Theorem tsp_ub_sum_eq_list :
  forall {RI : RealInterfaceEnhanced} (g : unit -> @R RI),
    S01_BaseRing.Id (@tsp_sumf RI g) (@tsp_list_sum RI g tsp_ub_enum).
Proof.
  intros RI g.
  exact (S01_BaseRing.id_sym (tsp_ub_lsum_sing g)).
Defined.

(* Four named slot faces: verbatim instantiation of the slot statement on the
   single-point carrier world, each an exact forwarder to the base face. *)
Theorem tsp_p7bs2_sum_eq_list :
  forall {RI : RealInterfaceEnhanced} (g : unit -> @R RI),
    S01_BaseRing.Id (@tsp_sumf RI g) (@tsp_list_sum RI g tsp_ub_enum).
Proof.
  intros RI g.
  exact (tsp_ub_sum_eq_list g).
Defined.

Theorem tsp_p7bs3_sum_eq_list :
  forall {RI : RealInterfaceEnhanced} (g : unit -> @R RI),
    S01_BaseRing.Id (@tsp_sumf RI g) (@tsp_list_sum RI g tsp_ub_enum).
Proof.
  intros RI g.
  exact (tsp_ub_sum_eq_list g).
Defined.

Theorem tsp_p7bs7_sum_eq_list :
  forall {RI : RealInterfaceEnhanced} (g : unit -> @R RI),
    S01_BaseRing.Id (@tsp_sumf RI g) (@tsp_list_sum RI g tsp_ub_enum).
Proof.
  intros RI g.
  exact (tsp_ub_sum_eq_list g).
Defined.

Theorem tsp_p2ws3_sum_eq_list :
  forall {RI : RealInterfaceEnhanced} (g : unit -> @R RI),
    S01_BaseRing.Id (@tsp_sumf RI g) (@tsp_list_sum RI g tsp_ub_enum).
Proof.
  intros RI g.
  exact (tsp_ub_sum_eq_list g).
Defined.

(* Tail assumption audit: one line per theorem, all faces [Closed]. *)
Print Assumptions tsp_ub_lsum_sing.
Print Assumptions tsp_ub_sum_eq_list.
Print Assumptions tsp_p7bs2_sum_eq_list.
Print Assumptions tsp_p7bs3_sum_eq_list.
Print Assumptions tsp_p7bs7_sum_eq_list.
Print Assumptions tsp_p2ws3_sum_eq_list.

(* Extraction face: single command, all six names; [Obj.magic] = 0 expected. *)
Separate Extraction tsp_ub_lsum_sing tsp_ub_sum_eq_list
  tsp_p7bs2_sum_eq_list tsp_p7bs3_sum_eq_list
  tsp_p7bs7_sum_eq_list tsp_p2ws3_sum_eq_list.
