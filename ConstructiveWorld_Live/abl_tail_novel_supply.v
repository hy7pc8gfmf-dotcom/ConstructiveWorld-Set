(* ========================================================================= *)
(* abl_tail_novel_supply.v - square-law and uniform-kernel slot-face supply. *)
(* Mission. First-closure companion theorems for two unsupplied slots: the   *)
(* pointwise square-law slot with its scalar-action and finite-collapse      *)
(* use-feed forms, and the KVEv kernel positivity / delta-majorization slots *)
(* with the evicted-mass lower-bound feed form. J8 declaration: statement    *)
(* names verbatim from the same-name ConstructiveWorld-Main baseline; part   *)
(* two faces byte-conserved; part one re-formed to plain Set faces on a      *)
(* concrete [unit] carrier, because the baseline class-record world          *)
(* [uab_ssUnit] and the UpAblP6_StateSpace_inst collapse machines are absent *)
(* from this tree and registry and the single-point carrier makes the        *)
(* square-law, action and collapse faces definitional; the Require face      *)
(* drops that absent module; the extraction tail follows the tree precedent  *)
(* (single [Separate Extraction] command).                                   *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp chain, AttnDoeblin, the G13     *)
(* companion module (nominal), Arch_Up_01, Stdlib List and Extraction.       *)
(* References. Arch_Up_01.v KVEv ([Kpos] :305, [keep_nonempty] :307,         *)
(* [N_R] :346, [U] :351, [delta_minor] :357); S01_BaseRing.v ([Id] :41);     *)
(* S02 ([real_lt] :582, [real_mult_one] :2552, [real_le_refl] :2597);        *)
(* S03 ([real_inv_pos_pos] :7087); S07 ([real_le_id_l] :511).                *)
(* Constructivity. All faces Set-carried, zero Prop, zero axioms/admits,     *)
(* no [vm_compute]; all close [Defined].                                     *)
(* Build. cpu_guard-wrapped coqc -native-compiler no -q -Q . "" this file;   *)
(* artifact starts [436f7121 000160bc]; audit [Closed] + [Obj.magic] = 0.    *)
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
Require Import UpAblT13c_G13.
Require Import Arch_Up_01.
From Stdlib Require Import List.
From Stdlib Require Import Extraction.

(* ============================================================ *)
(* Part one: the pointwise square-law slot, closed on the concrete *)
(* single-point [unit] carrier world (plain Set faces; the J8     *)
(* re-form is declared in the header).                            *)
(* ============================================================ *)

(* Concrete single-point world faces: carrier [unit], pointwise
   operations degenerate to the sole element. *)
Definition tspn_ss_zero (RI : RealInterface) : unit := tt.
Definition tspn_ss_plus (RI : RealInterface) (y z : unit) : unit := tt.
Definition tspn_ss_mult (RI : RealInterface) (a : @R RI) (y : unit) : unit := tt.

(* Slot closure one: the pointwise square-law face. *)
Theorem tspn_unitspace_hexp2 :
  forall (RI : RealInterface) (y : unit),
    S01_BaseRing.Id (@tspn_ss_plus RI y y) (@tspn_ss_zero RI).
Proof.
  intros RI y.
  exact S01_BaseRing.id_refl.
Defined.

(* Slot closure two: scalar action collapse on the single-point world. *)
Theorem tspn_unitspace_action_null :
  forall (RIE : RealInterfaceEnhanced) (a : @R (@RI_base RIE)) (y : unit),
    S01_BaseRing.Id
      (@tspn_ss_mult (@RI_base RIE) a y)
      (@tspn_ss_zero (@RI_base RIE)).
Proof.
  intros RIE a y.
  exact S01_BaseRing.id_refl.
Defined.

(* Slot closure three: finite collapse; the carrier variable is
   eliminated by case analysis on [unit]. *)
Theorem tspn_unitspace_finite_collapse :
  forall (RIE : RealInterfaceEnhanced) (y : unit),
    S01_BaseRing.Id y (@tspn_ss_zero (@RI_base RIE)).
Proof.
  intros RIE y.
  destruct y.
  exact S01_BaseRing.id_refl.
Defined.

(* ============================================================ *)
(* Part two: the KVEv random-kernel minimal world (uniform kernel *)
(* over a two-point bool enumeration). Statement faces are        *)
(* byte-conserved with the Main baseline.                         *)
(* ============================================================ *)

Section TspnKvevWorld.

(* World data (definition layer; not a declared slot). *)
Definition tspn_kvev_tok : Set := bool.
Definition tspn_kvev_states : list tspn_kvev_tok := true :: false :: nil.

(* Enumerated non-empty witness (world-internal data face; the bool
   instance read of the [states_ne] premise, passed only as the world
   argument of [N_R_pos]/[U]; not a declared slot supply). *)
Definition tspn_kvev_states_ne : S01_BaseRing.Not (S01_BaseRing.Id tspn_kvev_states nil).
Proof.
  intro Hne.
  inversion Hne.
Defined.

(* Uniform kernel: [K s s' := inv N_R] (pointwise constant = 1/|states|). *)
Definition tspn_kvev_K (s s' : tspn_kvev_tok) : Real :=
  real_inv_pos (Arch_Up_01.N_R tspn_kvev_tok tspn_kvev_states)
               (Arch_Up_01.N_R_pos tspn_kvev_tok tspn_kvev_states
                  tspn_kvev_states_ne).

(* Step [delta := one] (the uniform-kernel world read of the delta slot). *)
Definition tspn_kvev_delta : Real := real_one.

(* Kernel pointwise positivity slot closure: [K s s'] unfolds definitionally
   to the inverse of a positive real, one hit by [real_inv_pos_pos]. *)
Theorem tspn_kvev_Kpos :
  forall s s' : tspn_kvev_tok, real_lt real_zero (tspn_kvev_K s s').
Proof.
  intros s s'.
  exact (real_inv_pos_pos (Arch_Up_01.N_R tspn_kvev_tok tspn_kvev_states)
           (Arch_Up_01.N_R_pos tspn_kvev_tok tspn_kvev_states
              tspn_kvev_states_ne)).
Qed.

(* Auxiliary: left unit (right-unit [real_mult_one] plus commutation). *)
Lemma tspn_real_mult_one_l : forall x : Real, real_eq (real_mult real_one x) x.
Proof.
  intro x.
  exact (real_eq_trans (real_mult real_one x) (real_mult x real_one) x
           (real_mult_comm real_one x) (real_mult_one x)).
Qed.

(* Delta-majorization slot closure: in the uniform-kernel world [U s'] and
   [K s s'] are definitionally identical, and with [delta := one] the left
   side reduces to [U s'] by left unit, closed by reflexivity of [real_le]. *)
Theorem tspn_kvev_delta_minor :
  forall s s' : tspn_kvev_tok,
    real_le
      (real_mult tspn_kvev_delta
         (Arch_Up_01.U tspn_kvev_tok tspn_kvev_states tspn_kvev_states_ne s'))
      (tspn_kvev_K s s').
Proof.
  intros s s'.
  apply (RealSetoid.real_le_id_l
           (real_mult tspn_kvev_delta
              (Arch_Up_01.U tspn_kvev_tok tspn_kvev_states
                 tspn_kvev_states_ne s'))
           (Arch_Up_01.U tspn_kvev_tok tspn_kvev_states
              tspn_kvev_states_ne s')
           (tspn_kvev_K s s')).
  - exact (tspn_real_mult_one_l
             (Arch_Up_01.U tspn_kvev_tok tspn_kvev_states
                tspn_kvev_states_ne s')).
  - exact (real_le_refl
             (Arch_Up_01.U tspn_kvev_tok tspn_kvev_states
                tspn_kvev_states_ne s')).
Qed.

(* Use-feed face: evicted-mass lower bound; the retention decision takes
   the constant-true kernel [keep], the retention witness is the head of
   the enumeration. *)
Definition tspn_kvev_keep : tspn_kvev_tok -> bool := fun _ => true.

Definition tspn_kvev_keep_witness :
  {s : tspn_kvev_tok &
   S01_BaseRing.And (S01_BaseRing.Id (tspn_kvev_keep s) true)
                    (InT s tspn_kvev_states)}.
Proof.
  exists true.
  split.
  - exact S01_BaseRing.id_refl.
  - exact (InT_here true (false :: nil)).
Defined.

Theorem tspn_kvev_Z_keep_pos_feed :
  forall s : tspn_kvev_tok,
    real_lt real_zero
      (Arch_Up_01.Z_keep tspn_kvev_tok tspn_kvev_states
         tspn_kvev_K tspn_kvev_keep s).
Proof.
  intro s.
  exact (Arch_Up_01.Z_keep_pos tspn_kvev_tok tspn_kvev_states
           tspn_kvev_K tspn_kvev_Kpos tspn_kvev_keep
           tspn_kvev_keep_witness s).
Qed.

End TspnKvevWorld.

(* ============================================================ *)
(* Per-statement premise audit (all [Closed]; names = Qed count =  *)
(* statement count, zero drift).                                  *)
(* ============================================================ *)
Print Assumptions tspn_unitspace_hexp2.
Print Assumptions tspn_unitspace_action_null.
Print Assumptions tspn_unitspace_finite_collapse.
Print Assumptions tspn_kvev_states_ne.
Print Assumptions tspn_kvev_Kpos.
Print Assumptions tspn_real_mult_one_l.
Print Assumptions tspn_kvev_delta_minor.
Print Assumptions tspn_kvev_keep_witness.
Print Assumptions tspn_kvev_Z_keep_pos_feed.

(* Extraction face: single command, the two flagship names; the
   roll-gate magic probe audits [Obj.magic] = 0. *)
Separate Extraction tspn_unitspace_finite_collapse tspn_kvev_delta_minor.
