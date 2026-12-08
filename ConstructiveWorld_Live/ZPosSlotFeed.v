(* ========================================================================= *)
(* Mission. Module ZPosSlotFeed. Forwarding block for the five positivity    *)
(* faces of the finite Boltzmann partition family over the tree's            *)
(* concrete Real carrier (Notation R := Real): the align-reward sum, the     *)
(* attention-iterator thermo sum and the Gibbs thermo sum are pure           *)
(* instantiations forwarded from the G12 lemmas; the Gibbs evicted-          *)
(* partition face and the RestB bare-carrier reconnection face are           *)
(* condition-shaped discharges forwarded from UpReqBranchPos B3/B4.          *)
(* Zero new mathematics: each face is one direct term-level forward.         *)
(* Dependencies. S01_BaseRing .. S15_TailFEPUp, UpReqAlgebra, UpReqSumD,     *)
(* UpReqBranchPos, UpSigMigrate2, UpReqAttnIter, UpReqAttnGibbs,             *)
(* G12_ZPosFam; Stdlib List.                                                 *)
(* References. G12_ZPosFam zpi2_sigmig2_Z_align_a_pos /                      *)
(* zpi2_iter_Z_thermo_i_pos / zpi2_gibbs_Z_thermo_r_pos; UpReqBranchPos      *)
(* brp_b3_evicted_partition_r_pos / brp_b4_of_carrier; host sums             *)
(* UpSigMigrate2.Z_align_a_sum, UpReqAttnIter.Z_thermo_i, real_lt            *)
(* (S02 :582), UpReqAttnGibbs.Z_thermo_r; Set Not/Or/InT (S01 :47-48,77).    *)
(* Constructivity. All statement faces are Set-sorted and extractable:       *)
(* order positions carry Set-valued real_lt, nonempty premises are           *)
(* the Set-sorted Not/sigT/InT carriers, branch conditions carry the         *)
(* Set-sorted Or face with an explicit keep-witness premise (the zero        *)
(* branch can be all zero, so strict positivity needs the witness). Every    *)
(* forward closes Defined; zero axioms, zero admits; globally closed.        *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" ZPosSlotFeed.v     *)
(* ========================================================================= *)

From Stdlib Require Import List.
Import ListNotations.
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
Require Import UpReqAlgebra.
Require Import UpReqSumD.
Require Import UpReqBranchPos.
Require Import UpSigMigrate2.
Require Import UpReqAttnIter.
Require Import UpReqAttnGibbs.
Require Import G12_ZPosFam.
Import RealInterfaceEnhancedMod.
Notation R := Real.

(* ---- Align-reward sum face: pure instantiation forwarded from G12. ---- *)
Theorem zsf_sigmig2_Z_align_a_pos :
  forall (S : Set) (enum : list S)
         (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
         (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
         (Hne : Not (enum = nil)),
    real_lt zero (@UpSigMigrate2.Z_align_a_sum S (@sumd_sumf S enum)
               reward beta beta_pos pi_ref).
Proof.
  exact zpi2_sigmig2_Z_align_a_pos.
Defined.

(* ---- Iterator thermo sum face: pure instantiation forwarded from G12. -- *)
Theorem zsf_iter_Z_thermo_i_pos :
  forall (S : Set) (enum : list S)
         (D : R) (D_pos : real_lt zero D) (energy : S -> R)
         (Hne : Not (enum = nil)),
    real_lt zero (@UpReqAttnIter.Z_thermo_i S (@sumd_sumf S enum)
               D D_pos energy).
Proof.
  exact zpi2_iter_Z_thermo_i_pos.
Defined.

(* ---- Gibbs thermo sum face: pure instantiation forwarded from G12. ---- *)
Theorem zsf_gibbs_Z_thermo_r_pos :
  forall (S : Set) (enum : list S)
         (D : R) (D_pos : real_lt zero D) (energy : S -> R)
         (Hne : Not (enum = nil)),
    real_lt zero (@UpReqAttnGibbs.Z_thermo_r S (@sumd_sumf S enum)
               D D_pos energy).
Proof.
  exact zpi2_gibbs_Z_thermo_r_pos.
Defined.

(* ---- Gibbs evicted-partition face: condition-shaped discharge forwarded *)
(* ---- from UpReqBranchPos B3; the conclusion carrier is the host         *)
(* ---- evicted_partition_r face at the concrete sumd_sumf key. ---------- *)
Theorem zsf_gibbs_evicted_partition_r_pos :
  forall (S : Set) (enum : list S)
         (D : R) (D_pos : real_lt zero D) (energy : S -> R)
         (keep : S -> Set) (keep_dec : forall s : S, Or (keep s) (Not (keep s)))
         (Hw : sigT (fun s : S => prod (InT s enum) (keep s))),
    real_lt zero (@UpReqBranchPos.brp_evicted_partition_r
               S enum D D_pos energy keep keep_dec).
Proof.
  intros S enum D D_pos energy keep keep_dec Hw.
  exact (brp_b3_evicted_partition_r_pos S enum D D_pos energy keep keep_dec Hw).
Defined.

(* ---- RestB bare-carrier reconnection face: condition-shaped discharge   *)
(* ---- forwarded from UpReqBranchPos B4 piece 2; for any sum carrier sov  *)
(* ---- holding the canonical condition against sumd_sumf, the positivity  *)
(* ---- of the source-slot branch sum follows directly. ------------------ *)
Theorem zsf_restb_req_evicted_partition_pos_of_carrier :
  forall (S : Set) (enum : list S)
         (D : R) (D_pos : real_lt zero D) (energy : S -> R)
         (keep : S -> Set) (keep_dec : forall s : S, Or (keep s) (Not (keep s)))
         (sov : (S -> R) -> R),
    (forall g : S -> R, real_eq (sov g) (@sumd_sumf S enum g)) ->
    sigT (fun s : S => prod (InT s enum) (keep s)) ->
    real_lt zero (sov (fun s : S =>
            match keep_dec s with
            | inl _ => @UpReqBranchPos.brp_kv_boltzmann_factor S D D_pos energy s
            | inr _ => zero
            end)).
Proof.
  intros S enum D D_pos energy keep keep_dec sov Hspec Hw.
  exact (brp_b4_of_carrier S enum D D_pos energy keep keep_dec sov Hspec Hw).
Defined.

(* ============ Assumption audit: one line per face. ==================== *)

Print Assumptions zsf_sigmig2_Z_align_a_pos.
Print Assumptions zsf_iter_Z_thermo_i_pos.
Print Assumptions zsf_gibbs_Z_thermo_r_pos.
Print Assumptions zsf_gibbs_evicted_partition_r_pos.
Print Assumptions zsf_restb_req_evicted_partition_pos_of_carrier.
