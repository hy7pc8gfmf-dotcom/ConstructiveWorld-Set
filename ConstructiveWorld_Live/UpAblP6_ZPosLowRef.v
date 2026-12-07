(* ========================================================================= *)
(* Mission. Concrete-instance companion of the five positivity faces of the finite *)
(* Boltzmann partition family and of the three LowRefFeed4 conclusions at the two-point *)
(* bool and one-point unit enumerations, unit temperature/energy (D := real_one via *)
(* real_lt_zero_one, reward and pi_ref constantly real_one): the align-reward, *)
(* iterator-thermo, Gibbs-thermo, Gibbs evicted-partition and RestB bare-carrier sums, plus *)
(* the bool/unit nonemptiness carriers, the decidable keep branch face, the keep witness, *)
(* the canonical-condition reflexivity premise, the 2x2 double-sum swap table and the *)
(* S01-window order chain.                                                  *)
(* Dependencies. S01_BaseRing .. S15_TailFEPUp, UpReqAlgebra, UpReqSumD, UpReqBranchPos, *)
(* G12_ZPosFam, ZPosSlotFeed, LowRefFeed4; Stdlib List.                     *)
(* References. ZPosSlotFeed zsf_sigmig2_Z_align_a_pos / zsf_iter_Z_thermo_i_pos / *)
(* zsf_gibbs_Z_thermo_r_pos / zsf_gibbs_evicted_partition_r_pos /           *)
(* zsf_restb_req_evicted_partition_pos_of_carrier; LowRefFeed4 lf4_sum_swap_i / *)
(* lf4_inv_pos_lt_contra / lf4_lt_plus_compat_lt_le_h; real_lt_zero_one (S07 :7625), *)
(* real_eq_refl (S02 :2177); Set Not/Or/InT (S01 :47-48, 77-79).            *)
(* Constructivity. Statement faces are Set-carried throughout: order positions carry *)
(* real_lt, equality positions real_eq, branch positions the Set-sorted Or/Not faces of *)
(* S01, the witness slot a sigT/prod of pure Set content; no Prop statement and no Prop *)
(* value-slot component. Each face is one direct term-level instantiation of a landed *)
(* upstream face; every proof closes Defined so the Set content stays transparent for the *)
(* structural witness consumption. Zero axioms, zero admits.                *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" UpAblP6_ZPosLowRef.v (single *)
(* shot; the audited tree root ahead of this file's directory).             *)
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
Require Import G12_ZPosFam.
Require Import ZPosSlotFeed.
Require Import LowRefFeed4.
Import RealInterfaceEnhancedMod.

(* ============ Section 1: concrete data base (Set-sorted witnesses) ====== *)

(* Two-point bool enumeration nonemptiness (Set-sorted Not carrier). *)
Lemma uazlr_ne_bool_two :
  Not ((true :: false :: nil)%list = nil).
Proof.
  intro H. discriminate H.
Defined.

(* One-point unit enumeration nonemptiness. *)
Lemma uazlr_ne_unit :
  Not ((tt :: nil)%list = nil).
Proof.
  intro H. discriminate H.
Defined.

(* Decidable per-point keep carrier: an indexed branch-inductive family    *)
(* with the single constructor at the true point (keep false is empty),    *)
(* so the family extracts as a concrete variant and the witness rides a    *)
(* real constructor value instead of a cast into an erased match-type.     *)
Inductive uazlr_keep : bool -> Set :=
| uazlr_keep_tt : uazlr_keep true.

(* Absorber for the impossible index equation at the empty false point     *)
(* (Set-sorted codomain; the same carrier shape as the nonemptiness faces). *)
Lemma uazlr_keep_false_absurd : true = false -> Empty_set.
Proof.
  intro e. discriminate e.
Defined.

(* The keep branch decision as a Set-sorted sum face over the keep carrier. *)
Lemma uazlr_kd_bool :
  forall b : bool, Or (uazlr_keep b) (Not (uazlr_keep b)).
Proof.
  intro b. destruct b.
  - exact (inl uazlr_keep_tt).
  - right. intro h.
    exact ((match h in uazlr_keep b return (b = false -> Empty_set) with
            | uazlr_keep_tt => uazlr_keep_false_absurd
            end) eq_refl).
Defined.

(* The keep witness: true belongs to the two-point enumeration and
   keep true holds (second component the true-point constructor). *)
Lemma uazlr_hw_bool :
  sigT (fun s : bool => prod (InT s (true :: false :: nil)%list)
                             (uazlr_keep s)).
Proof.
  exact (existT _ true
    (pair (@InT_here bool true (false :: nil)%list) uazlr_keep_tt)).
Defined.

(* Canonical-condition reflexivity premise at the concrete enumerated key. *)
Lemma uazlr_sumd_req_refl :
  forall g : bool -> Real,
    real_eq (@sumd_sumf bool (true :: false :: nil)%list g)
            (@sumd_sumf bool (true :: false :: nil)%list g).
Proof.
  intro g. apply real_eq_refl.
Defined.

(* ============ Section 2: the five positivity instantiations ============ *)
(* Each face evaluates the matching ZPosSlotFeed supply face at the        *)
(* concrete enumeration and the constant unit energy/temperature.          *)

(* Align-reward sum positivity: bool two points, beta := real_one. *)
Theorem uazlr_zsf_sigmig_align_bool :
  real_lt zero (@UpSigMigrate2.Z_align_a_sum bool
            (@sumd_sumf bool (true :: false :: nil)%list)
            (fun _ : bool => real_one) real_one real_lt_zero_one
            (fun _ : bool => real_one)).
Proof.
  exact (zsf_sigmig2_Z_align_a_pos bool (true :: false :: nil)%list
           (fun _ : bool => real_one) real_one real_lt_zero_one
           (fun _ : bool => real_one)
           (fun _ : bool => real_lt_zero_one)
           uazlr_ne_bool_two).
Defined.

(* Iterator thermo sum positivity: bool two points, D := real_one. *)
Theorem uazlr_zsf_iter_thermo_i_bool :
  real_lt zero (@UpReqAttnIter.Z_thermo_i bool
            (@sumd_sumf bool (true :: false :: nil)%list)
            real_one real_lt_zero_one (fun _ : bool => real_one)).
Proof.
  exact (zsf_iter_Z_thermo_i_pos bool (true :: false :: nil)%list
           real_one real_lt_zero_one (fun _ : bool => real_one)
           uazlr_ne_bool_two).
Defined.

(* Gibbs thermo sum positivity: unit one point, D := real_one. *)
Theorem uazlr_zsf_gibbs_thermo_r_unit :
  real_lt zero (@UpReqAttnGibbs.Z_thermo_r unit
            (@sumd_sumf unit (tt :: nil)%list)
            real_one real_lt_zero_one (fun _ : unit => real_one)).
Proof.
  exact (zsf_gibbs_Z_thermo_r_pos unit (tt :: nil)%list
           real_one real_lt_zero_one (fun _ : unit => real_one)
           uazlr_ne_unit).
Defined.

(* Gibbs evicted-partition positivity: bool two points with the concrete  *)
(* keep decider and the structural keep witness.                          *)
Theorem uazlr_zsf_gibbs_evicted_bool :
  real_lt zero (@UpReqBranchPos.brp_evicted_partition_r
             bool (true :: false :: nil)%list
             real_one real_lt_zero_one (fun _ : bool => real_one)
             uazlr_keep uazlr_kd_bool).
Proof.
  exact (brp_b3_evicted_partition_r_pos
           bool (true :: false :: nil)%list
           real_one real_lt_zero_one (fun _ : bool => real_one)
           uazlr_keep uazlr_kd_bool uazlr_hw_bool).
Defined.

(* RestB bare-carrier reconnection: the canonical sum key sov carries the *)
(* canonical condition by reflexivity, the branch sum is strictly positive. *)
Theorem uazlr_zsf_restb_canonical_sov :
  real_lt zero (@sumd_sumf bool (true :: false :: nil)%list
             (fun s : bool =>
              match uazlr_kd_bool s with
              | inl _ => @UpReqBranchPos.brp_kv_boltzmann_factor
                           bool real_one real_lt_zero_one
                           (fun _ : bool => real_one) s
              | inr _ => zero
              end)).
Proof.
  exact (zsf_restb_req_evicted_partition_pos_of_carrier
           bool (true :: false :: nil)%list
           real_one real_lt_zero_one (fun _ : bool => real_one)
           uazlr_keep uazlr_kd_bool
           (@sumd_sumf bool (true :: false :: nil)%list)
           uazlr_sumd_req_refl uazlr_hw_bool).
Defined.

(* ============ Section 3: LowRef instantiations and composition ========= *)

(* Double-sum swap at the concrete non-degenerate 2x2 table
   f a b := if a then (if b then real_one else real_zero) else real_zero
   over the bool x bool grid (rows and columns both non-constant). *)
Theorem uazlr_lf4_sum_swap_bool_table :
  real_eq (@sumd_sumf bool (true :: false :: nil)%list
         (fun s : bool => @sumd_sumf bool (true :: false :: nil)%list
            (fun s' : bool =>
               if s then (if s' then real_one else real_zero) else real_zero)))
      (@sumd_sumf bool (true :: false :: nil)%list
         (fun s' : bool => @sumd_sumf bool (true :: false :: nil)%list
            (fun s : bool =>
               if s then (if s' then real_one else real_zero) else real_zero))).
Proof.
  exact (lf4_sum_swap_i bool (true :: false :: nil)%list
           (fun a b : bool =>
              if a then (if b then real_one else real_zero) else real_zero)).
Defined.

(* S01 interface window (the same environment the LowRefFeed4 forwarders  *)
(* live in): the inversion swap composed with the addition order compat.  *)
Section UAZLRRIFace.

Context {RI : RealInterfaceEnhanced}.
Context {DO : DecidableOrder RI}.
Local Existing Instance RI_base.

Let R := @S01_BaseRing.R RI.
Let zero := @S01_BaseRing.zero RI.
Let plus := @S01_BaseRing.plus RI.
Let inv_pos := @S01_BaseRing.inv_pos RI.
Let lt := @S01_BaseRing.lt RI.
Let le := @S01_BaseRing.le RI.

Theorem uazlr_lf4_plus_inv_chain :
  forall (a b c d : R) (Ha : lt zero a) (Hb : lt zero b),
    lt a b -> le c d ->
    lt (plus (inv_pos b Hb) c) (plus (inv_pos a Ha) d).
Proof.
  intros a b c d Ha Hb Hab Hcd.
  exact (lf4_lt_plus_compat_lt_le_h (inv_pos b Hb) (inv_pos a Ha) c d
           (lf4_inv_pos_lt_contra a b Ha Hb Hab) Hcd).
Defined.

End UAZLRRIFace.

(* ============ assumption audit: one line per face ====================== *)

Print Assumptions uazlr_ne_bool_two.
Print Assumptions uazlr_ne_unit.
Print Assumptions uazlr_keep.
Print Assumptions uazlr_keep_false_absurd.
Print Assumptions uazlr_kd_bool.
Print Assumptions uazlr_hw_bool.
Print Assumptions uazlr_sumd_req_refl.
Print Assumptions uazlr_zsf_sigmig_align_bool.
Print Assumptions uazlr_zsf_iter_thermo_i_bool.
Print Assumptions uazlr_zsf_gibbs_thermo_r_unit.
Print Assumptions uazlr_zsf_gibbs_evicted_bool.
Print Assumptions uazlr_zsf_restb_canonical_sov.
Print Assumptions uazlr_lf4_sum_swap_bool_table.
Print Assumptions uazlr_lf4_plus_inv_chain.
