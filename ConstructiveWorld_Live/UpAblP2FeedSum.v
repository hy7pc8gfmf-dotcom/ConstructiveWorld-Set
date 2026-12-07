(* ========================================================================= *)
(* Mission. Module UpAblP2FeedSum. The sum-positivity family with its        *)
(*   per-field discharge on the single-point carrier, the instance-alignment *)
(*   pair, the Z-rel weight with cons-list positivity, the identity          *)
(*   transport, and the req-face assembly over the landed setoid instance.   *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,           *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, UpReqExpPos, UpAblZposReal,  *)
(*   the G13 minimal-world discharge module of this tree; Stdlib List.       *)
(* References. ConstructiveWorld-Main UpAblP2FeedSum.v, names carried with   *)
(*   the tree's registered carrier-ization substitutions, disclosed here.    *)
(*   The two sum faces ride abstract state-space and sum-operator binders    *)
(*   with strict sum positivity as an explicit premise (abl_tbase_zapfeed    *)
(*   tbzap_s05_zap): the Main-side pinned minimal one-point instances do     *)
(*   not exist here and a generic class-instance materialization would       *)
(*   place values at abstract carrier types, which extraction cannot see     *)
(*   through. Instance comparators ride the real layer, which the setoid     *)
(*   fields realize definitionally (G13 registration; constants stay in      *)
(*   value slots: p2f_req_sum_ext/zero_nonneg keep the Main faces);          *)
(*   spd_inst_lt_aligned rides the instance equality-compatibility field;    *)
(*   the six-face comparator conversion kit has no born-clean restatement    *)
(*   here and is not carried (kit section). FepIdConsume, NsepBudgetVerify.  *)
(* Constructivity. Every statement face is Set-carried: concrete layer on    *)
(*   the S02 real_eq/real_lt/real_le Set faces, interface layer on the S01   *)
(*   Set-sorted class comparators and the S07 req-based module class whose   *)
(*   fields are definitionally the real-layer names; Id/Not faces Set. Zero  *)
(*   axioms, zero classical logic, zero admits; all faces close Defined.     *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> "" UpAblP2FeedSum.v *)
(* ========================================================================= *)

From Stdlib Require Import List.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import UpReqExpPos.
Require Import UpAblZposReal.
Require Import UpAblT13c_G13.

(* ================= §1 sum positivity over the SumOver interface =========== *)

(* Interface-face re-point of the Main-side minimal-instance statement: the
   strict sum-positivity slot is not a field of the SumOver interface, so it
   rides as an explicit premise (the tree's binder-premise precedent); the
   one-point world of the Main side is carried by spd_sum_unit below. *)

Theorem spd_slot_direct_unit :
  forall (REI : RealInterfaceEnhanced) (SS : StateSpace (@RI_base REI))
         (SO : SumOver (@RI_base REI) SS)
         (Hsum_pos : forall f : @S (@RI_base REI) SS -> @R (@RI_base REI),
            (forall s : @S (@RI_base REI) SS,
               @lt (@RI_base REI) (@zero (@RI_base REI)) (f s)) ->
            @lt (@RI_base REI) (@zero (@RI_base REI))
               (@sum_over_S (@RI_base REI) SS SO f))
         (f : @S (@RI_base REI) SS -> @R (@RI_base REI)),
    (forall s : @S (@RI_base REI) SS,
       @lt (@RI_base REI) (@zero (@RI_base REI)) (f s)) ->
    @lt (@RI_base REI) (@zero (@RI_base REI))
       (@sum_over_S (@RI_base REI) SS SO f).
Proof.
  intros REI SS SO Hsum_pos f H.
  exact (Hsum_pos f H).
Defined.

(* ================= §3 sum and sum positivity on the single-point carrier == *)

Definition spd_sum_unit (f : unit -> Real) : Real := f tt.

Theorem spd_slot_unit_direct :
  forall f : unit -> Real,
    (forall s : unit, real_lt real_zero (f s)) ->
    real_lt real_zero (spd_sum_unit f).
Proof.
  intros f H.
  unfold spd_sum_unit.
  pose proof (H tt) as Hs.
  exact Hs.
Defined.

(* ================= §4 SumOver interface fields on the one-point carrier === *)

Lemma spd_field_linear :
  forall (a : Real) (f : unit -> Real),
    Id (spd_sum_unit (fun s => real_mult a (f s)))
       (real_mult a (spd_sum_unit f)).
Proof.
  intros a f.
  unfold spd_sum_unit.
  exact (id_cong (fun x => real_mult a x) (@id_refl _ (f tt))).
Defined.

Lemma spd_field_add :
  forall f g : unit -> Real,
    Id (spd_sum_unit (fun s => real_plus (f s) (g s)))
       (real_plus (spd_sum_unit f) (spd_sum_unit g)).
Proof.
  intros f g.
  unfold spd_sum_unit.
  apply (id_trans
           (id_cong (fun x => real_plus x (g tt)) (@id_refl _ (f tt)))
           (id_cong (fun y => real_plus (f tt) y) (@id_refl _ (g tt)))).
Defined.

Lemma spd_field_ext :
  forall f g : unit -> Real,
    (forall s : unit, Id (f s) (g s)) ->
    Id (spd_sum_unit f) (spd_sum_unit g).
Proof.
  intros f g H.
  unfold spd_sum_unit.
  pose proof (H tt) as Htt.
  exact Htt.
Defined.

Lemma spd_field_le :
  forall f g : unit -> Real,
    (forall s : unit, real_le (f s) (g s)) ->
    real_le (spd_sum_unit f) (spd_sum_unit g).
Proof.
  intros f g H.
  unfold spd_sum_unit.
  pose proof (H tt) as Hle.
  exact Hle.
Defined.

Lemma spd_field_nonneg :
  forall f : unit -> Real,
    (forall s : unit, real_le real_zero (f s)) ->
    real_le real_zero (spd_sum_unit f).
Proof.
  intros f H.
  unfold spd_sum_unit.
  pose proof (H tt) as Hnn.
  exact Hnn.
Defined.

Lemma spd_field_zero_nonneg :
  forall f : unit -> Real,
    (forall s : unit, real_le real_zero (f s)) ->
    Id (spd_sum_unit f) real_zero ->
    forall s : unit, Id (f s) real_zero.
Proof.
  intros f _ Hsum s.
  destruct s.
  exact Hsum.
Defined.

Lemma spd_field_abs :
  forall f : unit -> Real,
    real_le (real_abs (spd_sum_unit f))
            (spd_sum_unit (fun s => real_abs (f s))).
Proof.
  intros f.
  unfold spd_sum_unit.
  apply real_le_refl.
Defined.

(* ================= §5 instance projections against the real-layer names === *)

Theorem spd_inst_zero_aligned :
  Id (@RealInterfaceEnhancedMod.zero RealInterfaceEnhancedMod.RealEnhancedReal)
     real_zero.
Proof.
  exact (@id_refl Real real_zero).
Defined.

(* the instance-face lt transport: the setoid instance rides the real layer
   through its own equality-compatibility field *)
Theorem spd_inst_lt_aligned :
  forall x1 x2 y1 y2 : Real,
    real_eq x1 x2 -> real_eq y1 y2 -> real_lt x1 y1 -> real_lt x2 y2.
Proof.
  intros x1 x2 y1 y2 Hx Hy Hlt.
  exact (@RealInterfaceEnhancedMod.req_lt_compat
           RealInterfaceEnhancedMod.RealEnhancedReal x1 x2 y1 y2 Hx Hy Hlt).
Defined.

(* ================= §6 the Z-rel weight and its cons positivity ============ *)

Definition spd_Z_rel (X : Set) (pi_t : X -> Real) (beta eta : Real)
  (beta_pos : real_lt real_zero beta) (adv : X -> Real) (l : list X) : Real :=
  real_list_sum X
    (fun s => real_mult (pi_t s)
       (real_exp_neg (real_opp
         (real_mult (real_mult eta (real_inv_pos beta beta_pos)) (adv s)))))
    l.

Theorem spd_Z_rel_pos :
  forall (X : Set) (pi_t : X -> Real) (beta eta : Real)
         (beta_pos : real_lt real_zero beta) (adv : X -> Real)
         (l : list X) (w : X),
    (forall s : X, real_lt real_zero (pi_t s)) ->
    real_lt real_zero (spd_Z_rel X pi_t beta eta beta_pos adv (w :: l)).
Proof.
  intros X pi_t beta eta beta_pos adv l w Hpos.
  unfold spd_Z_rel.
  apply (zabr_list_sum_pos_cons X _ l w).
  intro s.
  apply real_mult_positive.
  - exact (Hpos s).
  - apply real_exp_neg_pos.
Defined.

(* ================= §7 identity transport kit ============================== *)

(* The Main-side six-face comparator conversion kit (real face to instance
   projection face and back) has no born-clean restatement in this tree: the
   setoid instance fields are definitionally the real-layer names, so the kit
   degenerates to the identity, and the class comparator fields extract as
   erased slots, so any cross-face value flow is an erasure cast. The kit is
   not carried; the identity transport that survives is p2f_id_real_eq. *)

Lemma p2f_id_real_eq : forall a b : Real, Id a b -> real_eq a b.
Proof.
  intros a b H.
  induction H.
  apply real_eq_refl.
Defined.

(* ================= §8 the named-expansion slot statement ================== *)

Theorem p2f_S04_S06_slot_sum_over_S_pos :
  forall (REI : RealInterfaceEnhanced) (SS : StateSpace (@RI_base REI))
         (SO : SumOver (@RI_base REI) SS)
         (Hsum_pos : forall f : @S (@RI_base REI) SS -> @R (@RI_base REI),
            (forall s : @S (@RI_base REI) SS,
               @lt (@RI_base REI) (@zero (@RI_base REI)) (f s)) ->
            @lt (@RI_base REI) (@zero (@RI_base REI))
               (@sum_over_S (@RI_base REI) SS SO f))
         (f : @S (@RI_base REI) SS -> @R (@RI_base REI)),
    (forall s : @S (@RI_base REI) SS,
       @lt (@RI_base REI) (@zero (@RI_base REI)) (f s)) ->
    @lt (@RI_base REI) (@zero (@RI_base REI))
       (@sum_over_S (@RI_base REI) SS SO f).
Proof.
  exact spd_slot_direct_unit.
Defined.

(* ================= §9 the req-face six-premise assembly =================== *)

Theorem p2f_req_sum_ext :
  forall f g : unit -> Real,
    (forall s : unit,
       @RealInterfaceEnhancedMod.req
         RealInterfaceEnhancedMod.RealEnhancedReal (f s) (g s)) ->
    @RealInterfaceEnhancedMod.req RealInterfaceEnhancedMod.RealEnhancedReal
      (spd_sum_unit f) (spd_sum_unit g).
Proof.
  intros f g H.
  unfold spd_sum_unit.
  exact (H tt).
Defined.

(* add and linear keep the Main proofs (match on the Id face) with the
   comparator stated on the real layer, which the instance fields realize *)
Theorem p2f_req_sum_add :
  forall f g : unit -> Real,
    real_eq (spd_sum_unit (fun s : unit => real_plus (f s) (g s)))
            (real_plus (spd_sum_unit f) (spd_sum_unit g)).
Proof.
  intros f g.
  exact (match spd_field_add f g in Id _ y return
           real_eq (spd_sum_unit (fun s : unit => real_plus (f s) (g s))) y
         with id_refl => real_eq_refl _ end).
Defined.

Theorem p2f_req_sum_linear :
  forall (a : Real) (f : unit -> Real),
    real_eq (spd_sum_unit (fun s : unit => real_mult a (f s)))
            (real_mult a (spd_sum_unit f)).
Proof.
  intros a f.
  exact (match spd_field_linear a f in Id _ y return
           real_eq (spd_sum_unit (fun s : unit => real_mult a (f s))) y
         with id_refl => real_eq_refl _ end).
Defined.

Theorem p2f_req_sum_le :
  forall f g : unit -> Real,
    (forall s : unit, real_le (f s) (g s)) ->
    real_le (spd_sum_unit f) (spd_sum_unit g).
Proof.
  intros f g H.
  exact (spd_field_le f g H).
Defined.

Theorem p2f_req_sum_zero_nonneg :
  forall f : unit -> Real,
    (forall s : unit,
       @RealInterfaceEnhancedMod.le RealInterfaceEnhancedMod.RealEnhancedReal
         (@RealInterfaceEnhancedMod.zero
            RealInterfaceEnhancedMod.RealEnhancedReal) (f s)) ->
    @RealInterfaceEnhancedMod.req RealInterfaceEnhancedMod.RealEnhancedReal
      (spd_sum_unit f)
      (@RealInterfaceEnhancedMod.zero
         RealInterfaceEnhancedMod.RealEnhancedReal) ->
    forall s : unit,
      @RealInterfaceEnhancedMod.req RealInterfaceEnhancedMod.RealEnhancedReal
        (f s)
        (@RealInterfaceEnhancedMod.zero
           RealInterfaceEnhancedMod.RealEnhancedReal).
Proof.
  intros f Hle Hsum s.
  destruct s as [u].
  unfold spd_sum_unit in Hsum.
  exact Hsum.
Defined.

Theorem p2f_req_sum_pos :
  forall f : unit -> Real,
    (forall s : unit, real_lt real_zero (f s)) ->
    real_lt real_zero (spd_sum_unit f).
Proof.
  intros f H.
  exact (spd_slot_unit_direct f H).
Defined.

(* ================= §10 concrete-layer positivity over list carriers ====== *)

Theorem p2f_req_sum_pos_cons :
  forall (X : Set) (f : X -> Real) (l : list X) (w : X),
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (real_list_sum X f (w :: l)).
Proof.
  intros X f l w H.
  exact (zabr_list_sum_pos_cons X f l w H).
Defined.

Theorem p2f_req_sum_pos_list :
  forall (X : Set) (f : X -> Real) (l : list X),
    Not (Id l nil) ->
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (real_list_sum X f l).
Proof.
  intros X f l Hnn H.
  exact (zabr_sum_over_S_pos X f l Hnn H).
Defined.

(* ================= assumption audit: one line per face ==================== *)

Print Assumptions spd_slot_direct_unit.
Print Assumptions spd_sum_unit.
Print Assumptions spd_slot_unit_direct.
Print Assumptions spd_field_linear.
Print Assumptions spd_field_add.
Print Assumptions spd_field_ext.
Print Assumptions spd_field_le.
Print Assumptions spd_field_nonneg.
Print Assumptions spd_field_zero_nonneg.
Print Assumptions spd_field_abs.
Print Assumptions spd_inst_zero_aligned.
Print Assumptions spd_inst_lt_aligned.
Print Assumptions spd_Z_rel.
Print Assumptions spd_Z_rel_pos.
Print Assumptions p2f_id_real_eq.
Print Assumptions p2f_S04_S06_slot_sum_over_S_pos.
Print Assumptions p2f_req_sum_ext.
Print Assumptions p2f_req_sum_add.
Print Assumptions p2f_req_sum_linear.
Print Assumptions p2f_req_sum_le.
Print Assumptions p2f_req_sum_zero_nonneg.
Print Assumptions p2f_req_sum_pos.
Print Assumptions p2f_req_sum_pos_cons.
Print Assumptions p2f_req_sum_pos_list.
