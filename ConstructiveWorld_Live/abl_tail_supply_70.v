(* ========================================================================= *)
(* Module   : abl_tail_supply_70                                             *)
(* Mission.  Supplies alignment partition positivity and sum positivity:     *)
(*            (1) definitional conversion between [Z_align] and              *)
(*            [zab_Z_align] ([tsp_up01_zalign_slot_body_conv]) and           *)
(*            conditional positivity of [Z_align] from a sum-positivity      *)
(*            premise ([tsp_up01_Z_align_pos_slot]); (2) strict positivity   *)
(*            of the one-point sum [uab_unit_sum] on [unit -> Real]          *)
(*            ([tsp_up01_sum_pos_unit], [tsp_up01_align_sum_over_S_pos],     *)
(*            [tsp_up01_fwloop_sum_over_S_pos]); (3) unconditional           *)
(*            positivity of the one-point alignment partition function       *)
(*            ([tsp_up01_Z_align_pos_unit_world]).                           *)
(* Dependencies. S01_BaseRing ([Id], [RealInterfaceEnhanced], [StateSpace],  *)
(*            [SumOver], [mult_positive], [exp_neg_pos]),                    *)
(*            S02_CauchyComplete ([Real], [real_zero], [real_mult],          *)
(*            [real_opp], [real_lt]), S03_QExp ([real_inv_pos]),             *)
(*            S05_AlignmentGRPO ([Z_align]), S07_RealSetoidExpLog            *)
(*            ([real_exp_neg], [real_mult_positive], [real_exp_neg_pos]),    *)
(*            UpAblZpos ([zab_Z_align]), the landed unit-sum module ([uab_unit_sum]).     *)
(* References. S05_AlignmentGRPO.v ([Z_align]), UpAblZpos.v ([zab_Z_align]), *)
(*            the landed unit-sum module file ([uab_unit_sum]), Arch_Up_01.v ([AlignIdWorld] *)
(*            and [FirewallLoop] sections).                                  *)
(* Constructivity. All statements are [Set]-carried ([Id], interface [lt],   *)
(*            and concrete [real_lt]); zero Prop statements, zero embedded   *)
(*            Prop components, zero axioms, zero classical logic, zero       *)
(*            admits.  Every proof closes transparently with [Defined];      *)
(*            [Print Assumptions] audits every lemma and theorem.            *)
(* Build.    rocq c -native-compiler no -q -Q <tree root> ""                 *)
(*            abl_tail_supply_70.v                                           *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S05_AlignmentGRPO.
Require Import S07_RealSetoidExpLog.
Require Import UpAblZpos.
Require Import UpAblT13c_G13.

(* ============================================================ *)
(* Section 1. Alignment partition conversion and conditional    *)
(*   positivity over an abstract [RealInterfaceEnhanced],       *)
(*   [StateSpace], and [SumOver].                               *)
(* ============================================================ *)

Section TspUp01AlignSupply.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.
Local Existing Instance RI_base.

Let R_car : Set := @R (@RI_base RI).
Let S_car : Set := @S (@RI_base RI) SS.
Let zero_r : R_car := @zero (@RI_base RI).
Let mult_r : R_car -> R_car -> R_car := @mult (@RI_base RI).
Let opp_r : R_car -> R_car := @opp (@RI_base RI).
Let inv_pos_r : forall x : R_car, @lt (@RI_base RI) zero_r x -> R_car :=
  @inv_pos (@RI_base RI).
Let exp_neg_r : R_car -> R_car := @exp_neg (@RI_base RI).
Let lt_r : R_car -> R_car -> Set := @lt (@RI_base RI).
Let sum_r : (S_car -> R_car) -> R_car := @sum_over_S (@RI_base RI) SS SO.

(* Carrier-annotated summand of [Z_align]. *)
Definition tsp_up01_zalign_summand
    (reward : S_car -> R_car) (beta : R_car) (beta_pos : lt_r zero_r beta)
    (pi_ref : S_car -> R_car) (s : S_car) : R_car :=
  mult_r (pi_ref s) (exp_neg_r (opp_r (mult_r (inv_pos_r beta beta_pos) (reward s)))).

(* Carrier-annotated identity face between [Z_align] and [zab_Z_align]. *)
Definition tsp_up01_zalign_conv_face
    (reward : S_car -> R_car) (beta : R_car) (beta_pos : lt_r zero_r beta)
    (pi_ref : S_car -> R_car) : Set :=
  @Id R_car
      (@Z_align RI SS SO reward beta beta_pos pi_ref)
      (@zab_Z_align RI SS SO reward beta beta_pos pi_ref).

(* Carrier-annotated positivity face of [Z_align]. *)
Definition tsp_up01_zalign_pos_face
    (reward : S_car -> R_car) (beta : R_car) (beta_pos : lt_r zero_r beta)
    (pi_ref : S_car -> R_car) : Set :=
  lt_r zero_r (@Z_align RI SS SO reward beta beta_pos pi_ref).

(* Pointwise positivity of each summand of [Z_align] via [mult_positive] and
   [exp_neg_pos]. *)
Lemma tsp_up01_zalign_summand_pos :
  forall (reward : S_car -> R_car) (beta : R_car) (beta_pos : lt_r zero_r beta)
         (pi_ref : S_car -> R_car)
         (pi_ref_pos : forall s : S_car, lt_r zero_r (pi_ref s))
         (s : S_car),
    lt_r zero_r (tsp_up01_zalign_summand reward beta beta_pos pi_ref s).
Proof.
  intros reward beta beta_pos pi_ref pi_ref_pos s.
  unfold tsp_up01_zalign_summand.
  exact (@mult_positive RI
           (pi_ref s)
           (exp_neg_r (opp_r (mult_r (inv_pos_r beta beta_pos) (reward s))))
           (pi_ref_pos s)
           (@exp_neg_pos (@RI_base RI)
              (opp_r (mult_r (inv_pos_r beta beta_pos) (reward s))))).
Defined.

(* Definitional conversion witness: [S05_AlignmentGRPO.Z_align] and
   [UpAblZpos.zab_Z_align] unfold to the same term. *)
Theorem tsp_up01_zalign_slot_body_conv :
  forall (reward : S_car -> R_car) (beta : R_car) (beta_pos : lt_r zero_r beta)
         (pi_ref : S_car -> R_car),
    tsp_up01_zalign_conv_face reward beta beta_pos pi_ref.
Proof.
  intros reward beta beta_pos pi_ref.
  unfold tsp_up01_zalign_conv_face.
  exact (@id_refl R_car (@Z_align RI SS SO reward beta beta_pos pi_ref)).
Defined.

(* Conditional positivity of [Z_align] under an explicit strict-positivity
   premise [Hsum_pos] for [sum_over_S]. *)
Theorem tsp_up01_Z_align_pos_slot :
  forall (reward : S_car -> R_car) (beta : R_car) (beta_pos : lt_r zero_r beta)
         (pi_ref : S_car -> R_car)
         (pi_ref_pos : forall s : S_car, lt_r zero_r (pi_ref s))
         (Hsum_pos : forall f : S_car -> R_car,
                       (forall s : S_car, lt_r zero_r (f s)) ->
                       lt_r zero_r (sum_r f)),
    tsp_up01_zalign_pos_face reward beta beta_pos pi_ref.
Proof.
  intros reward beta beta_pos pi_ref pi_ref_pos Hsum_pos.
  unfold tsp_up01_zalign_pos_face, Z_align.
  exact (Hsum_pos
           (tsp_up01_zalign_summand reward beta beta_pos pi_ref)
           (tsp_up01_zalign_summand_pos reward beta beta_pos pi_ref pi_ref_pos)).
Defined.

End TspUp01AlignSupply.

(* ============================================================ *)
(* Section 2. Strict positivity of the one-point sum            *)
(*   [uab_unit_sum] on the concrete Cauchy real carrier [Real]. *)
(* ============================================================ *)

(* Shared body: on the one-point state space [unit], [uab_unit_sum f]
   reduces to [f tt], so pointwise positivity yields positivity of the sum. *)
Theorem tsp_up01_sum_pos_unit :
  forall (f : unit -> Real),
    (forall s : unit, real_lt real_zero (f s)) ->
    real_lt real_zero (uab_unit_sum f).
Proof.
  intros f H.
  unfold uab_unit_sum.
  exact (H tt).
Defined.

(* Named supply for the [AlignIdWorld] [sum_over_S_pos] obligation on the
   concrete one-point [Real] world. *)
Theorem tsp_up01_align_sum_over_S_pos :
  forall (f : unit -> Real),
    (forall s : unit, real_lt real_zero (f s)) ->
    real_lt real_zero (uab_unit_sum f).
Proof.
  intros f H.
  exact (tsp_up01_sum_pos_unit f H).
Defined.

(* Named supply for the [FirewallLoop] [sum_over_S_pos] obligation on the
   concrete one-point [Real] world. *)
Theorem tsp_up01_fwloop_sum_over_S_pos :
  forall (f : unit -> Real),
    (forall s : unit, real_lt real_zero (f s)) ->
    real_lt real_zero (uab_unit_sum f).
Proof.
  intros f H.
  exact (tsp_up01_sum_pos_unit f H).
Defined.

(* ============================================================ *)
(* Section 3. Unconditional alignment partition positivity on   *)
(*   the concrete one-point [Real] world.                       *)
(* ============================================================ *)

(* Concrete one-point alignment partition function over [Real]. *)
Definition tsp_up01_Z_align_unit
    (reward : unit -> Real) (beta : Real) (beta_pos : real_lt real_zero beta)
    (pi_ref : unit -> Real) : Real :=
  uab_unit_sum
    (fun s : unit =>
       real_mult (pi_ref s)
         (real_exp_neg
            (real_opp (real_mult (real_inv_pos beta beta_pos) (reward s))))).

(* Unconditional strict positivity of [tsp_up01_Z_align_unit] on the concrete
   one-point [Real] world, discharging sum positivity via
   [tsp_up01_align_sum_over_S_pos]. *)
Theorem tsp_up01_Z_align_pos_unit_world :
  forall (reward : unit -> Real) (beta : Real)
         (beta_pos : real_lt real_zero beta)
         (pi_ref : unit -> Real)
         (pi_ref_pos : forall s : unit, real_lt real_zero (pi_ref s)),
    real_lt real_zero (tsp_up01_Z_align_unit reward beta beta_pos pi_ref).
Proof.
  intros reward beta beta_pos pi_ref pi_ref_pos.
  unfold tsp_up01_Z_align_unit.
  apply tsp_up01_align_sum_over_S_pos.
  intro s.
  exact (real_mult_positive
           (pi_ref s)
           (real_exp_neg
              (real_opp (real_mult (real_inv_pos beta beta_pos) (reward s))))
           (pi_ref_pos s)
           (real_exp_neg_pos
              (real_opp (real_mult (real_inv_pos beta beta_pos) (reward s))))).
Defined.

(* ============================================================ *)
(* Section 4. Assumption audit (one line per lemma and theorem) *)
(* ============================================================ *)

Print Assumptions tsp_up01_zalign_summand_pos.
Print Assumptions tsp_up01_zalign_slot_body_conv.
Print Assumptions tsp_up01_Z_align_pos_slot.
Print Assumptions tsp_up01_sum_pos_unit.
Print Assumptions tsp_up01_align_sum_over_S_pos.
Print Assumptions tsp_up01_fwloop_sum_over_S_pos.
Print Assumptions tsp_up01_Z_align_pos_unit_world.
