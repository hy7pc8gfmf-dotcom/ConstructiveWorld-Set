(* ========================================================================= *)
(* Module   : UpReqCf2TvGenSupply                                            *)
(* Mission. Total-variation supply theorems for enumerated finite worlds:   *)
(*            the two-point (bool) statement discharging general TV         *)
(*            nonnegativity from the plain pointwise abs-nonneg field, its  *)
(*            normalized variant, and the reverse direction recovering that *)
(*            field from the normalized statement at a swinging half-mass   *)
(*            pair; the enumerated-carrier generic TV block (operator,      *)
(*            equality bridge, nonnegativity, constant sums, uniform       *)
(*            normalization, enum nonemptiness) with concrete bool-carrier  *)
(*            specializations; and the three-state world point-mass pair    *)
(*            strict positivity block.                                      *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp (interface instance           *)
(*            RealInterfaceEnhancedMod), UpReqAlgebra, UpReqSumD, UpReqDist, *)
(*            UpReqConcFin2; Stdlib List.                                   *)
(* References. UpReqSumD (sumd_list_sum fold, sumd_lt_le,                  *)
(*            sumd_list_sum_nonneg), UpReqConcFin2 (cf2_inv_two, cf2_sumf,  *)
(*            cf2_tv, enum slot cf2_enum_ne), UpReqAlgebra (req law family),*)
(*            UpReqDist (reqd_nat_to_R family).                             *)
(* Constructivity. Statement faces are carried by Set: the req/lt/le slot  *)
(*            tokens are re-pointed to the concrete carriers real_eq/      *)
(*            real_lt/real_le by three head notations (S02 spelling, as in *)
(*            UpReqConcFin2); the S02 real_lt unfolds over a QltT-nested    *)
(*            sigT, the stdlib-mirrored existing form, never re-defined or  *)
(*            unfolded here; no Q-order predicate enters any statement.     *)
(*            Nonemptiness slots take the Set-sorted S01 Not of the Stdlib  *)
(*            equality. Every proof ends in Defined; zero Qed, zero axioms, *)
(*            zero admits, zero classical steps.                           *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" this file.       *)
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
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpReqAlgebra.
Require Import UpReqSumD.
Require Import UpReqDist.
Require Import UpReqConcFin2.
Import RealInterfaceEnhancedMod.
Import ListNotations.

(* Statement-face slot tokens are spelled on the concrete informative S02
   carriers: the bare req/lt/le slot tokens of the interface instance would
   extract as erased type synonyms, so the three head notations re-point
   them to real_eq/real_lt/real_le (same move as UpReqConcFin2). *)
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.

(* ============================================================ *)
(* Section 0: the two-point world. General TV nonnegativity      *)
(* discharged from the plain abs-nonneg field alone, with the    *)
(* normalized variant and its reverse direction.                 *)
(* ============================================================ *)

(* Forward supply: for any pair mu nu, the plain abs_nonneg field alone
   discharges general TV nonnegativity (no normalization premise). *)
Lemma uc2t_habs_cf2tv_nonneg : forall (mu nu : bool -> Real),
  (forall x : Real, le zero (abs x)) -> le zero (cf2_tv mu nu).
Proof.
  intros mu nu Habs.
  apply (le_id_l zero (mult cf2_inv_two zero) (cf2_tv mu nu)
           (req_sym (mult cf2_inv_two zero) zero (mult_zero cf2_inv_two))).
  unfold cf2_tv.
  apply (req_le_mult_compat_r cf2_inv_two zero
           (cf2_sumf (fun s : bool => abs (req_minus (mu s) (nu s))))).
  - (* cf2_inv_two = (1+1)^{-1} is positive; strictness lifts to nonnegativity. *)
    exact (sumd_lt_le cf2_inv_two (inv_pos_pos (plus one one) req_two_pos)).
  - (* Pointwise Habs lifts to the nonnegativity of the list sum;
       cf2_sumf is definitionally the list fold over [true; false]. *)
    exact (sumd_list_sum_nonneg bool
             (fun s : bool => abs (req_minus (mu s) (nu s))) [true; false]
             (fun s : bool => Habs (req_minus (mu s) (nu s)))).
Defined.

(* Normalized variant: with both masses summing to one, the strong form
   applies unchanged (the normalization premises are recorded but unused). *)
Lemma uc2t_habs_cf2tv_nonneg_norm : forall (mu nu : bool -> Real),
  (forall x : Real, le zero (abs x)) ->
  req (cf2_sumf mu) one -> req (cf2_sumf nu) one -> le zero (cf2_tv mu nu).
Proof.
  intros mu nu Habs _ _.
  exact (uc2t_habs_cf2tv_nonneg mu nu Habs).
Defined.

(* Reverse direction: the normalized statement, applied to a swinging
   half-mass pair against the constant half mass, recovers the plain
   abs_nonneg field for every point. *)
Lemma uc2t_cf2tv_nonneg_habs_rev :
  (forall (mu nu : bool -> Real),
     req (cf2_sumf mu) one -> req (cf2_sumf nu) one -> le zero (cf2_tv mu nu)) ->
  forall x : Real, le zero (abs x).
Proof.
  intros H x.
  (* nu is the constant half mass: half + (half + 0) = (1+1) * half = 1. *)
  assert (Hnu : req (cf2_sumf (fun _ : bool => cf2_inv_two)) one).
  { exact (req_trans (plus cf2_inv_two (plus cf2_inv_two zero))
                     (plus cf2_inv_two cf2_inv_two) one
             (req_plus_compat cf2_inv_two cf2_inv_two (plus cf2_inv_two zero) cf2_inv_two
                              (req_refl cf2_inv_two) (plus_zero cf2_inv_two))
             (req_trans (plus cf2_inv_two cf2_inv_two)
                        (mult (plus one one) cf2_inv_two) one
                        (req_sym (mult (plus one one) cf2_inv_two)
                                 (plus cf2_inv_two cf2_inv_two)
                                 (req_two_mult cf2_inv_two))
                        (inv_pos_correct (plus one one) req_two_pos))). }
  (* mu is the swinging pair half +/- x: (half+x) + ((half-x)+0)
     = (half+half) + (x+(-x)) = half+half = (1+1) * half = 1. *)
  assert (Hmu : req (cf2_sumf (fun s : bool => if s then plus cf2_inv_two x else plus cf2_inv_two (opp x))) one).
  { exact (req_trans (plus (plus cf2_inv_two x) (plus (plus cf2_inv_two (opp x)) zero))
                     (plus (plus cf2_inv_two x) (plus cf2_inv_two (opp x)))
                     one
                     (req_plus_compat (plus cf2_inv_two x) (plus cf2_inv_two x)
                                      (plus (plus cf2_inv_two (opp x)) zero) (plus cf2_inv_two (opp x))
                                      (req_refl (plus cf2_inv_two x))
                                      (plus_zero (plus cf2_inv_two (opp x))))
                     (req_trans (plus (plus cf2_inv_two x) (plus cf2_inv_two (opp x)))
                                (plus (plus cf2_inv_two cf2_inv_two) (plus x (opp x)))
                                one
                                (req_plus_swap_mid cf2_inv_two x cf2_inv_two (opp x))
                                (req_trans (plus (plus cf2_inv_two cf2_inv_two) (plus x (opp x)))
                                           (plus (plus cf2_inv_two cf2_inv_two) zero)
                                           one
                                           (req_plus_compat (plus cf2_inv_two cf2_inv_two) (plus cf2_inv_two cf2_inv_two)
                                                            (plus x (opp x)) zero
                                                            (req_refl (plus cf2_inv_two cf2_inv_two))
                                                            (req_plus_opp_r x))
                                           (req_trans (plus (plus cf2_inv_two cf2_inv_two) zero)
                                                      (plus cf2_inv_two cf2_inv_two)
                                                      one
                                                      (req_plus_zero_r (plus cf2_inv_two cf2_inv_two))
                                                      (req_trans (plus cf2_inv_two cf2_inv_two)
                                                                 (mult (plus one one) cf2_inv_two)
                                                                 one
                                                                 (req_sym (mult (plus one one) cf2_inv_two)
                                                                          (plus cf2_inv_two cf2_inv_two)
                                                                          (req_two_mult cf2_inv_two))
                                                                 (inv_pos_correct (plus one one) req_two_pos)))))). }
  (* Pointwise differences: (half+x)-half = x and (half-x)-half = -x; the
     -x branch returns to abs x through abs_opp, and the half-scaled sum
     half * (|x| + |x|) = |x| closes the equality. *)
  assert (Htv : req (cf2_tv (fun s : bool => if s then plus cf2_inv_two x else plus cf2_inv_two (opp x)) (fun _ : bool => cf2_inv_two)) (abs x)).
  { exact (req_trans
             (mult cf2_inv_two
                   (plus (abs (req_minus (plus cf2_inv_two x) cf2_inv_two))
                         (plus (abs (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two)) zero)))
             (mult cf2_inv_two (plus (abs x) (abs x)))
             (abs x)
             (req_mult_compat cf2_inv_two cf2_inv_two
                              (plus (abs (req_minus (plus cf2_inv_two x) cf2_inv_two))
                                    (plus (abs (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two)) zero))
                              (plus (abs x) (abs x))
                              (req_refl cf2_inv_two)
                              (req_trans (plus (abs (req_minus (plus cf2_inv_two x) cf2_inv_two))
                                               (plus (abs (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two)) zero))
                                         (plus (abs (req_minus (plus cf2_inv_two x) cf2_inv_two))
                                               (abs (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two)))
                                         (plus (abs x) (abs x))
                                         (req_plus_compat (abs (req_minus (plus cf2_inv_two x) cf2_inv_two))
                                                          (abs (req_minus (plus cf2_inv_two x) cf2_inv_two))
                                                          (plus (abs (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two)) zero)
                                                          (abs (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two))
                                                          (req_refl (abs (req_minus (plus cf2_inv_two x) cf2_inv_two)))
                                                          (plus_zero (abs (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two))))
                                         (req_plus_compat (abs (req_minus (plus cf2_inv_two x) cf2_inv_two))
                                                          (abs x)
                                                          (abs (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two))
                                                          (abs x)
                                                          (req_abs_compat (req_minus (plus cf2_inv_two x) cf2_inv_two) x
                                                                          (req_minus_plus_cancel_r cf2_inv_two x))
                                                          (req_trans (abs (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two))
                                                                     (abs (opp x)) (abs x)
                                                                     (req_abs_compat (req_minus (plus cf2_inv_two (opp x)) cf2_inv_two) (opp x)
                                                                                     (req_minus_plus_cancel_r cf2_inv_two (opp x)))
                                                                     (abs_opp x)))))
             (req_trans (mult cf2_inv_two (plus (abs x) (abs x)))
                        (plus (mult cf2_inv_two (abs x)) (mult cf2_inv_two (abs x)))
                        (abs x)
                        (distrib cf2_inv_two (abs x) (abs x))
                        (req_trans (plus (mult cf2_inv_two (abs x)) (mult cf2_inv_two (abs x)))
                                   (mult (plus cf2_inv_two cf2_inv_two) (abs x))
                                   (abs x)
                                   (req_sym (mult (plus cf2_inv_two cf2_inv_two) (abs x))
                                            (plus (mult cf2_inv_two (abs x)) (mult cf2_inv_two (abs x)))
                                            (req_mult_plus_distr_r cf2_inv_two cf2_inv_two (abs x)))
                                   (req_trans (mult (plus cf2_inv_two cf2_inv_two) (abs x))
                                              (mult one (abs x)) (abs x)
                                              (req_mult_compat (plus cf2_inv_two cf2_inv_two) one (abs x) (abs x)
                                                               (req_trans (plus cf2_inv_two cf2_inv_two)
                                                                          (mult (plus one one) cf2_inv_two) one
                                                                          (req_sym (mult (plus one one) cf2_inv_two)
                                                                                   (plus cf2_inv_two cf2_inv_two)
                                                                                   (req_two_mult cf2_inv_two))
                                                                          (inv_pos_correct (plus one one) req_two_pos))
                                                               (req_refl (abs x)))
                                              (req_mult_one_l (abs x)))))). }
  exact (le_id_r zero
           (cf2_tv (fun s : bool => if s then plus cf2_inv_two x else plus cf2_inv_two (opp x))
                   (fun _ : bool => cf2_inv_two))
           (abs x) Htv (H _ _ Hmu Hnu)).
Defined.

(* ============================================================ *)
(* Section 1: the generic enumerated-carrier TV block. Every     *)
(* statement is parameterized by the carrier S : Set only; the   *)
(* real line is the fixed Cauchy carrier of the interface        *)
(* instance.                                                     *)
(* ============================================================ *)

Section Uc2tGenWorld.

Variable S : Set.

(* Generic TV operator: inv2 * sum_{s in l} |mu s - nu s|. The scale is
   passed explicitly (a self-held constant of the 1/2 class); the sum is
   the enumerated list fold of UpReqSumD. *)
Definition uc2t_gen_tv (inv2 : Real) (mu nu : S -> Real) (l : list S) : Real :=
  mult inv2 (sumd_list_sum S (fun s : S => abs (req_minus (mu s) (nu s))) l).

(* Summation bridge: the generic TV operator is definitionally the scale
   times the list fold, closed at the definition level. *)
Lemma uc2t_gen_tv_eq_list :
  forall (inv2 : Real) (mu nu : S -> Real) (l : list S),
    req (uc2t_gen_tv inv2 mu nu l)
        (mult inv2 (sumd_list_sum S (fun s : S => abs (req_minus (mu s) (nu s))) l)).
Proof.
  intros inv2 mu nu l. exact (req_refl _).
Defined.

(* Main statement: the plain-form abs-nonneg premise (Habs as an explicit
   assumption slot) discharges generic TV nonnegativity. Two steps:
   pointwise nonnegativity lifts to the list sum (sumd_list_sum_nonneg),
   then multiplication by a nonnegative scale preserves le
   (req_le_mult_compat_r) with one req re-routing (le_id_l). *)
Lemma uc2t_gen_tv_nonneg_habs :
  forall (inv2 : Real) (mu nu : S -> Real) (l : list S),
    lt zero inv2 ->
    (forall x : Real, le zero (abs x)) ->
    le zero (uc2t_gen_tv inv2 mu nu l).
Proof.
  intros inv2 mu nu l Hinv2 Habs. unfold uc2t_gen_tv.
  exact (le_id_l zero (mult inv2 zero)
           (mult inv2
              (sumd_list_sum S (fun s : S => abs (req_minus (mu s) (nu s))) l))
           (req_sym _ _ (mult_zero inv2))
           (req_le_mult_compat_r inv2 zero
              (sumd_list_sum S (fun s : S => abs (req_minus (mu s) (nu s))) l)
              (sumd_lt_le inv2 Hinv2)
              (sumd_list_sum_nonneg S
                 (fun s : S => abs (req_minus (mu s) (nu s))) l
                 (fun s : S => Habs (req_minus (mu s) (nu s)))))).
Defined.

(* ---- Constant list sums (the uniform-normalization leg) ---- *)

Lemma uc2t_gen_sum_const :
  forall (c : Real) (l : list S),
    req (sumd_list_sum S (fun _ : S => c) l)
        (mult c (reqd_nat_to_R (length l))).
Proof.
  intro c. intro l. induction l as [| x t IH].
  - exact (req_sym _ _ (mult_zero c)).
  - exact (req_trans _ _ _
             (req_plus_compat c (mult c one)
                (sumd_list_sum S (fun _ : S => c) t)
                (mult c (reqd_nat_to_R (length t)))
                (req_sym _ _ (req_mult_one_r c)) IH)
             (req_sym _ _ (distrib c one (reqd_nat_to_R (length t))))).
Defined.

(* The generic world cardinal (the real embedding of the enum length)
   with its positivity certificate. *)
Definition uc2t_gen_nR (l : list S) : Real := reqd_nat_to_R (length l).

Lemma uc2t_gen_nR_pos :
  forall (l : list S), Not (l = (@nil S)) -> lt zero (uc2t_gen_nR l).
Proof.
  intro l. intro Hne. destruct l as [| x t].
  - destruct (Hne eq_refl).
  - exact (reqd_nat_to_R_pos (length t)).
Defined.

(* Uniform-distribution normalization: constant 1/n mass sums to one on
   any nonempty enum. *)
Lemma uc2t_gen_unif_norm :
  forall (l : list S) (Hne : Not (l = (@nil S))),
    req (sumd_list_sum S
           (fun _ : S => inv_pos (uc2t_gen_nR l) (uc2t_gen_nR_pos l Hne)) l)
        one.
Proof.
  intro l. intro Hne.
  apply (req_trans _
           (mult (inv_pos (uc2t_gen_nR l) (uc2t_gen_nR_pos l Hne))
                 (uc2t_gen_nR l)) _).
  - exact (uc2t_gen_sum_const
             (inv_pos (uc2t_gen_nR l) (uc2t_gen_nR_pos l Hne)) l).
  - exact (req_trans _ _ _
             (req_mult_comm_rewrite
                (inv_pos (uc2t_gen_nR l) (uc2t_gen_nR_pos l Hne))
                (uc2t_gen_nR l))
             (inv_pos_correct (uc2t_gen_nR l) (uc2t_gen_nR_pos l Hne))).
Defined.

(* Enum nonemptiness certificate (Set-sorted slot form, discharged by the
   cons/nil constructor mismatch). *)
Lemma uc2t_gen_enum_ne :
  forall (s : S) (l : list S), Not (cons s l = (@nil S)).
Proof.
  intros s l H. discriminate H.
Defined.

End Uc2tGenWorld.

(* ---- Concrete bool-carrier specializations of the generic block ---- *)

Definition uc2t_gen_tv_nonneg_habs_bool :
  lt zero cf2_inv_two ->
  (forall x : Real, le zero (abs x)) ->
  le zero (uc2t_gen_tv bool cf2_inv_two
             (fun _ : bool => cf2_inv_two) (fun _ : bool => cf2_inv_two)
             [true; false]).
Proof.
  intros Hinv2 Habs.
  exact (uc2t_gen_tv_nonneg_habs bool cf2_inv_two
           (fun _ : bool => cf2_inv_two) (fun _ : bool => cf2_inv_two)
           [true; false] Hinv2 Habs).
Defined.

Definition uc2t_gen_unif_norm_bool :
  req (sumd_list_sum bool
         (fun _ : bool =>
            inv_pos (uc2t_gen_nR bool [true; false])
                    (uc2t_gen_nR_pos bool [true; false] cf2_enum_ne))
         [true; false])
      one.
Proof.
  exact (uc2t_gen_unif_norm bool [true; false] cf2_enum_ne).
Defined.

(* ============================================================ *)
(* Section 2: the three-state world. Point-mass pair             *)
(* [1;0] / [0;1] with strict positivity of the TV distance.      *)
(* ============================================================ *)

(* Three-state world data (explicit three-value enum; non-degenerate =
   the two rows differ). *)

Inductive uc2t_w3 : Set := uc2t_wA | uc2t_wB | uc2t_wC.

Definition uc2t_enum3 : list uc2t_w3 := [uc2t_wA; uc2t_wB; uc2t_wC].

(* Point-mass pair: mu0 = [1;0;0], nu0 = [0;1;0]. *)
Definition uc2t_mu0w3 : uc2t_w3 -> Real :=
  fun s : uc2t_w3 => match s with uc2t_wA => one | _ => zero end.
Definition uc2t_nu0w3 : uc2t_w3 -> Real :=
  fun s : uc2t_w3 => match s with uc2t_wB => one | _ => zero end.

(* Pointwise difference certificate (one on the wA/wB supports, zero where
   the two masses coincide). *)
Definition uc2t_pt3 : uc2t_w3 -> Real :=
  fun s : uc2t_w3 => match s with uc2t_wC => zero | _ => one end.

(* The TV3 operator (same shape as cf2_tv on the three-state world; the
   1/2 scale is the self-held constant of UpReqConcFin2; the sum is the
   enumerated list fold). *)
Definition uc2t_tv3 (mu nu : uc2t_w3 -> Real) : Real :=
  mult cf2_inv_two
       (sumd_list_sum uc2t_w3
          (fun s : uc2t_w3 => abs (req_minus (mu s) (nu s))) uc2t_enum3).

(* ---- Three-leg template: pointwise certificate, sum fold, strict positivity. ---- *)

(* Leg 1: pointwise |mu0 - nu0| = uc2t_pt3 s (wA: one - zero directly;
   wB: zero - one through abs_opp; wC: zero - zero through abs_zero). *)
Lemma uc2t_abs_pt_w3 : forall s : uc2t_w3,
  req (abs (req_minus (uc2t_mu0w3 s) (uc2t_nu0w3 s))) (uc2t_pt3 s).
Proof.
  intro s. destruct s as [ | | ].
  - exact (req_trans _ _ _
             (req_abs_compat
                (req_minus (uc2t_mu0w3 uc2t_wA) (uc2t_nu0w3 uc2t_wA)) one
                (req_trans _ _ _
                   (req_plus_compat one one (opp zero) zero
                      (req_refl one) reqd_opp_zero)
                   (plus_zero one)))
             (abs_pos one one_pos)).
  - exact (req_trans _ _ _
             (req_abs_compat
                (req_minus (uc2t_mu0w3 uc2t_wB) (uc2t_nu0w3 uc2t_wB)) (opp one)
                (req_plus_zero_l (opp one)))
             (req_trans _ _ _ (abs_opp one) (abs_pos one one_pos))).
  - exact (req_trans _ _ _
             (req_abs_compat
                (req_minus (uc2t_mu0w3 uc2t_wC) (uc2t_nu0w3 uc2t_wC)) zero
                (req_trans _ _ _ (req_plus_zero_l zero) reqd_opp_zero))
             abs_zero).
Defined.

(* Leg 2: the pointwise-difference sum folds to 1 + 1 (the 1+1+0 merge). *)
Lemma uc2t_tv3_sum_two : req
  (sumd_list_sum uc2t_w3
     (fun s : uc2t_w3 => abs (req_minus (uc2t_mu0w3 s) (uc2t_nu0w3 s)))
     uc2t_enum3)
  (plus one one).
Proof.
  (* Kernel-conversion discipline: every intermediate of the trans chain is
     written in the true whnf shape of the list fold (right-nested, with the
     trailing (plus _ zero) tail kept explicit); the tail collapse and the
     final 1+0 merge are routed through cited lemma terms (plus_zero,
     req_plus_compat, req_trans, req_refl) so the kernel compares req
     applications structurally and never delta-unfolds real_eq into the
     Qseq normalization chain. *)
  exact (req_trans
           (sumd_list_sum uc2t_w3
              (fun s : uc2t_w3 => abs (req_minus (uc2t_mu0w3 s) (uc2t_nu0w3 s)))
              uc2t_enum3)
           (plus one (plus one zero))
           (plus one one)
           (req_plus_compat
              (abs (req_minus (uc2t_mu0w3 uc2t_wA) (uc2t_nu0w3 uc2t_wA)))
              one
              (plus (abs (req_minus (uc2t_mu0w3 uc2t_wB) (uc2t_nu0w3 uc2t_wB)))
                    (plus (abs (req_minus (uc2t_mu0w3 uc2t_wC) (uc2t_nu0w3 uc2t_wC))) zero))
              (plus one zero)
              (uc2t_abs_pt_w3 uc2t_wA)
              (req_plus_compat
                 (abs (req_minus (uc2t_mu0w3 uc2t_wB) (uc2t_nu0w3 uc2t_wB)))
                 one
                 (plus (abs (req_minus (uc2t_mu0w3 uc2t_wC) (uc2t_nu0w3 uc2t_wC))) zero)
                 zero
                 (uc2t_abs_pt_w3 uc2t_wB)
                 (req_trans
                    (plus (abs (req_minus (uc2t_mu0w3 uc2t_wC) (uc2t_nu0w3 uc2t_wC))) zero)
                    (abs (req_minus (uc2t_mu0w3 uc2t_wC) (uc2t_nu0w3 uc2t_wC)))
                    zero
                    (plus_zero (abs (req_minus (uc2t_mu0w3 uc2t_wC) (uc2t_nu0w3 uc2t_wC))))
                    (uc2t_abs_pt_w3 uc2t_wC))))
           (req_plus_compat one one (plus one zero) one
              (req_refl one) (plus_zero one))).
Defined.

(* Leg 3: TV3 is strictly positive (req_mult_compat on the inner sum, then
   mult_positive with the 2 > 0 certificates; one req re-routing). *)
Theorem uc2t_tv3_pos : lt zero (uc2t_tv3 uc2t_mu0w3 uc2t_nu0w3).
Proof.
  apply (req_lt_id_r_loc zero
           (mult cf2_inv_two (plus one one))
           (uc2t_tv3 uc2t_mu0w3 uc2t_nu0w3)).
  - exact (req_sym
             (mult cf2_inv_two
                (sumd_list_sum uc2t_w3
                   (fun s : uc2t_w3 =>
                      abs (req_minus (uc2t_mu0w3 s) (uc2t_nu0w3 s)))
                   uc2t_enum3))
             (mult cf2_inv_two (plus one one))
             (req_mult_compat cf2_inv_two cf2_inv_two
                (sumd_list_sum uc2t_w3
                   (fun s : uc2t_w3 =>
                      abs (req_minus (uc2t_mu0w3 s) (uc2t_nu0w3 s)))
                   uc2t_enum3)
                (plus one one)
                (req_refl cf2_inv_two) uc2t_tv3_sum_two)).
  - exact (mult_positive cf2_inv_two (plus one one)
             (inv_pos_pos (plus one one) req_two_pos) req_two_pos).
Defined.

(* One le-step for the point-mass pair (strict positivity to nonnegativity;
   the point-mass closing path is independent of the carrier cardinal). *)
Lemma uc2t_tv3_nonneg : le zero (uc2t_tv3 uc2t_mu0w3 uc2t_nu0w3).
Proof.
  apply (lt_le_iff zero (uc2t_tv3 uc2t_mu0w3 uc2t_nu0w3)).
  left.
  exact uc2t_tv3_pos.
Defined.

(* Fin2 summation instance note: cf2_sumf is definitionally the generic
   list fold at bool / [true; false] (one req_refl step; the generic block
   and the Fin2 line share the same machine). *)
Lemma uc2t_fin2_sumf_gen_instance : forall f : bool -> Real,
  req (cf2_sumf f) (sumd_list_sum bool f [true; false]).
Proof.
  intro f. exact (req_refl _).
Defined.

(* ============================================================ *)
(* Assumption audit: every theorem of this file, one line each.  *)
(* ============================================================ *)

Print Assumptions uc2t_habs_cf2tv_nonneg.
Print Assumptions uc2t_habs_cf2tv_nonneg_norm.
Print Assumptions uc2t_cf2tv_nonneg_habs_rev.
Print Assumptions uc2t_gen_tv_eq_list.
Print Assumptions uc2t_gen_tv_nonneg_habs.
Print Assumptions uc2t_gen_sum_const.
Print Assumptions uc2t_gen_nR_pos.
Print Assumptions uc2t_gen_unif_norm.
Print Assumptions uc2t_gen_enum_ne.
Print Assumptions uc2t_gen_tv_nonneg_habs_bool.
Print Assumptions uc2t_gen_unif_norm_bool.
Print Assumptions uc2t_abs_pt_w3.
Print Assumptions uc2t_tv3_sum_two.
Print Assumptions uc2t_tv3_pos.
Print Assumptions uc2t_tv3_nonneg.
Print Assumptions uc2t_fin2_sumf_gen_instance.
