(* ============================================================================================== *)
(* Module. PA_ToyR_SecondLawConsume                                                               *)
(* Mission. Quantitative second-law consumers over the constructive Real layer: three arithmetic  *)
(*   choreography lemmas ((a-b)+b = a, (a+b)+(-b) = a, the right-summand shift), then the two     *)
(*   per-eps KL/entropy-gain bounds, their band pairing (slc_band), the floor gain >= KL - eps,   *)
(*   the equilibrium pin KL(p_T||p_T)=0 (deficit identity at p := p_T), and the floor KL >= -eps  *)
(*   (eps-list second law x deficit identity confluence).                                         *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp, UpReqTempDefs, UpReqEntropyDeficitTemp,             *)
(*   SecondLawQuantified; Stdlib List.                                                            *)
(* References. real_entropy_deficit_kl_temp (UpReqEntropyDeficitTemp);                            *)
(*   slq_entropy_gain_kl_lower/upper, slq_second_law_eps_list (SecondLawQuantified);              *)
(*   real_eq/real_lt/real_le : Set (S02:513/582/586); RealSetoid bridges, real_le_plus_compat     *)
(*   (S07); real_minus_r (S12); real_list_sum family (S08).                                       *)
(* Constructivity. Conclusions fully Set-carried (real_eq/real_le : Set, slc_band Set inductive); *)
(*   the donor Not-form l <> nil survives only in premise slots of the two list-carrier           *)
(*   theorems, mirroring slq_second_law_eps_list (premise position, never a carrier component);   *)
(*   every proof closes by transparent [Defined] so Set conclusions stay extractable -- zero      *)
(*   Qed, zero axioms, zero admits; Prop reasoning stays in proof bodies.                         *)
(* Build. rocq c -native-compiler no -q -Q ConstructiveWorld_Live "" PA_ToyR_SecondLawConsume.v;  *)
(*   tail prints one Print Assumptions per statement.                                             *)
(* ============================================================================================== *)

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
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import SecondLawQuantified.

(* ---------------------------------------------------------- *)
(* Part 0: the Set-level band pairing carrier.                  *)
(* ---------------------------------------------------------- *)
Inductive slc_band (A B : Set) : Set :=
| slc_band_intro : A -> B -> slc_band A B.

(* ---------------------------------------------------------- *)
(* Part 1: real-arithmetic choreography lemmas (all real_eq face) *)
(*   (a - b) + b = a  /  (a + b) + (-b) = a                    *)
(*   (x + y) + (-z) = (x + (-z)) + y                           *)
(* ---------------------------------------------------------- *)
Lemma slc_minus_r_plus_cancel :
  forall a b : Real,
    real_eq (real_plus (real_minus_r a b) b) a.
Proof.
  intros a b.
  exact (real_eq_trans           (real_plus (real_minus_r a b) b)           (real_plus a (real_plus (real_opp b) b))           a           (real_eq_sym (real_plus a (real_plus (real_opp b) b))                        (real_plus (real_plus a (real_opp b)) b)                        (real_plus_assoc a (real_opp b) b))           (real_eq_trans              (real_plus a (real_plus (real_opp b) b))              (real_plus a (real_plus b (real_opp b)))              a              (RealSetoid.real_eq_plus_compat_adapt a a                 (real_plus (real_opp b) b) (real_plus b (real_opp b))                 (real_eq_refl a) (real_plus_comm (real_opp b) b))              (real_eq_trans                 (real_plus a (real_plus b (real_opp b)))                 (real_plus a real_zero)                 a                 (RealSetoid.real_eq_plus_compat_adapt a a                    (real_plus b (real_opp b)) real_zero                    (real_eq_refl a) (real_plus_opp b))                 (real_plus_zero a)))).
Defined.

Lemma slc_plus_r_assoc_cancel :
  forall a b : Real,
    real_eq (real_plus (real_plus a b) (real_opp b)) a.
Proof.
  intros a b.
  exact (real_eq_trans           (real_plus (real_plus a b) (real_opp b))           (real_plus a (real_plus b (real_opp b)))           a           (real_eq_sym (real_plus a (real_plus b (real_opp b)))                        (real_plus (real_plus a b) (real_opp b))                        (real_plus_assoc a b (real_opp b)))           (real_eq_trans              (real_plus a (real_plus b (real_opp b)))              (real_plus a real_zero)              a              (RealSetoid.real_eq_plus_compat_adapt a a                 (real_plus b (real_opp b)) real_zero                 (real_eq_refl a) (real_plus_opp b))              (real_plus_zero a))).
Defined.

Lemma slc_plus_comm_r_shift :
  forall x y z : Real,
    real_eq (real_plus (real_plus x y) (real_opp z))
            (real_plus (real_plus x (real_opp z)) y).
Proof.
  intros x y z.
  exact (real_eq_trans           (real_plus (real_plus x y) (real_opp z))           (real_plus x (real_plus y (real_opp z)))           (real_plus (real_plus x (real_opp z)) y)           (real_eq_sym (real_plus x (real_plus y (real_opp z)))                        (real_plus (real_plus x y) (real_opp z))                        (real_plus_assoc x y (real_opp z)))           (real_eq_trans              (real_plus x (real_plus y (real_opp z)))              (real_plus x (real_plus (real_opp z) y))              (real_plus (real_plus x (real_opp z)) y)              (RealSetoid.real_eq_plus_compat_adapt x x                 (real_plus y (real_opp z)) (real_plus (real_opp z) y)                 (real_eq_refl x) (real_plus_comm y (real_opp z)))              (real_plus_assoc x (real_opp z) y))).
Defined.

(* ============================================================ *)
(* Part 2: two-sided per-eps consumption over an abstract sum    *)
(*   machine (Section slots mirroring the donor slq shape).      *)
(* ============================================================ *)

Section SlcSecondLawConsume.

Variable S : Type.
Variable sumf : (S -> Real) -> Real.
Hypothesis sumpos :
  forall (f : S -> Real),
    (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (sumf f).
Hypothesis sumext : forall (f g : S -> Real),
  (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g).
Hypothesis sumlinear : forall (a : Real) (f : S -> Real),
  real_eq (sumf (fun s : S => real_mult a (f s))) (real_mult a (sumf f)).
Hypothesis sumadd : forall (f g : S -> Real),
  real_eq (sumf (fun s : S => real_plus (f s) (g s)))
          (real_plus (sumf f) (sumf g)).
Variable T : Real.
Hypothesis T_pos : real_lt real_zero T.
Variable energy : S -> Real.

(* Limb 1: KL <= gain + eps (plus-shaped lower donor bound). *)
Lemma slc_kl_le_gain_plus_leg :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      real_le (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
              (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  pose proof (slq_entropy_gain_kl_lower S sumf sumpos sumext sumlinear sumadd
                T T_pos energy p Hp Hnp Henergy eps Heps) as Hlow.
  exact (RealSetoid.real_le_id_r
           (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
           (real_plus eps (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
           (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps)
           (real_plus_comm eps (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
           (RealSetoid.real_le_id_l
              (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
              (real_plus (real_minus_r (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                                       (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
                         (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
              (real_plus eps (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
              (real_eq_sym
                 (real_plus (real_minus_r (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                                          (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
                            (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
                 (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                 (slc_minus_r_plus_cancel
                    (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                    (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)))
              (real_le_plus_compat
                 (real_minus_r (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                               (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))
                 eps
                 (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                 (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                 Hlow
                 (real_le_refl (slq_entropy_gain S sumf sumpos T T_pos energy p Hp))))).
Defined.

(* Limb 2: gain <= KL + eps (plus-shaped upper donor bound). *)
Lemma slc_gain_le_kl_plus_leg :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      real_le (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
              (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  pose proof (slq_entropy_gain_kl_upper S sumf sumpos sumext sumlinear sumadd
                T T_pos energy p Hp Hnp Henergy eps Heps) as Hup.
  exact (RealSetoid.real_le_id_r
           (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
           (real_plus eps (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
           (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps)
           (real_plus_comm eps (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
           (RealSetoid.real_le_id_l
              (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
              (real_plus (real_minus_r (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                                       (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
                         (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
              (real_plus eps (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
              (real_eq_sym
                 (real_plus (real_minus_r (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                                          (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
                            (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
                 (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                 (slc_minus_r_plus_cancel
                    (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                    (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)))
              (real_le_plus_compat
                 (real_minus_r (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                               (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))
                 eps
                 (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                 (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                 Hup
                 (real_le_refl (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp))))).
Defined.

(* Main item 1: the per-eps two-sided band (lower + upper assembled). *)
Theorem slc_gain_kl_two_sided_eps :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      slc_band
        (real_le (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)
                 (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps))
        (real_le (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)
                 (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps)).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  exact (slc_band_intro           (real_le (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)                    (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps))           (real_le (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)                    (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps))           (slc_kl_le_gain_plus_leg p Hp Hnp Henergy eps Heps)           (slc_gain_le_kl_plus_leg p Hp Hnp Henergy eps Heps)).
Defined.

(* Main item 2: gain >= KL - eps (explicit minus-r floor form). *)
Theorem slc_gain_ge_kl_minus_eps :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      real_le (real_minus_r (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) eps)
              (slq_entropy_gain S sumf sumpos T T_pos energy p Hp).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  exact (RealSetoid.real_le_id_r           (real_plus (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp) (real_opp eps))           (real_plus (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps)                      (real_opp eps))           (slq_entropy_gain S sumf sumpos T T_pos energy p Hp)           (slc_plus_r_assoc_cancel (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps)           (real_le_plus_compat              (slq_kl_cur_boltz S sumf sumpos T T_pos energy p Hp)              (real_plus (slq_entropy_gain S sumf sumpos T T_pos energy p Hp) eps)              (real_opp eps)              (real_opp eps)              (slc_kl_le_gain_plus_leg p Hp Hnp Henergy eps Heps)              (real_le_refl (real_opp eps)))).
Defined.

End SlcSecondLawConsume.

(* ============================================================ *)
(* Part 3: list-machine fully closed consumers (the core         *)
(*   deficit identity x the eps-list second-law donor).          *)
(* ============================================================ *)

(* ---------------------------------------------------------- *)
(* Main item 3: equilibrium pin KL(p_T || p_T) = 0 -- the core   *)
(*   identity instantiated at p := p_T: normalization holds      *)
(*   definitionally (boltzmann_normalized) and the energy        *)
(*   premise E(p_T) = E_T is reflexivity, so the deficit         *)
(*   S[p_T] - S[p_T] = KL(p_T || p_T) collapses to zero.         *)
(* ---------------------------------------------------------- *)
Theorem slc_kl_boltz_self_zero :
  forall (X : Type) (l : list X) (Hnil : l <> nil)
         (T : Real) (Ht : real_lt real_zero T) (energy : X -> Real),
    real_eq real_zero
      (slq_kl_cur_boltz X (fun g : X -> Real => real_list_sum X g l)
         (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
            real_list_sum_pos X f l Hf Hnil)
         T Ht energy
         (real_boltzmann_dist_temp X (fun g : X -> Real => real_list_sum X g l)
            (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
               real_list_sum_pos X f l Hf Hnil)
            T Ht energy)
         (real_boltzmann_dist_temp_pos X (fun g : X -> Real => real_list_sum X g l)
            (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
               real_list_sum_pos X f l Hf Hnil)
            T Ht energy)).
Proof.
  intros X l Hnil T Ht energy.
  set (SF := fun g : X -> Real => real_list_sum X g l).
  set (SP := fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
               real_list_sum_pos X f l Hf Hnil).
  set (B := real_boltzmann_dist_temp X SF SP T Ht energy).
  set (Bp := real_boltzmann_dist_temp_pos X SF SP T Ht energy).
  set (SD := real_entropy_dist X SF B Bp).
  pose proof (real_entropy_deficit_kl_temp X SF SP
                (fun f0 g0 : X -> Real => real_list_sum_ext X f0 g0 l)
                (fun (a0 : Real) (f0 : X -> Real) => real_list_sum_linear X a0 f0 l)
                (fun f0 g0 : X -> Real => real_list_sum_add X f0 g0 l)
                T Ht energy B Bp
                (real_boltzmann_dist_temp_normalized X SF SP
                   (fun f0 g0 : X -> Real => real_list_sum_ext X f0 g0 l)
                   (fun (a0 : Real) (f0 : X -> Real) => real_list_sum_linear X a0 f0 l)
                   T Ht energy)
                (real_eq_refl
                   (real_energy_exp_temp X SF SP T Ht energy))) as Hdef.
  unfold real_minus_r in Hdef.
  exact (real_eq_sym
           (real_KL_temp X SF SP T Ht energy B Bp) real_zero
           (real_eq_trans
              (real_KL_temp X SF SP T Ht energy B Bp)
              (real_plus SD (real_opp SD))
              real_zero
              (real_eq_sym (real_plus SD (real_opp SD))
                           (real_KL_temp X SF SP T Ht energy B Bp)
                           Hdef)
              (real_plus_opp SD))).
Defined.

(* ---------------------------------------------------------- *)
(* Main item 4: second-law eps form x the core identity          *)
(*   confluence gives the floor KL >= -eps (list-machine fully   *)
(*   closed, two-donor lower-bound piece).                       *)
(* ---------------------------------------------------------- *)
Theorem slc_second_law_kl_floor_eps_list :
  forall (X : Type) (l : list X) (Hnil : l <> nil)
         (T : Real) (Ht : real_lt real_zero T) (energy : X -> Real)
         (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s))
         (Hnp : real_eq (real_list_sum X p l) real_one)
         (Henergy : real_eq
                      (real_list_sum X (fun s : X => real_mult (p s) (energy s)) l)
                      (real_energy_exp_temp X (fun g : X -> Real => real_list_sum X g l)
                         (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
                            real_list_sum_pos X f l Hf Hnil)
                         T Ht energy))
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le (real_opp eps)
            (slq_kl_cur_boltz X (fun g : X -> Real => real_list_sum X g l)
               (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
                  real_list_sum_pos X f l Hf Hnil)
               T Ht energy p Hp).
Proof.
  intros X l Hnil T Ht energy p Hp Hnp Henergy eps Heps.
  pose proof (slq_second_law_eps_list X l Hnil T Ht energy p Hp Hnp Henergy eps Heps) as Hsl.
  pose proof (real_entropy_deficit_kl_temp X
                (fun g : X -> Real => real_list_sum X g l)
                (fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
                   real_list_sum_pos X f l Hf Hnil)
                (fun f0 g0 : X -> Real => real_list_sum_ext X f0 g0 l)
                (fun (a0 : Real) (f0 : X -> Real) => real_list_sum_linear X a0 f0 l)
                (fun f0 g0 : X -> Real => real_list_sum_add X f0 g0 l)
                T Ht energy p Hp Hnp Henergy) as Hdef.
  set (SF := fun g : X -> Real => real_list_sum X g l) in *.
  set (SP := fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
               real_list_sum_pos X f l Hf Hnil) in *.
  set (Sp := real_entropy_dist X SF p Hp) in *.
  set (Sb := real_entropy_dist X SF
               (real_boltzmann_dist_temp X SF SP T Ht energy)
               (real_boltzmann_dist_temp_pos X SF SP T Ht energy)) in *.
  set (K := real_KL_temp X SF SP T Ht energy p Hp) in *.
  (* Step 1: add -Sp to the eps-list bound: 0 <= (Sb + eps) + (-Sp). *)
  pose proof (RealSetoid.real_le_id_l real_zero
                (real_plus Sp (real_opp Sp))
                (real_plus (real_plus Sb eps) (real_opp Sp))
                (real_eq_sym (real_plus Sp (real_opp Sp)) real_zero
                             (real_plus_opp Sp))
                (real_le_plus_compat Sp (real_plus Sb eps)
                 (real_opp Sp) (real_opp Sp)
                 Hsl (real_le_refl (real_opp Sp)))) as Hstep1.
  (* Step 2: reorder: 0 <= (Sb + (-Sp)) + eps. *)
  pose proof (RealSetoid.real_le_id_r real_zero
                (real_plus (real_plus Sb eps) (real_opp Sp))
                (real_plus (real_plus Sb (real_opp Sp)) eps)
                (slc_plus_comm_r_shift Sb eps Sp)
                Hstep1) as Hstep2.
  (* Step 3: swap the load along the core identity gain = KL. *)
  pose proof (RealSetoid.real_le_id_r real_zero
                (real_plus (real_minus_r Sb Sp) eps)
                (real_plus K eps)
                (RealSetoid.real_eq_plus_compat_adapt (real_minus_r Sb Sp) K eps eps
                   Hdef (real_eq_refl eps))
                Hstep2) as Hstep3.
  (* Step 4: add -eps: -eps <= (KL + eps) + (-eps). *)
  pose proof (real_le_plus_compat real_zero (real_plus K eps)
                 (real_opp eps) (real_opp eps)
                 Hstep3 (real_le_refl (real_opp eps))) as Hstep4.
  (* Step 5: close to zero: -eps <= KL. *)
  exact (RealSetoid.real_le_id_r (real_opp eps)
           (real_plus (real_plus K eps) (real_opp eps))
           K
           (slc_plus_r_assoc_cancel K eps)
           (RealSetoid.real_le_id_l (real_opp eps)
              (real_plus real_zero (real_opp eps))
              (real_plus (real_plus K eps) (real_opp eps))
              (real_eq_sym (real_plus real_zero (real_opp eps)) (real_opp eps)
                 (real_eq_trans (real_plus real_zero (real_opp eps))
                                (real_plus (real_opp eps) real_zero)
                                (real_opp eps)
                                (real_plus_comm real_zero (real_opp eps))
                                (real_plus_zero (real_opp eps))))
              Hstep4)).
Defined.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per statement.        *)
(* ============================================================ *)
Print Assumptions slc_minus_r_plus_cancel.
Print Assumptions slc_plus_r_assoc_cancel.
Print Assumptions slc_plus_comm_r_shift.
Print Assumptions slc_kl_le_gain_plus_leg.
Print Assumptions slc_gain_le_kl_plus_leg.
Print Assumptions slc_gain_kl_two_sided_eps.
Print Assumptions slc_gain_ge_kl_minus_eps.
Print Assumptions slc_kl_boltz_self_zero.
Print Assumptions slc_second_law_kl_floor_eps_list.
