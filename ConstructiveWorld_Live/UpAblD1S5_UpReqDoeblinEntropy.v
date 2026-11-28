(* ========================================================================= *)
(* Module   : UpAblD1S5_UpReqDoeblinEntropy                                 *)
(* Mission. The eighteen-slot Doeblin one-step kernel carrier pack of the    *)
(*    source Section DoeblinEntropyList, re-homed as a Set-carried module:   *)
(*    one inductive record uabd1s5_doe_pack18 collects the interface slots   *)
(*    (state list with emptiness witness, temperature/energy/weight/         *)
(*    proposal devices with positivity, normalization and energy            *)
(*    agreement, defect radius, squared-defect bound); the single-state      *)
(*    carrier realizes every slot constructively, every finite sum folds    *)
(*    by the cons collapse, and the pack is inhabited by one closed         *)
(*    transparent term.                                                     *)
(* Dependencies. Stdlib List; landed chain S01_BaseRing through             *)
(*    S15_TailFEPUp (S02 Set Real carrier, S03 inverse, S07 congruences,    *)
(*    S08 list-sum, S12 right subtraction) plus UpReqTempDefs.              *)
(* References. Source section DoeblinEntropyList; UpReqTempDefs Section     *)
(*    RealTempDefs; landed pack precedent UpAblD1S4_UpReqStepKLEtaInst.     *)
(* Constructivity. Every statement face is Set-carried: Real : Set and       *)
(*    real_eq/real_lt/real_le are the S02 Set-valued predicate family (the   *)
(*    Real-layer counterpart of the QeqT/QltT decidable carrier forms;       *)
(*    real_lt embeds its separating margin through sigT, the mirror of the   *)
(*    landed S02 library form, declared here).  The source disequality slot  *)
(*    (states <> nil, a Prop atom) is recast as the Set-carried head         *)
(*    witness uabd1s5_doe_headT (head, tail, identity); its single Qed exit  *)
(*    uabd1s5_doe_headT_neq is the pure-Prop bridge feeding the list-sum     *)
(*    positivity lemma's nonemptiness premise (proof position only, erased   *)
(*    at extraction).  Every other exit is Defined-transparent; zero        *)
(*    axioms/variables/admits, no classical logic, vm_compute unused.       *)
(* Build. rocq c -native-compiler no -q -Q <development root> "" single shot. *)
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
Require Import UpReqTempDefs.

(* ============ Supply constants (single-state instance) ============ *)

Definition uabd1s5_doe_states : list (list Real) := cons nil nil.

Definition uabd1s5_doe_T : Real := real_one.

Definition uabd1s5_doe_Ht : real_lt real_zero uabd1s5_doe_T := real_lt_zero_one.

Definition uabd1s5_doe_energy : list Real -> Real := fun _ : list Real => real_zero.

Definition uabd1s5_doe_om : Real := real_one.

Definition uabd1s5_doe_w : list Real -> Real := fun _ : list Real => real_one.

Definition uabd1s5_doe_epss0 : Real := real_one.

Definition uabd1s5_doe_p : list Real -> Real := fun _ : list Real => real_one.

Definition uabd1s5_doe_r2 : Real := real_zero.

(* ============ Set-carried head witness (recast of the disequality slot) ============ *)

Definition uabd1s5_doe_headT (st : list (list Real)) : Set :=
  sigT (fun h : list Real =>
          sigT (fun t : list (list Real) => Id st (cons h t))).

Definition uabd1s5_doe_Hnil
  : uabd1s5_doe_headT uabd1s5_doe_states :=
  existT
    (fun h : list Real =>
       sigT (fun t : list (list Real) => Id uabd1s5_doe_states (cons h t)))
    nil
    (existT
       (fun t : list (list Real) => Id uabd1s5_doe_states (cons nil t))
       nil id_refl).

(* Pure-Prop bridge (proof position only): the head witness contradicts
   emptiness; it feeds the nonemptiness premise of the library list-sum
   positivity lemma and is erased at extraction. *)
Lemma uabd1s5_doe_headT_neq :
  forall st : list (list Real), uabd1s5_doe_headT st -> st <> nil.
Proof.
  intros st Hw.
  destruct Hw as [hd [tl Hid]].
  intro Hc.
  rewrite (id_eq_SI (list (list Real)) st (cons hd tl) Hid) in Hc.
  discriminate Hc.
Qed.

(* ============ Section-local device mirrors (explicit-argument copies) ============ *)
(* sumf: the finite sum over the state list *)

Definition uabd1s5_doe_sumf (states : list (list Real))
  : (list Real -> Real) -> Real :=
  fun g : list Real -> Real => real_list_sum (list Real) g states.

(* sumpos: positivity of a pointwise-positive sum (nonemptiness carried in
   Set form by the head witness) *)

Definition uabd1s5_doe_sumpos (states : list (list Real))
  (Hnil : uabd1s5_doe_headT states)
  : forall f : list Real -> Real,
      (forall s : list Real, real_lt real_zero (f s)) ->
      real_lt real_zero (uabd1s5_doe_sumf states f) :=
  fun (f : list Real -> Real)
      (Hf : forall s : list Real, real_lt real_zero (f s)) =>
    real_list_sum_pos (list Real) f states Hf
      (uabd1s5_doe_headT_neq states Hnil).

(* pb: the Boltzmann distribution of the temperature family, specialized to
   the explicit list-sum carrier *)

Definition uabd1s5_doe_pb (states : list (list Real))
  (Hnil : uabd1s5_doe_headT states)
  (T : Real) (Ht : real_lt real_zero T) (energy : list Real -> Real)
  (s : list Real) : Real :=
  real_boltzmann_dist_temp (list Real)
    (uabd1s5_doe_sumf states) (uabd1s5_doe_sumpos states Hnil) T Ht energy s.

(* Hpb: pointwise positivity of the Boltzmann distribution *)

Definition uabd1s5_doe_Hpb (states : list (list Real))
  (Hnil : uabd1s5_doe_headT states)
  (T : Real) (Ht : real_lt real_zero T) (energy : list Real -> Real)
  : forall s : list Real, real_lt real_zero (uabd1s5_doe_pb states Hnil T Ht energy s) :=
  real_boltzmann_dist_temp_pos (list Real)
    (uabd1s5_doe_sumf states) (uabd1s5_doe_sumpos states Hnil) T Ht energy.

(* energy_exp: the temperature-scaled energy expectation, same carrier *)

Definition uabd1s5_doe_energy_exp (states : list (list Real))
  (Hnil : uabd1s5_doe_headT states)
  (T : Real) (Ht : real_lt real_zero T) (energy : list Real -> Real) : Real :=
  real_energy_exp_temp (list Real)
    (uabd1s5_doe_sumf states) (uabd1s5_doe_sumpos states Hnil) T Ht energy.

(* omd: 1 - om *)

Definition uabd1s5_doe_omd (om : Real) : Real := real_minus_r real_one om.

(* K s := om * pb s + (1 - om) * w s *)

Definition uabd1s5_doe_K (states : list (list Real))
  (Hnil : uabd1s5_doe_headT states)
  (T : Real) (Ht : real_lt real_zero T) (energy : list Real -> Real)
  (om : Real) (w : list Real -> Real) (s : list Real) : Real :=
  real_plus (real_mult om (uabd1s5_doe_pb states Hnil T Ht energy s))
            (real_mult (uabd1s5_doe_omd om) (w s)).

(* h s := K s - pb s *)

Definition uabd1s5_doe_h (states : list (list Real))
  (Hnil : uabd1s5_doe_headT states)
  (T : Real) (Ht : real_lt real_zero T) (energy : list Real -> Real)
  (om : Real) (w : list Real -> Real) (s : list Real) : Real :=
  real_minus_r (uabd1s5_doe_K states Hnil T Ht energy om w s)
               (uabd1s5_doe_pb states Hnil T Ht energy s).

(* ============ Mechanical one-step limbs ============ *)

Lemma uabd1s5_doe_mult_one_l : forall x : Real,
  real_eq (real_mult real_one x) x.
Proof.
  intro x.
  exact (real_eq_trans _ _ _ (real_mult_comm real_one x) (real_mult_one x)).
Defined.

Lemma uabd1s5_doe_mult_zero_l : forall x : Real,
  real_eq (real_mult real_zero x) real_zero.
Proof.
  intro x.
  exact (real_eq_trans _ _ _ (real_mult_comm real_zero x) (real_mult_zero x)).
Defined.

Lemma uabd1s5_doe_omd_one_zero : real_eq (uabd1s5_doe_omd real_one) real_zero.
Proof.
  exact (real_plus_opp real_one).
Defined.

Lemma uabd1s5_doe_omd_mult_zero : forall x : Real,
  real_eq (real_mult (uabd1s5_doe_omd real_one) x) real_zero.
Proof.
  intro x.
  exact (real_eq_trans
           (real_mult (uabd1s5_doe_omd real_one) x)
           (real_mult real_zero x)
           real_zero
           (RealSetoid.real_eq_mult_compat_adapt
              (uabd1s5_doe_omd real_one) real_zero x x
              uabd1s5_doe_omd_one_zero (real_eq_refl x))
           (uabd1s5_doe_mult_zero_l x)).
Defined.

(* At om = 1 the mixed kernel K agrees with the Boltzmann proposal *)
Lemma uabd1s5_doe_K_eq_pb :
  forall (states : list (list Real)) (Hnil : uabd1s5_doe_headT states)
         (T : Real) (Ht : real_lt real_zero T) (energy : list Real -> Real)
         (w : list Real -> Real) (s : list Real),
    real_eq (uabd1s5_doe_K states Hnil T Ht energy real_one w s)
            (uabd1s5_doe_pb states Hnil T Ht energy s).
Proof.
  intros states Hnil T Ht energy w s.
  apply (real_eq_trans
           (real_plus
              (real_mult real_one (uabd1s5_doe_pb states Hnil T Ht energy s))
              (real_mult (uabd1s5_doe_omd real_one) (w s)))
           (real_plus (uabd1s5_doe_pb states Hnil T Ht energy s) real_zero)
           (uabd1s5_doe_pb states Hnil T Ht energy s)).
  - exact (RealSetoid.real_eq_plus_compat_adapt
             (real_mult real_one (uabd1s5_doe_pb states Hnil T Ht energy s))
             (uabd1s5_doe_pb states Hnil T Ht energy s)
             (real_mult (uabd1s5_doe_omd real_one) (w s))
             real_zero
             (uabd1s5_doe_mult_one_l (uabd1s5_doe_pb states Hnil T Ht energy s))
             (uabd1s5_doe_omd_mult_zero (w s))).
  - exact (real_plus_zero (uabd1s5_doe_pb states Hnil T Ht energy s)).
Defined.

(* The defect h vanishes pointwise at om = 1 *)
Lemma uabd1s5_doe_h_zero :
  forall (states : list (list Real)) (Hnil : uabd1s5_doe_headT states)
         (T : Real) (Ht : real_lt real_zero T) (energy : list Real -> Real)
         (w : list Real -> Real) (s : list Real),
    real_eq (uabd1s5_doe_h states Hnil T Ht energy real_one w s) real_zero.
Proof.
  intros states Hnil T Ht energy w s.
  apply (real_eq_trans
           (uabd1s5_doe_h states Hnil T Ht energy real_one w s)
           (real_plus
              (uabd1s5_doe_pb states Hnil T Ht energy s)
              (real_opp (uabd1s5_doe_pb states Hnil T Ht energy s)))
           real_zero).
  - exact (RealSetoid.real_eq_plus_compat_adapt
             (uabd1s5_doe_K states Hnil T Ht energy real_one w s)
             (uabd1s5_doe_pb states Hnil T Ht energy s)
             (real_opp (uabd1s5_doe_pb states Hnil T Ht energy s))
             (real_opp (uabd1s5_doe_pb states Hnil T Ht energy s))
             (uabd1s5_doe_K_eq_pb states Hnil T Ht energy w s)
             (real_eq_refl (real_opp (uabd1s5_doe_pb states Hnil T Ht energy s)))).
  - exact (real_plus_opp (uabd1s5_doe_pb states Hnil T Ht energy s)).
Defined.

(* Squared-defect sum vanishes: h == 0 pointwise, so the squared defect
   times the positive inverse collapses to zero, and the sum over [nil]
   folds to g(nil) + 0. *)
Lemma uabd1s5_doe_sumsq_zero :
  real_eq
    (uabd1s5_doe_sumf uabd1s5_doe_states
       (fun s : list Real =>
          real_mult
            (real_mult
               (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                  uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                  uabd1s5_doe_om uabd1s5_doe_w s)
               (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                  uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                  uabd1s5_doe_om uabd1s5_doe_w s))
            (real_inv_pos
               (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                  uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy s)
               (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                  uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy s))))
    real_zero.
Proof.
  apply (real_eq_trans
           (uabd1s5_doe_sumf uabd1s5_doe_states
              (fun s : list Real =>
                 real_mult
                   (real_mult
                      (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                         uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                         uabd1s5_doe_om uabd1s5_doe_w s)
                      (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                         uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                         uabd1s5_doe_om uabd1s5_doe_w s))
                   (real_inv_pos
                      (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                         uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy s)
                      (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                         uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy s))))
           (real_mult
              (real_mult
                 (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                    uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                    uabd1s5_doe_om uabd1s5_doe_w nil)
                 (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                    uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                    uabd1s5_doe_om uabd1s5_doe_w nil))
              (real_inv_pos
                 (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                    uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)
                 (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                    uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)))
           real_zero).
  - exact (real_plus_zero
             (real_mult
                (real_mult
                   (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                      uabd1s5_doe_om uabd1s5_doe_w nil)
                   (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                      uabd1s5_doe_om uabd1s5_doe_w nil))
                (real_inv_pos
                   (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)
                   (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)))).
  - apply (real_eq_trans
             (real_mult
                (real_mult
                   (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                      uabd1s5_doe_om uabd1s5_doe_w nil)
                   (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                      uabd1s5_doe_om uabd1s5_doe_w nil))
                (real_inv_pos
                   (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)
                   (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)))
             (real_mult real_zero
                (real_inv_pos
                   (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)
                   (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                      uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)))
             real_zero).
    + exact (RealSetoid.real_eq_mult_compat_adapt
               (real_mult
                  (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                     uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                     uabd1s5_doe_om uabd1s5_doe_w nil)
                  (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                     uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                     uabd1s5_doe_om uabd1s5_doe_w nil))
               real_zero
               (real_inv_pos
                  (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                     uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)
                  (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                     uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil))
               (real_inv_pos
                  (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                     uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)
                  (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                     uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil))
               (real_eq_trans
                  (real_mult
                     (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                        uabd1s5_doe_om uabd1s5_doe_w nil)
                     (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                        uabd1s5_doe_om uabd1s5_doe_w nil))
                  (real_mult real_zero
                     (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                        uabd1s5_doe_om uabd1s5_doe_w nil))
                  real_zero
                  (RealSetoid.real_eq_mult_compat_adapt
                     (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                        uabd1s5_doe_om uabd1s5_doe_w nil)
                     real_zero
                     (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                        uabd1s5_doe_om uabd1s5_doe_w nil)
                     (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                        uabd1s5_doe_om uabd1s5_doe_w nil)
                     (uabd1s5_doe_h_zero uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                        uabd1s5_doe_w nil)
                     (real_eq_refl
                        (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                           uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                           uabd1s5_doe_om uabd1s5_doe_w nil)))
                  (uabd1s5_doe_mult_zero_l
                     (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                        uabd1s5_doe_om uabd1s5_doe_w nil)))
               (real_eq_refl
                  (real_inv_pos
                     (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)
                     (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                        uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)))).
    + exact (uabd1s5_doe_mult_zero_l
               (real_inv_pos
                  (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                     uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)
                  (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                     uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil))).
Defined.

(* Normalization limb: the sum of the one map over [nil] equals one
   (cons fold, delta/iota expansion) *)
Lemma uabd1s5_doe_Hwn_leg :
  real_eq (real_list_sum (list Real) uabd1s5_doe_w uabd1s5_doe_states) real_one.
Proof.
  exact (real_eq_trans
           (real_list_sum (list Real) uabd1s5_doe_w uabd1s5_doe_states)
           (uabd1s5_doe_w nil)
           real_one
           (real_plus_zero (uabd1s5_doe_w nil))
           (real_eq_refl real_one)).
Defined.

(* Energy-agreement limb for the weight map: both sides collapse to zero
   (the weight map times the zero energy map, folded by cons) *)
Lemma uabd1s5_doe_Hew_leg :
  real_eq
    (real_list_sum (list Real)
       (fun s : list Real => real_mult (uabd1s5_doe_w s) (uabd1s5_doe_energy s))
       uabd1s5_doe_states)
    (uabd1s5_doe_energy_exp uabd1s5_doe_states uabd1s5_doe_Hnil
       uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy).
Proof.
  apply (real_eq_trans
           (real_list_sum (list Real)
              (fun s : list Real => real_mult (uabd1s5_doe_w s) (uabd1s5_doe_energy s))
              uabd1s5_doe_states)
           real_zero
           (uabd1s5_doe_energy_exp uabd1s5_doe_states uabd1s5_doe_Hnil
              uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy)).
  - exact (real_eq_trans
             (real_list_sum (list Real)
                (fun s : list Real => real_mult (uabd1s5_doe_w s) (uabd1s5_doe_energy s))
                uabd1s5_doe_states)
             (real_plus real_zero real_zero)
             real_zero
             (RealSetoid.real_eq_plus_compat_adapt
                (real_mult (uabd1s5_doe_w nil) (uabd1s5_doe_energy nil))
                real_zero
                real_zero real_zero
                (real_eq_trans
                   (real_mult (uabd1s5_doe_w nil) (uabd1s5_doe_energy nil))
                   (real_mult (uabd1s5_doe_energy nil) (uabd1s5_doe_w nil))
                   real_zero
                   (real_mult_comm (uabd1s5_doe_w nil) (uabd1s5_doe_energy nil))
                   (real_mult_one (uabd1s5_doe_energy nil)))
                (real_eq_refl real_zero))
             (real_plus_zero real_zero)).
  - exact (real_eq_sym
             (uabd1s5_doe_energy_exp uabd1s5_doe_states uabd1s5_doe_Hnil
                uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy)
             real_zero
             (real_eq_trans
                (uabd1s5_doe_energy_exp uabd1s5_doe_states uabd1s5_doe_Hnil
                   uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy)
                (real_plus real_zero real_zero)
                real_zero
                (RealSetoid.real_eq_plus_compat_adapt
                   (real_mult
                      (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                         uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil)
                      (uabd1s5_doe_energy nil))
                   real_zero
                   real_zero real_zero
                   (real_mult_zero
                      (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                         uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy nil))
                   (real_eq_refl real_zero))
                (real_plus_zero real_zero))).
Defined.

(* Energy-agreement limb for the Boltzmann proposal: the two sides are the
   same carrier expression (reflexivity after delta/iota) *)
Lemma uabd1s5_doe_Heb_leg :
  real_eq
    (real_list_sum (list Real)
       (fun s : list Real =>
          real_mult
            (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
               uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy s)
            (uabd1s5_doe_energy s))
       uabd1s5_doe_states)
    (uabd1s5_doe_energy_exp uabd1s5_doe_states uabd1s5_doe_Hnil
       uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy).
Proof.
  exact (real_eq_refl
           (uabd1s5_doe_energy_exp uabd1s5_doe_states uabd1s5_doe_Hnil
              uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy)).
Defined.

(* Squared-defect bound limb: the vanishing sum sits on the equal face of
   real_le (the Or encoding, inr branch) against r2 = 0 *)
Lemma uabd1s5_doe_Hsq_leg :
  real_le
    (uabd1s5_doe_sumf uabd1s5_doe_states
       (fun s : list Real =>
          real_mult
            (real_mult
               (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                  uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                  uabd1s5_doe_om uabd1s5_doe_w s)
               (uabd1s5_doe_h uabd1s5_doe_states uabd1s5_doe_Hnil
                  uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy
                  uabd1s5_doe_om uabd1s5_doe_w s))
            (real_inv_pos
               (uabd1s5_doe_pb uabd1s5_doe_states uabd1s5_doe_Hnil
                  uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy s)
               (uabd1s5_doe_Hpb uabd1s5_doe_states uabd1s5_doe_Hnil
                  uabd1s5_doe_T uabd1s5_doe_Ht uabd1s5_doe_energy s))))
    uabd1s5_doe_r2.
Proof.
  exact (inr uabd1s5_doe_sumsq_zero).
Defined.

(* ============ Carrier pack record: the eighteen slots ============ *)

Inductive uabd1s5_doe_pack18 : Set :=
| uabd1s5_doe_pack18_intro :
    forall states : list (list Real),
      forall Hnil : uabd1s5_doe_headT states,
        forall T : Real,
          forall Ht : real_lt real_zero T,
            forall energy : list Real -> Real,
              forall om : Real,
                forall Hom : real_lt real_zero om,
                  forall Hom1 : real_le om real_one,
                    forall w : list Real -> Real,
                      forall Hwp : forall s : list Real, real_lt real_zero (w s),
                        forall Hwn :
                          real_eq
                            (real_list_sum (list Real) w states)
                            real_one,
                          forall Hew :
                            real_eq
                              (real_list_sum (list Real)
                                 (fun s : list Real =>
                                    real_mult (w s) (energy s))
                                 states)
                              (uabd1s5_doe_energy_exp states Hnil T Ht energy),
                          forall epss0 : Real,
                            forall p : list Real -> Real,
                              forall Hpp :
                                forall s : list Real, real_lt real_zero (p s),
                                forall Heb :
                                  real_eq
                                    (real_list_sum (list Real)
                                       (fun s : list Real =>
                                          real_mult
                                            (uabd1s5_doe_pb states Hnil T Ht
                                               energy s)
                                            (energy s))
                                       states)
                                    (uabd1s5_doe_energy_exp states Hnil T Ht
                                       energy),
                                forall r2 : Real,
                                  forall Hsq :
                                    real_le
                                      (uabd1s5_doe_sumf states
                                         (fun s : list Real =>
                                            real_mult
                                              (real_mult
                                                 (uabd1s5_doe_h states Hnil
                                                    T Ht energy om w s)
                                                 (uabd1s5_doe_h states Hnil
                                                    T Ht energy om w s))
                                              (real_inv_pos
                                                 (uabd1s5_doe_pb states Hnil
                                                    T Ht energy s)
                                                 (uabd1s5_doe_Hpb states Hnil
                                                    T Ht energy s))))
                                      r2,
                                    uabd1s5_doe_pack18.

(* ============ Supply theorem: the single-state instance feeds all 18 slots ============ *)

Theorem uabd1s5_doe_pack18_supplied : uabd1s5_doe_pack18.
Proof.
  exact (uabd1s5_doe_pack18_intro
           uabd1s5_doe_states
           uabd1s5_doe_Hnil
           uabd1s5_doe_T
           uabd1s5_doe_Ht
           uabd1s5_doe_energy
           uabd1s5_doe_om
           real_lt_zero_one
           (inr (real_eq_refl real_one))
           uabd1s5_doe_w
           (fun _ : list Real => real_lt_zero_one)
           uabd1s5_doe_Hwn_leg
           uabd1s5_doe_Hew_leg
           uabd1s5_doe_epss0
           uabd1s5_doe_p
           (fun _ : list Real => real_lt_zero_one)
           uabd1s5_doe_Heb_leg
           uabd1s5_doe_r2
           uabd1s5_doe_Hsq_leg).
Defined.

(* ============ Assumption audit: one line per exit ============ *)

Print Assumptions uabd1s5_doe_headT_neq.
Print Assumptions uabd1s5_doe_mult_one_l.
Print Assumptions uabd1s5_doe_mult_zero_l.
Print Assumptions uabd1s5_doe_omd_one_zero.
Print Assumptions uabd1s5_doe_omd_mult_zero.
Print Assumptions uabd1s5_doe_K_eq_pb.
Print Assumptions uabd1s5_doe_h_zero.
Print Assumptions uabd1s5_doe_sumsq_zero.
Print Assumptions uabd1s5_doe_Hwn_leg.
Print Assumptions uabd1s5_doe_Hew_leg.
Print Assumptions uabd1s5_doe_Heb_leg.
Print Assumptions uabd1s5_doe_Hsq_leg.
Print Assumptions uabd1s5_doe_pack18_supplied.
