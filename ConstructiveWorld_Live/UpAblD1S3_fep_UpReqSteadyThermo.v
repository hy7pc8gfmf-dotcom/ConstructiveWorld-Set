(* ========================================================================= *)
(* ========================================================================= *)
(* Module   : UpAblD1S3_fep_UpReqSteadyThermo                                *)
(* Mission.  The finite-state Boltzmann thermodynamics package over the      *)
(*            Set-carried Real layer: the partition-sum carrier              *)
(*            [uabd1s3_fep_st_Z] (enumerated sum of exp(-e/T) weights), its  *)
(*            positivity, the Boltzmann distribution [uabd1s3_fep_st_dist],  *)
(*            the proposal kernel [uabd1s3_fep_st_kernel] (k(s,s'):=pi(s')), *)
(*            and four closing statements: partition-sign reshaping, kernel  *)
(*            nonnegativity, normalization, and detailed balance.            *)
(* Dependencies. Stdlib List/Extraction; S01_BaseRing..S15_TailFEPUp;        *)
(*            UpReqSumD (sumd_sumf engine, sumd_sum_pos/ext/linear),         *)
(*            UpReqFEPAttn (req_fep_partition_condition), UpReqRealFEP       *)
(*            (rfep_boltzmann_normalized_real), S08_RealMainlineDPO          *)
(*            (real_boltzmann_dist_r and positivity), S07's                  *)
(*            RealInterfaceEnhancedMod import for global field names.        *)
(* References. Boltzmann-Gibbs statistics: Z = sum_s exp(-e(s)/T),           *)
(*            pi(s) = exp(-e(s)/T)/Z, detailed balance of k(s,s') = pi(s').  *)
(* Constructivity. Statement atoms are all Set-carried: real_eq, real_lt     *)
(*            and real_le of S02 are per-epsilon Set faces over QltT, NatLe  *)
(*            and the Set identity Id; real_le is an Or of two Set faces.    *)
(*            The single Prop face is the negative nonemptiness premise      *)
(*            Not (enum0 = nil), mirroring UpReqSumD sumd_sum_pos. Every     *)
(*            definition and theorem closes Defined; zero Qed; zero axioms,  *)
(*            admits or classical logic.                                     *)
(* Build. coqc -native-compiler no -q -Q <dependency world root> ""          *)
(*            UpAblD1S3_fep_UpReqSteadyThermo.v (single shot); tail census   *)
(*            is one Print Assumptions per theorem, all closed.              *)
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
Require Import UpReqSumD.
Require Import UpReqFEPAttn.
Require Import UpReqRealFEP.
From Stdlib Require Import List.
From Stdlib Require Import Extraction.
Import RealInterfaceEnhancedMod.

(* ---- Carrier: the unnormalized Boltzmann partition sum Z over the enumeration (the sumd engine). ---- *)
Definition uabd1s3_fep_st_Z (S0 : Set) (enum0 : list S0)
  (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D) : Real :=
  sumd_sumf S0 enum0
    (fun s : S0 => real_exp_neg (real_mult (real_inv_pos D D_pos) (base_loss s))).

Lemma uabd1s3_fep_st_Z_pos :
  forall (S0 : Set) (enum0 : list S0) (Hne : Not (enum0 = nil))
         (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D),
    real_lt real_zero (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos).
Proof.
  intros S0 enum0 Hne base_loss D D_pos.
  exact (sumd_sum_pos S0 enum0
           (fun s : S0 => real_exp_neg (real_mult (real_inv_pos D D_pos) (base_loss s)))
           Hne
           (fun s : S0 => real_exp_neg_pos (real_mult (real_inv_pos D D_pos) (base_loss s)))).
Defined.

(* ---- Carrier: the Boltzmann distribution pi over the Z carrier. ---- *)
Definition uabd1s3_fep_st_dist (S0 : Set) (enum0 : list S0)
  (Hne : Not (enum0 = nil)) (base_loss : S0 -> Real) (D : Real)
  (D_pos : real_lt real_zero D) (s : S0) : Real :=
  real_boltzmann_dist_r S0 base_loss D D_pos
    (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
    (uabd1s3_fep_st_Z_pos S0 enum0 Hne base_loss D D_pos) s.

(* ---- Carrier: the independent proposal kernel k(s,s') := pi(s') (independent of the first argument). ---- *)
Definition uabd1s3_fep_st_kernel (S0 : Set) (enum0 : list S0)
  (Hne : Not (enum0 = nil)) (base_loss : S0 -> Real) (D : Real)
  (D_pos : real_lt real_zero D) : S0 -> S0 -> Real :=
  fun _ s' => uabd1s3_fep_st_dist S0 enum0 Hne base_loss D D_pos s'.

(* ---- Statement 1: partition-sign reshaping: the sum of exp(-(-e)/T) equals
   the sum of exp(-e/T) (pointwise double-sign commutation under the sum). ---- *)
Theorem uabd1s3_fep_st_real_partition_condition :
  forall (S0 : Set) (enum0 : list S0) (Hne : Not (enum0 = nil))
         (z0 : S0 -> Real) (T0 : Real) (HT0 : real_lt real_zero T0),
    real_eq (sumd_sumf S0 enum0
              (fun s : S0 => real_exp_neg
                              (real_opp (real_mult (real_inv_pos T0 HT0) (z0 s)))))
            (sumd_sumf S0 enum0
              (fun s : S0 => real_exp_neg
                              (real_mult (real_inv_pos T0 HT0) (real_opp (z0 s))))).
Proof.
  intros S0 enum0 Hne z0 T0 HT0.
  exact (req_fep_partition_condition S0 (sumd_sumf S0 enum0)
           (sumd_sum_ext S0 enum0) z0 T0 HT0).
Defined.

(* ---- Statement 2: kernel nonnegativity: 0 <= k(s,s') (strict positivity of
   the Boltzmann distribution lifted one step to the weak order). ---- *)
Theorem uabd1s3_fep_st_real_transition_nonneg :
  forall (S0 : Set) (enum0 : list S0) (Hne : Not (enum0 = nil))
         (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D)
         (s s' : S0),
    real_le real_zero (uabd1s3_fep_st_kernel S0 enum0 Hne base_loss D D_pos s s').
Proof.
  intros S0 enum0 Hne base_loss D D_pos s s'.
  exact (real_lt_le_iff real_zero
           (uabd1s3_fep_st_kernel S0 enum0 Hne base_loss D D_pos s s')
           (@inl (real_lt real_zero
                    (uabd1s3_fep_st_kernel S0 enum0 Hne base_loss D D_pos s s'))
                 (Id real_zero
                    (uabd1s3_fep_st_kernel S0 enum0 Hne base_loss D D_pos s s'))
                 (real_boltzmann_dist_r_pos S0 base_loss D D_pos
                    (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
                    (uabd1s3_fep_st_Z_pos S0 enum0 Hne base_loss D D_pos) s'))).
Defined.

(* ---- Statement 3: kernel normalization: sum_{s'} k(s,s') = 1; the partition
   premise is carried by the Z carrier's own defining equality. ---- *)
Theorem uabd1s3_fep_st_real_transition_normalization :
  forall (S0 : Set) (enum0 : list S0) (Hne : Not (enum0 = nil))
         (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D)
         (s : S0),
    real_eq (sumd_sumf S0 enum0
              (fun s' : S0 => uabd1s3_fep_st_kernel S0 enum0 Hne base_loss D D_pos s s'))
            real_one.
Proof.
  intros S0 enum0 Hne base_loss D D_pos s.
  exact (rfep_boltzmann_normalized_real S0 (sumd_sumf S0 enum0)
           (sumd_sum_ext S0 enum0) (sumd_sum_linear S0 enum0)
           base_loss D D_pos
           (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
           (uabd1s3_fep_st_Z_pos S0 enum0 Hne base_loss D D_pos)
           (real_eq_refl _)).
Defined.

(* ---- Statement 4: detailed balance: pi(s)*k(s,s') = pi(s')*k(s',s); with the
   independent proposal kernel this is field commutativity. ---- *)
Theorem uabd1s3_fep_st_real_detailed_balance :
  forall (S0 : Set) (enum0 : list S0) (Hne : Not (enum0 = nil))
         (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D)
         (s s' : S0),
    real_eq (real_mult (uabd1s3_fep_st_dist S0 enum0 Hne base_loss D D_pos s)
                       (uabd1s3_fep_st_kernel S0 enum0 Hne base_loss D D_pos s s'))
            (real_mult (uabd1s3_fep_st_dist S0 enum0 Hne base_loss D D_pos s')
                       (uabd1s3_fep_st_kernel S0 enum0 Hne base_loss D D_pos s' s)).
Proof.
  intros S0 enum0 Hne base_loss D D_pos s s'.
  unfold uabd1s3_fep_st_kernel.
  exact (real_mult_comm
           (uabd1s3_fep_st_dist S0 enum0 Hne base_loss D D_pos s)
           (uabd1s3_fep_st_dist S0 enum0 Hne base_loss D D_pos s')).
Defined.

(* ---- Extraction face: the Z carrier and the four closing statements all
   extract from the Set carriers (Obj.magic-free). ---- *)
Set Extraction Output Directory "_tuabd1s3_g3out".
Extraction "tuabd1s3_G3_fep_st_Z.ml" uabd1s3_fep_st_Z.
Separate Extraction uabd1s3_fep_st_real_partition_condition
  uabd1s3_fep_st_real_transition_nonneg
  uabd1s3_fep_st_real_transition_normalization
  uabd1s3_fep_st_real_detailed_balance
  uabd1s3_fep_st_dist uabd1s3_fep_st_kernel.

(* ---- Assumption census: one Print Assumptions per theorem. ---- *)
Print Assumptions uabd1s3_fep_st_Z_pos.
Print Assumptions uabd1s3_fep_st_real_partition_condition.
Print Assumptions uabd1s3_fep_st_real_transition_nonneg.
Print Assumptions uabd1s3_fep_st_real_transition_normalization.
Print Assumptions uabd1s3_fep_st_real_detailed_balance.
