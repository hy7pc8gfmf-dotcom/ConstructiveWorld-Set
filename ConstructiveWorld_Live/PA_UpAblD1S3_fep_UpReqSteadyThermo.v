(* ========================================================================= *)
(* Module   : PA_UpAblD1S3_fep_UpReqSteadyThermo                            *)
(* Mission. Boltzmann thermodynamics over an enumerated finite carrier: the  *)
(*            partition function Z (enumerated sum of exp(-(1/D)*loss(s))),  *)
(*            its positivity, the Boltzmann distribution pi and the          *)
(*            independent-proposal kernel k(s,s') := pi(s'); carrier         *)
(*            theorems: partition condition, kernel nonnegativity,           *)
(*            normalization, detailed balance (mult_comm closure).           *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp; UpReqSumD (sumd_sumf/ext/     *)
(*            linear/pos), UpReqFEPAttn (req_fep_partition_condition);      *)
(*            Stdlib List, Extraction.                                      *)
(* References. ConstructiveWorld-Main PA_UpAblD1S3_fep_UpReqSteadyThermo.v, *)
(*            statement names carried over; deviations: the enumeration     *)
(*            nonemptiness slot Not (enum = nil) lifted to the Set witness  *)
(*            (s0 : S0) (InT s0 enum0), and the normalization theorem       *)
(*            proven in place (linear + comm + inv_pos_correct) instead of  *)
(*            consuming rfep_boltzmann_normalized_real, whose module is     *)
(*            not yet landed in this development; statement unchanged.      *)
(* Constructivity. All statement faces are Set-carried: real_eq/real_lt/    *)
(*            real_le and InT are Set-valued, the nonemptiness witness is a  *)
(*            Set pair; all five theorems end Defined and no Qed is used     *)
(*            (no pure-Prop proof bridge is needed); constructive Prop       *)
(*            reasoning appears only inside proofs (the nil-case             *)
(*            contradiction feeding the sum positivity slot); zero axioms,   *)
(*            zero admits, zero classical logic.                             *)
(* Build. coqc -native-compiler no -q -Q <development root> "" this file    *)
(*            (single shot); the extraction unit writes _tuabd1s3_g3out/.    *)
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
From Stdlib Require Import List.
From Stdlib Require Import Extraction.
Import RealInterfaceEnhancedMod.

(* ---- Carrier: the Boltzmann partition function as an enumerated sum ---- *)
Definition uabd1s3_fep_st_Z (S0 : Set) (enum0 : list S0)
  (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D) : Real :=
  sumd_sumf S0 enum0
    (fun s : S0 => real_exp_neg (real_mult (real_inv_pos D D_pos) (base_loss s))).

Theorem uabd1s3_fep_st_Z_pos :
  forall (S0 : Set) (enum0 : list S0) (s0 : S0) (Hin : InT s0 enum0)
         (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D),
    real_lt real_zero (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos).
Proof.
  intros S0 enum0 s0 Hin base_loss D D_pos.
  apply (sumd_sum_pos S0 enum0
           (fun s : S0 => real_exp_neg
                           (real_mult (real_inv_pos D D_pos) (base_loss s)))).
  - intro Heq. rewrite Heq in Hin. inversion Hin.
  - intro s. apply real_exp_neg_pos.
Defined.

(* ---- Carrier: the Boltzmann distribution pi and the independent proposal ---- *)
(* ---- kernel k(s,s') := pi(s') (independent of the first argument)       ---- *)
Definition uabd1s3_fep_st_dist (S0 : Set) (enum0 : list S0)
  (s0 : S0) (Hin : InT s0 enum0) (base_loss : S0 -> Real) (D : Real)
  (D_pos : real_lt real_zero D) (s : S0) : Real :=
  real_boltzmann_dist_r S0 base_loss D D_pos
    (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
    (uabd1s3_fep_st_Z_pos S0 enum0 s0 Hin base_loss D D_pos) s.

Definition uabd1s3_fep_st_kernel (S0 : Set) (enum0 : list S0)
  (s0 : S0) (Hin : InT s0 enum0) (base_loss : S0 -> Real) (D : Real)
  (D_pos : real_lt real_zero D) : S0 -> S0 -> Real :=
  fun _ s' => uabd1s3_fep_st_dist S0 enum0 s0 Hin base_loss D D_pos s'.

(* ---- Slot 1: the partition condition (Z equals the reshaped loss sum;    ---- *)
(*      req_fep_partition_condition discharged on the enumerated sum)       ---- *)
Theorem uabd1s3_fep_st_real_partition_condition :
  forall (S0 : Set) (enum0 : list S0) (z0 : S0 -> Real) (T0 : Real)
         (HT0 : real_lt real_zero T0),
    real_eq (sumd_sumf S0 enum0
              (fun s : S0 => real_exp_neg
                              (real_opp (real_mult (real_inv_pos T0 HT0) (z0 s)))))
            (sumd_sumf S0 enum0
              (fun s : S0 => real_exp_neg
                              (real_mult (real_inv_pos T0 HT0) (real_opp (z0 s))))).
Proof.
  intros S0 enum0 z0 T0 HT0.
  exact (req_fep_partition_condition S0 (sumd_sumf S0 enum0)
           (sumd_sum_ext S0 enum0) z0 T0 HT0).
Defined.

(* ---- Slot 2: kernel nonnegativity (strict positivity of pi, lifted one  ---- *)
(*      step through real_lt_le_iff)                                       ---- *)
Theorem uabd1s3_fep_st_real_transition_nonneg :
  forall (S0 : Set) (enum0 : list S0) (s0 : S0) (Hin : InT s0 enum0)
         (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D)
         (s s' : S0),
    real_le real_zero
      (uabd1s3_fep_st_kernel S0 enum0 s0 Hin base_loss D D_pos s s').
Proof.
  intros S0 enum0 s0 Hin base_loss D D_pos s s'.
  apply real_lt_le_iff.
  apply inl.
  exact (real_boltzmann_dist_r_pos S0 base_loss D D_pos
           (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
           (uabd1s3_fep_st_Z_pos S0 enum0 s0 Hin base_loss D D_pos) s').
Defined.

(* ---- Slot 3: normalization (the kernel row sums to one; the partition   ---- *)
(*      premise is carried by the defining equation of Z)                   ---- *)
Theorem uabd1s3_fep_st_real_transition_normalization :
  forall (S0 : Set) (enum0 : list S0) (s0 : S0) (Hin : InT s0 enum0)
         (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D)
         (s : S0),
    real_eq (sumd_sumf S0 enum0
              (fun s' : S0 =>
                 uabd1s3_fep_st_kernel S0 enum0 s0 Hin base_loss D D_pos s s'))
            real_one.
Proof.
  intros S0 enum0 s0 Hin base_loss D D_pos s.
  apply (real_eq_trans
           (sumd_sumf S0 enum0
              (fun s' : S0 =>
                 uabd1s3_fep_st_kernel S0 enum0 s0 Hin base_loss D D_pos s s'))
           (real_mult (real_inv_pos (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
                        (uabd1s3_fep_st_Z_pos S0 enum0 s0 Hin base_loss D D_pos))
                      (sumd_sumf S0 enum0
                         (fun s : S0 => real_exp_neg
                                         (real_mult (real_inv_pos D D_pos)
                                                    (base_loss s)))))
           real_one).
  - exact (sumd_sum_linear S0 enum0
             (real_inv_pos (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
                (uabd1s3_fep_st_Z_pos S0 enum0 s0 Hin base_loss D D_pos))
             (fun s : S0 => real_exp_neg
                             (real_mult (real_inv_pos D D_pos) (base_loss s)))).
  - apply (real_eq_trans
             (real_mult (real_inv_pos (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
                          (uabd1s3_fep_st_Z_pos S0 enum0 s0 Hin base_loss D D_pos))
                        (sumd_sumf S0 enum0
                           (fun s : S0 => real_exp_neg
                                           (real_mult (real_inv_pos D D_pos)
                                                      (base_loss s)))))
             (real_mult (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
                        (real_inv_pos (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
                          (uabd1s3_fep_st_Z_pos S0 enum0 s0 Hin base_loss D D_pos)))
             real_one).
    + exact (real_mult_comm
               (real_inv_pos (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
                  (uabd1s3_fep_st_Z_pos S0 enum0 s0 Hin base_loss D D_pos))
               (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)).
    + exact (real_inv_pos_correct (uabd1s3_fep_st_Z S0 enum0 base_loss D D_pos)
               (uabd1s3_fep_st_Z_pos S0 enum0 s0 Hin base_loss D D_pos)).
Defined.

(* ---- Slot 4: detailed balance (the proposal kernel closes by commutativity ---- *)
Theorem uabd1s3_fep_st_real_detailed_balance :
  forall (S0 : Set) (enum0 : list S0) (s0 : S0) (Hin : InT s0 enum0)
         (base_loss : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D)
         (s s' : S0),
    real_eq (real_mult (uabd1s3_fep_st_dist S0 enum0 s0 Hin base_loss D D_pos s)
                       (uabd1s3_fep_st_kernel S0 enum0 s0 Hin base_loss D D_pos s s'))
            (real_mult (uabd1s3_fep_st_dist S0 enum0 s0 Hin base_loss D D_pos s')
                       (uabd1s3_fep_st_kernel S0 enum0 s0 Hin base_loss D D_pos s' s)).
Proof.
  intros S0 enum0 s0 Hin base_loss D D_pos s s'.
  exact (real_mult_comm (uabd1s3_fep_st_dist S0 enum0 s0 Hin base_loss D D_pos s)
                        (uabd1s3_fep_st_dist S0 enum0 s0 Hin base_loss D D_pos s')).
Defined.

(* ---- Concrete extraction unit: the partition function specialized to the ---- *)
(*      two-point carrier bool with a pinned temperature and loss.          ---- *)
Definition uabd1s3_fep_st_loss_conc (b : bool) : Real :=
  if b then real_one else real_zero.
Definition uabd1s3_fep_st_D_conc : Real := real_exp_neg real_zero.
Definition uabd1s3_fep_st_D_pos_conc :
  real_lt real_zero uabd1s3_fep_st_D_conc := real_exp_neg_pos real_zero.
Definition uabd1s3_fep_st_Z_conc : Real :=
  uabd1s3_fep_st_Z bool (true :: false :: nil)
    uabd1s3_fep_st_loss_conc uabd1s3_fep_st_D_conc uabd1s3_fep_st_D_pos_conc.

Set Extraction Output Directory "_tuabd1s3_g3out".
Extraction "tuabd1s3_G3_fep_st_Z.ml" uabd1s3_fep_st_Z_conc.

Print Assumptions uabd1s3_fep_st_Z_pos.
Print Assumptions uabd1s3_fep_st_real_partition_condition.
Print Assumptions uabd1s3_fep_st_real_transition_nonneg.
Print Assumptions uabd1s3_fep_st_real_transition_normalization.
Print Assumptions uabd1s3_fep_st_real_detailed_balance.
