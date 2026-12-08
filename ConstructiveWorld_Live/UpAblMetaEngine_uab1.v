(* ========================================================================= *)
(* Module      : UpAblMetaEngine_uab1                                        *)
(* Mission.    single-point concrete instance of the entropy-split meta      *)
(*             engine: nine interface arguments pinned, three section        *)
(*             premises computed; the five entropy-split theorems fully      *)
(*             applied and discharged (uab1_discharge_pinned_kl_entropy_eq,  *)
(*             uab1_discharge_peak_bound, uab1_discharge_split pair),        *)
(*             over the canonical anchors uab1_sum uab1_bd uab1_ent          *)
(*             uab1_kl uab1_bt_pt_one uab1_Hpinned uab1_kl_zero              *)
(*             uab1_Hkl_right uab1_Hkl_left.                                 *)
(* Source.     ConstructiveWorld_Live/UpAblMetaEngine.v lines 1195-1647,     *)
(*             carried verbatim with all fixes; no statement or proof edits. *)
(* Dependencies. modules S01_BaseRing through S15_TailFEPUp plus             *)
(*             UpReqTempDefs, UpReqEntropyDeficitTemp and                    *)
(*             UpReqEntropyMonoSplit of this development.                    *)
(* Constructivity. every printed anchor is axiom-free: Print Assumptions on  *)
(*             the ten output faces reads Closed under the global context.   *)
(* Build.      rocq c -native-compiler no -q with the development root       *)
(*             mapped empty, under the thermal-guard wrapper; .vo magic      *)
(*             436f7121 000160bc and extraction probe Obj.magic 0/0.         *)
(* Custodian.  recorded in the dispatch ledger of the decomposition run;     *)
(*             identity is kept out of the source per the comment gate.      *)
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
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import UpReqEntropyMonoSplit.

(* ---- single-point concrete instance: nine interface arguments pinned, three section premises computed; the five entropy-split theorems fully applied ---- *)

Definition uab1_sum : (unit -> Real) -> Real :=
  fun f : unit -> Real => f tt.

Definition uab1_sumpos
  : forall f : unit -> Real,
      (forall s : unit, real_lt real_zero (f s)) ->
      real_lt real_zero (uab1_sum f) :=
  fun (f : unit -> Real)
      (Hf : forall s : unit, real_lt real_zero (f s)) => Hf tt.

Definition uab1_ext : forall f g : unit -> Real,
    (forall s : unit, real_eq (f s) (g s)) ->
    real_eq (uab1_sum f) (uab1_sum g) :=
  fun (f g : unit -> Real)
      (H : forall s : unit, real_eq (f s) (g s)) => H tt.

Definition uab1_le : forall f g : unit -> Real,
    (forall s : unit, real_le (f s) (g s)) ->
    real_le (uab1_sum f) (uab1_sum g) :=
  fun (f g : unit -> Real)
      (H : forall s : unit, real_le (f s) (g s)) => H tt.

Definition uab1_linear : forall (a : Real) (f : unit -> Real),
    real_eq (uab1_sum (fun s : unit => real_mult a (f s)))
            (real_mult a (uab1_sum f)) :=
  fun (a : Real) (f : unit -> Real) => real_eq_refl (real_mult a (f tt)).

Definition uab1_add : forall f g : unit -> Real,
    real_eq (uab1_sum (fun s : unit => real_plus (f s) (g s)))
            (real_plus (uab1_sum f) (uab1_sum g)) :=
  fun (f g : unit -> Real) => real_eq_refl (real_plus (f tt) (g tt)).

Definition uab1_T_star : Real := real_one.
Definition uab1_T_star_pos : real_lt real_zero uab1_T_star := real_lt_zero_one.
Definition uab1_energy : unit -> Real := fun _ : unit => real_one.

Definition uab1_bd (u : Real) (Hu : real_lt real_zero u) : unit -> Real :=
  real_boltzmann_dist_temp unit uab1_sum uab1_sumpos u Hu uab1_energy.

Definition uab1_bd_pos (u : Real) (Hu : real_lt real_zero u)
  : forall s : unit, real_lt real_zero (uab1_bd u Hu s) :=
  real_boltzmann_dist_temp_pos unit uab1_sum uab1_sumpos u Hu uab1_energy.

Definition uab1_ent (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_entropy_dist unit uab1_sum (uab1_bd u Hu) (uab1_bd_pos u Hu).

Definition uab1_kl (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_KL_temp unit uab1_sum uab1_sumpos uab1_T_star uab1_T_star_pos uab1_energy
               (uab1_bd u Hu) (uab1_bd_pos u Hu).

Lemma uab1_mult_one_l : forall x : Real,
  real_eq (real_mult real_one x) x.
Proof.
  intro x. exact (real_eq_trans _ _ _ (real_mult_comm real_one x) (real_mult_one x)).
Qed.

Lemma uab1_plus_zero_l : forall x : Real,
  real_eq (real_plus real_zero x) x.
Proof.
  intro x. exact (real_eq_trans _ _ _ (real_plus_comm real_zero x) (real_plus_zero x)).
Qed.

Lemma uab1_bt_pt_one : forall (t : Real) (Ht : real_lt real_zero t),
  real_eq (uab1_bd t Ht tt) real_one.
Proof.
  intros t Ht.
  pose proof
    (real_inv_pos_correct
       (real_Z_temp unit uab1_sum t Ht uab1_energy)
       (real_Z_temp_pos unit uab1_sum uab1_sumpos
          t Ht uab1_energy)) as Hinv.
  assert (Hswap : real_eq (uab1_bd t Ht tt)
                    (real_mult
                       (real_boltzmann_factor_temp unit t Ht uab1_energy tt)
                       (real_inv_pos
                          (real_Z_temp unit uab1_sum t Ht uab1_energy)
                          (real_Z_temp_pos unit uab1_sum uab1_sumpos
                             t Ht uab1_energy)))).
  { exact (real_mult_comm
             (real_inv_pos
                (real_Z_temp unit uab1_sum t Ht uab1_energy)
                (real_Z_temp_pos unit uab1_sum uab1_sumpos
                   t Ht uab1_energy))
             (real_boltzmann_factor_temp unit t Ht uab1_energy tt)). }
  exact (real_eq_trans (uab1_bd t Ht tt)
           (real_mult
              (real_boltzmann_factor_temp unit t Ht uab1_energy tt)
              (real_inv_pos
                 (real_Z_temp unit uab1_sum t Ht uab1_energy)
                 (real_Z_temp_pos unit uab1_sum uab1_sumpos
                    t Ht uab1_energy)))
           real_one Hswap Hinv).
Qed.

Lemma uab1_Hpinned :
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq
      (uab1_sum
         (fun s : unit =>
            real_mult (uab1_bd u Hu s) (uab1_energy s)))
      (real_energy_exp_temp unit uab1_sum uab1_sumpos
         uab1_T_star uab1_T_star_pos uab1_energy).
Proof.
  intros u Hu.
  apply (real_eq_trans
           (uab1_sum
              (fun s : unit =>
                 real_mult (uab1_bd u Hu s) (uab1_energy s)))
           (uab1_bd u Hu tt)
           (real_energy_exp_temp unit uab1_sum uab1_sumpos
              uab1_T_star uab1_T_star_pos uab1_energy)).
  - exact (real_mult_one (uab1_bd u Hu tt)).
  - exact (real_eq_trans
             (uab1_bd u Hu tt)
             real_one
             (real_energy_exp_temp unit uab1_sum uab1_sumpos
                uab1_T_star uab1_T_star_pos uab1_energy)
             (uab1_bt_pt_one u Hu)
             (real_eq_sym
                (real_energy_exp_temp unit uab1_sum uab1_sumpos
                   uab1_T_star uab1_T_star_pos uab1_energy)
                real_one
                (real_eq_trans
                   (real_energy_exp_temp unit uab1_sum uab1_sumpos
                      uab1_T_star uab1_T_star_pos uab1_energy)
                   (uab1_bd uab1_T_star uab1_T_star_pos tt)
                   real_one
                   (real_mult_one (uab1_bd uab1_T_star uab1_T_star_pos tt))
                   (uab1_bt_pt_one uab1_T_star uab1_T_star_pos)))).
Qed.

Lemma uab1_kl_zero : forall (u : Real) (Hu : real_lt real_zero u),
  real_eq (uab1_kl u Hu) real_zero.
Proof.
  intros u Hu.
  assert (Hlu : real_eq
             (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
             real_zero).
  { exact (real_eq_trans
             (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
             (real_log real_one real_lt_zero_one)
             real_zero
             (real_log_wd
                (uab1_bd u Hu tt) real_one
                (uab1_bd_pos u Hu tt) real_lt_zero_one
                (uab1_bt_pt_one u Hu))
             (real_log_one real_lt_zero_one)). }
  assert (Hl1 : real_eq
             (real_log (uab1_bd uab1_T_star uab1_T_star_pos tt)
                       (uab1_bd_pos uab1_T_star uab1_T_star_pos tt))
             real_zero).
  { exact (real_eq_trans
             (real_log (uab1_bd uab1_T_star uab1_T_star_pos tt)
                       (uab1_bd_pos uab1_T_star uab1_T_star_pos tt))
             (real_log real_one real_lt_zero_one)
             real_zero
             (real_log_wd
                (uab1_bd uab1_T_star uab1_T_star_pos tt) real_one
                (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)
                real_lt_zero_one
                (uab1_bt_pt_one uab1_T_star uab1_T_star_pos))
             (real_log_one real_lt_zero_one)). }
  apply (real_eq_trans
           (uab1_kl u Hu)
           (real_mult
              (uab1_bd u Hu tt)
              (real_plus
                 (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                 (real_opp
                    (real_log
                       (uab1_bd uab1_T_star uab1_T_star_pos tt)
                       (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)))))
           real_zero).
  - exact (real_eq_refl
             (real_mult
                (uab1_bd u Hu tt)
                (real_plus
                   (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                   (real_opp
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)))))).
  - exact (real_eq_trans
             (real_mult
                (uab1_bd u Hu tt)
                (real_plus
                   (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                   (real_opp
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)))))
             (real_mult real_one (real_plus real_zero (real_opp real_zero)))
             real_zero
             (RealSetoid.real_eq_mult_compat_adapt
                (uab1_bd u Hu tt) real_one
                (real_plus
                   (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                   (real_opp
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt))))
                (real_plus real_zero (real_opp real_zero))
                (uab1_bt_pt_one u Hu)
                (RealSetoid.real_eq_plus_compat_adapt
                   (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                   real_zero
                   (real_opp
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)))
                   (real_opp real_zero)
                   Hlu
                   (RealSetoid.real_eq_opp_compat
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt))
                      real_zero
                      Hl1)))
             (real_eq_trans
                (real_mult real_one (real_plus real_zero (real_opp real_zero)))
                (real_mult real_one real_zero)
                real_zero
                (RealSetoid.real_eq_mult_compat_adapt
                   real_one real_one
                   (real_plus real_zero (real_opp real_zero))
                   real_zero
                   (real_eq_refl real_one)
                   (real_plus_opp real_zero))
                (uab1_mult_one_l real_zero))).
Qed.

Lemma uab1_Hkl_right :
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le uab1_T_star u -> real_le u v ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus
           (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
           eps).
Proof.
  intros u v Hu Hv _ _ eps Heps.
  pose proof (uab1_kl_zero v Hv) as Hv0.
  pose proof (uab1_kl_zero u Hu) as Hu0.
  assert (Hdiff : real_eq
                    (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                    real_zero).
  { exact (RealSetoid.real_eq_plus_compat_adapt
             (uab1_kl v Hv) real_zero
             (real_opp (uab1_kl u Hu)) (real_opp real_zero)
             Hv0
             (RealSetoid.real_eq_opp_compat (uab1_kl u Hu) real_zero Hu0)). }
  assert (Hsum : real_eq
                   (real_plus
                      (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                      eps)
                   eps).
  { exact (real_eq_trans
             (real_plus
                (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                eps)
             (real_plus real_zero eps)
             eps
             (RealSetoid.real_eq_plus_compat_adapt
                (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                real_zero
                eps eps
                Hdiff
                (real_eq_refl eps))
             (uab1_plus_zero_l eps)). }
  exact (inl
           (RealSetoid.real_lt_compat
              real_zero real_zero
              eps
              (real_plus
                 (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                 eps)
              (real_eq_refl real_zero)
              (real_eq_sym
                 (real_plus
                    (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                    eps)
                 eps
                 Hsum)
              Heps)).
Qed.

Lemma uab1_Hkl_left :
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le u v -> real_le v uab1_T_star ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus
           (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
           eps).
Proof.
  intros u v Hu Hv _ _ eps Heps.
  pose proof (uab1_kl_zero u Hu) as Hu0.
  pose proof (uab1_kl_zero v Hv) as Hv0.
  assert (Hdiff : real_eq
                    (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                    real_zero).
  { exact (RealSetoid.real_eq_plus_compat_adapt
             (uab1_kl u Hu) real_zero
             (real_opp (uab1_kl v Hv)) (real_opp real_zero)
             Hu0
             (RealSetoid.real_eq_opp_compat (uab1_kl v Hv) real_zero Hv0)). }
  assert (Hsum : real_eq
                   (real_plus
                      (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                      eps)
                   eps).
  { exact (real_eq_trans
             (real_plus
                (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                eps)
             (real_plus real_zero eps)
             eps
             (RealSetoid.real_eq_plus_compat_adapt
                (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                real_zero
                eps eps
                Hdiff
                (real_eq_refl eps))
             (uab1_plus_zero_l eps)). }
  exact (inl
           (RealSetoid.real_lt_compat
              real_zero real_zero
              eps
              (real_plus
                 (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                 eps)
              (real_eq_refl real_zero)
              (real_eq_sym
                 (real_plus
                    (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                    eps)
                 eps
                 Hsum)
              Heps)).
Qed.

Theorem uab1_discharge_pinned_kl_entropy_eq :
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq (real_plus (uab1_kl u Hu) (uab1_ent u Hu))
            (uab1_ent uab1_T_star uab1_T_star_pos).
Proof.
  intros u Hu.
  exact (ems_pinned_kl_entropy_eq
           unit uab1_sum uab1_sumpos
           uab1_ext uab1_linear uab1_add
           uab1_T_star uab1_T_star_pos uab1_energy
           uab1_Hpinned u Hu).
Qed.

Theorem uab1_discharge_antitone_above :
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le uab1_T_star u -> real_le u v ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le (uab1_ent v Hv) (real_plus (uab1_ent u Hu) eps).
Proof.
  intros u v Hu Hv Htu Huv eps Heps.
  exact (snd
           (ems_entropy_split_at_peak
              unit uab1_sum uab1_sumpos
              uab1_ext uab1_linear uab1_add
              uab1_T_star uab1_T_star_pos uab1_energy
              uab1_Hpinned uab1_Hkl_right uab1_Hkl_left)
           u v Hu Hv Htu Huv eps Heps).
Qed.

Theorem uab1_discharge_mono_below :
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le u v -> real_le v uab1_T_star ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le (uab1_ent u Hu) (real_plus (uab1_ent v Hv) eps).
Proof.
  intros u v Hu Hv Huv Hvt eps Heps.
  exact (fst
           (ems_entropy_split_at_peak
              unit uab1_sum uab1_sumpos
              uab1_ext uab1_linear uab1_add
              uab1_T_star uab1_T_star_pos uab1_energy
              uab1_Hpinned uab1_Hkl_right uab1_Hkl_left)
           u v Hu Hv Huv Hvt eps Heps).
Qed.

Theorem uab1_discharge_peak_bound :
  forall (u : Real) (Hu : real_lt real_zero u),
    forall eps : Real,
      real_lt real_zero eps ->
      real_le (uab1_ent u Hu)
              (real_plus (uab1_ent uab1_T_star uab1_T_star_pos) eps).
Proof.
  intros u Hu eps Heps.
  exact (ems_entropy_peak_bound_above
           unit uab1_sum uab1_sumpos
           uab1_ext uab1_le uab1_linear uab1_add
           uab1_T_star uab1_T_star_pos uab1_energy
           uab1_Hpinned
           u Hu eps Heps).
Qed.

Theorem uab1_discharge_split :
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le u v -> real_le v uab1_T_star ->
     forall eps : Real,
       real_lt real_zero eps ->
       real_le (uab1_ent u Hu) (real_plus (uab1_ent v Hv) eps)) *
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le uab1_T_star u -> real_le u v ->
     forall eps : Real,
       real_lt real_zero eps ->
       real_le (uab1_ent v Hv) (real_plus (uab1_ent u Hu) eps)).
Proof.
  split.
  - exact uab1_discharge_mono_below.
  - exact uab1_discharge_antitone_above.
Qed.

Print Assumptions uab1_bt_pt_one.
Print Assumptions uab1_Hpinned.
Print Assumptions uab1_kl_zero.
Print Assumptions uab1_Hkl_right.
Print Assumptions uab1_Hkl_left.
Print Assumptions uab1_discharge_pinned_kl_entropy_eq.
Print Assumptions uab1_discharge_antitone_above.
Print Assumptions uab1_discharge_mono_below.
Print Assumptions uab1_discharge_peak_bound.
Print Assumptions uab1_discharge_split.
