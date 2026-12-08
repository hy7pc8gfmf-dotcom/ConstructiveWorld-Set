(* ========================================================================= *)
(* Module   : G12_ZPosFam                                                    *)
(* Mission. Positivity of the finite Boltzmann partition sum: Z is a finite  *)
(*            sum of strictly positive exponential terms, hence positive;    *)
(*            the Boltzmann weights and softmax distributions built on Z are *)
(*            positive, and the normalized policy distributions sum to one;  *)
(*            the Gibbs partition function is identified definitionally.     *)
(* Dependencies. S01_BaseRing through S15_TailFEPUp, UpReqAlgebra, UpReqSumD,*)
(*            UpSigMigrate, UpSigMigrate2, UpReqAlign, UpReqAlign2,          *)
(*            UpReqAlignRestA, UpReqDpoLoss, UpReqAttnIter, UpReqAttnGibbs,  *)
(*            G13_EvictFam; Stdlib List.                                     *)
(* References. Faces re-carried from the same-named library source onto this *)
(*            tree's unparameterized interface class (carrier R := Real).    *)
(* Constructivity. All statement faces are Set-sorted and extractable; the   *)
(*            predicate positions carry the Set-valued real_lt/real_eq of   *)
(*            the interface; no Prop-sorted statement and no Prop component  *)
(*            in any Set carrier; no Q-domain faces. Every lemma proof ends  *)
(*            in Defined (no pure Prop bridge, hence no Qed); the nonempty   *)
(*            premise is eliminated constructively; the eviction face        *)
(*            carries the interface sum strict-positivity slot as an         *)
(*            explicit premise (the interface sum fields carry no            *)
(*            nonemptiness information). No external axioms; closed under    *)
(*            the global context.                                            *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" G12_ZPosFam.v      *)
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
Require Import UpReqAlgebra.
Require Import UpReqSumD.
Require Import UpSigMigrate.
Require Import UpSigMigrate2.
Require Import UpReqAlign.
Require Import UpReqAlign2.
Require Import UpReqAlignRestA.
Require Import UpReqDpoLoss.
Require Import UpReqAttnIter.
Require Import UpReqAttnGibbs.
Require Import G13_EvictFam.
From Stdlib Require Import List.
Import ListNotations.
Import RealInterfaceEnhancedMod.

(* The interface class of this tree is unparameterized (the zero-argument
   Class RealInterfaceEnhancedSetoid of the RealInterfaceEnhancedMod module,
   fields resolved through the global Real instance); the carrier is bound by
   the notation below, following the landed siblings of this tree. *)
Notation R := Real.

(* ===== Part 1. Partition-sum positivity over a finite enumeration ===== *)
Section ZPosDischarge.

Variable S : Set.
Variable enum : list S.
Variable base_loss : S -> R.
Variable beta : R.
Variable beta_pos : real_lt zero beta.

Lemma zposd_boltz_factor_pos : forall s : S,
  real_lt zero (exp_neg (mult (inv_pos beta beta_pos) (base_loss s))).
Proof.
  intro s. exact (exp_neg_pos (mult (inv_pos beta beta_pos) (base_loss s))).
Defined.

Definition zposd_Z : R :=
  sumd_sumf S enum
    (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))).

Lemma zposd_Z_pos : Not (enum = nil) -> real_lt zero zposd_Z.
Proof.
  intro Hne.
  unfold zposd_Z, sumd_sumf.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x)
             (plus ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) l0))
             ((fun s : S => exp_neg_pos (mult (inv_pos beta beta_pos) (base_loss s))) x)
             (le_id_l ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x)
                (plus ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) zero)
                (plus ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) l0))
                (req_sym (plus ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) zero) ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x)
                   (plus_zero ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x)))
                (le_plus_compat ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) zero
                   (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) l0)
                   (le_refl ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x))
                   (Hnn (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) (fun s : S => exp_neg_pos (mult (inv_pos beta beta_pos) (base_loss s))) l0)))).

Defined.

Lemma zposd_Z_pos_of_partition : forall Z : R,
  real_eq Z (sumd_sumf S enum
          (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s)))) ->
  Not (enum = nil) -> real_lt zero Z.
Proof.
  intros Z Hcond Hne.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  assert (Hkey : real_lt zero (@sumd_sumf S enum (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))))).
  { unfold sumd_sumf. destruct enum as [| x l0].
    - destruct (Hne eq_refl).
      - exact (lt_le_trans zero ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x)
             (plus ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) l0))
             ((fun s : S => exp_neg_pos (mult (inv_pos beta beta_pos) (base_loss s))) x)
             (le_id_l ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x)
                (plus ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) zero)
                (plus ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) l0))
                (req_sym (plus ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) zero) ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x)
                   (plus_zero ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x)))
                (le_plus_compat ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x) zero
                   (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) l0)
                   (le_refl ((fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) x))
                   (Hnn (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s))) (fun s : S => exp_neg_pos (mult (inv_pos beta beta_pos) (base_loss s))) l0)))).
  }
  exact (req_lt_compat zero zero
           (@sumd_sumf S enum (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s)))) Z
           (req_refl zero)
           (req_sym Z (@sumd_sumf S enum (fun s : S => exp_neg (mult (inv_pos beta beta_pos) (base_loss s)))) Hcond)
           Hkey).
Defined.

Definition zposd_boltzmann_dist (Hne : Not (enum = nil)) (s : S) : R :=
  mult (inv_pos zposd_Z (zposd_Z_pos Hne))
       (exp_neg (mult (inv_pos beta beta_pos) (base_loss s))).

Lemma zposd_boltzmann_dist_pos : forall (Hne : Not (enum = nil)) (s : S),
  real_lt zero (zposd_boltzmann_dist Hne s).
Proof.
  intros Hne s. unfold zposd_boltzmann_dist.
  exact (mult_positive (inv_pos zposd_Z (zposd_Z_pos Hne))
           (exp_neg (mult (inv_pos beta beta_pos) (base_loss s)))
           (inv_pos_pos zposd_Z (zposd_Z_pos Hne))
           (zposd_boltz_factor_pos s)).
Defined.

Definition zposd_Z_temp (t : R) (Ht : real_lt zero t) : R :=
  sumd_sumf S enum
    (fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))).

Lemma zposd_Z_temp_pos : forall (t : R) (Ht : real_lt zero t),
  Not (enum = nil) -> real_lt zero (zposd_Z_temp t Ht).
Proof.
  intros t Ht Hne.
  unfold zposd_Z_temp, sumd_sumf.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x)
             (plus ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) l0))
             ((fun s : S => exp_neg_pos (mult (inv_pos t Ht) (base_loss s))) x)
             (le_id_l ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x)
                (plus ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x) zero)
                (plus ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) l0))
                (req_sym (plus ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x) zero) ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x)
                   (plus_zero ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x)))
                (le_plus_compat ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x) ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x) zero
                   (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) l0)
                   (le_refl ((fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) x))
                   (Hnn (fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s))) (fun s : S => exp_neg_pos (mult (inv_pos t Ht) (base_loss s))) l0)))).

Defined.

Definition zposd_boltzmann_dist_temp (t : R) (Ht : real_lt zero t)
           (Hne : Not (enum = nil)) (s : S) : R :=
  mult (inv_pos (zposd_Z_temp t Ht) (zposd_Z_temp_pos t Ht Hne))
       (exp_neg (mult (inv_pos t Ht) (base_loss s))).

Lemma zposd_boltzmann_dist_temp_pos :
  forall (t : R) (Ht : real_lt zero t) (Hne : Not (enum = nil)) (s : S),
  real_lt zero (zposd_boltzmann_dist_temp t Ht Hne s).
Proof.
  intros t Ht Hne s. unfold zposd_boltzmann_dist_temp.
  exact (mult_positive (inv_pos (zposd_Z_temp t Ht) (zposd_Z_temp_pos t Ht Hne))
           (exp_neg (mult (inv_pos t Ht) (base_loss s)))
           (inv_pos_pos (zposd_Z_temp t Ht) (zposd_Z_temp_pos t Ht Hne))
           (exp_neg_pos (mult (inv_pos t Ht) (base_loss s)))).
Defined.

Definition zposd_partition :
  real_eq zposd_Z (sumd_sumf S enum
                 (fun s : S =>
                    exp_neg (mult (inv_pos beta beta_pos) (base_loss s)))) :=
  req_refl (sumd_sumf S enum
             (fun s : S =>
                exp_neg (mult (inv_pos beta beta_pos) (base_loss s)))).

End ZPosDischarge.

Lemma zauto_mirror_point_setoid :
  forall (S : Type)
         (D : R) (D_pos : real_lt zero D) (energy z : S -> R),
  real_eq (inv_pos D D_pos) one ->
  (forall s : S, real_eq (energy s) (opp (z s))) ->
  forall s : S,
  real_eq (@boltzmann_factor_setoid S D D_pos energy s)
      (@exp_pos_fn_setoid (z s)).
Proof.
  intros S D D_pos energy z HD Henergy s.
  exact (exp_neg_req_compat_setoid
           (mult (inv_pos D D_pos) (energy s)) (opp (z s))
           (req_trans (mult (inv_pos D D_pos) (energy s)) (energy s) (opp (z s))
              (req_trans (mult (inv_pos D D_pos) (energy s))
                             (mult one (energy s)) (energy s)
                 (req_mult_compat (inv_pos D D_pos) one (energy s) (energy s)
                    HD (req_refl (energy s)))
                 (req_trans (mult one (energy s)) (mult (energy s) one) (energy s)
                    (mult_comm one (energy s))
                    (mult_one (energy s))))
              (Henergy s))).
Defined.

Lemma zauto_Z_eq_setoid :
  forall (S : Type)
         (sum_req_over_S : (S -> R) -> R)
         (sum_req_ext : forall f g : S -> R,
            (forall s : S, real_eq (f s) (g s)) -> real_eq (sum_req_over_S f) (sum_req_over_S g))
         (D : R) (D_pos : real_lt zero D) (energy z : S -> R),
  real_eq (inv_pos D D_pos) one ->
  (forall s : S, real_eq (energy s) (opp (z s))) ->
  real_eq (@partition_function_setoid S sum_req_over_S z)
      (@Z_thermo_setoid S sum_req_over_S D D_pos energy).
Proof.
  intros S sum_req_over_S sum_req_ext D D_pos energy z HD Henergy.
  exact (sum_req_ext (fun s : S => exp_neg (opp (z s)))
                     (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s)))
                     (fun s : S =>
                        req_sym (exp_neg (mult (inv_pos D D_pos) (energy s)))
                          (exp_neg (opp (z s)))
                          (zauto_mirror_point_setoid S D D_pos energy z
                                                     HD Henergy s))).
Defined.

Lemma zauto_attention_is_gibbs_noZ_setoid :
  forall (S : Type)
         (sum_req_over_S : (S -> R) -> R)
         (sum_req_ext : forall f g : S -> R,
            (forall s : S, real_eq (f s) (g s)) -> real_eq (sum_req_over_S f) (sum_req_over_S g))
         (sum_pos_preserved_req : forall f : S -> R,
            (forall s : S, real_lt zero (f s)) -> real_lt zero (sum_req_over_S f))
         (D : R) (D_pos : real_lt zero D) (energy z : S -> R)
         (Z_thermo_pos : real_lt zero (@Z_thermo_setoid S sum_req_over_S D D_pos energy)),
  real_eq (inv_pos D D_pos) one ->
  (forall s : S, real_eq (energy s) (opp (z s))) ->
  forall s : S,
  real_eq (@softmax_setoid S sum_req_over_S sum_pos_preserved_req z s)
      (@boltzmann_dist_attn_setoid S sum_req_over_S D D_pos energy
                                   Z_thermo_pos s).
Proof.
  intros S sum_req_over_S sum_req_ext sum_pos_preserved_req
         D D_pos energy z Z_thermo_pos HD Henergy s.
  exact (@attention_is_gibbs_setoid S sum_req_over_S sum_pos_preserved_req
           D D_pos energy z Z_thermo_pos HD Henergy
           (req_sym (@partition_function_setoid S sum_req_over_S z)
                     (@Z_thermo_setoid S sum_req_over_S D D_pos energy)
                     (zauto_Z_eq_setoid S sum_req_over_S sum_req_ext
                                        D D_pos energy z HD Henergy)) s).
Defined.

Lemma zauto_mirror_point_temp :
  forall (S : Set)
         (T : R) (T_pos : real_lt zero T) (D : R) (D_pos : real_lt zero D)
         (energy z : S -> R),
  real_eq (inv_pos T T_pos) (inv_pos D D_pos) ->
  (forall s : S, real_eq (energy s) (opp (z s))) ->
  forall s : S,
  real_eq (UpSigMigrate.sigm_boltzmann_factor S D D_pos energy s)
      (exp_neg (opp (mult (inv_pos T T_pos) (z s)))).
Proof.
  intros S T T_pos D D_pos energy z HD Henergy s.
  exact (exp_neg_req_compat_setoid
           (mult (inv_pos D D_pos) (energy s)) (opp (mult (inv_pos T T_pos) (z s)))
           (req_trans (mult (inv_pos D D_pos) (energy s))
                       (opp (mult (inv_pos D D_pos) (z s)))
                       (opp (mult (inv_pos T T_pos) (z s)))
              (req_trans (mult (inv_pos D D_pos) (energy s))
                          (mult (inv_pos D D_pos) (opp (z s)))
                          (opp (mult (inv_pos D D_pos) (z s)))
                 (req_mult_compat (inv_pos D D_pos) (inv_pos D D_pos)
                                   (energy s) (opp (z s))
                    (req_refl (inv_pos D D_pos)) (Henergy s))
                 (UpSigMigrate.req_mult_opp_l (inv_pos D D_pos) (z s)))
              (req_opp_compat (mult (inv_pos D D_pos) (z s))
                               (mult (inv_pos T T_pos) (z s))
                 (req_mult_compat (inv_pos D D_pos) (inv_pos T T_pos)
                                   (z s) (z s)
                    (req_sym (inv_pos T T_pos) (inv_pos D D_pos) HD)
                    (req_refl (z s)))))).
Defined.

Lemma zauto_Z_eq_temp :
  forall (S : Set)
         (sumf : (S -> R) -> R)
         (sumf_req_ext : forall f g : S -> R,
            (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g))
         (T : R) (T_pos : real_lt zero T) (D : R) (D_pos : real_lt zero D)
         (energy z : S -> R),
  real_eq (inv_pos T T_pos) (inv_pos D D_pos) ->
  (forall s : S, real_eq (energy s) (opp (z s))) ->
  real_eq (UpSigMigrate.sigm_partition_function_temp S sumf T T_pos z)
      (UpSigMigrate.sigm_Z_thermo S sumf D D_pos energy).
Proof.
  intros S sumf sumf_req_ext T T_pos D D_pos energy z HD Henergy.
  exact (sumf_req_ext (fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s))))
                      (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s)))
                      (fun s : S =>
                         req_sym (exp_neg (mult (inv_pos D D_pos) (energy s)))
                           (exp_neg (opp (mult (inv_pos T T_pos) (z s))))
                           (zauto_mirror_point_temp S T T_pos D D_pos energy z
                                                    HD Henergy s))).
Defined.

Lemma zauto_attention_is_gibbs_temp_noZ :
  forall (S : Set)
         (sumf : (S -> R) -> R)
         (sumf_req_ext : forall f g : S -> R,
            (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g))
         (T : R) (T_pos : real_lt zero T) (D : R) (D_pos : real_lt zero D)
         (energy z : S -> R)
         (partition_function_temp_pos :
            real_lt zero (UpSigMigrate.sigm_partition_function_temp S sumf T T_pos z))
         (Z_thermo_pos : real_lt zero (UpSigMigrate.sigm_Z_thermo S sumf D D_pos energy)),
  real_eq (inv_pos T T_pos) (inv_pos D D_pos) ->
  (forall s : S, real_eq (energy s) (opp (z s))) ->
  forall s : S,
  real_eq (UpSigMigrate.sigm_softmax_temp S sumf T T_pos z
                                partition_function_temp_pos s)
      (UpSigMigrate.sigm_boltzmann_dist_attn S sumf D D_pos energy Z_thermo_pos s).
Proof.
  intros S sumf sumf_req_ext T T_pos D D_pos energy z
         partition_function_temp_pos Z_thermo_pos HD Henergy s.
  exact (UpSigMigrate.req_attention_is_gibbs_temp S sumf
           (exp_neg_req_compat_setoid)
           T T_pos D D_pos energy z partition_function_temp_pos Z_thermo_pos
           HD Henergy
           (req_sym (UpSigMigrate.sigm_partition_function_temp S sumf T T_pos z)
                     (UpSigMigrate.sigm_Z_thermo S sumf D D_pos energy)
                     (zauto_Z_eq_temp S sumf sumf_req_ext T T_pos D D_pos
                                      energy z HD Henergy)) s).
Defined.

(* ===== Part 2. Gibbs partition identification in three carrier forms ===== *)
Section ZAutoId.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.

Let R := @S01_BaseRing.R RI.
Let S := @S RI SS.
Let zero := @S01_BaseRing.zero RI.
Let one := @S01_BaseRing.one RI.
Let mult := @S01_BaseRing.mult RI.
Let opp := @S01_BaseRing.opp RI.
Let lt := @S01_BaseRing.lt RI.
Let inv_pos := @S01_BaseRing.inv_pos RI.
Let exp_neg := @S01_BaseRing.exp_neg RI.
Let sum_over_S := @sum_over_S RI SS SO.

Variable D : R.
Variable D_pos : lt zero D.
Variable energy : S -> R.
Variable z : S -> R.

Definition zauto_id_boltzmann_factor (s : S) : R :=
  exp_neg (mult (inv_pos D D_pos) (energy s)).

Definition zauto_id_Z_thermo : R :=
  sum_over_S zauto_id_boltzmann_factor.

Definition zauto_id_exp_pos (x : R) : R := exp_neg (opp x).

Definition zauto_id_partition : R :=
  sum_over_S (fun s : S => zauto_id_exp_pos (z s)).

Lemma zauto_id_mirror :
  Id (inv_pos D D_pos) one ->
  (forall s : S, Id (energy s) (opp (z s))) ->
  forall s : S,
  Id (zauto_id_boltzmann_factor s) (zauto_id_exp_pos (z s)).
Proof.
  intros HD Henergy s.
  exact (id_cong (fun x : R => exp_neg x)
           (id_trans
              (id_trans (id_cong (fun x : R => mult x (energy s)) HD)
                        (id_trans (@S01_BaseRing.mult_comm RI one (energy s))
                                  (@S01_BaseRing.mult_one RI (energy s))))
              (Henergy s))).
Defined.

Lemma zauto_id_Z_eq :
  Id (inv_pos D D_pos) one ->
  (forall s : S, Id (energy s) (opp (z s))) ->
  Id zauto_id_partition zauto_id_Z_thermo.
Proof.
  intros HD Henergy.
  exact (@sum_over_S_ext RI SS SO (fun s : S => zauto_id_exp_pos (z s))
                         zauto_id_boltzmann_factor
                         (fun s : S => id_sym (zauto_id_mirror HD Henergy s))).
Defined.

End ZAutoId.

(* ===== Part 3. Slot instances for the Gibbs-pilot signature carriers ===== *)
Definition zpi1_partition_condition
           (S : Set) (enum : list S) (base_loss : S -> R)
           (D : R) (D_pos : real_lt zero D) :
  real_eq (@zposd_Z S enum base_loss D D_pos)
      (@sumd_sumf S enum
         (fun s : S => exp_neg (mult (inv_pos D D_pos) (base_loss s)))) :=
  @zposd_partition S enum base_loss D D_pos.

Lemma zpi1_Z_pos
      (S : Set) (enum : list S) (base_loss : S -> R)
      (D : R) (D_pos : real_lt zero D) (Hne : Not (enum = nil)) :
  real_lt zero (@zposd_Z S enum base_loss D D_pos).
Proof.
  exact (@zposd_Z_pos S enum base_loss D D_pos Hne).
Defined.

Definition zpi1_boltzmann_dist
           (S : Set) (enum : list S) (base_loss : S -> R)
           (D : R) (D_pos : real_lt zero D) (Hne : Not (enum = nil)) : S -> R :=
  @zposd_boltzmann_dist S enum base_loss D D_pos Hne.

Lemma zpi1_req_boltzmann_positive
      (S : Set) (enum : list S) (base_loss : S -> R)
      (D : R) (D_pos : real_lt zero D) (Hne : Not (enum = nil)) :
  (@UpSigMigrate.sigm_positive_dist S
     (@UpSigMigrate.sigm_boltzmann_dist S base_loss D D_pos
        (@zposd_Z S enum base_loss D D_pos)
        (@zposd_Z_pos S enum base_loss D D_pos Hne))).
Proof.
  exact (@UpSigMigrate.req_boltzmann_positive S base_loss D D_pos
           (@zposd_Z S enum base_loss D D_pos)
           (@zposd_Z_pos S enum base_loss D D_pos Hne)).
Defined.

Definition zpi2_partition_condition
           (S : Set) (enum : list S) (base_loss : S -> R)
           (D : R) (D_pos : real_lt zero D) :
  real_eq (@zposd_Z S enum base_loss D D_pos)
      (@sumd_sumf S enum
         (fun s : S => exp_neg (mult (inv_pos D D_pos) (base_loss s)))) :=
  @zposd_partition S enum base_loss D D_pos.

Lemma zpi2_Z_pos
      (S : Set) (enum : list S) (base_loss : S -> R)
      (D : R) (D_pos : real_lt zero D) (Hne : Not (enum = nil)) :
  real_lt zero (@zposd_Z S enum base_loss D D_pos).
Proof.
  exact (@zposd_Z_pos S enum base_loss D D_pos Hne).
Defined.

Definition zpi2_boltzmann_dist_m2
           (S : Set) (enum : list S) (base_loss : S -> R)
           (D : R) (D_pos : real_lt zero D) (Hne : Not (enum = nil)) : S -> R :=
  @zposd_boltzmann_dist S enum base_loss D D_pos Hne.

Lemma zpi2_req_boltzmann_positive
      (S : Set) (enum : list S) (base_loss : S -> R)
      (D : R) (D_pos : real_lt zero D) (Hne : Not (enum = nil)) :
  (@UpSigMigrate2.positive_dist_m2 S
     (@UpSigMigrate2.boltzmann_dist_m2 S base_loss D D_pos
        (@zposd_Z S enum base_loss D D_pos)
        (@zposd_Z_pos S enum base_loss D D_pos Hne))).
Proof.
  exact (@UpSigMigrate2.req_boltzmann_positive S base_loss D D_pos
           (@zposd_Z S enum base_loss D D_pos)
           (@zposd_Z_pos S enum base_loss D D_pos Hne)).
Defined.

Definition zpi3_Z_temp_spec
           (S : Set) (enum : list S) (base_loss : S -> R)
           (t : R) (Ht : real_lt zero t) :
  real_eq (@zposd_Z_temp S enum base_loss t Ht)
      (@sumd_sumf S enum
         (fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s)))) :=
  req_refl (@sumd_sumf S enum
              (fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s)))).

Lemma zpi3_tZpos
      (S : Set) (enum : list S) (base_loss : S -> R)
      (t : R) (Ht : real_lt zero t) (Hne : Not (enum = nil)) :
  real_lt zero (@zposd_Z_temp S enum base_loss t Ht).
Proof.
  exact (@zposd_Z_temp_pos S enum base_loss t Ht Hne).
Defined.

Definition zpi_fw_req_Z_temp_spec
           (S : Set) (enum : list S) (base_loss : S -> R)
           (t : R) (Ht : real_lt zero t) :
  real_eq (@zposd_Z_temp S enum base_loss t Ht)
      (@sumd_sumf S enum
         (fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s)))) :=
  req_refl (@sumd_sumf S enum
              (fun s : S => exp_neg (mult (inv_pos t Ht) (base_loss s)))).

Lemma zpi_fw_bt_pos
      (S : Set) (enum : list S) (base_loss : S -> R)
      (t : R) (Ht : real_lt zero t) (Hne : Not (enum = nil)) (s : S) :
  real_lt zero (@zposd_boltzmann_dist_temp S enum base_loss t Ht Hne s).
Proof.
  exact (@zposd_boltzmann_dist_temp_pos S enum base_loss t Ht Hne s).
Defined.

(* ===== Part 4. Positivity slot instances across alignment carriers ===== *)
Lemma zpi2_align1_Z_align_pos
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign.Z_align_req S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_align2_req2_Z_align_pos
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign2.req2_Z_align S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_resta_Z_align_pos
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign.Z_align_req S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_dpo_Z_align_pos
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign.Z_align_req S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_align3_ZAL_pos
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign2.req2_Z_align S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_u2_ZAL_pos
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign2.req2_Z_align S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_alignidreq_ZAL_pos
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign2.req2_Z_align S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_ppoplain_Zap
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign.Z_align_req S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_ppo_Zap
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign.Z_align_req S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_sigmig_Z_thermo_pos
      (S : Set) (enum : list S)
      (D : R) (D_pos : real_lt zero D) (energy : S -> R)
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpSigMigrate.sigm_Z_thermo S (@sumd_sumf S enum)
             D D_pos energy).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)
             (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) l0))
             ((fun s : S => exp_neg_pos (mult (inv_pos D D_pos) (energy s))) x)
             (le_id_l ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)
                (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) zero)
                (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) l0))
                (req_sym (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) zero) ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)
                   (plus_zero ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)))
                (le_plus_compat ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) zero
                   (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) l0)
                   (le_refl ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x))
                   (Hnn (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) (fun s : S => exp_neg_pos (mult (inv_pos D D_pos) (energy s))) l0)))).

Defined.

Section ZPosEvict.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.

Let R := @S01_BaseRing.R RI.
Let S := @S01_BaseRing.S RI SS.
Let lt := @S01_BaseRing.lt RI.
Let zero := @S01_BaseRing.zero RI.
Let mult := @S01_BaseRing.mult RI.
Let inv_pos := @S01_BaseRing.inv_pos RI.
Let exp_neg := @S01_BaseRing.exp_neg RI.
Let sum_over_S := @S01_BaseRing.sum_over_S RI SS SO.

(* The eviction partition is carried by the interface sum over the state
   space; its strict-positivity slot enters as an explicit premise, the slot
   shape the Gibbs-demonstration face takes (the interface sum fields carry
   no nonemptiness information). *)
Lemma zpi2_evict_Z_thermo_pos :
  forall (D : R) (D_pos : lt zero D) (energy : S -> R)
         (sum_strict_pos : forall f : S -> R,
            (forall s : S, lt zero (f s)) -> lt zero (sum_over_S f)),
  lt zero (@G13_EvictFam.evict_Z_thermo RI SS SO D D_pos energy).
Proof.
  intros D D_pos energy sum_strict_pos.
  exact (sum_strict_pos
           (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s)))
           (fun s : S => @S01_BaseRing.exp_neg_pos RI
                           (mult (inv_pos D D_pos) (energy s)))).
Defined.

End ZPosEvict.

Lemma zpi2_iter_Z_thermo_i_pos
      (S : Set) (enum : list S)
      (D : R) (D_pos : real_lt zero D) (energy : S -> R)
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAttnIter.Z_thermo_i S (@sumd_sumf S enum)
             D D_pos energy).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)
             (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) l0))
             ((fun s : S => exp_neg_pos (mult (inv_pos D D_pos) (energy s))) x)
             (le_id_l ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)
                (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) zero)
                (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) l0))
                (req_sym (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) zero) ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)
                   (plus_zero ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)))
                (le_plus_compat ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) zero
                   (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) l0)
                   (le_refl ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x))
                   (Hnn (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) (fun s : S => exp_neg_pos (mult (inv_pos D D_pos) (energy s))) l0)))).

Defined.

Lemma zpi2_gibbs_Z_thermo_r_pos
      (S : Set) (enum : list S)
      (D : R) (D_pos : real_lt zero D) (energy : S -> R)
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAttnGibbs.Z_thermo_r S (@sumd_sumf S enum)
             D D_pos energy).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)
             (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) l0))
             ((fun s : S => exp_neg_pos (mult (inv_pos D D_pos) (energy s))) x)
             (le_id_l ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)
                (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) zero)
                (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) l0))
                (req_sym (plus ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) zero) ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)
                   (plus_zero ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x)))
                (le_plus_compat ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x) zero
                   (@sumd_list_sum S (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) l0)
                   (le_refl ((fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) x))
                   (Hnn (fun s : S => exp_neg (mult (inv_pos D D_pos) (energy s))) (fun s : S => exp_neg_pos (mult (inv_pos D D_pos) (energy s))) l0)))).

Defined.

Lemma zpi2_sigmig2_Z_align_a_pos
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpSigMigrate2.Z_align_a_sum S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
             ((fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
             (le_id_l ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero)
                (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0))
                (req_sym (plus ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)
                   (plus_zero ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x)))
                (le_plus_compat ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x) zero
                   (@sumd_list_sum S (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)
                   (le_refl ((fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) x))
                   (Hnn (fun s : S => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) (fun s : S => mult_positive (pi_ref s) (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s)))) (pi_ref_pos s) (exp_neg_pos (opp (mult (inv_pos beta beta_pos) (reward s))))) l0)))).

Defined.

Lemma zpi2_sigmig_partition_function_temp_pos
      (S : Set) (enum : list S)
      (T : R) (T_pos : real_lt zero T) (z : S -> R)
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpSigMigrate.sigm_partition_function_temp S
             (@sumd_sumf S enum) T T_pos z).
Proof.
  assert (Hnn : forall (g : S -> R), (forall s : S, real_lt zero (g s)) ->
                  forall l : list S,
                  real_le zero (@sumd_list_sum S g l)).
  { intros g Hg l. induction l as [| y l0 IH].
    - exact (le_refl zero).
    - exact (le_id_l zero
               (plus zero zero)
               (plus (g y) (@sumd_list_sum S g l0))
               (req_sym (plus zero zero) zero
                  (plus_zero zero))
               (le_plus_compat zero (g y) zero
                  (@sumd_list_sum S g l0)
                  (lt_le_iff zero (g y)
                     (inl (Hg y)))
                  IH)). }
  destruct enum as [| x l0].
  - destruct (Hne eq_refl).
  - exact (lt_le_trans zero ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x)
             (plus ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x) (@sumd_list_sum S (fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) l0))
             ((fun s : S => exp_neg_pos (opp (mult (inv_pos T T_pos) (z s)))) x)
             (le_id_l ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x)
                (plus ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x) zero)
                (plus ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x) (@sumd_list_sum S (fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) l0))
                (req_sym (plus ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x) zero) ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x)
                   (plus_zero ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x)))
                (le_plus_compat ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x) ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x) zero
                   (@sumd_list_sum S (fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) l0)
                   (le_refl ((fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) x))
                   (Hnn (fun s : S => exp_neg (opp (mult (inv_pos T T_pos) (z s)))) (fun s : S => exp_neg_pos (opp (mult (inv_pos T T_pos) (z s)))) l0)))).

Defined.

(* ===== Part 5. Premise-free restatements at the consumption sites ===== *)
Definition zpfinal1_Z_align_pos_key
           (S : Set) (enum : list S)
           (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
           (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
           (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign.Z_align_req S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref) :=
  @zposd_Z_pos_of_partition S enum
    (@UpReqAlign.align_energy_req S reward beta pi_ref pi_ref_pos)
    beta beta_pos
    (@UpReqAlign.Z_align_req S (@sumd_sumf S enum)
       reward beta beta_pos pi_ref)
    (@UpReqAlign.req_align_partition_condition S
       (@sumd_sumf S enum)
       (@sumd_sum_ext S enum)
       reward beta beta_pos pi_ref pi_ref_pos)
    Hne.

Lemma zpfinal2_req2_Z_align_pos_key
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_lt zero (@UpReqAlign2.req2_Z_align S (@sumd_sumf S enum)
             reward beta beta_pos pi_ref).
Proof.
  exact (zpfinal1_Z_align_pos_key S enum reward beta beta_pos pi_ref
           pi_ref_pos Hne).
Defined.

Definition pi_star_req_zpfinal_1
           (S : Set) (enum : list S)
           (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
           (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
           (Hne : Not (enum = nil)) : S -> R :=
  @UpReqAlign.pi_star_req S (@sumd_sumf S enum)
    (fun f0 => @sumd_sum_pos S enum f0 Hne)
    reward beta beta_pos pi_ref pi_ref_pos.

Lemma req_pi_star_pos_zpfinal_1
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  @UpReqAlign.pos_dist S
    (@UpReqAlign.pi_star_req S (@sumd_sumf S enum)
       (fun f0 => @sumd_sum_pos S enum f0 Hne)
       reward beta beta_pos pi_ref pi_ref_pos).
Proof.
  exact (@UpReqAlign.req_pi_star_pos S (@sumd_sumf S enum)
           (fun f0 => @sumd_sum_pos S enum f0 Hne)
           reward beta beta_pos pi_ref pi_ref_pos).
Defined.

Lemma req_pi_star_normalized_zpfinal_1
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_eq
    (@sumd_sumf S enum
       (@UpReqAlign.pi_star_req S (@sumd_sumf S enum)
          (fun f0 => @sumd_sum_pos S enum f0 Hne)
          reward beta beta_pos pi_ref pi_ref_pos))
    one.
Proof.
  exact (@UpReqAlign.req_pi_star_normalized S
           (@sumd_sumf S enum)
           (@sumd_sum_linear S enum)
           (fun f0 => @sumd_sum_pos S enum f0 Hne)
           reward beta beta_pos pi_ref pi_ref_pos).
Defined.

Definition req2_pi_star_zpfinal_2
           (S : Set) (enum : list S)
           (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
           (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
           (Hne : Not (enum = nil)) : S -> R :=
  @UpReqAlign2.req2_pi_star S (@sumd_sumf S enum)
    reward beta beta_pos pi_ref
    (zpfinal2_req2_Z_align_pos_key S enum reward beta beta_pos pi_ref
       pi_ref_pos Hne).

Lemma req2_pi_star_normalized_zpfinal_2
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil)) :
  real_eq
    (@sumd_sumf S enum
       (@UpReqAlign2.req2_pi_star S (@sumd_sumf S enum)
          reward beta beta_pos pi_ref
          (zpfinal2_req2_Z_align_pos_key S enum reward beta beta_pos
             pi_ref pi_ref_pos Hne)))
    one.
Proof.
  exact (@UpReqAlign2.req2_pi_star_normalized S
           (@sumd_sumf S enum)
           (@sumd_sum_linear S enum)
           reward beta beta_pos pi_ref
           (zpfinal2_req2_Z_align_pos_key S enum reward beta beta_pos
              pi_ref pi_ref_pos Hne)).
Defined.

Definition ralt_pistar_zpfinal_3
           (S : Set) (enum : list S)
           (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
           (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
           (Hne : Not (enum = nil)) : S -> R :=
  @UpReqAlignRestA.ralt_pistar S (@sumd_sumf S enum)
    (fun f0 => @sumd_sum_pos S enum f0 Hne)
    reward beta beta_pos pi_ref pi_ref_pos.

Definition ralt_pistar_pos_zpfinal_3
           (S : Set) (enum : list S)
           (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
           (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
           (Hne : Not (enum = nil)) (s : S) :
  real_lt zero
    (@UpReqAlign.pi_star_req S (@sumd_sumf S enum)
       (fun f0 => @sumd_sum_pos S enum f0 Hne)
       reward beta beta_pos pi_ref pi_ref_pos s) :=
  @UpReqAlignRestA.ralt_pistar_pos S (@sumd_sumf S enum)
    (fun f0 => @sumd_sum_pos S enum f0 Hne)
    reward beta beta_pos pi_ref pi_ref_pos s.

Lemma ralt_log_pi_star_zpfinal_3
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil))
      (Hlog : forall (x y : R) (Hx : real_lt zero x) (Hy : real_lt zero y),
                real_eq x y -> real_eq (log x Hx) (log y Hy))
      (Hlie : forall x : R, real_eq (log_inv (exp_neg x) (exp_neg_pos x)) x) :
  forall s : S,
  real_eq
    (log
       (@UpReqAlign.pi_star_req S (@sumd_sumf S enum)
          (fun f0 => @sumd_sum_pos S enum f0 Hne)
          reward beta beta_pos pi_ref pi_ref_pos s)
       (ralt_pistar_pos_zpfinal_3 S enum reward beta beta_pos pi_ref
          pi_ref_pos Hne s))
    (plus
       (opp
          (log
             (@UpReqAlign.Z_align_req S (@sumd_sumf S enum)
                reward beta beta_pos pi_ref)
             (zpfinal1_Z_align_pos_key S enum reward beta beta_pos
                pi_ref pi_ref_pos Hne)))
       (plus (log (pi_ref s) (pi_ref_pos s))
             (mult (inv_pos beta beta_pos) (reward s)))).
Proof.
  exact (@UpReqAlignRestA.ralt_log_pi_star S (@sumd_sumf S enum)
           (fun f0 => @sumd_sum_pos S enum f0 Hne)
           reward beta beta_pos pi_ref pi_ref_pos
           (zpfinal1_Z_align_pos_key S enum reward beta beta_pos pi_ref
              pi_ref_pos Hne)
           Hlog Hlie).
Defined.

Lemma ralt_dpo_reward_recovers_zpfinal_3
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil))
      (Hlog : forall (x y : R) (Hx : real_lt zero x) (Hy : real_lt zero y),
                real_eq x y -> real_eq (log x Hx) (log y Hy))
      (Hlie : forall x : R, real_eq (log_inv (exp_neg x) (exp_neg_pos x)) x) :
  forall s : S,
  real_eq
    (@UpReqAlignRestA.ralt_dir S beta pi_ref pi_ref_pos
       (@UpReqAlign.pi_star_req S (@sumd_sumf S enum)
          (fun f0 => @sumd_sum_pos S enum f0 Hne)
          reward beta beta_pos pi_ref pi_ref_pos)
       (ralt_pistar_pos_zpfinal_3 S enum reward beta beta_pos pi_ref
          pi_ref_pos Hne)
       s)
    (plus (reward s)
          (opp
             (mult beta
                (log
                   (@UpReqAlign.Z_align_req S (@sumd_sumf S enum)
                      reward beta beta_pos pi_ref)
                   (zpfinal1_Z_align_pos_key S enum reward beta beta_pos
                      pi_ref pi_ref_pos Hne))))).
Proof.
  exact (@UpReqAlignRestA.ralt_dpo_reward_recovers S
           (@sumd_sumf S enum)
           (fun f0 => @sumd_sum_pos S enum f0 Hne)
           reward beta beta_pos pi_ref pi_ref_pos
           (zpfinal1_Z_align_pos_key S enum reward beta beta_pos pi_ref
              pi_ref_pos Hne)
           Hlog Hlie).
Defined.

Lemma ralt_dpo_reward_relative_exact_zpfinal_3
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil))
      (Hlog : forall (x y : R) (Hx : real_lt zero x) (Hy : real_lt zero y),
                real_eq x y -> real_eq (log x Hx) (log y Hy))
      (Hlie : forall x : R, real_eq (log_inv (exp_neg x) (exp_neg_pos x)) x) :
  forall s s' : S,
  real_eq
    (req_minus
       (@UpReqAlignRestA.ralt_dir S beta pi_ref pi_ref_pos
          (@UpReqAlign.pi_star_req S (@sumd_sumf S enum)
             (fun f0 => @sumd_sum_pos S enum f0 Hne)
             reward beta beta_pos pi_ref pi_ref_pos)
          (ralt_pistar_pos_zpfinal_3 S enum reward beta beta_pos pi_ref
             pi_ref_pos Hne)
          s)
       (@UpReqAlignRestA.ralt_dir S beta pi_ref pi_ref_pos
          (@UpReqAlign.pi_star_req S (@sumd_sumf S enum)
             (fun f0 => @sumd_sum_pos S enum f0 Hne)
             reward beta beta_pos pi_ref pi_ref_pos)
          (ralt_pistar_pos_zpfinal_3 S enum reward beta beta_pos pi_ref
             pi_ref_pos Hne)
          s'))
    (req_minus (reward s) (reward s')).
Proof.
  exact (@UpReqAlignRestA.ralt_dpo_reward_relative_exact S
           (@sumd_sumf S enum)
           (fun f0 => @sumd_sum_pos S enum f0 Hne)
           reward beta beta_pos pi_ref pi_ref_pos
           (zpfinal1_Z_align_pos_key S enum reward beta beta_pos pi_ref
              pi_ref_pos Hne)
           Hlog Hlie).
Defined.

Lemma ralt_dpo_loss_at_pi_star_zpfinal_3
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil))
      (Hlog : forall (x y : R) (Hx : real_lt zero x) (Hy : real_lt zero y),
                real_eq x y -> real_eq (log x Hx) (log y Hy))
      (Hlie : forall x : R, real_eq (log_inv (exp_neg x) (exp_neg_pos x)) x) :
  forall s_w s_l : S,
  real_eq
    (@UpReqAlignRestA.ralt_dpo_loss_pair S beta pi_ref pi_ref_pos
       (ralt_pistar_zpfinal_3 S enum reward beta beta_pos pi_ref
          pi_ref_pos Hne)
       (ralt_pistar_pos_zpfinal_3 S enum reward beta beta_pos pi_ref
          pi_ref_pos Hne)
       s_w s_l)
    (opp
       (log (sigmoid_req (req_minus (reward s_w) (reward s_l)))
          (req_sigmoid_pos (req_minus (reward s_w) (reward s_l))))).
Proof.
  exact (@UpReqAlignRestA.ralt_dpo_loss_at_pi_star S
           (@sumd_sumf S enum)
           (fun f0 => @sumd_sum_pos S enum f0 Hne)
           reward beta beta_pos pi_ref pi_ref_pos
           (zpfinal1_Z_align_pos_key S enum reward beta beta_pos pi_ref
              pi_ref_pos Hne)
           Hlog Hlie).
Defined.

Definition rdl_pistar_zpfinal_4
           (S : Set) (enum : list S)
           (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
           (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
           (Hne : Not (enum = nil)) : S -> R :=
  @UpReqDpoLoss.rdl_pistar S (@sumd_sumf S enum)
    (fun f0 => @sumd_sum_pos S enum f0 Hne)
    reward beta beta_pos pi_ref pi_ref_pos.

Definition rdl_pistar_pos_zpfinal_4
           (S : Set) (enum : list S)
           (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
           (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
           (Hne : Not (enum = nil)) (s : S) :
  real_lt zero
    (@UpReqDpoLoss.rdl_pistar S (@sumd_sumf S enum)
       (fun f0 => @sumd_sum_pos S enum f0 Hne)
       reward beta beta_pos pi_ref pi_ref_pos s) :=
  @UpReqDpoLoss.rdl_pistar_pos S (@sumd_sumf S enum)
    (fun f0 => @sumd_sum_pos S enum f0 Hne)
    reward beta beta_pos pi_ref pi_ref_pos s.

Lemma rdl_dpo_total_loss_at_star_zpfinal_4
      (S : Set) (enum : list S)
      (reward : S -> R) (beta : R) (beta_pos : real_lt zero beta)
      (pi_ref : S -> R) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s))
      (Hne : Not (enum = nil))
      (Hlog : forall (x y : R) (Hx : real_lt zero x) (Hy : real_lt zero y),
                real_eq x y -> real_eq (log x Hx) (log y Hy))
      (Hlie : forall x : R, real_eq (log_inv (exp_neg x) (exp_neg_pos x)) x)
      (Preference : Set) (pref_win pref_lose : Preference -> S)
      (pref_dataset : list Preference) :
  real_eq
    (@UpReqDpoLoss.rdl_dpo_total_loss S beta pi_ref pi_ref_pos
       Preference pref_win pref_lose pref_dataset
       (rdl_pistar_zpfinal_4 S enum reward beta beta_pos pi_ref
          pi_ref_pos Hne)
       (rdl_pistar_pos_zpfinal_4 S enum reward beta beta_pos pi_ref
          pi_ref_pos Hne))
    (@UpReqDpoLoss.rdl_dpo_total_loss_star S reward Preference
       pref_win pref_lose pref_dataset).
Proof.
  exact (@UpReqDpoLoss.rdl_dpo_total_loss_at_star S
           (@sumd_sumf S enum)
           (fun f0 => @sumd_sum_pos S enum f0 Hne)
           reward beta beta_pos pi_ref pi_ref_pos
           (zpfinal1_Z_align_pos_key S enum reward beta beta_pos pi_ref
              pi_ref_pos Hne)
           Hlog Hlie Preference pref_win pref_lose pref_dataset).
Defined.

(* ===== Assumption audit: one line per face, all closed under the global context ===== *)

Extraction "_zpfinal_extract.ml" zpfinal1_Z_align_pos_key
  zpfinal2_req2_Z_align_pos_key pi_star_req_zpfinal_1
  req_pi_star_pos_zpfinal_1 req_pi_star_normalized_zpfinal_1
  req2_pi_star_zpfinal_2 req2_pi_star_normalized_zpfinal_2
  ralt_pistar_zpfinal_3 ralt_pistar_pos_zpfinal_3
  ralt_log_pi_star_zpfinal_3 ralt_dpo_reward_recovers_zpfinal_3
  ralt_dpo_reward_relative_exact_zpfinal_3
  ralt_dpo_loss_at_pi_star_zpfinal_3 rdl_pistar_zpfinal_4
  rdl_pistar_pos_zpfinal_4 rdl_dpo_total_loss_at_star_zpfinal_4.

Print Assumptions zposd_boltz_factor_pos.
Print Assumptions zposd_Z.
Print Assumptions zposd_Z_pos.
Print Assumptions zposd_Z_pos_of_partition.
Print Assumptions zposd_boltzmann_dist.
Print Assumptions zposd_boltzmann_dist_pos.
Print Assumptions zposd_Z_temp.
Print Assumptions zposd_Z_temp_pos.
Print Assumptions zposd_boltzmann_dist_temp.
Print Assumptions zposd_boltzmann_dist_temp_pos.
Print Assumptions zposd_partition.
Print Assumptions zauto_mirror_point_setoid.
Print Assumptions zauto_Z_eq_setoid.
Print Assumptions zauto_attention_is_gibbs_noZ_setoid.
Print Assumptions zauto_mirror_point_temp.
Print Assumptions zauto_Z_eq_temp.
Print Assumptions zauto_attention_is_gibbs_temp_noZ.
Print Assumptions zauto_id_boltzmann_factor.
Print Assumptions zauto_id_Z_thermo.
Print Assumptions zauto_id_exp_pos.
Print Assumptions zauto_id_partition.
Print Assumptions zauto_id_mirror.
Print Assumptions zauto_id_Z_eq.
Print Assumptions zpi1_partition_condition.
Print Assumptions zpi1_Z_pos.
Print Assumptions zpi1_boltzmann_dist.
Print Assumptions zpi1_req_boltzmann_positive.
Print Assumptions zpi2_partition_condition.
Print Assumptions zpi2_Z_pos.
Print Assumptions zpi2_boltzmann_dist_m2.
Print Assumptions zpi2_req_boltzmann_positive.
Print Assumptions zpi3_Z_temp_spec.
Print Assumptions zpi3_tZpos.
Print Assumptions zpi_fw_req_Z_temp_spec.
Print Assumptions zpi_fw_bt_pos.
Print Assumptions zpi2_align1_Z_align_pos.
Print Assumptions zpi2_align2_req2_Z_align_pos.
Print Assumptions zpi2_resta_Z_align_pos.
Print Assumptions zpi2_dpo_Z_align_pos.
Print Assumptions zpi2_align3_ZAL_pos.
Print Assumptions zpi2_u2_ZAL_pos.
Print Assumptions zpi2_alignidreq_ZAL_pos.
Print Assumptions zpi2_ppoplain_Zap.
Print Assumptions zpi2_ppo_Zap.
Print Assumptions zpi2_sigmig_Z_thermo_pos.
Print Assumptions zpi2_evict_Z_thermo_pos.
Print Assumptions zpi2_iter_Z_thermo_i_pos.
Print Assumptions zpi2_gibbs_Z_thermo_r_pos.
Print Assumptions zpi2_sigmig2_Z_align_a_pos.
Print Assumptions zpi2_sigmig_partition_function_temp_pos.
Print Assumptions zpfinal1_Z_align_pos_key.
Print Assumptions zpfinal2_req2_Z_align_pos_key.
Print Assumptions pi_star_req_zpfinal_1.
Print Assumptions req_pi_star_pos_zpfinal_1.
Print Assumptions req_pi_star_normalized_zpfinal_1.
Print Assumptions req2_pi_star_zpfinal_2.
Print Assumptions req2_pi_star_normalized_zpfinal_2.
Print Assumptions ralt_pistar_zpfinal_3.
Print Assumptions ralt_pistar_pos_zpfinal_3.
Print Assumptions ralt_log_pi_star_zpfinal_3.
Print Assumptions ralt_dpo_reward_recovers_zpfinal_3.
Print Assumptions ralt_dpo_reward_relative_exact_zpfinal_3.
Print Assumptions ralt_dpo_loss_at_pi_star_zpfinal_3.
Print Assumptions rdl_pistar_zpfinal_4.
Print Assumptions rdl_pistar_pos_zpfinal_4.
Print Assumptions rdl_dpo_total_loss_at_star_zpfinal_4.
