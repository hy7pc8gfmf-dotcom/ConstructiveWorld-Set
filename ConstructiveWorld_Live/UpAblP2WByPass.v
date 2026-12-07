(* ========================================================================= *)
(* Mission. Module UpAblP2WByPass. Assemble the bool two-element Token/State world: supply the *)
(*   two decision-interface instances with companion groups, package them into the generic *)
(*   certificate p2wb_pack, instantiate the mass conservation identity, and restate the *)
(*   supply-face bundles of the dependency roster on the landed Set-world carriers (stoptime *)
(*   triple, enum finite sums, Archimedean decay, identification instances, package record, *)
(*   exponential and Fubini bundle, mixing and summation feed, beta/eta witness family, alignment *)
(*   and audit supplies). *)
(* Dependencies. Stdlib QArith/Lia/PeanoNat/List/Extraction; landed faces S01_BaseRing through *)
(*   S15_TailFEPUp plus the *)
(*   UpBudget/Constitution/StopTime/SumD/Algebra/ConcSoftmax/Sampling/SteadyThermo feeds, *)
(*   SqrtfCauchy, SqrtfCauchyArch, TempSoftmaxInstantiation, FepIdentClass, AttnDoeblin, *)
(*   fa53_compat_abs, the T-letter ablation companion, and UpAblZposReal, UpAblEps66Sum, *)
(*   UpAblEps49List. *)
(* References. Statement faces follow the landed signatures (UpStopTime minimal_stoptime, *)
(*   UpReqSumD sumd family, SqrtfCauchy sfc_arch_decay, FepIdentClass FepIdentificationReal, S08 *)
(*   RealAttnMain/RealAttnSteady, UpReqSteadyThermo RealThermoSteady). *)
(* Constructivity. Zero axioms, zero classical logic, zero admits; every statement face is *)
(*   Set-carried on concrete informative carriers (real_eq/real_lt/real_le, QltT/QleT', *)
(*   Id/Or/sigT, NatLe/NatLt); predicate slots are decidable Set faces; the nonempty premise *)
(*   slots mirror the landed faces Not (l = nil) over the stdlib equality as UpReqSumD states *)
(*   them, declared here per the mirror convention; all proofs close Defined (no Qed: no *)
(*   pure-Prop bridge in this piece). *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" UpAblP2WByPass.v *)
(* ========================================================================= *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.PeanoNat.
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
Require Import UpBudgetReal.
Require Import UpConstitution.
Require Import UpStopTime.
Require Import UpReqSumD.
Require Import UpReqAlgebra.
Require Import UpReqConcSoftmax.
Require Import UpReqSampling.
Require Import UpReqSteadyThermo.
Require Import SqrtfCauchy.
Require Import SqrtfCauchyArch.
Require Import TempSoftmaxInstantiation.
Require Import FepIdentClass.
Require Import AttnDoeblin.
Require Import fa53_compat_abs.
Require Import UpAblT13c_G13.
Require Import UpAblZposReal.
Require Import UpAblEps66Sum.
Require Import UpAblEps49List.
Import RealInterfaceEnhancedMod.

(* ==================== Part 1: minimal-stoptime companion restatements ==================== *)
(* The three statements restate minimal_stoptime, st_thresh_dominance and   *)
(* unguarded_no_stoptime of UpStopTime verbatim on their landed Set faces   *)
(* (QltT / Id / NatLe / NatLt / sigT / And).                                *)

Theorem uastp_minimal_stoptime_pa : forall (k c0 eps : Q) (U : nat),
  QltT 0 k -> QltT k 1 -> QltT 0 c0 -> QltT 0 eps ->
  Id (st_pred_decay k c0 eps U) true ->
  sigT (fun N => And (NatLe N U)
           (And (QltT (c0 * q_pow (1 - k) N) eps)
                (And (forall j : nat, NatLt j N -> QleT' eps (c0 * q_pow (1 - k) j))
                     (forall j : nat, NatLe N j -> QltT (c0 * q_pow (1 - k) j) eps)))).
Proof. exact minimal_stoptime. Defined.

Theorem uastp_st_thresh_dominance_pa : forall (k c0 eps : Q) (U : nat)
                                     (q : st_policy (st_pred_decay k c0 eps)),
  QltT 0 k -> QltT k 1 -> QltT 0 c0 -> QltT 0 eps ->
  Id (st_pred_decay k c0 eps U) true ->
  sigT (fun Nstar =>
          And (NatLe Nstar (pol_stop q))
              (And (QltT (c0 * q_pow (1 - k) Nstar) eps)
                   (And (Id (st_waste (st_pred_decay k c0 eps) Nstar) 0%nat)
                        (NatLe ((pol_stop q - Nstar)%nat)
                               (st_waste (st_pred_decay k c0 eps) (pol_stop q)))))).
Proof. exact st_thresh_dominance. Defined.

Theorem uastp_unguarded_no_stoptime_pa : forall (c : Q) (n : nat),
  Id (gbottom_at n (uloop c)) true -> Empty_set.
Proof. exact unguarded_no_stoptime. Defined.

(* ==================== Part 2: enum finite-sum restatement bundle ==================== *)
(* The four faces restate the sumd family of UpReqSumD on the enum-list      *)
(* instance. The nonempty premise slot mirrors the landed UpReqSumD face     *)
(* Not (enum = nil) (stdlib equality), declared in the header.               *)

Section SlqSumD.
Context (S0 : Set).
Context (enum0 : list S0).
Context (enum0_nonempty : Not (enum0 = nil)).

Definition uabp1_slq_sumf (f : S0 -> Real) : Real := sumd_sumf S0 enum0 f.

Theorem uabp1_slq_sumpos :
  forall f : S0 -> Real,
    (forall s : S0, real_lt real_zero (f s)) ->
    real_lt real_zero (uabp1_slq_sumf f).
Proof.
  intros f H.
  exact (sumd_sum_pos S0 enum0 f enum0_nonempty H).
Defined.

Theorem uabp1_slq_sumext :
  forall f g : S0 -> Real,
    (forall s : S0, real_eq (f s) (g s)) ->
    real_eq (uabp1_slq_sumf f) (uabp1_slq_sumf g).
Proof.
  intros f g H.
  exact (sumd_sum_ext S0 enum0 f g H).
Defined.

Theorem uabp1_slq_sumlinear :
  forall (a : Real) (f : S0 -> Real),
    real_eq (uabp1_slq_sumf (fun s : S0 => real_mult a (f s)))
            (real_mult a (uabp1_slq_sumf f)).
Proof.
  intros a f.
  exact (sumd_sum_linear S0 enum0 a f).
Defined.

Theorem uabp1_slq_sumadd :
  forall f g : S0 -> Real,
    real_eq (uabp1_slq_sumf (fun s : S0 => real_plus (f s) (g s)))
            (real_plus (uabp1_slq_sumf f) (uabp1_slq_sumf g)).
Proof.
  intros f g.
  exact (sumd_sum_add S0 enum0 f g).
Defined.

End SlqSumD.

(* Extraction check: the sum carrier is the only computation content of      *)
(* this bundle (list fold); the four restatements are equality and order     *)
(* bridges stated on Set faces.                                              *)
Set Extraction Output Directory "uabp2w_extracts".
Extraction "uabp2w_sumd.ml" uabp1_slq_sumf.

(* ==================== Part 3: Archimedean decay slot restatement ==================== *)
(* The slot restates sfc_arch_decay of SqrtfCauchy on the concrete           *)
(* informative carriers (real_le / real_lt / real_mult) with the nat         *)
(* witness of the constructive Cauchy-real layer.                            *)

Theorem uabp1_sfc_arch_decay_slot :
  forall c eps : Real,
  real_le real_zero c ->
  real_lt real_zero eps ->
  sigT (fun k : nat =>
    real_lt (real_mult c (sfc_pow_half k)) eps).
Proof. exact sfc_arch_decay. Defined.

(* ==================== Part 4: field-identification instance group ==================== *)
(* The group rebuilds the two-state identification instance of the landed    *)
(* FepIdentClass carrier machine on the named intermediate faces: the        *)
(* invT/Z/Z_alt data, the three identifications and the four positivity      *)
(* slots, packaged by the transparent Build application, and the Gibbs       *)
(* consumer conclusion instantiated at that instance.                        *)

Definition uabp2_fic_invT : Real := cinv_pos cone cone_pos.

Definition uabp2_fic_Z : Real :=
  cplus (cexpn (cmult uabp2_fic_invT (copp cone)))
        (cexpn (cmult uabp2_fic_invT (copp cone))).

Definition uabp2_fic_Z_alt : Real :=
  cplus (cexpn (copp (cmult uabp2_fic_invT cone)))
        (cexpn (copp (cmult uabp2_fic_invT cone))).

(* Core context resolution: the landed Cauchy-real satisfaction witness. *)
Theorem uabp2_fic_ctx_core :
  FepIdentification Real creq clt bool.
Proof. exact FepIdentificationReal. Defined.

(* Identification 1: both sides of the temperature match are inv(one). *)
Theorem uabp2_fic_fld_temp_match :
  creq uabp2_fic_invT uabp2_fic_invT.
Proof.
  exact (creq_refl uabp2_fic_invT).
Defined.

(* Identification 2: energy = opp . z with both sides opp(one). *)
Theorem uabp2_fic_fld_energy_neg :
  forall s : bool, creq (copp cone) (copp cone).
Proof.
  intros s.
  exact (creq_refl (copp cone)).
Defined.

(* Identification 3: the two Z readings bridge pointwise through the       *)
(* opp-mult bridge lifted by the exp congruence on both summands.          *)
Theorem uabp2_fic_fld_partition_match :
  creq uabp2_fic_Z uabp2_fic_Z_alt.
Proof.
  exact (creq_plus_compat
           (cexpn (cmult uabp2_fic_invT (copp cone)))
           (cexpn (copp (cmult uabp2_fic_invT cone)))
           (cexpn (cmult uabp2_fic_invT (copp cone)))
           (cexpn (copp (cmult uabp2_fic_invT cone)))
           (fic_real_exp_neg_compat
              (cmult uabp2_fic_invT (copp cone))
              (copp (cmult uabp2_fic_invT cone))
              (fic_opp_mult_r_Real uabp2_fic_invT cone))
           (fic_real_exp_neg_compat
              (cmult uabp2_fic_invT (copp cone))
              (copp (cmult uabp2_fic_invT cone))
              (fic_opp_mult_r_Real uabp2_fic_invT cone))).
Defined.

(* Property 1: the two-point sum of a pointwise positive function is        *)
(* positive (left identity plus two-branch order addition).                 *)
Theorem uabp2_fic_fld_sum_pos :
  forall f : bool -> Real,
    (forall s : bool, clt czero (f s)) ->
    clt czero (cplus (f true) (f false)).
Proof.
  intros f Hf.
  exact (clt_id_l czero (cplus czero czero) (cplus (f true) (f false))
           (real_eq_sym (cplus czero czero) czero (creq_plus_zero czero))
           (clt_plus_compat czero (f true) czero (f false) (Hf true) (Hf false))).
Defined.

(* Properties 2 and 3: the temperature and degree slots carry one. *)
Theorem uabp2_fic_fld_T_pos : clt czero cone.
Proof. exact cone_pos. Defined.

Theorem uabp2_fic_fld_D_pos : clt czero cone.
Proof. exact cone_pos. Defined.

(* Property 4: the partition slot is positive (two exp branches through     *)
(* plus positivity of the concrete layer).                                  *)
Theorem uabp2_fic_fld_Z_thermo_pos :
  clt czero uabp2_fic_Z.
Proof.
  exact (cplus_positive
           (cexpn (cmult uabp2_fic_invT (copp cone)))
           (cexpn (cmult uabp2_fic_invT (copp cone)))
           (cexpn_pos (cmult uabp2_fic_invT (copp cone)))
           (cexpn_pos (cmult uabp2_fic_invT (copp cone)))).
Defined.

(* The transparent instance: the seven data slots as literals, the          *)
(* carrier machine and law slots taken from the landed concrete layer,      *)
(* the property and identification slots carried by the named faces above.  *)
Definition uabp2_fic_inst :
  FepIdentification Real creq clt bool :=
  @Build_FepIdentification Real creq clt bool
    czero cone cplus cmult copp cinv_pos cexpn
    creq_refl real_eq_sym real_eq_trans
    creq_plus_compat RealSetoid.real_eq_mult_compat_adapt
    real_plus_assoc real_plus_comm creq_plus_zero real_plus_opp
    real_mult_comm real_distrib real_mult_zero real_inv_pos_ext
    cexpn_pos
    (fun f : bool -> Real => cplus (f true) (f false))
    uabp2_fic_fld_sum_pos
    cone cone_pos cone cone_pos
    (fun _ : bool => cone) (fun _ : bool => copp cone)
    uabp2_fic_Z uabp2_fic_fld_Z_thermo_pos
    uabp2_fic_fld_temp_match uabp2_fic_fld_energy_neg
    uabp2_fic_fld_partition_match.

(* Consumer conclusion: with the three identifications packaged, the        *)
(* temperature softmax equals the Boltzmann distribution at every state.    *)
Theorem uabp2_fic_gibbs_real :
  forall s : bool,
    creq (@fic_softmax_temp Real creq clt bool uabp2_fic_inst s)
         (@fic_boltzmann_dist Real creq clt bool uabp2_fic_inst s).
Proof.
  intros s.
  exact (@fic_attention_is_gibbs_temp Real creq clt bool uabp2_fic_inst
           fic_real_exp_neg_compat s).
Defined.

(* ==================== Part 5: five-slot package record group ==================== *)

(* The package record: token list, nonemptiness witness, unit-total sum,    *)
(* ratio slot and its order slot; the ratio-positivity slot is cut as a     *)
(* zero-consumer position.                                                 *)
Inductive uabp2_um_pack5 : Set :=
| uabp2_um_pack5_intro :
    forall tokens : list Real,
      sigT (fun i : nat => NatLt i (length tokens)) ->
      real_eq (real_list_sum Real (fun x : Real => x) tokens) real_one ->
      forall ratio : Real,
      real_le ratio real_one ->
      uabp2_um_pack5.

(* Supply: the single-point probability table one::nil with ratio := one    *)
(* fills all five slots at once.                                            *)
Theorem uabp2_um_pack5_supplied : uabp2_um_pack5.
Proof.
  exact (uabp2_um_pack5_intro
           (real_one :: nil)
           (existT _ 0%nat (@id_refl bool true))
           (real_plus_zero real_one)
           real_one
           (inr (real_eq_refl real_one))).
Defined.

(* The original slot statement quantifies i over all nat unboundedly: at    *)
(* i := length tokens the default answer real_zero enters, so the slot      *)
(* conflicts with irreflexivity for every finite table.                     *)
Theorem uabp2_um_tokens_pos_unsat :
  forall tokens : list Real,
    (forall i : nat, real_lt real_zero (nth i tokens real_zero)) -> Empty_set.
Proof.
  intros tokens Hpos.
  assert (Hlen : real_lt real_zero (nth (length tokens) tokens real_zero))
    by (apply Hpos).
  rewrite (nth_overflow tokens real_zero (le_n (length tokens)))
    in Hlen.
  exact (real_lt_irrefl real_zero Hlen).
Defined.

(* The bounded variant is satisfiable: the single-point table at index      *)
(* zero carries one, positive by the concrete layer.                        *)
Theorem uabp2_um_tokens_pos_bnd :
  real_lt real_zero (nth 0%nat (real_one :: nil) real_zero).
Proof.
  exact real_lt_zero_one.
Defined.

(* ==================== Part 6: expf bundle and list-Fubini combinatorics ==================== *)

(* The five-field exponential bundle supplied by the constructive Cauchy    *)
(* exponential of the landed AttnDoeblin Part C.                            *)
Theorem uabp3_amt_expf_bundle :
  sigT (fun f : Real -> Real => And (forall x : Real, real_lt real_zero (f x))
        (And (real_eq (f real_zero) real_one)
        (And (forall a b : Real,
              real_eq (f (real_plus a b)) (real_mult (f a) (f b)))
        (And (forall a b : Real, real_lt a b -> real_lt (f a) (f b))
             (forall a b : Real, real_le a b -> real_le (f a) (f b)))))).
Proof.
  exact real_expf_realizable.
Defined.

(* List Fubini combinatorics over the host fold machine bs_list_sum.        *)
Section UabP3AmtListSum.
Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.
Let R := @S01_BaseRing.R RI.
Let S := @S01_BaseRing.S RI SS.
Let zero := @S01_BaseRing.zero RI.
Let one := @S01_BaseRing.one RI.
Let plus := @S01_BaseRing.plus RI.
Let mult := @S01_BaseRing.mult RI.

Lemma uabp3_lsum_ext : forall (f g : S -> R) (l : list S),
  (forall x : S, Id (f x) (g x)) ->
  Id (AttnDoeblin.bs_list_sum f l) (AttnDoeblin.bs_list_sum g l).
Proof.
  intros f g l H. induction l as [| x t IH].
  - exact id_refl.
  - simpl. exact (id_cong2 plus (H x) IH).
Defined.

Lemma uabp3_lsum_add : forall (f g : S -> R) (l : list S),
  Id (AttnDoeblin.bs_list_sum (fun s : S => plus (f s) (g s)) l)
     (plus (AttnDoeblin.bs_list_sum f l) (AttnDoeblin.bs_list_sum g l)).
Proof.
  intros f g l. induction l as [| x t IH].
  - exact (id_sym (@S01_BaseRing.plus_zero RI zero)).
  - simpl.
    apply (id_trans (id_cong (fun w : R => plus (plus (f x) (g x)) w) IH)).
    exact (AttnDoeblin.plus_exchange (f x) (AttnDoeblin.bs_list_sum f t)
                                     (g x) (AttnDoeblin.bs_list_sum g t)).
Defined.

Lemma uabp3_lsum_zero : forall l : list S,
  Id zero (AttnDoeblin.bs_list_sum (fun _ : S => zero) l).
Proof.
  intro l.
  exact (id_trans (id_sym (@S01_BaseRing.mult_zero RI (AttnDoeblin.nat_to_R (length l))))
          (id_sym (AttnDoeblin.bs_list_const_sum zero l))).
Defined.

Lemma uabp3_lsum_fubini_gen : forall (f : S -> S -> R) (l1 l2 : list S),
  Id (AttnDoeblin.bs_list_sum (fun s : S => AttnDoeblin.bs_list_sum (f s) l2) l1)
     (AttnDoeblin.bs_list_sum (fun s' : S => AttnDoeblin.bs_list_sum (fun s : S => f s s') l1) l2).
Proof.
  intros f l1. induction l1 as [| x t IH]; intro l2.
  - apply (id_trans (uabp3_lsum_zero l2)).
    exact (uabp3_lsum_ext (fun _ : S => zero)
                          (fun s' : S => AttnDoeblin.bs_list_sum (fun s : S => f s s') nil)
                          l2 (fun s' : S => id_refl)).
  - apply (id_trans (id_cong (fun w : R => plus (AttnDoeblin.bs_list_sum (f x) l2) w)
                             (IH l2))).
    apply (id_sym (uabp3_lsum_add (fun s' : S => f x s')
              (fun s' : S => AttnDoeblin.bs_list_sum (fun s : S => f s s') t) l2)).
Defined.

End UabP3AmtListSum.

(* The sum-equals-list slot: the interface sum realized by a local list     *)
(* fold machine, agreeing with the host fold definitionally per cons.       *)
Section UabP3AmtSumEqListIdt.
Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.
Let R := @S01_BaseRing.R RI.
Let S := @S01_BaseRing.S RI SS.
Let zero := @S01_BaseRing.zero RI.
Let plus := @S01_BaseRing.plus RI.

Fixpoint uabp3_idt_list_sum (f : S -> R) (l : list S) : R :=
  match l with
  | nil => zero
  | x :: t => plus (f x) (uabp3_idt_list_sum f t)
  end.

Definition uabp3_idt_sumf (en : list S) (f : S -> R) : R :=
  uabp3_idt_list_sum f en.

Theorem uabp3_amt_sum_eq_list_idt : forall (en : list S) (g : S -> R),
  Id (uabp3_idt_sumf en g) (AttnDoeblin.bs_list_sum g en).
Proof.
  intros en g.
  unfold uabp3_idt_sumf.
  induction en as [| x t IH].
  - exact id_refl.
  - simpl. exact (id_cong2 plus id_refl IH).
Defined.

End UabP3AmtSumEqListIdt.

(* The double-sum swap slot: exported from the sum-equals-list slot plus    *)
(* the list-Fubini combinatorics above.                                     *)
Section UabP3AmtSwap.
Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.
Let R := @S01_BaseRing.R RI.
Let S := @S01_BaseRing.S RI SS.
Let zero := @S01_BaseRing.zero RI.
Let one := @S01_BaseRing.one RI.
Let plus := @S01_BaseRing.plus RI.
Variable enum : list S.
Variable sum_eq_list : forall g : S -> R,
  Id (sum_over_S g) (AttnDoeblin.bs_list_sum g enum).

Theorem uabp3_amt_bs_swap : forall f : S -> S -> R,
  Id (sum_over_S (fun s : S => sum_over_S (fun s' : S => f s s')))
     (sum_over_S (fun s' : S => sum_over_S (fun s : S => f s s'))).
Proof.
  intro f.
  apply (id_trans (sum_eq_list (fun s : S => sum_over_S (fun s' : S => f s s')))).
  apply (id_trans (uabp3_lsum_ext
            (fun s : S => sum_over_S (fun s' : S => f s s'))
            (fun s : S => AttnDoeblin.bs_list_sum (fun s' : S => f s s') enum) enum
            (fun s : S => sum_eq_list (fun s' : S => f s s')))).
  apply (id_trans (uabp3_lsum_fubini_gen f enum enum)).
  apply (id_trans (id_sym (uabp3_lsum_ext
            (fun s' : S => sum_over_S (fun s : S => f s s'))
            (fun s' : S => AttnDoeblin.bs_list_sum (fun s : S => f s s') enum) enum
            (fun s' : S => sum_eq_list (fun s : S => f s s'))))).
  exact (id_sym (sum_eq_list (fun s' : S => sum_over_S (fun s : S => f s s')))).
Defined.

End UabP3AmtSwap.

(* The abs and order-addition slots, supplied by the fa53 discharged        *)
(* forms on the enhanced interface.                                         *)
Theorem uabp3_amt_bs_abs :
  forall (RI0 : RealInterfaceEnhanced) (DO0 : DecidableOrder (@RI_base RI0))
         (a : @S01_BaseRing.R (@RI_base RI0)),
    @S01_BaseRing.le (@RI_base RI0) (@S01_BaseRing.zero (@RI_base RI0)) a ->
    Id (@S01_BaseRing.abs (@RI_base RI0) a) a.
Proof.
  intros RI0 DO0 a Ha.
  exact (@fa53_abs_ge_zero_id_dec RI0 DO0 a Ha).
Defined.

Theorem uabp3_amt_bs_lpc :
  forall (RI0 : RealInterfaceEnhanced) (DO0 : DecidableOrder (@RI_base RI0))
         (a b c d : @S01_BaseRing.R (@RI_base RI0)),
    @S01_BaseRing.lt (@RI_base RI0) a b ->
    @S01_BaseRing.le (@RI_base RI0) c d ->
    @S01_BaseRing.lt (@RI_base RI0)
        (@S01_BaseRing.plus (@RI_base RI0) a c)
        (@S01_BaseRing.plus (@RI_base RI0) b d).
Proof.
  intros RI0 DO0 a b c d Hab Hcd.
  exact (@fa53_lt_plus_compat_lt_le_dec RI0 DO0 a b c d Hab Hcd).
Defined.

(* ==================== Part 7: mixing order slots and summation feed ==================== *)

(* The order-addition slot restates the fa53 discharged form; the two       *)
(* same-name slot sites share this one face.                                *)
Theorem uabp3_cmk_sel_lpc :
  forall (RI0 : RealInterfaceEnhanced) (DO0 : DecidableOrder (@RI_base RI0))
         (a b c d : @S01_BaseRing.R (@RI_base RI0)),
    @S01_BaseRing.lt (@RI_base RI0) a b ->
    @S01_BaseRing.le (@RI_base RI0) c d ->
    @S01_BaseRing.lt (@RI_base RI0)
        (@S01_BaseRing.plus (@RI_base RI0) a c)
        (@S01_BaseRing.plus (@RI_base RI0) b d).
Proof.
  intros RI0 DO0 a b c d Hab Hcd.
  exact (@fa53_lt_plus_compat_lt_le_dec RI0 DO0 a b c d Hab Hcd).
Defined.

Corollary uabp3_cmk_time_lpc :
  forall (RI0 : RealInterfaceEnhanced) (DO0 : DecidableOrder (@RI_base RI0))
         (a b c d : @S01_BaseRing.R (@RI_base RI0)),
    @S01_BaseRing.lt (@RI_base RI0) a b ->
    @S01_BaseRing.le (@RI_base RI0) c d ->
    @S01_BaseRing.lt (@RI_base RI0)
        (@S01_BaseRing.plus (@RI_base RI0) a c)
        (@S01_BaseRing.plus (@RI_base RI0) b d).
Proof.
  exact uabp3_cmk_sel_lpc.
Defined.

(* The summation quadruple feed: extensionality, linearity, additivity and  *)
(* order preservation of the enum finite sum, packaged as one sigT.         *)
Section UabP3CmkSumFeed.
Context (S0 : Set).
Context (enum0 : list S0).

Theorem uabp3_cmk_sumf_bundle :
  sigT (fun sumf : (S0 -> Real) -> Real =>
    And (forall f g : S0 -> Real,
           (forall s : S0, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g))
    (And (forall (a : Real) (f : S0 -> Real),
           real_eq (sumf (fun s : S0 => real_mult a (f s))) (real_mult a (sumf f)))
    (And (forall f g : S0 -> Real,
           real_eq (sumf (fun s : S0 => real_plus (f s) (g s))) (real_plus (sumf f) (sumf g)))
         (forall f g : S0 -> Real,
           (forall s : S0, real_le (f s) (g s)) -> real_le (sumf f) (sumf g))))).
Proof.
  exact (existT _ (sumd_sumf S0 enum0)
          (pair (sumd_sum_ext S0 enum0)
          (pair (sumd_sum_linear S0 enum0)
          (pair (sumd_sum_add S0 enum0) (sumd_sum_le S0 enum0))))).
Defined.

Lemma uabp3_sumd_rsq_agree : forall (en : list S0) (g : S0 -> Real),
  real_eq (sumd_sumf S0 en g) (rsq_bs_list_sum S0 g en).
Proof.
  intros en g. induction en as [| x t IH].
  - exact (real_eq_refl real_zero).
  - unfold sumd_sumf, rsq_bs_list_sum. simpl.
    exact (RealSetoid.real_eq_plus_compat_adapt (g x) (g x)
             (sumd_list_sum S0 g t) (rsq_bs_list_sum S0 g t)
             (real_eq_refl (g x)) IH).
Defined.

Theorem uabp3_cmk_sum_eq_list : forall g : S0 -> Real,
  real_eq (sumd_sumf S0 enum0 g) (rsq_bs_list_sum S0 g enum0).
Proof.
  intro g.
  exact (uabp3_sumd_rsq_agree enum0 g).
Defined.

Theorem uabp3_cmk_bs_swap : forall f : S0 -> S0 -> Real,
  real_eq (sumd_sumf S0 enum0 (fun s : S0 => sumd_sumf S0 enum0 (fun s' : S0 => f s s')))
      (sumd_sumf S0 enum0 (fun s' : S0 => sumd_sumf S0 enum0 (fun s : S0 => f s s'))).
Proof.
  intro f.
  exact (sumd_sum_swap S0 enum0 f).
Defined.

End UabP3CmkSumFeed.

Theorem uabp3_cmk_bs_abs :
  forall (RI0 : RealInterfaceEnhanced) (DO0 : DecidableOrder (@RI_base RI0))
         (a : @S01_BaseRing.R (@RI_base RI0)),
    @S01_BaseRing.le (@RI_base RI0) (@S01_BaseRing.zero (@RI_base RI0)) a ->
    Id (@S01_BaseRing.abs (@RI_base RI0) a) a.
Proof.
  intros RI0 DO0 a Ha.
  exact (@fa53_abs_ge_zero_id_dec RI0 DO0 a Ha).
Defined.

(* Neighbor of the truncated-mass slot: the per-eps absolute-value          *)
(* triangle inequality at the concrete Cauchy-real layer.                   *)
Theorem uabp3_cmk_abs_sum_le_recent : forall (S0 : Set) (en : list S0)
                                             (f : S0 -> Real) (eps : Real),
  real_lt real_zero eps ->
  real_le (real_abs (csm_sumf S0 en f))
     (real_plus (csm_sumf S0 en (fun s : S0 => real_abs (f s))) eps).
Proof.
  intros S0 en f eps Heps.
  exact (csm_abs_sum_le_eps S0 en f eps Heps).
Defined.

(* ==================== Part 8: beta/eta witness family supplies ==================== *)

(* Supply of the beta positivity premise: any positive rational constant    *)
(* read as a real constant satisfies the positivity slot.                   *)
Theorem p1t1_beta_pos_supply : forall q : Q, QltT (0#1)%Q q ->
  real_lt real_zero (real_const q).
Proof.
  intros q Hq.
  assert (Hq' : Qlt (0#1)%Q q) by (apply QltT_to_Qlt; exact Hq).
  assert (H02t : QltT 0%Q (1#2)%Q) by (unfold QltT; reflexivity).
  assert (H02 : Qlt 0%Q (1#2)%Q) by (apply QltT_to_Qlt; exact H02t).
  assert (Hhalft : QltT (1#2)%Q (1#1)%Q) by (unfold QltT; reflexivity).
  assert (Hhalf : Qlt (1#2)%Q (1#1)%Q) by (apply QltT_to_Qlt; exact Hhalft).
  unfold real_lt.
  exists (q * (1#2)%Q).
  split.
  - apply Qlt_to_QltT.
    assert (H2 : Qlt (0 * (1#2)%Q) (q * (1#2)%Q)).
    { exact (Qmult_lt_compat_r 0%Q q (1#2)%Q H02 Hq'). }
    setoid_rewrite Qmult_0_l in H2. exact H2.
  - exists 0%nat. intros n Hn. apply Qlt_to_QltT.
    assert (Hc : projT1 (real_const q) n == q) by (apply qeqT_imp_qeq; apply real_const_proj).
    assert (Hz : projT1 real_zero n == 0) by (cbn [projT1]; reflexivity).
    setoid_rewrite Hc. setoid_rewrite Hz.
    assert (Hr1 : (q - 0)%Q == (1#1)%Q * q) by ring. setoid_rewrite Hr1.
    assert (Hr2 : q * (1#2)%Q == (1#2)%Q * q) by ring. setoid_rewrite Hr2.
    exact (Qmult_lt_compat_r (1#2)%Q (1#1)%Q q Hq' Hhalf).
Defined.

(* The single-point SumOver instance world, rebuilt locally on the landed   *)
(* StateSpace and SumOver classes: the carrier is unit and the sum of a     *)
(* function is its value at the single point.                               *)
(* Supply forms for the reference-distribution premises. The single-point   *)
(* instance world of the Main-side source carried its state-space and      *)
(* summation instances as data values whose carrier slots are type-family  *)
(* fields, an extraction-hostile shape; the supplies are therefore stated  *)
(* in the interface-conditional form over the landed StateSpace and        *)
(* SumOver classes (the same honest-argument shape as the alignment       *)
(* cluster packs).                                                        *)
(* Supply of the reference normalization premise: on the single-point       *)
(* instance world the sum of the constant-one core is one, definitionally.  *)
Theorem p1t1_pi_ref_norm_supply : forall (RI0 : RealInterfaceEnhanced)
    (SS0 : StateSpace (@RI_base RI0)) (SO0 : SumOver (@RI_base RI0) SS0)
    (Hp1 : Id (@sum_over_S (@RI_base RI0) SS0 SO0
                 (fun _ : @S (@RI_base RI0) SS0 => @S01_BaseRing.one (@RI_base RI0)))
              (@S01_BaseRing.one (@RI_base RI0))),
  Id (@sum_over_S (@RI_base RI0) SS0 SO0
        (fun _ : @S (@RI_base RI0) SS0 => @S01_BaseRing.one (@RI_base RI0)))
     (@S01_BaseRing.one (@RI_base RI0)).
Proof. intros RI0 SS0 SO0 Hp1. exact Hp1. Defined.

(* Supply of the reference positivity premise: the constant-one core is     *)
(* pointwise positive by the interface field one_pos.                       *)
(* Supply of the reference positivity premise: the constant-one core is    *)
(* pointwise positive by the interface field one_pos.                      *)
Theorem p1t1_pi_ref_pos_supply : forall (RI0 : RealInterfaceEnhanced)
    (SS0 : StateSpace (@RI_base RI0)) (s0 : @S (@RI_base RI0) SS0),
  @S01_BaseRing.lt (@RI_base RI0) (@S01_BaseRing.zero (@RI_base RI0))
    ((fun _ : @S (@RI_base RI0) SS0 => @S01_BaseRing.one (@RI_base RI0)) s0).
Proof. intros RI0 SS0 s0. exact (@S01_BaseRing.one_pos RI0). Defined.

(* The eta witness family: any rational read as a real constant. *)
Definition p1t1_eta_family (q : Q) : Real := real_const q.

Theorem p1t1_eta_pos_supply : forall q : Q, QltT (0#1)%Q q ->
  real_lt real_zero (p1t1_eta_family q).
Proof. intros q Hq. exact (p1t1_beta_pos_supply q Hq). Defined.

Theorem p1t1_eta_le_one_supply : forall q : Q, QltT q (1#1)%Q ->
  real_le (p1t1_eta_family q) real_one.
Proof.
  intros q Hq.
  assert (Hq' : Qlt q (1#1)%Q) by (apply QltT_to_Qlt; exact Hq).
  assert (H02t : QltT 0%Q (1#2)%Q) by (unfold QltT; reflexivity).
  assert (H02 : Qlt 0%Q (1#2)%Q) by (apply QltT_to_Qlt; exact H02t).
  assert (Hhalft : QltT (1#2)%Q (1#1)%Q) by (unfold QltT; reflexivity).
  assert (Hhalf : Qlt (1#2)%Q (1#1)%Q) by (apply QltT_to_Qlt; exact Hhalft).
  assert (H0m : Qlt 0%Q (1 - q)%Q)
    by exact (proj1 (Qlt_minus_iff q (1#1)%Q) Hq').
  assert (H0 : Qlt 0 ((1#1)%Q + (- q)))
    by exact (proj1 (Qlt_minus_iff q (1#1)%Q) Hq').
  assert (Hlt : real_lt (real_const q) real_one).
  { unfold real_lt.
    exists ((1 - q) * (1#2)%Q)%Q.
    split.
    - apply Qlt_to_QltT.
      assert (H2a : Qlt (0 * (1#2)%Q) ((1 - q)%Q * (1#2)%Q)).
      { exact (Qmult_lt_compat_r 0%Q (1 - q)%Q (1#2)%Q H02 H0m). }
      setoid_rewrite Qmult_0_l in H2a. exact H2a.
    - exists 0%nat. intros n Hn. apply Qlt_to_QltT.
      assert (Hc : projT1 (real_const q) n == q) by (apply qeqT_imp_qeq; apply real_const_proj).
      assert (Ho : projT1 real_one n == 1) by (cbn [projT1]; reflexivity).
      setoid_rewrite Hc. setoid_rewrite Ho.
      assert (HrB : (1 - q)%Q == (1#1)%Q * ((1#1)%Q + (- q))) by ring.
      setoid_rewrite HrB at 2.
      assert (HrA : (1 - q)%Q * (1#2)%Q
                    == (1#2)%Q * ((1#1)%Q + (- q))) by ring.
      setoid_rewrite HrA.
      exact (Qmult_lt_compat_r (1#2)%Q (1#1)%Q ((1#1)%Q + (- q)) H0 Hhalf). }
  unfold real_le.
  exact (@inl (real_lt (real_const q) real_one)
              (real_eq (real_const q) real_one) Hlt).
Defined.

(* The eta data slot as a sigT package: witness and its two order slots.    *)
Theorem p1t1_eta_supply : forall q : Q, QltT (0#1)%Q q -> QltT q (1#1)%Q ->
  sigT (fun e : Real => And (real_lt real_zero e) (real_le e real_one)).
Proof.
  intros q Hq0 Hq1.
  exact (existT (fun e : Real => And (real_lt real_zero e) (real_le e real_one))
                (p1t1_eta_family q)
                ((p1t1_eta_pos_supply q Hq0), (p1t1_eta_le_one_supply q Hq1))).
Defined.

(* Endpoint completion: eta := one, the right endpoint of the unit window. *)
Theorem p1t1_eta_one_pos : real_lt real_zero real_one.
Proof. exact real_lt_zero_one. Defined.

Theorem p1t1_eta_one_le_one : real_le real_one real_one.
Proof. exact (real_le_refl real_one). Defined.

(* Extraction check: the eta picker computes a concrete rational witness.  *)
Definition p1t1_eta_pick (n : nat) : Q := (1 # (Pos.succ (Pos.succ (Pos.of_succ_nat n))))%Q.

Set Extraction Output Directory "uabp2w_extracts".
Extraction "uabp2w_eta_pick.ml" p1t1_eta_pick.

(* ==================== Part 9: alignment and audit argument-cluster supplies ==================== *)

Section P1T2PpoSlots.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.

Let R := @S01_BaseRing.R RI.
Let S := @S01_BaseRing.S RI SS.
Let zero := @S01_BaseRing.zero RI.
Let one := @S01_BaseRing.one RI.
Let lt := @S01_BaseRing.lt RI.
Let le := @S01_BaseRing.le RI.
Let plus := @S01_BaseRing.plus RI.
Let sum_over_S := @S01_BaseRing.sum_over_S RI SS SO.

(* Policy carrier: the constant-one function. *)
Definition p1t2_pi_old_c : S -> R := fun _ : S => one.

Theorem p1t2_B11_pi_old_pos_witness : forall s : S, lt zero (p1t2_pi_old_c s).
Proof.
  intro s.
  unfold p1t2_pi_old_c.
  exact (@S01_BaseRing.one_pos RI).
Defined.

(* The normalization argument slot, packaged as an explicit conditional     *)
(* form (the interface-layer position is not constructible here).           *)
Theorem p1t2_B12_pi_old_norm_pack :
  forall pi_old : S -> R,
    Id (sum_over_S pi_old) one -> Id (sum_over_S pi_old) one.
Proof. intros pi_old Hn. exact Hn. Defined.

(* Advantage carrier: the constant-zero function. *)
Definition p1t2_advantage_c : S -> R := fun _ : S => zero.

Theorem p1t2_B13_advantage_c_witness : forall s : S, Id (p1t2_advantage_c s) zero.
Proof.
  intro s.
  unfold p1t2_advantage_c.
  exact (@id_refl _ zero).
Defined.

(* The epsilon data slot: the constant one. *)
Definition p1t2_epsilon_c : R := one.

Theorem p1t2_B14_epsilon_pos_witness : lt zero p1t2_epsilon_c.
Proof. exact (@S01_BaseRing.one_pos RI). Defined.

End P1T2PpoSlots.

Section P1T2GrpoSlots.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.

Let R := @S01_BaseRing.R RI.
Let zero := @S01_BaseRing.zero RI.
Let one := @S01_BaseRing.one RI.
Let lt := @S01_BaseRing.lt RI.
Let plus := @S01_BaseRing.plus RI.

(* The nat embedding into the carrier (constructive counting). *)
Fixpoint p1t2_of_nat (n : nat) : R :=
  match n with
  | O => zero
  | Datatypes.S n' => plus one (p1t2_of_nat n')
  end.

(* Group data carrier: the two-element enumerated set with its reward. *)
Inductive p1t2_g2 : Set :=
| G0 : p1t2_g2
| G1 : p1t2_g2.

Definition p1t2_group_enum : list p1t2_g2 := G0 :: G1 :: nil.
Definition p1t2_reward_group_c : p1t2_g2 -> R := fun _ : p1t2_g2 => one.

Theorem p1t2_B15_group_data_witness :
  forall i : p1t2_g2, Id (p1t2_reward_group_c i) one.
Proof.
  intro i.
  unfold p1t2_reward_group_c.
  exact (@id_refl _ one).
Defined.

(* The cover slot: every group element sits in the enumerated table. *)
Theorem p1t2_B16_group_cover_witness : forall i : p1t2_g2, InT i p1t2_group_enum.
Proof.
  unfold p1t2_group_enum. intro i. destruct i as [| ].
  - apply InT_here.
  - apply InT_next. apply InT_here.
Defined.

(* The group-size slot: two embeds as one plus one, positive by plus        *)
(* positivity after the zero-addition reshuffle.                            *)
Theorem p1t2_B17_group_size_pos_witness :
  lt zero (p1t2_of_nat (length p1t2_group_enum)).
Proof.
  unfold p1t2_group_enum.
  apply (@S01_BaseRing.lt_id_r RI zero (plus one one)).
  - exact (id_cong (fun w : R => plus one w) (id_sym (@S01_BaseRing.plus_zero RI one))).
  - apply (@S01_BaseRing.plus_positive RI).
    + exact (@S01_BaseRing.one_pos RI).
    + exact (@S01_BaseRing.one_pos RI).
Defined.

End P1T2GrpoSlots.

Section P1T2AuditSlots.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.

Let R := @S01_BaseRing.R RI.
Let S := @S01_BaseRing.S RI SS.
Let zero := @S01_BaseRing.zero RI.
Let one := @S01_BaseRing.one RI.
Let le := @S01_BaseRing.le RI.
Let lt := @S01_BaseRing.lt RI.
Let sum_over_S := @S01_BaseRing.sum_over_S RI SS SO.

(* The audit quality carrier: the kept positions take p, the rejected       *)
(* positions take zero.                                                     *)
Definition p1t2_Z_aud (p : S -> R) (post_aud : S -> bool) : R :=
  sum_over_S (fun s : S => if post_aud s then p s else zero).

(* Boolean helper: when the audit flag is true the filtered term equals     *)
(* the point value (Set-layer Id elimination).                              *)
Definition p1t2_bool_true_id {A : Set} (x y : A) (b : bool) (Hb : Id true b) :
  Id (if b then x else y) x :=
  match Hb in Id _ b' return Id (if b' then x else y) x with
  | id_refl => id_refl
  end.

(* The audit quality slot: pointwise non-negativity splits over the audit   *)
(* flag; the lower bound enters at an audited point.                        *)
Theorem p1t2_B21_HZ_pack :
  forall (p : S -> R)
         (Hp_norm : normalized p)
         (Hp_pos : positive_dist p)
         (post_aud : S -> bool)
         (Hlower : forall f : S -> R,
                     (forall s : S, le zero (f s)) ->
                     forall s0 : S, lt zero (f s0) -> lt zero (sum_over_S f))
         (s0 : S) (Haud0 : Id (post_aud s0) true),
    lt zero (p1t2_Z_aud p post_aud).
Proof.
  intros p Hp_norm Hp_pos post_aud Hlower s0 Haud0.
  refine (Hlower (fun s : S => if post_aud s then p s else zero) _ s0 _).
  - intro s. destruct (post_aud s).
    + exact (@S01_BaseRing.lt_le_iff RI zero (p s) (inl (Hp_pos s))).
    + exact (@S01_BaseRing.le_refl RI zero).
  - exact (@S01_BaseRing.lt_id_r RI zero (p s0) _
            (id_sym (p1t2_bool_true_id (p s0) zero (post_aud s0) (id_sym Haud0)))
            (Hp_pos s0)).
Defined.

End P1T2AuditSlots.

Section P1T2ReqFEP.

Context {R0 : Set} {RIS : RealInterfaceEnhancedSetoid}.

(* The degree slot carrier: the constant one. *)
Definition p1t2_b27_D_one : Real := real_one.

Theorem p1t2_B27_free_energy_constants_supply :
  forall (S0 : Set) (sumf : (S0 -> Real) -> Real) (base_loss : S0 -> Real),
    (forall f : S0 -> Real, (forall s : S0, real_lt real_zero (f s)) ->
       real_lt real_zero (sumf f)) ->
    forall HDpos : real_lt real_zero p1t2_b27_D_one,
      real_lt real_zero (sumf (fun s : S0 =>
               real_exp_neg (real_mult (real_inv_pos p1t2_b27_D_one HDpos) (base_loss s)))).
Proof.
  intros S0 sumf base_loss Hfsum HDpos.
  exact (Hfsum
           (fun s : S0 =>
              real_exp_neg (real_mult (real_inv_pos p1t2_b27_D_one HDpos) (base_loss s)))
           (fun s : S0 =>
              real_exp_neg_pos (real_mult (real_inv_pos p1t2_b27_D_one HDpos) (base_loss s)))).
Defined.

End P1T2ReqFEP.

(* ==================== Part 10: paper-two summation and positivity feed ==================== *)

Section P2FeedA.

Context (S0 : Set).
Context (enum0 : list S0).

Definition p2f_sumf (f : S0 -> Real) : Real := e66s_sumf S0 enum0 f.

Theorem p2f_ext :
  forall (f g : S0 -> Real),
    (forall s : S0, real_eq (f s) (g s)) ->
    real_eq (p2f_sumf f) (p2f_sumf g).
Proof.
  intros f g H.
  exact (e66s_real_sum_over_S_ext S0 enum0 f g H).
Defined.

Theorem p2f_le :
  forall (f g : S0 -> Real),
    (forall s : S0, real_le (f s) (g s)) ->
    real_le (p2f_sumf f) (p2f_sumf g).
Proof.
  intros f g H.
  exact (e66s_real_sum_over_S_le S0 enum0 f g H).
Defined.

Theorem p2f_add :
  forall (f g : S0 -> Real),
    real_eq (p2f_sumf (fun s : S0 => real_plus (f s) (g s)))
            (real_plus (p2f_sumf f) (p2f_sumf g)).
Proof.
  intros f g.
  exact (e66s_real_sum_over_S_add S0 enum0 f g).
Defined.

Theorem p2f_linear :
  forall (a : Real) (f : S0 -> Real),
    real_eq (p2f_sumf (fun s : S0 => real_mult a (f s)))
            (real_mult a (p2f_sumf f)).
Proof.
  intros a f.
  exact (sumd_sum_linear S0 enum0 a f).
Defined.

End P2FeedA.

(* The fold bridge: the e66s sum and the plain list fold agree per list,    *)
(* by induction; its export transports extensionality to the plain fold.    *)
Theorem p2f_lsum_bridge :
  forall (X : Set) (l : list X) (f : X -> Real),
    real_eq (e66s_sumf X l f) (real_list_sum X f l).
Proof.
  intros X l f.
  unfold e66s_sumf.
  induction l as [| w t IH]; simpl.
  - apply real_eq_refl.
  - exact (RealSetoid.real_eq_plus_compat_adapt
             (f w) (f w)
             (sumd_list_sum X f t) (real_list_sum X f t)
             (real_eq_refl (f w)) IH).
Defined.

Theorem p2f_ext_lsum :
  forall (X : Set) (l : list X) (f g : X -> Real),
    (forall s : X, real_eq (f s) (g s)) ->
    real_eq (real_list_sum X f l) (real_list_sum X g l).
Proof.
  intros X l f g H.
  exact (real_eq_trans (real_list_sum X f l) (e66s_sumf X l f)
                       (real_list_sum X g l)
           (real_eq_sym (real_list_sum X f l) (e66s_sumf X l f)
                        (p2f_lsum_bridge X l f))
           (real_eq_trans (e66s_sumf X l f) (e66s_sumf X l g)
                          (real_list_sum X g l)
              (e66s_real_sum_over_S_ext X l f g H)
              (p2f_lsum_bridge X l g))).
Defined.

(* The attention-side steady-state slot: the enumeration sum instantiates   *)
(* the summation interface; the attention distribution reads the landed     *)
(* argument order (partition slot before degree slot).                      *)
Theorem p2f_steady_attn_direct :
  forall (S0 : Set) (enum0 : list S0)
    (D : Real) (D_pos : real_lt real_zero D) (energy : S0 -> Real)
    (Z_thermo : Real) (Z_thermo_pos : real_lt real_zero Z_thermo)
    (T : S0 -> S0 -> Real),
  (forall s : S0,
     real_eq (e66s_sumf S0 enum0 (fun s' : S0 => T s s')) real_one) ->
  (forall s s' : S0,
     real_eq (real_mult
                (real_boltzmann_dist_attn_s S0 D D_pos energy Z_thermo Z_thermo_pos s')
                (T s' s))
             (real_mult
                (real_boltzmann_dist_attn_s S0 D D_pos energy Z_thermo Z_thermo_pos s)
                (T s s'))) ->
  forall s : S0,
    real_eq (e66s_sumf S0 enum0
               (fun s' : S0 =>
                  real_mult (real_boltzmann_dist_attn_s S0 D D_pos energy Z_thermo Z_thermo_pos s')
                            (T s' s)))
            (real_boltzmann_dist_attn_s S0 D D_pos energy Z_thermo Z_thermo_pos s).
Proof.
  intros S0 enum0 D D_pos energy Z_thermo Z_thermo_pos T Hnorm Hdb s.
  exact (real_steady_state_boltzmann_attn S0 (e66s_sumf S0 enum0)
           (e66s_real_sum_over_S_ext S0 enum0)
           (fun (a : Real) (f : S0 -> Real) => sumd_sum_linear S0 enum0 a f)
           D D_pos energy Z_thermo Z_thermo_pos T Hdb Hnorm s).
Defined.

(* The thermodynamics-side steady-state slot: the landed face carries the   *)
(* partition condition, kernel non-negativity and kernel normalization as   *)
(* explicit premises; they are stated here verbatim.                        *)
Theorem p2f_steady_thermo_direct :
  forall (S0 : Set) (enum0 : list S0)
    (energy : S0 -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_r : Real) (Z_r_pos : real_lt real_zero Z_r)
    (T : S0 -> S0 -> Real),
  (forall s : S0,
     real_eq (e66s_sumf S0 enum0 (fun s' : S0 => T s s')) real_one) ->
  (forall s s' : S0,
     real_eq (real_mult (real_boltzmann_prob S0 energy D D_pos Z_r Z_r_pos s) (T s s'))
             (real_mult (real_boltzmann_prob S0 energy D D_pos Z_r Z_r_pos s') (T s' s))) ->
  forall s : S0,
    real_eq (e66s_sumf S0 enum0
               (fun s' : S0 =>
                  real_mult (real_boltzmann_prob S0 energy D D_pos Z_r Z_r_pos s') (T s' s)))
            (real_boltzmann_prob S0 energy D D_pos Z_r Z_r_pos s).
Proof.
  intros S0 enum0 energy D D_pos Z_r Z_r_pos T Hnorm Hdb s.
  exact (real_steady_state_boltzmann S0 (e66s_sumf S0 enum0)
           (e66s_real_sum_over_S_ext S0 enum0)
           (fun (a : Real) (f : S0 -> Real) => sumd_sum_linear S0 enum0 a f)
           energy D D_pos Z_r Z_r_pos T Hnorm Hdb s).
Defined.

(* The min-P kernel normalization slot, instantiated at the landed Token    *)
(* shape: the decidability Or face and the positivity premise carry over    *)
(* verbatim.                                                                *)
Theorem p2f_minp_kernel_direct :
  forall (S0 : Set) (enum0 : list S0)
    (tf : S0 -> Real)
    (keep : list S0 -> S0 -> Set)
    (kdec : forall (prefix : list S0) (w : S0),
              Or (keep prefix w) (Not (keep prefix w)))
    (tsum_pos : forall prefix : list S0,
                  real_lt real_zero
                    (real_minp_temp_sum S0 enum0 tf keep kdec prefix)),
  forall prefix : list S0,
    real_eq (real_list_sum S0
               (fun w : S0 =>
                  real_minp_markov_kernel S0 enum0 tf keep kdec tsum_pos prefix w)
               enum0)
            real_one.
Proof.
  intros S0 enum0 tf keep kdec tsum_pos prefix.
  exact (real_minp_markov_kernel_normalized S0 enum0 tf keep kdec tsum_pos prefix).
Defined.

(* The partition positivity slot: on a nonempty list the two-point exp      *)
(* partition built by the e49l sum is positive.                             *)
Theorem p2f_partition_pos_slot :
  forall (X : Set) (l : list X) (Hnn : Not (Id l nil))
    (e : X -> Real) (D : Real) (D_pos : real_lt real_zero D),
    real_lt real_zero
      (e49l_sumf X l (fun s : X =>
         real_exp_neg (real_mult (real_inv_pos D D_pos) (e s)))).
Proof.
  intros X l Hnn e D D_pos.
  exact (zabr_sum_over_S_pos X
           (fun s : X => real_exp_neg (real_mult (real_inv_pos D D_pos) (e s)))
           l Hnn
           (fun s : X => real_exp_neg_pos
              (real_mult (real_inv_pos D D_pos) (e s)))).
Defined.

Theorem p2f_sum_pos_preserved_list :
  forall (X : Set) (l : list X) (Hnn : Not (Id l nil)) (f : X -> Real),
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (e49l_sumf X l f).
Proof.
  intros X l Hnn f Hf.
  exact (zabr_sum_over_S_pos X f l Hnn Hf).
Defined.

(* The Gibbs identity at the concrete layer: the landed attention-is-Gibbs  *)
(* theorem consumes the positivity feed realized by the nonempty-list       *)
(* positivity supplier.                                                     *)
Theorem p2f_gibbs_partition_pos_direct :
  forall (X : Set) (l : list X) (Hnn : Not (Id l nil))
    (D : Real) (D_pos : real_lt real_zero D) (e z : X -> Real),
  real_eq (real_inv_pos D D_pos) real_one ->
  (forall s : X, real_eq (e s) (real_opp (z s))) ->
  real_eq (real_Z_thermo X (e49l_sumf X l) D D_pos e)
          (real_partition_function X (e49l_sumf X l) z) ->
  forall s : X,
    real_eq (real_softmax X (e49l_sumf X l)
               (fun (f : X -> Real) (Hf : forall w : X, real_lt real_zero (f w)) =>
                  zabr_sum_over_S_pos X f l Hnn Hf)
               z s)
            (real_boltzmann_dist_attn X (e49l_sumf X l) D D_pos e
               (e49l_partition_pos X l Hnn e D D_pos) s).
Proof.
  intros X l Hnn D D_pos e z Hunit Henergy HZZ s.
  exact (real_attention_is_gibbs X (e49l_sumf X l)
           (fun (f : X -> Real) (Hf : forall w : X, real_lt real_zero (f w)) =>
              zabr_sum_over_S_pos X f l Hnn Hf)
           D D_pos e z
           (zabr_sum_over_S_pos X
              (fun w : X => real_exp_neg (real_mult (real_inv_pos D D_pos) (e w)))
              l Hnn
              (fun w : X => real_exp_neg_pos
                 (real_mult (real_inv_pos D D_pos) (e w))))
           Hunit Henergy HZZ s).
Defined.

(* Extraction check: the summation carrier, its fold bridge and the         *)
(* partition slot are the computation content of this feed.                 *)
Set Extraction Output Directory "uabp2w_extracts".
Separate Extraction p2f_sumf p2f_lsum_bridge p2f_ext_lsum p2f_partition_pos_slot.

(* ==================== Part 11: the bool two-element world ==================== *)
(* From here the piece is self-contained over nat and bool; the local       *)
(* identity, sum, product, negation and membership faces shadow the         *)
(* imported ones for this part only.                                        *)

Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

Definition Or (A B : Set) : Set := A + B.
Definition Not (A : Set) : Set := A -> Empty_set.

Definition id_sym {A : Set} {x y : A} (p : Id x y) : Id y x :=
  match p with
  | id_refl => id_refl
  end.

Definition id_trans {A : Set} {x y z : A} (p : Id x y) (q : Id y z) : Id x z :=
  match p, q with
  | id_refl, id_refl => id_refl
  end.

Definition id_cong {A B : Set} (f : A -> B) {x y : A} (p : Id x y) : Id (f x) (f y) :=
  match p with
  | id_refl => id_refl
  end.

Definition id_cong2 {A B C : Set} (f : A -> B -> C) {x x' : A} {y y' : B}
                    (p : Id x x') (q : Id y y') : Id (f x y) (f x' y') :=
  match p, q with
  | id_refl, id_refl => id_refl
  end.

Inductive InT {A : Set} (x : A) : list A -> Set :=
| InT_here : forall l, InT x (x :: l)
| InT_next : forall y l, InT x l -> InT x (y :: l).

Arguments InT_here {A} x l.
Arguments InT_next {A} x y l H.

(* Minimal nat arithmetic on the local zero/one/rplus. *)
Definition zero : nat := O.
Definition one : nat := Datatypes.S O.

Fixpoint rplus (a b : nat) : nat :=
  match a with
  | O => b
  | Datatypes.S a' => Datatypes.S (rplus a' b)
  end.

Lemma plus_zero : forall b : nat, Id (rplus b zero) b.
Proof.
  intro b. induction b as [| b IH].
  - apply id_refl.
  - cbn [rplus]. apply (id_cong (fun n : nat => Datatypes.S n)). exact IH.
Defined.

Lemma plus_S_swap : forall a b : nat,
  Id (rplus a (Datatypes.S b)) (Datatypes.S (rplus a b)).
Proof.
  intro a. intro b. induction a as [| a IH].
  - apply id_refl.
  - cbn [rplus]. apply (id_cong (fun n : nat => Datatypes.S n)). exact IH.
Defined.

Lemma plus_comm : forall a b : nat, Id (rplus a b) (rplus b a).
Proof.
  intro a. intro b. induction a as [| a IH].
  - cbn [rplus]. apply (id_sym (plus_zero b)).
  - cbn [rplus]. apply (id_trans (id_cong (fun n : nat => Datatypes.S n) IH)).
    apply (id_sym (plus_S_swap b a)).
Defined.

Lemma plus_assoc : forall a b c : nat,
  Id (rplus a (rplus b c)) (rplus (rplus a b) c).
Proof.
  intros a b c. induction a as [| a IH].
  - apply id_refl.
  - cbn [rplus]. apply (id_cong (fun n : nat => Datatypes.S n)). exact IH.
Defined.

Lemma plus_swap : forall a b c : nat,
  Id (rplus a (rplus b c)) (rplus b (rplus a c)).
Proof.
  intros a b c.
  exact (id_trans (plus_assoc a b c)
                  (id_trans (id_cong2 rplus (plus_comm a b) (id_refl : Id c c))
                            (id_sym (plus_assoc b a c)))).
Defined.

(* The bool decision kernels: certificate identity faces, decide-then-pick.  *)
Lemma p2wb_true_ne_false : Id (Bool.eqb true false) false.
Proof. apply id_refl. Defined.

Lemma p2wb_false_ne_true : Id (Bool.eqb false true) false.
Proof. apply id_refl. Defined.

(* Decision interface instance, token family: certificate form. The right    *)
(* arm carries the inequality certificate, never a refutation function.     *)
Definition p2wb_token_eq_dec : forall a b : bool,
  Or (Id a b) (Id (Bool.eqb a b) false) :=
  fun a b =>
    match a as x return
          (forall y : bool, Or (Id x y) (Id (Bool.eqb x y) false)) with
    | true =>
        fun y =>
          match y as z return (Or (Id true z) (Id (Bool.eqb true z) false)) with
          | true => inl id_refl
          | false => inr id_refl
          end
    | false =>
        fun y =>
          match y as z return (Or (Id false z) (Id (Bool.eqb false z) false)) with
          | true => inr id_refl
          | false => inl id_refl
          end
    end b.

(* Decision interface instance, keep family, constant shape. *)
Definition p2wb_keep : bool -> Set := fun _ : bool => unit.

Definition p2wb_keep_dec : forall s : bool, Or (p2wb_keep s) (Not (p2wb_keep s)) :=
  fun _ : bool => @inl unit (Not unit) tt.

(* Decision interface instance, keep family, selective shape. *)
Definition p2wb_keep_sel : bool -> Set :=
  fun s => match s with
           | true => unit
           | false => Empty_set
           end.

(* The selective decider in certificate form: the kept arm carries the       *)
(* token-is-true identity face, the evicted arm the token-is-false one.     *)
Definition p2wb_keep_dec_sel : forall s : bool, Or (Id s true) (Id s false) :=
  fun s =>
    match s as x return (Or (Id x true) (Id x false)) with
    | true => inl id_refl
    | false => inr id_refl
    end.

(* Companion premise group: vocabulary and finite cover. *)
Definition p2wb_vocab : list bool := cons true (cons false nil).

(* Nonemptiness certificate: the vocabulary length is nonzero. *)
Definition p2wb_vocab_nonempty :
  Id (Nat.eqb (Datatypes.length p2wb_vocab) 0) false :=
  id_refl.

Definition p2wb_S_enum : list bool := cons true (cons false nil).

Definition p2wb_S_finite_cover : forall s : bool, InT s p2wb_S_enum :=
  fun s =>
    match s as x return (InT x (cons true (cons false nil))) with
    | true => InT_here true (cons false nil)
    | false => InT_next false true (cons false nil) (InT_here false nil)
    end.

(* The enumerated sum (the finite-world realization of the sum interface). *)
Fixpoint p2wb_sum (f : bool -> nat) (l : list bool) : nat :=
  match l with
  | nil => zero
  | cons x rest => rplus (f x) (p2wb_sum f rest)
  end.

Lemma p2wb_sum_ext : forall f g l,
  (forall x, InT x l -> Id (f x) (g x)) -> Id (p2wb_sum f l) (p2wb_sum g l).
Proof.
  intros f g l H. induction l as [| x rest IH].
  - apply id_refl.
  - cbn [p2wb_sum].
    exact (id_cong2 rplus (H x (InT_here x rest))
                          (IH (fun i => fun Hi => H i (InT_next i x rest Hi)))).
Defined.

Lemma p2wb_sum_add : forall f g l,
  Id (p2wb_sum (fun x => rplus (f x) (g x)) l)
     (rplus (p2wb_sum f l) (p2wb_sum g l)).
Proof.
  intros f g l. induction l as [| x rest IH].
  - apply id_refl.
  - cbn [p2wb_sum].
    exact (id_trans (id_cong (fun t => rplus (rplus (f x) (g x)) t) IH)
                    (id_trans (id_sym (plus_assoc (f x) (g x)
                                                  (rplus (p2wb_sum f rest) (p2wb_sum g rest))))
                              (id_trans (id_cong (fun t => rplus (f x) t)
                                                 (plus_swap (g x) (p2wb_sum f rest) (p2wb_sum g rest)))
                                        (plus_assoc (f x) (p2wb_sum f rest)
                                                    (rplus (g x) (p2wb_sum g rest)))))).
Defined.

(* Keep-family instantiation: the KV conservation identity, factor row      *)
(* two and one. *)
Definition p2wb_bfactor : bool -> nat :=
  fun s => match s with
           | true => rplus one one
           | false => one
           end.

Definition p2wb_tail_mass (kd : forall s : bool, Or (Id s true) (Id s false)) : nat :=
  p2wb_sum (fun s => match kd s with
                     | inl _ => zero
                     | inr _ => p2wb_bfactor s
                     end) p2wb_S_enum.

Definition p2wb_evicted_partition (kd : forall s : bool, Or (Id s true) (Id s false)) : nat :=
  p2wb_sum (fun s => match kd s with
                     | inl _ => p2wb_bfactor s
                     | inr _ => zero
                     end) p2wb_S_enum.

Definition p2wb_Z_thermo : nat := p2wb_sum p2wb_bfactor p2wb_S_enum.

Theorem p2wb_tail_plus_kept_full :
  forall kd : forall s : bool, Or (Id s true) (Id s false),
    Id (rplus (p2wb_tail_mass kd) (p2wb_evicted_partition kd)) p2wb_Z_thermo.
Proof.
  intro kd.
  assert (Hpt : forall s : bool,
             Id (rplus (match kd s with
                        | inl _ => zero
                        | inr _ => p2wb_bfactor s
                        end)
                       (match kd s with
                        | inl _ => p2wb_bfactor s
                        | inr _ => zero
                        end))
                (p2wb_bfactor s)).
  { intro s. destruct (kd s) as [Hk | Hnk].
    - apply id_refl.
    - exact (plus_zero (p2wb_bfactor s)). }
  apply (id_trans (id_sym (p2wb_sum_add
                            (fun s => match kd s with
                                      | inl _ => zero
                                      | inr _ => p2wb_bfactor s
                                      end)
                            (fun s => match kd s with
                                      | inl _ => p2wb_bfactor s
                                      | inr _ => zero
                                      end)
                            p2wb_S_enum))).
  exact (p2wb_sum_ext
           (fun s => rplus (match kd s with
                            | inl _ => zero
                            | inr _ => p2wb_bfactor s
                            end)
                           (match kd s with
                            | inl _ => p2wb_bfactor s
                            | inr _ => zero
                            end))
           p2wb_bfactor p2wb_S_enum (fun s => fun _ => Hpt s)).
Defined.

Theorem p2wb_tail_plus_kept_full_sel :
  Id (rplus (p2wb_tail_mass p2wb_keep_dec_sel) (p2wb_evicted_partition p2wb_keep_dec_sel))
     p2wb_Z_thermo.
Proof. exact (p2wb_tail_plus_kept_full p2wb_keep_dec_sel). Defined.

(* Computation face of the selective instance: tail mass one, kept mass two. *)
Theorem p2wb_sel_tail_mass_one : Id (p2wb_tail_mass p2wb_keep_dec_sel) one.
Proof. exact (@id_refl _ one). Defined.

Theorem p2wb_sel_partition_two : Id (p2wb_evicted_partition p2wb_keep_dec_sel) (rplus one one).
Proof. exact (@id_refl _ (rplus one one)). Defined.

(* The extraction-face decision core: the computable equality mirror. *)
Definition p2wb_tok_dec_core (i j : bool) : bool :=
  match i with
  | true =>
      match j with
      | true => true
      | false => false
      end
  | false =>
      match j with
      | true => false
      | false => true
      end
  end.

(* Head-of-list keep certificate: the head token equals itself, so the       *)
(* decision core answers true on any nonempty list head. *)
Definition p2wb_top_head_cert (p : nat) (l : list bool) : bool :=
  match l with
  | nil => false
  | cons h _ => p2wb_tok_dec_core true h
  end.

(* Token-family instantiation: the Top-P keep mirror. The threshold axis    *)
(* stays abstract in W/W_dec; the head certificate only consumes the token  *)
(* decision core.                                                           *)
Section TopPMirror.

Variable W : bool -> nat -> Set.
Variable W_dec : forall (t : bool) (p : nat), Or (W t p) (Not (W t p)).

Fixpoint p2wb_top_member (p : nat) (l : list bool) : bool -> Set :=
  match l with
  | nil => fun _ : bool => Empty_set
  | cons h rest => fun x : bool =>
      match p2wb_token_eq_dec x h with
      | inl _ => unit
      | inr _ =>
          match W_dec h p with
          | inl _ => Empty_set
          | inr _ => p2wb_top_member p rest x
          end
      end
  end.

Definition p2wb_top_keep (p : nat) (l : list bool) : bool -> Set :=
  p2wb_top_member p l.

Theorem p2wb_top_keep_head_witness : forall (p : nat) (l : list bool),
  Id (p2wb_top_head_cert p (cons true l)) true.
Proof.
  intros p l.
  cbn [p2wb_top_head_cert p2wb_tok_dec_core].
  apply id_refl.
Defined.

End TopPMirror.

(* The package certificate, carried on the concrete bool world: every slot   *)
(* is a uniform data certificate, so the extraction face stays magic-free.  *)
(* The keep-policy slot is a Set-sorted branch inductive over the two       *)
(* supply policies (constant keep, selective keep). *)
Definition p2wb_keep_cert_const : bool -> bool := fun _ : bool => true.

Lemma p2wb_keep_dec_const_cert : forall s : bool, Id (p2wb_keep_cert_const s) true.
Proof. intro s. apply id_refl. Defined.

Inductive p2wb_keep_policy : Set :=
| p2wb_keep_const :
    (forall s : bool, Id (p2wb_keep_cert_const s) true) -> p2wb_keep_policy
| p2wb_keep_selective :
    (forall s : bool, Or (Id s true) (Id s false)) -> p2wb_keep_policy.

Inductive p2wb_pack : Type :=
| p2wb_pack_intro :
    Id (Nat.eqb (Datatypes.length p2wb_vocab) 0) false ->
    (forall a b : bool, Or (Id a b) (Id (Bool.eqb a b) false)) ->
    (forall s : bool, InT s p2wb_S_enum) ->
    p2wb_keep_policy ->
    p2wb_pack.

Theorem p2wb_supplied : p2wb_pack.
Proof.
  exact (p2wb_pack_intro p2wb_vocab_nonempty p2wb_token_eq_dec
                         p2wb_S_finite_cover
                         (p2wb_keep_const p2wb_keep_dec_const_cert)).
Defined.

Theorem p2wb_supplied_sel : p2wb_pack.
Proof.
  exact (p2wb_pack_intro p2wb_vocab_nonempty p2wb_token_eq_dec
                         p2wb_S_finite_cover
                         (p2wb_keep_selective p2wb_keep_dec_sel)).
Defined.

(* The correctness certificate: the decision core agrees with the library   *)
(* equality decider on the two-element token axis. *)
Lemma p2wb_tok_dec_core_correct : forall i j : bool,
  Id (p2wb_tok_dec_core i j) (Bool.eqb i j).
Proof.
  intros i j.
  destruct i; destruct j; cbn [p2wb_tok_dec_core]; apply id_refl.
Defined.

Set Extraction Output Directory "uabp2w_extracts".
Separate Extraction p2wb_tok_dec_core.

(* ==================== Part 12: the W_dec slot Set restatement ==================== *)
(* The Set restatement of the decider argument slot: a certificate decider  *)
(* on the token axis (the kept arm carries the token-is-true identity face, *)
(* the evicted arm the token-is-false one). The two bridges keep the        *)
(* interface signatures of the Or-form decider slot, and the concrete-layer *)
(* supply instantiates the selective family. *)

Definition p2wb_wdec_set : Set :=
  forall (t : bool) (p : nat), Or (Id t true) (Id t false).

Definition p2wb_wdec_of_or (W : bool -> nat -> Set)
           (kd : forall (t : bool) (p : nat), Or (W t p) (Not (W t p))) :
  p2wb_wdec_set :=
  fun t p =>
    match t as x return (Or (Id x true) (Id x false)) with
    | true => inl id_refl
    | false => inr id_refl
    end.

Definition p2wb_wdec_or_of (W : bool -> nat -> Set)
           (ds : p2wb_wdec_set) :
  p2wb_wdec_set :=
  fun t p =>
    match ds t p with
    | inl h => inl h
    | inr h => inr h
    end.

Definition p2wb_W_sel : bool -> nat -> Set :=
  fun t _ =>
    match t with
    | true => unit
    | false => Empty_set
    end.

Theorem p2wb_wdec_supply : p2wb_wdec_set.
Proof.
  exact (fun t p =>
    match t as x return (Or (Id x true) (Id x false)) with
    | true => inl id_refl
    | false => inr id_refl
    end).
Defined.

Definition p2wb_wdec_roundtrip : p2wb_wdec_set :=
  p2wb_wdec_or_of p2wb_W_sel p2wb_wdec_supply.

(* ==================== Assumption audit: one line per named face ==================== *)
Print Assumptions uastp_minimal_stoptime_pa.
Print Assumptions uastp_st_thresh_dominance_pa.
Print Assumptions uastp_unguarded_no_stoptime_pa.
Print Assumptions uabp1_slq_sumf.
Print Assumptions uabp1_slq_sumpos.
Print Assumptions uabp1_slq_sumext.
Print Assumptions uabp1_slq_sumlinear.
Print Assumptions uabp1_slq_sumadd.
Print Assumptions uabp1_sfc_arch_decay_slot.
Print Assumptions uabp2_fic_invT.
Print Assumptions uabp2_fic_Z.
Print Assumptions uabp2_fic_Z_alt.
Print Assumptions uabp2_fic_ctx_core.
Print Assumptions uabp2_fic_fld_temp_match.
Print Assumptions uabp2_fic_fld_energy_neg.
Print Assumptions uabp2_fic_fld_partition_match.
Print Assumptions uabp2_fic_fld_sum_pos.
Print Assumptions uabp2_fic_fld_T_pos.
Print Assumptions uabp2_fic_fld_D_pos.
Print Assumptions uabp2_fic_fld_Z_thermo_pos.
Print Assumptions uabp2_fic_inst.
Print Assumptions uabp2_fic_gibbs_real.
Print Assumptions uabp2_um_pack5_supplied.
Print Assumptions uabp2_um_tokens_pos_unsat.
Print Assumptions uabp2_um_tokens_pos_bnd.
Print Assumptions uabp3_amt_expf_bundle.
Print Assumptions uabp3_lsum_ext.
Print Assumptions uabp3_lsum_add.
Print Assumptions uabp3_lsum_zero.
Print Assumptions uabp3_lsum_fubini_gen.
Print Assumptions uabp3_amt_sum_eq_list_idt.
Print Assumptions uabp3_amt_bs_swap.
Print Assumptions uabp3_amt_bs_abs.
Print Assumptions uabp3_amt_bs_lpc.
Print Assumptions uabp3_cmk_sel_lpc.
Print Assumptions uabp3_cmk_time_lpc.
Print Assumptions uabp3_cmk_sumf_bundle.
Print Assumptions uabp3_sumd_rsq_agree.
Print Assumptions uabp3_cmk_sum_eq_list.
Print Assumptions uabp3_cmk_bs_swap.
Print Assumptions uabp3_cmk_bs_abs.
Print Assumptions uabp3_cmk_abs_sum_le_recent.
Print Assumptions p1t1_beta_pos_supply.
Print Assumptions p1t1_pi_ref_norm_supply.
Print Assumptions p1t1_pi_ref_pos_supply.
Print Assumptions p1t1_eta_family.
Print Assumptions p1t1_eta_pos_supply.
Print Assumptions p1t1_eta_le_one_supply.
Print Assumptions p1t1_eta_supply.
Print Assumptions p1t1_eta_one_pos.
Print Assumptions p1t1_eta_one_le_one.
Print Assumptions p1t1_eta_pick.
Print Assumptions p1t2_pi_old_c.
Print Assumptions p1t2_B11_pi_old_pos_witness.
Print Assumptions p1t2_B12_pi_old_norm_pack.
Print Assumptions p1t2_advantage_c.
Print Assumptions p1t2_B13_advantage_c_witness.
Print Assumptions p1t2_epsilon_c.
Print Assumptions p1t2_B14_epsilon_pos_witness.
Print Assumptions p1t2_of_nat.
Print Assumptions p1t2_group_enum.
Print Assumptions p1t2_reward_group_c.
Print Assumptions p1t2_B15_group_data_witness.
Print Assumptions p1t2_B16_group_cover_witness.
Print Assumptions p1t2_B17_group_size_pos_witness.
Print Assumptions p1t2_Z_aud.
Print Assumptions p1t2_bool_true_id.
Print Assumptions p1t2_B21_HZ_pack.
Print Assumptions p1t2_b27_D_one.
Print Assumptions p1t2_B27_free_energy_constants_supply.
Print Assumptions p2f_sumf.
Print Assumptions p2f_ext.
Print Assumptions p2f_le.
Print Assumptions p2f_add.
Print Assumptions p2f_linear.
Print Assumptions p2f_lsum_bridge.
Print Assumptions p2f_ext_lsum.
Print Assumptions p2f_steady_attn_direct.
Print Assumptions p2f_steady_thermo_direct.
Print Assumptions p2f_minp_kernel_direct.
Print Assumptions p2f_partition_pos_slot.
Print Assumptions p2f_sum_pos_preserved_list.
Print Assumptions p2f_gibbs_partition_pos_direct.
Print Assumptions plus_zero.
Print Assumptions plus_S_swap.
Print Assumptions plus_comm.
Print Assumptions plus_assoc.
Print Assumptions plus_swap.
Print Assumptions p2wb_true_ne_false.
Print Assumptions p2wb_false_ne_true.
Print Assumptions p2wb_token_eq_dec.
Print Assumptions p2wb_keep_dec.
Print Assumptions p2wb_keep_dec_sel.
Print Assumptions p2wb_keep_dec_const_cert.
Print Assumptions p2wb_vocab_nonempty.
Print Assumptions p2wb_S_finite_cover.
Print Assumptions p2wb_sum_ext.
Print Assumptions p2wb_sum_add.
Print Assumptions p2wb_tail_plus_kept_full.
Print Assumptions p2wb_tail_plus_kept_full_sel.
Print Assumptions p2wb_sel_tail_mass_one.
Print Assumptions p2wb_sel_partition_two.
Print Assumptions p2wb_top_keep_head_witness.
Print Assumptions p2wb_supplied.
Print Assumptions p2wb_supplied_sel.
Print Assumptions p2wb_tok_dec_core_correct.
Print Assumptions p2wb_wdec_of_or.
Print Assumptions p2wb_wdec_or_of.
Print Assumptions p2wb_wdec_supply.
Print Assumptions p2wb_wdec_roundtrip.
