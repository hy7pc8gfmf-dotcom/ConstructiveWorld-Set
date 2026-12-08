(* ========================================================================= *)
(* Mission. UpReqConcB2Time (born-clean Set-carrier recast): Unconditional mixing-time  *)
(*   terminal block for the concrete 2D mixed-sign logit kernel on the one-point world  *)
(*   unit: the expf mono dual pair; world data and kernel instance (z := temp * dot (q  *)
(*   s) (k s'), Delta := temp * max|dot| + 1, positivity and z bounds); the             *)
(*   kernel/fold/iterator instantiation; the TV nonnegativity lemma; the closing        *)
(*   certificates; two terminal theorems (explicit step count below any positive        *)
(*   budget, strict and weak); computed smoke pins.                                     *)
(* Dependencies. S01..S15 (RealInterfaceEnhancedMod, expf chain), UpReqAlgebra,         *)
(*   UpReqSumD, UpReqConcSoftmax (csm sums), UpReqSampling (rsq_bs_kernel, k_titer,     *)
(*   rsq_bs_list_sum), UpReqConcMixSel (cmk_attention_mixing_time(_le)), UpReqConcB1,   *)
(*   UpReqConcB2; Stdlib List, QArith, Lia.                                             *)
(* References. S02 real_lt/real_eq/real_le Set carriers, QeqT/QltT; UpReqConcFin2 face  *)
(*   rebinding; UpReqConcB1 assembly + b1_enum_ne.                                      *)
(* Constructivity. All statement faces are Set-carried: lt/le/req are locally re-bound  *)
(*   to the concrete S02 families real_lt/real_le/real_eq (the projections of the       *)
(*   global instance RealEnhancedReal unfold to exactly these), so every terminal       *)
(*   conclusion is a sigT extraction unit; definitions are transparent (Defined). The   *)
(*   sole opaque exception cbt_enum_ne is a Not-face certificate (S01 Not A := A ->     *)
(*   Empty_set), discharged by discriminate, fed to kernel slots with no elimination    *)
(*   site (b1_enum_ne precedent); the In-face certificate cbt_lmax_complete likewise    *)
(*   feeds the landed cb2_z_lb_all/cb2_z_ub_all; mirrors are Set-sorted (S01 And/Or/Id, *)
(*   S02 QltT/QeqT); no classical logic, no axioms, zero admits.                        *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" UpReqConcB2Time.v               *)
(* ========================================================================= *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Lia.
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
Require Import UpReqConcSoftmax.
Require Import UpReqSampling.
Require Import UpReqConcMixSel.
Require Import UpReqConcB1.
Require Import UpReqConcB2.
Require Import AttnDoeblin.
Import RealInterfaceEnhancedMod.
Import ListNotations.

(* ---- Face-carrier rebinding: the statement faces are typed by the ---- *)
(* concrete S02 families; on the fixed global instance these coincide    *)
(* with the class projections, so every body typechecks under conversion.---- *)
Local Abbreviation lt := real_lt.
Local Abbreviation le := real_le.
Local Abbreviation req := real_eq.

(* ============================================================ *)
(* Section 1. The expf monotonicity dual pair (the S03/S07 concrete     *)
(* exponential, with the le-face split branchwise over the constructive *)
(* disjunction real_le = Or real_lt real_eq).                           *)
(* ============================================================ *)

Definition cbt_expf : Real -> Real := cauchy_real_exp.

(* Strict monotonicity, direct. *)
Lemma cbt_expf_mono_lt : forall a b : Real,
  lt a b -> lt (cbt_expf a) (cbt_expf b).
Proof. intros a b H. exact (cauchy_real_exp_mono a b H). Defined.

(* Weak monotonicity: each disjunct discharged by its own engine. *)
Lemma cbt_expf_mono_le : forall a b : Real,
  le a b -> le (cbt_expf a) (cbt_expf b).
Proof.
  intros a b H. destruct H as [Hlt | Heq].
  - exact (inl (cauchy_real_exp_mono a b Hlt)).
  - exact (inr (cauchy_real_exp_wd a b Heq)).
Defined.

(* ============================================================ *)
(* Section 2. World data and kernel instantiation (the one-point world  *)
(* with the 2D mixed-sign logit vectors).                               *)
(* ============================================================ *)

Definition cbt_q : unit -> list Real :=
  fun _ : unit => real_one :: real_opp real_one :: nil.
Definition cbt_k : unit -> list Real :=
  fun _ : unit => real_opp real_one :: real_one :: nil.
Definition cbt_lmax : list (list Real * list Real) := (cbt_q tt, cbt_k tt) :: nil.

(* Completeness certificate: the constant vectors reduce by beta, so the *)
(* pair is the head of the singleton cap list. *)
Lemma cbt_lmax_complete : forall s s' : unit, In (cbt_q s, cbt_k s') cbt_lmax.
Proof.
  intros s s'.
  unfold cbt_lmax.
  simpl.
  left.
  reflexivity.
Defined.

(* The unit temperature. *)
Definition cbt_temp : Real := one.

Lemma cbt_temp_pos : lt zero cbt_temp.
Proof. unfold cbt_temp. exact one_pos. Defined.

(* Kernel value and cap: the +1-unit slack assembly from UpReqConcB2. *)
Definition cbt_z (s s' : unit) : Real := cb2_z unit cbt_q cbt_k cbt_temp s s'.
Definition cbt_Delta_core : Real := cb2_Delta_core cbt_temp cbt_lmax.
Definition cbt_Delta : Real := cb2_Delta cbt_temp cbt_lmax.

(* Positivity of the slack cap: the strict half carries eps = 1#2. *)
Lemma cbt_Delta_pos : lt zero cbt_Delta.
Proof. exact (cb2_Delta_pos cbt_temp one_pos cbt_lmax). Defined.

(* Two-sided z bounds; the landed all-forms absorb the completeness *)
(* certificate, so the statements carry no In premise. *)
Lemma cbt_z_lb : forall s s' : unit, le (opp cbt_Delta) (cbt_z s s').
Proof.
  intros s s'.
  exact (cb2_z_lb_all unit cbt_q cbt_k cbt_temp one_pos cbt_lmax
           cbt_lmax_complete s s').
Defined.

Lemma cbt_z_ub : forall s s' : unit, le (cbt_z s s') cbt_Delta.
Proof.
  intros s s'.
  exact (cb2_z_ub_all unit cbt_q cbt_k cbt_temp one_pos cbt_lmax
           cbt_lmax_complete s s').
Defined.

(* Enumerated sum on the one-point enumeration. *)
Definition cbt_sumf (f : unit -> Real) : Real := @csm_sumf unit [tt] f.

(* Enum nonemptiness in the Set-sorted slot form demanded by the upstream *)
(* interfaces (S01 Not A := A -> Empty_set). This Not-face certificate has *)
(* no informative inhabitant; it is discharged by discriminate, closed    *)
(* opaque, and fed to the kernel slots with no elimination site, exactly  *)
(* like the certified b1_enum_ne of UpReqConcB1 (disclosed in the header). *)
Definition cbt_enum_ne : Not ([tt] = (@nil unit)).
Proof. intro H. discriminate H. Qed.

(* The two folding machines agree definitionally on the one-element list. *)
Lemma cbt_sum_eq_list : forall g : unit -> Real,
  req (cbt_sumf g) (rsq_bs_list_sum unit g [tt]).
Proof. intro g. exact (req_refl (rsq_bs_list_sum unit g [tt])). Defined.

(* The softmax kernel: all slots fed concretely. *)
Definition cbt_kernel : unit -> unit -> Real :=
  rsq_bs_kernel unit cbt_sumf [tt] cbt_enum_ne
    cbt_temp cbt_temp_pos cbt_Delta cbt_z cbt_z_lb cbt_sum_eq_list.

(* ============================================================ *)
(* Section 3. Sum-interface slots and the TV nonnegativity lemma (the   *)
(* plain one-element triangle and the mass-premise resolution).         *)
(* ============================================================ *)

(* The triangle slot as a plain one-element bound: |cbt_sumf f| reads    *)
(* |f tt + 0| hence |f tt|, while cbt_sumf of the abs-composition reads  *)
(* |f tt| + 0 hence |f tt|; req rewrites on both sides and le_refl close *)
(* the chain. *)
Lemma cbt_abs_sum_le : forall f : unit -> Real,
  le (abs (cbt_sumf f)) (cbt_sumf (fun s : unit => abs (f s))).
Proof.
  intro f.
  assert (Hle0 : le (abs (plus (f tt) zero)) (abs (f tt))).
  { exact (le_id_l _ _ _
             (req_abs_compat (plus (f tt) zero) (f tt) (plus_zero (f tt)))
             (le_refl (abs (f tt)))). }
  exact (le_id_r _ _ _ (req_sym _ _ (plus_zero (abs (f tt)))) Hle0).
Defined.

(* Per-eps side form of the triangle slot (recorded for slot exchanges;  *)
(* the plain slot above feeds this assembly). *)
Definition cbt_abs_sum_le_eps : forall (f : unit -> Real) (eps : Real),
  lt zero eps ->
  le (abs (cbt_sumf f)) (plus (cbt_sumf (fun s : unit => abs (f s))) eps) :=
  csm_abs_sum_le_eps unit [tt].

(* The inverse of two as a positive constant. *)
Definition cbt_inv_two : Real := inv_pos (plus one one) req_two_pos.

(* Total variation between two distributions. *)
Definition cbt_tv (mu nu : unit -> Real) : Real :=
  mult cbt_inv_two (cbt_sumf (fun s : unit => abs (req_minus (mu s) (nu s)))).

(* Nonnegativity of TV under the mass-one premises: the premises force   *)
(* the single difference to be zero, so the abs chain is nonnegative     *)
(* without any case analysis. *)
Lemma cbt_tv0 : forall mu nu : unit -> Real,
  req (cbt_sumf mu) one -> req (cbt_sumf nu) one -> le zero (cbt_tv mu nu).
Proof.
  intros mu nu Hmu Hnu.
  assert (Hmu0 : req (mu tt) one).
  { exact (req_trans _ _ _ (req_sym _ _ (plus_zero (mu tt))) Hmu). }
  assert (Hnu0 : req (nu tt) one).
  { exact (req_trans _ _ _ (req_sym _ _ (plus_zero (nu tt))) Hnu). }
  assert (Hw0 : req (req_minus (mu tt) (nu tt)) zero).
  { exact (req_trans _ _ _
             (req_plus_compat (mu tt) one (opp (nu tt)) (opp one)
                Hmu0 (req_opp_compat (nu tt) one Hnu0))
             (plus_opp one)). }
  assert (Habs : le zero (abs (req_minus (mu tt) (nu tt)))).
  { exact (le_id_r _ _ _
             (req_sym _ _ (req_abs_compat (req_minus (mu tt) (nu tt)) zero Hw0))
             (le_id_r zero zero (abs zero)
                (req_sym _ _ abs_zero) (le_refl zero))). }
  assert (Hprod : le zero (mult (abs (req_minus (mu tt) (nu tt))) cbt_inv_two)).
  { exact (le_id_l _ _ _
             (req_sym _ _
                (req_trans _ _ _ (mult_comm zero cbt_inv_two)
                   (mult_zero cbt_inv_two)))
             (le_mult_compat_weak zero (abs (req_minus (mu tt) (nu tt)))
                cbt_inv_two
                (lt_le_iff zero cbt_inv_two
                   (inl (inv_pos_pos (plus one one) req_two_pos)))
                Habs)). }
  assert (Hsw : le zero (mult cbt_inv_two (abs (req_minus (mu tt) (nu tt))))).
  { exact (le_id_r _ _ _ (mult_comm (abs (req_minus (mu tt) (nu tt))) cbt_inv_two)
             Hprod). }
  unfold cbt_tv.
  exact (le_id_r _ _ _
           (req_mult_compat cbt_inv_two cbt_inv_two
              (abs (req_minus (mu tt) (nu tt)))
              (plus (abs (req_minus (mu tt) (nu tt))) zero)
              (req_refl cbt_inv_two)
              (req_sym _ _ (plus_zero (abs (req_minus (mu tt) (nu tt))))))
           Hsw).
Defined.

(* The iterated kernel: the upstream iterator fed the full B2 data. *)
Definition cbt_titer (n : nat) (mu : unit -> Real) : unit -> Real :=
  k_titer unit cbt_sumf [tt] cbt_enum_ne cbt_temp cbt_temp_pos
          cbt_Delta cbt_z cbt_z_lb cbt_sum_eq_list n mu.

(* ============================================================ *)
(* Section 4. The closing certificates and the two unconditional        *)
(* terminal theorems (every slot fed explicitly; the terminal statement *)
(* carries no interface, Arch, or certificate premise).                 *)
(* ============================================================ *)

Definition cbt_mixing_cert :=
  cmk_attention_mixing_time
    real_lt_plus_compat_lt_le          (* the lt_plus_compat_lt_le slot *)
    unit cbt_sumf
    (csm_sum_ext unit [tt])            (* sum_ext *)
    (csm_sum_linear unit [tt])         (* sum_linear *)
    (csm_sum_add unit [tt])            (* sum_add *)
    (csm_sum_le unit [tt])             (* sum_le *)
    cbt_abs_sum_le                     (* abs_sum_le_h slot: plain one-element bound *)
    [tt] cbt_enum_ne                   (* enum / enum_nonempty (certificate feed) *)
    cbt_temp cbt_temp_pos              (* temp (concretely positive) *)
    cbt_Delta cbt_Delta_pos            (* Delta (+1 slack assembly) and its strict half *)
    cbt_z cbt_z_lb cbt_z_ub            (* the concrete logit kernel with two-sided bounds *)
    (fun f : unit -> unit -> Real => cb1_swap_lists unit f [tt] [tt])  (* bs_swap *)
    cb1_bs_abs                         (* bs_abs *)
    real_lt_plus_compat_lt_le          (* bs_lpc slot: the same lemma, same shape *)
    cbt_sum_eq_list.

Definition cbt_mixing_cert_le :=
  cmk_attention_mixing_time_le
    real_lt_plus_compat_lt_le
    unit cbt_sumf
    (csm_sum_ext unit [tt])
    (csm_sum_linear unit [tt])
    (csm_sum_add unit [tt])
    (csm_sum_le unit [tt])
    cbt_abs_sum_le
    [tt] cbt_enum_ne
    cbt_temp cbt_temp_pos
    cbt_Delta cbt_Delta_pos
    cbt_z cbt_z_lb cbt_z_ub
    (fun f : unit -> unit -> Real => cb1_swap_lists unit f [tt] [tt])
    cb1_bs_abs
    real_lt_plus_compat_lt_le
    cbt_sum_eq_list.

(* Terminal theorem, strict form. *)
Theorem cbt_unconditional_mixing_time :
  forall mu nu : unit -> Real,
  req (cbt_sumf mu) one -> req (cbt_sumf nu) one ->
  forall budget : Real, lt zero budget ->
  sigT (fun k : nat =>
    lt (cbt_tv (cbt_titer k mu) (cbt_titer k nu)) budget).
Proof.
  intros mu nu Hmu Hnu budget Hbudget.
  exact (cbt_mixing_cert mu nu Hmu Hnu budget Hbudget
           cb1_arch (cbt_tv0 mu nu Hmu Hnu)).
Defined.

(* Terminal theorem, weak form. *)
Theorem cbt_unconditional_mixing_time_le :
  forall mu nu : unit -> Real,
  req (cbt_sumf mu) one -> req (cbt_sumf nu) one ->
  forall budget : Real, lt zero budget ->
  sigT (fun k : nat =>
    le (cbt_tv (cbt_titer k mu) (cbt_titer k nu)) budget).
Proof.
  intros mu nu Hmu Hnu budget Hbudget.
  exact (cbt_mixing_cert_le mu nu Hmu Hnu budget Hbudget
           cb1_arch (cbt_tv0 mu nu Hmu Hnu)).
Defined.

(* ============================================================ *)
(* Section 5. Computed smoke pins: the kernel value, the cap core, the  *)
(* slack cap and the strict-half margin reduce at index 5 by            *)
(* computation alone (Set-carried QeqT / QltT faces).                   *)
(* ============================================================ *)

Definition cbt_smoke_z : QeqT (projT1 (cbt_z tt tt) 5%nat) (-2)%Q.
Proof. unfold QeqT. reflexivity. Defined.

Definition cbt_smoke_Delta_core : QeqT (projT1 cbt_Delta_core 5%nat) 2%Q.
Proof. unfold QeqT. reflexivity. Defined.

Definition cbt_smoke_Delta : QeqT (projT1 cbt_Delta 5%nat) 3%Q.
Proof. unfold QeqT. reflexivity. Defined.

Definition cbt_smoke_gap : QltT (1#2)%Q
  (projT1 cbt_Delta 5%nat - projT1 (cbt_z tt tt) 5%nat).
Proof. unfold QltT. reflexivity. Defined.

(* ============ Assumption audit: one line per named face ============ *)
Print Assumptions cbt_expf.
Print Assumptions cbt_expf_mono_lt.
Print Assumptions cbt_expf_mono_le.
Print Assumptions cbt_q.
Print Assumptions cbt_k.
Print Assumptions cbt_lmax.
Print Assumptions cbt_lmax_complete.
Print Assumptions cbt_temp.
Print Assumptions cbt_temp_pos.
Print Assumptions cbt_z.
Print Assumptions cbt_Delta_core.
Print Assumptions cbt_Delta.
Print Assumptions cbt_Delta_pos.
Print Assumptions cbt_z_lb.
Print Assumptions cbt_z_ub.
Print Assumptions cbt_sumf.
Print Assumptions cbt_enum_ne.
Print Assumptions cbt_sum_eq_list.
Print Assumptions cbt_kernel.
Print Assumptions cbt_abs_sum_le.
Print Assumptions cbt_abs_sum_le_eps.
Print Assumptions cbt_inv_two.
Print Assumptions cbt_tv.
Print Assumptions cbt_tv0.
Print Assumptions cbt_titer.
Print Assumptions cbt_mixing_cert.
Print Assumptions cbt_mixing_cert_le.
Print Assumptions cbt_unconditional_mixing_time.
Print Assumptions cbt_unconditional_mixing_time_le.
Print Assumptions cbt_smoke_z.
Print Assumptions cbt_smoke_Delta_core.
Print Assumptions cbt_smoke_Delta.
Print Assumptions cbt_smoke_gap.
