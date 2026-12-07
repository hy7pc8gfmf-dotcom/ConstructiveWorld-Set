(* ==================================================================================== *)
(* Module   : ToyR_EntropyMonoSplitInst                                                 *)
(* Mission. Landing piece for the entropy-monolith split certificate family: the le-zero*)
(*             identity block with its concrete-Real discharge; the energy pin and two  *)
(*             KL growth/decay loading theorems; the one-over-(1-v)^k family with       *)
(*             expansion, existence and coefficient-fingerprint faces (Q statements     *)
(*             recast on the Set QeqT/QltT/sigT/Not faces); the force-is-gradient,      *)
(*             attractor and macro-loss slots; the enumerated-sum instantiations; four  *)
(*             writeoff forwarders; partition-positivity conditionals.                  *)
(* Dependencies. S01_BaseRing through S15_TailFEPUp, UpReqTempDefs,                     *)
(*             UpReqEntropyDeficitTemp, UpReqEntropyMaxTemp, UpReqAlgebra, UpReqSumD,   *)
(*             UpReqSampling, UpReqBranchPos, G12_ZPosFam, AttnDoeblin,                 *)
(*             IdSlotTranslate, S13_NLiveAudit, fa51_sumpos_id, fa53_compat_abs,        *)
(*             fa56_id_carrier, fa56b_ext, fa56c_ext; Stdlib QArith_base/Qring/List.    *)
(* References. This development; statement faces follow the homonymous baseline module, *)
(*             retyped against the landed Set faces; the Q nonzero recast follows the   *)
(*             landed Not (QeqT x 0) shape.                                             *)
(* Constructivity. Every statement face is carried by Set: order and equality predicates*)
(*             are interface fields and the real_eq / real_lt / real_le faces; Q        *)
(*             statements use QeqT / QltT with Set-sorted Not and sigT witnesses; zero  *)
(*             axioms, zero admits, every face closes Defined; the numeric pin closes   *)
(*             by vm_compute then reflexivity.                                          *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" ToyR_EntropyMonoSplitInst.v     *)
(*             (single shot).                                                           *)
(* ==================================================================================== *)

Require Import S01_BaseRing.
Require Import fa53_compat_abs.

(* ============================ ali block: le zero a -> Id (abs a) a, symmetric and multiplication wrappers ============================ *)

(* Layer 1: the abstract interface block (same context shape as fa53:
   RI_base subsumption projection plus an Existing Instance so bare
   field names resolve; DO is the optional decidable order extension). *)
Section AbsLeIdAbstract.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

(* Main face: abs_ge_zero_id slot statement, discharged by the fa53
   decidable-order trichotomy elimination. *)
Theorem ali_abs_ge_zero_id : forall a : R, le zero a -> Id (abs a) a.
Proof.
  intros a Ha.
  exact (@fa53_abs_ge_zero_id_dec RI DO a Ha).
Defined.

(* Reverse shape: le zero a -> a == |a| (the other rewrite direction). *)
Theorem ali_abs_ge_zero_id_sym : forall a : R, le zero a -> Id a (abs a).
Proof.
  intros a Ha.
  exact (id_sym (ali_abs_ge_zero_id a Ha)).
Defined.

(* Left multiplication wrapper: feed id_cong preassembled. *)
Theorem ali_abs_id_mult_l : forall a b : R, le zero a -> Id (mult (abs a) b) (mult a b).
Proof.
  intros a b Ha.
  exact (id_cong (fun w => mult w b) (ali_abs_ge_zero_id a Ha)).
Defined.

(* Right multiplication wrapper. *)
Theorem ali_abs_id_mult_r : forall a b : R, le zero b -> Id (mult a (abs b)) (mult a b).
Proof.
  intros a b Hb.
  exact (id_cong (fun w => mult a w) (ali_abs_ge_zero_id b Hb)).
Defined.

End AbsLeIdAbstract.

(* Layer 2: concrete Real discharge. The Cauchy real layer carries
   Real := sigT (fun u : Qseq => cauchy u); real_le := Or real_lt real_eq,
   decided branch by branch. The concrete Requires sit after the abstract
   section so concrete names cannot shadow interface projections. *)
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.

Theorem ali_real_abs_ge_zero_id :
  forall a : Real, real_le real_zero a -> real_eq (real_abs a) a.
Proof.
  intros a H.
  unfold real_le in H.
  destruct H as [Hlt | Heq].
  - (* 0 < a: the strict pointwise face supplies it directly *)
    exact (real_abs_pos_req a Hlt).
  - (* 0 == a: |a| == |0| == 0 == a (compat plus zero plus sym chain) *)
    apply (real_eq_trans _ (real_abs real_zero)).
    + apply (RealSetoid.real_eq_abs_compat a real_zero).
      apply real_eq_sym.
      exact Heq.
    + apply (real_eq_trans _ real_zero).
      * exact real_abs_zero_req.
      * exact Heq.
Defined.

(* G1 self-audit: explicit Print Assumptions lines. *)
Print Assumptions ali_abs_ge_zero_id.
Print Assumptions ali_abs_ge_zero_id_sym.
Print Assumptions ali_abs_id_mult_l.
Print Assumptions ali_abs_id_mult_r.
Print Assumptions ali_real_abs_ge_zero_id.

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
Require Import UpReqEntropyMaxTemp.

(* ============================================================ *)
(* Section EntropyMonoSplitInst: the interface face mirrors the   *)
(*   EmsEntropyMonoSplit source section (sum face slots plus peak *)
(*   temperature plus energy). Certificate slots enter as explicit *)
(*   premises; this piece's mission is to load the certificates.  *)
(* ============================================================ *)
Section EntropyMonoSplitInst.

Variable S : Type.
Variable real_sum_over_S : (S -> Real) -> Real.
Variable real_sum_pos_preserved :
  forall (f : S -> Real),
    (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (real_sum_over_S f).
Variable real_sum_over_S_ext : forall (f g : S -> Real),
  (forall s : S, real_eq (f s) (g s)) -> real_eq (real_sum_over_S f) (real_sum_over_S g).
Variable real_sum_over_S_le : forall (f g : S -> Real),
  (forall s : S, real_le (f s) (g s)) -> real_le (real_sum_over_S f) (real_sum_over_S g).
Variable real_sum_over_S_linear : forall (a : Real) (f : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
          (real_mult a (real_sum_over_S f)).
Variable real_sum_over_S_add : forall (f g : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
          (real_plus (real_sum_over_S f) (real_sum_over_S g)).
Variable T_star : Real.
Variable T_star_pos : real_lt real_zero T_star.
Variable energy : S -> Real.

(* Abbreviations shaped exactly as the source-section equivalents, so
   the slot statements line up verbatim after the renaming. The KL
   direction rule is kept from the source: p_u takes the first
   distribution position, the peak distribution the reference position. *)
Let emsi_bt (u : Real) (Hu : real_lt real_zero u) : S -> Real :=
  real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved u Hu energy.
Let emsi_bt_pos (u : Real) (Hu : real_lt real_zero u) :
  forall s : S, real_lt real_zero (emsi_bt u Hu s) :=
  real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved u Hu energy.
Let emsi_kl (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_KL_temp S real_sum_over_S real_sum_pos_preserved T_star T_star_pos energy
               (emsi_bt u Hu) (emsi_bt_pos u Hu).

(* Bridging lemma one (self pin): the per-temperature energy expectation
   pins to itself; the left lambda is definitionally the renamed
   boltzmann expectation, so real_eq_refl carries it. *)
Lemma emsi_energy_pin_self :
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq
      (real_sum_over_S (fun s : S => real_mult (emsi_bt u Hu s) (energy s)))
      (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
         u Hu energy).
Proof.
  intros u Hu.
  exact (real_eq_refl           (real_sum_over_S              (fun s : S => real_mult (emsi_bt u Hu s) (energy s)))).
Defined.

(* Bridging lemma two (order algebra, difference nonnegative):
   a <= b gives 0 <= b - a. Compat adds -a on both sides, then the
   left end is restated from (a + -a) to 0 by the setoid identity. *)
Lemma emsi_le_diff_ge_zero :
  forall a b : Real,
    real_le a b -> real_le real_zero (real_plus b (real_opp a)).
Proof.
  intros a b Hab.
  apply (RealSetoid.real_le_id_l real_zero           (real_plus a (real_opp a))           (real_plus b (real_opp a))           (real_eq_sym (real_plus a (real_opp a)) real_zero              (real_plus_opp a))).
  exact (real_le_plus_compat a b (real_opp a) (real_opp a) Hab           (real_le_refl (real_opp a))).
Defined.

(* Bridging lemma three (eps relaxation lift): 0 <= X and 0 < eps
   give 0 <= X + eps. Compat adds eps on both sides, the left end
   (0 + 0) restated to 0. *)
Lemma emsi_le_plus_eps :
  forall X eps : Real,
    real_le real_zero X -> real_lt real_zero eps ->
    real_le real_zero (real_plus X eps).
Proof.
  intros X eps HX Heps.
  apply (RealSetoid.real_le_id_l real_zero           (real_plus real_zero real_zero)           (real_plus X eps)           (real_eq_sym (real_plus real_zero real_zero) real_zero              (real_plus_zero real_zero))).
  exact (real_le_plus_compat real_zero X real_zero eps HX           (real_le_from_lt_aux real_zero eps Heps)).
Defined.

(* Mirror corollary of the registered KL-plus-eps certificate with all
   sixteen arguments applied explicitly, the temperature slot restated
   at the peak: 0 <= KL(p || p_peak) + eps under normalization,
   pointwise positivity and eps positivity. *)
Corollary emsi_kl_ge_zero_eps_mirror :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (real_sum_over_S p) real_one ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus
           (real_KL_temp S real_sum_over_S real_sum_pos_preserved
              T_star T_star_pos energy p Hp)
           eps).
Proof.
  intros p Hp Hnp eps Heps.
  exact (real_KL_temp_ge_zero_eps           S real_sum_over_S real_sum_pos_preserved           real_sum_over_S_ext real_sum_over_S_le real_sum_over_S_linear           real_sum_over_S_add           T_star T_star_pos energy p Hp Hnp eps Heps).
Defined.

(* Loading theorem one (energy pin): the slice supply transports through
   the self pin, constraint content carried by the explicit premise. *)
Theorem inst_pinned :
  (forall (u : Real) (Hu : real_lt real_zero u),
     real_eq
       (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
          u Hu energy)
       (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
          T_star T_star_pos energy)) ->
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq
      (real_sum_over_S (fun s : S => real_mult (emsi_bt u Hu s) (energy s)))
      (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
         T_star T_star_pos energy).
Proof.
  intros Hslice u Hu.
  exact (real_eq_trans           (real_sum_over_S              (fun s : S => real_mult (emsi_bt u Hu s) (energy s)))           (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved              u Hu energy)           (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved              T_star T_star_pos energy)           (emsi_energy_pin_self u Hu)           (Hslice u Hu)).
Defined.

(* Loading theorem one, twin at the peak: the supply degenerates to
   reflexivity, the slot face is the self-pin face. *)
Theorem inst_pinned_at_peak :
  real_eq
    (real_sum_over_S
       (fun s : S => real_mult (emsi_bt T_star T_star_pos s) (energy s)))
    (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
       T_star T_star_pos energy).
Proof.
  exact (emsi_energy_pin_self T_star T_star_pos).
Defined.

(* Loading theorem two (KL growth, right of the peak): plain growth in
   the supply restated as a difference and lifted by eps. *)
Theorem inst_kl_right :
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le T_star u -> real_le u v ->
     real_le (emsi_kl u Hu) (emsi_kl v Hv)) ->
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le T_star u -> real_le u v ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus (real_plus (emsi_kl v Hv) (real_opp (emsi_kl u Hu))) eps).
Proof.
  intros Hgrowth u v Hu Hv Htu Huv eps Heps.
  exact (emsi_le_plus_eps           (real_plus (emsi_kl v Hv) (real_opp (emsi_kl u Hu))) eps           (emsi_le_diff_ge_zero (emsi_kl u Hu) (emsi_kl v Hv)              (Hgrowth u v Hu Hv Htu Huv))           Heps).
Defined.

(* Loading theorem three (KL decay toward the peak, left of it): plain
   decay in the supply restated through the same two bridges. *)
Theorem inst_kl_left :
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le u v -> real_le v T_star ->
     real_le (emsi_kl v Hv) (emsi_kl u Hu)) ->
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le u v -> real_le v T_star ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus (real_plus (emsi_kl u Hu) (real_opp (emsi_kl v Hv))) eps).
Proof.
  intros Hdecay u v Hu Hv Huv Hvt eps Heps.
  exact (emsi_le_plus_eps           (real_plus (emsi_kl u Hu) (real_opp (emsi_kl v Hv))) eps           (emsi_le_diff_ge_zero (emsi_kl v Hv) (emsi_kl u Hu)              (Hdecay u v Hu Hv Huv Hvt))           Heps).
Defined.

End EntropyMonoSplitInst.

(* Assumption audit after the section. *)
Print Assumptions emsi_energy_pin_self.
Print Assumptions emsi_le_diff_ge_zero.
Print Assumptions emsi_le_plus_eps.
Print Assumptions emsi_kl_ge_zero_eps_mirror.
Print Assumptions inst_pinned.
Print Assumptions inst_pinned_at_peak.
Print Assumptions inst_kl_right.
Print Assumptions inst_kl_left.

(* ============================ Q-layer family: s = (1-v)^(-k) - 1 and the general-k expansion ============================ *)
From Stdlib Require Import QArith_base Qring.

(* Self-contained definitions (bitwise the baseline family shape). *)

Fixpoint p12_qpow (x : Q) (n : nat) : Q :=
  match n with
  | O => 1%Q
  | Datatypes.S m => p12_qpow x m * x
  end.

(* Family core: s = 1/(1-v)^k - 1 *)
Definition p12_s (k : nat) (v : Q) : Q := (1 # 1) / p12_qpow (1 - v) k - (1 # 1).

(* Family coefficient b = k(k+1)/2 *)
Definition p12_bcoef (k : nat) : Q :=
  ((Z.of_nat k # 1) * ((Z.of_nat k # 1) + 1)) / ((1 + 1)%Q).

(* Fingerprint coefficient (k+1)/(2k) *)
Definition p12_coef (k : nat) : Q :=
  ((Z.of_nat k # 1) + 1) / ((1 + 1)%Q * (Z.of_nat k # 1)).

(* NOTE on the Q statement faces: the baseline Prop faces (Leibniz <>,
   Qeq ==, ex witness, Qlt) are recast on the Set faces Not (QeqT _ 0),
   QeqT, sigT and QltT per the born-clean rule; the Qeq bridges of
   S02 convert the proof bodies, whose internal Prop reasoning is
   unchanged. *)

(* Support lemma: right cancellation on the Set QeqT face (avoids any
   Prop elimination into the Set conclusion). *)
Lemma p12_mult_canc : forall a b c : Q,
  QeqT (a * c) (b * c) -> Not (QeqT c 0%Q) -> QeqT a b.
Proof.
  intros a b c H Hc0. apply qeq_imp_qeqT.
  assert (Hc0' : ~ (c == 0%Q))
    by (intro E; destruct (Hc0 (qeq_imp_qeqT _ _ E))).
  apply (proj1 (Qmult_inj_r a b c Hc0')). exact (qeqT_imp_qeq _ _ H).
Defined.

(* Support lemma: product of two nonzero factors is nonzero (Set face). *)
Lemma p12_mul_neq0 : forall a b : Q, Not (QeqT a 0) -> Not (QeqT b 0) -> Not (QeqT (a * b) 0).
Proof.
  intros a b Ha Hb Hab. apply Ha.
  apply (p12_mult_canc a 0%Q b).
  - apply qeq_imp_qeqT. rewrite Qmult_0_l. exact (qeqT_imp_qeq _ _ Hab).
  - exact Hb.
Defined.

(* Support lemma: division cancellation (Set face). *)
Lemma p12_div_cancel : forall a x : Q, Not (QeqT a 0) -> QeqT (a * (x / a)) x.
Proof.
  intros a x Ha.
  apply qeq_imp_qeqT.
  assert (Hae : ~ a == 0) by (intro h; destruct (Ha (qeq_imp_qeqT a 0 h))).
  unfold Qdiv.
  transitivity (x * (a * / a)).
  - ring.
  - rewrite Qmult_inv_r by exact Hae. apply Qmult_1_r.
Defined.

(* Support lemma: v == 0 (Set face) makes (1-v)^k == 1. *)
Lemma p12_qpow_zero_r : forall (k : nat) (v : Q),
  QeqT v 0 -> QeqT (p12_qpow (1 - v) k) 1.
Proof.
  intros k. induction k as [| k IH]; intros v Hv.
  - apply qeq_imp_qeqT. reflexivity.
  - simpl. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH v Hv)). rewrite (qeqT_imp_qeq _ _ Hv). reflexivity.
Defined.

(* Main face: the general-k unconditional expansion (Set-carried witness). *)
Theorem p12_param_general_k : forall (k : nat) (v : Q),
  (1 <= k)%nat -> Not (QeqT v 0) ->
  sigT (fun w : Q =>
    QeqT (p12_s k v)
         ((Z.of_nat k # 1) * v + p12_bcoef k * v * v + v * v * v * w)).
Proof.
  intros k v Hk Hv.
  destruct (Qeq_dec v 0) as [Hv0 | Hvn].
  - (* zero branch: p12_s == 0, take w := 0 *)
    exists 0%Q.
    assert (Hs : QeqT (p12_s k v) 0).
    { apply qeq_imp_qeqT. unfold p12_s.
      rewrite (qeqT_imp_qeq _ _ (p12_qpow_zero_r k v (qeq_imp_qeqT v 0 Hv0))).
      reflexivity. }
    apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ Hs). rewrite Hv0. ring.
  - (* nonzero branch: solve for w and close by division cancellation *)
    exists ((p12_s k v - (Z.of_nat k # 1) * v - p12_bcoef k * v * v)
            / (v * v * v)).
    apply qeq_imp_qeqT.
    assert (Hv3 : Not (QeqT (v * v * v) 0))
      by exact (p12_mul_neq0 (v * v) v (p12_mul_neq0 v v Hv Hv) Hv).
    assert (Hdc : forall y : Q, (v * v * v) * (y / (v * v * v)) == y).
    { intros y. apply qeqT_imp_qeq. exact (p12_div_cancel (v * v * v) y Hv3). }
    rewrite (Hdc (p12_s k v - (Z.of_nat k # 1) * v - p12_bcoef k * v * v)).
    ring.
Defined.

(* k = 1 specialization. *)
Corollary p12_param_k1 : forall v : Q,
  Not (QeqT v 0) ->
  sigT (fun w : Q =>
    QeqT (p12_s 1%nat v)
         ((Z.of_nat 1 # 1) * v + p12_bcoef 1%nat * v * v
            + v * v * v * w)).
Proof.
  intros v Hv.
  apply (p12_param_general_k 1%nat v); [ apply le_n | exact Hv ].
Defined.

(* Corner fingerprint: the k = 1 coefficient exceeds 1/2, unconditional. *)
Lemma p12_coef_fingerprint_one : QltT (1 # 2) (p12_coef 1%nat).
Proof. vm_compute. reflexivity. Defined.

Print Assumptions p12_mul_neq0.
Print Assumptions p12_div_cancel.
Print Assumptions p12_qpow_zero_r.
Print Assumptions p12_param_general_k.
Print Assumptions p12_param_k1.
Print Assumptions p12_coef_fingerprint_one.

(* ============================ Physical force, attractor and macro-loss slots ============================ *)
Require Import S01_BaseRing.
Require Import fa51_sumpos_id.
Require Import fa56_id_carrier.
Require Import fa56b_ext.
Require Import fa56c_ext.
From Stdlib Require Import Lists.List.

Section PpaPhysPred.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

(* Lift the concrete Real state space into the Enhanced context. *)
Let SSR  : StateSpace RI := @RealSelfSS (@RI_base RI).
Let S    := @S RI SSR.
Let R    := @R RI.
Let zero := @zero RI.
Let one  := @one RI.
Let plus := @plus RI.
Let mult := @mult RI.
Let opp  := @opp RI.
Let le   := @le RI.
Let lt   := @lt RI.
Let splus := @splus RI SSR.
Let sopp  := @sopp RI SSR.
Let clim  := @clim RI SSR.

(* ============ Slot 1: physical_force_is_gradient ====== *)
(* Carriers: linear potential V(q) := q, gradient of a linear potential
   := the function value, force F(q) := -(V q) + 0. *)

Definition ppa_potential (q : R) : R := q.
Definition ppa_grad_lin (V : R -> R) (q : R) : R := V q.
Definition ppa_force_physical (q : R) : R := plus (opp q) zero.

Theorem ppa_physical_force_is_gradient :
  forall q : R, Id (ppa_force_physical q) (sopp (ppa_grad_lin ppa_potential q)).
Proof.
  intro q.
  exact (plus_zero (opp q)).
Defined.

(* Hamiltonian with kinetic overlay; p >= 0 dominates the potential. *)
Definition ppa_hamiltonian (q p : R) : R := plus (ppa_potential q) p.

Theorem ppa_hamiltonian_dominates_potential :
  forall q p : R, le zero p -> le (ppa_potential q) (ppa_hamiltonian q p).
Proof.
  intros q p Hp.
  exact (le_plus_nonneg_r (ppa_potential q) p Hp).
Defined.

(* Strict and weak monotonicity of the scaled potential. *)
Definition ppa_potential_scaled (k q : R) : R := mult k q.

Theorem ppa_potential_scaled_strict_mono :
  forall k q1 q2 : R, lt zero k -> lt q1 q2 ->
    lt (ppa_potential_scaled k q1) (ppa_potential_scaled k q2).
Proof.
  intros k q1 q2 Hk H.
  exact (fa56c_lt_mult_compat_l q1 q2 k Hk H).
Defined.

Theorem ppa_potential_scaled_mono :
  forall k q1 q2 : R, lt zero k -> lt q1 q2 ->
    le (ppa_potential_scaled k q1) (ppa_potential_scaled k q2).
Proof.
  intros k q1 q2 Hk H.
  exact (fa51_lt_le _ _ (fa56c_lt_mult_compat_l q1 q2 k Hk H)).
Defined.

(* ============ Slot 2: differentiation_attractor ====== *)
(* Realization on the linear carrier: flat landscape W := fun _ => zero,
   gradient step identity, noise := zero, so dynamics x = x + (-x + 0)
   and the orbit lands on zero in one step. The convergence slot takes
   the clim field as an explicit premise, honestly discharged by the
   caller. *)

Definition ppa_waddington (x : R) : R := zero.
Definition ppa_dev_grad (V : R -> R) (x : R) : R := x.
Definition ppa_dev_noise (x : R) : R := zero.
Definition ppa_dev_dynamics (x : R) : R :=
  splus x (splus (sopp (ppa_dev_grad ppa_waddington x)) (ppa_dev_noise x)).

Definition ppa_dev_orbit (x : R) : nat -> S :=
  fun n : nat => iterate ppa_dev_dynamics n x.

(* One step into zero. *)
Theorem ppa_dev_dynamics_zero : forall x : R, Id (ppa_dev_dynamics x) zero.
Proof.
  intro x.
  apply (id_trans (id_cong (fun w => plus x w) (plus_zero (opp x)))                  (plus_opp x)).
Defined.

(* Discrete convergence witness: every iterate beyond step one is zero. *)
Theorem ppa_dev_iterate_step_zero :
  forall (n : nat) (x : R),
    Id (iterate ppa_dev_dynamics (Datatypes.S n) x) zero.
Proof.
  intro n. induction n as [|n IH]; intro x.
  - exact (ppa_dev_dynamics_zero x).
  - apply (id_trans (id_cong (fun w => ppa_dev_dynamics w) (IH x))
                    (ppa_dev_dynamics_zero zero)).
Defined.

(* Slot 2 main face: attractor assembly (sigT with the Set And; the
   convergence premise enters the signature). *)
Theorem ppa_differentiation_attractor :
  forall x : R,
    clim (ppa_dev_orbit x) zero ->
    sigT (fun x_star : S =>
      And (forall s' : S, le (ppa_waddington x_star) (ppa_waddington s'))
          (clim (ppa_dev_orbit x) x_star)).
Proof.
  intros x Hcl.
  exact (existT _ zero (pair (fun s' => le_refl zero) Hcl)).
Defined.

(* Limit uniqueness companion. *)
Theorem ppa_attractor_lim_unique :
  forall (x l1 l2 : R),
    clim (ppa_dev_orbit x) l1 ->
    clim (ppa_dev_orbit x) l2 ->
    Id l1 l2.
Proof.
  intros x l1 l2 H1 H2.
  exact (@clim_unique RI SSR (ppa_dev_orbit x) l1 l2 H1 H2).
Defined.

(* Starting-point transport companion. *)
Theorem ppa_attractor_transport :
  forall (x y l : R),
    Id x y ->
    clim (ppa_dev_orbit x) l ->
    clim (ppa_dev_orbit y) l.
Proof.
  intros x y l p Hcl.
  exact (fa56b_id_transport R           (fun z => clim (ppa_dev_orbit z) l)           x y p Hcl).
Defined.

(* ============ Slot 3: macro_loss_monotone ============ *)
(* Realization: the macrostate reads as the real line itself, entropy is
   the self-reading, coarse dynamics adds one, macro_loss is negated
   entropy, hence nonincreasing along orbits. The nat-to-line map has no
   interface field, so it enters the signatures as an explicit argument
   with zero, step and nonnegativity premises listed slot by slot. *)

Definition ppa_macro_entropy (m : R) : R := m.
Definition ppa_macro_dynamics (m : R) : R := plus m one.
Definition ppa_macro_loss (m : R) : R := opp (ppa_macro_entropy m).

(* Iterate closure: d^t m == m + of_nat t (induction, associativity,
   step premise). *)
Theorem ppa_iterate_macro_step :
  forall (of_nat_R : nat -> R),
    Id (of_nat_R O) zero ->
    (forall n : nat, Id (of_nat_R (Datatypes.S n)) (plus (of_nat_R n) one)) ->
    forall (t : nat) (m : R),
      Id (iterate ppa_macro_dynamics t m) (plus m (of_nat_R t)).
Proof.
  intros of_nat_R H0 Hstep t.
  induction t as [|t IH]; intro m.
  - apply (id_trans (id_sym (plus_zero m))
      (id_cong (fun z => plus m z) (id_sym H0))).
  - apply (id_trans (id_cong (fun z => plus z one) (IH m))
      (id_trans (id_sym (plus_assoc m (of_nat_R t) one))
                (id_cong (fun z => plus m z) (id_sym (Hstep t))))).
Defined.

(* Slot 3 main face: macro loss nonincreasing along orbits. *)
Theorem ppa_macro_loss_monotone :
  forall (of_nat_R : nat -> R),
    Id (of_nat_R O) zero ->
    (forall n : nat, Id (of_nat_R (Datatypes.S n)) (plus (of_nat_R n) one)) ->
    (forall n : nat, le zero (of_nat_R n)) ->
    forall (m0 : R) (t : nat),
      le (ppa_macro_loss (iterate ppa_macro_dynamics t m0))
         (ppa_macro_loss m0).
Proof.
  intros of_nat_R H0 Hstep Hnn m0 t.
  apply (le_id_l (ppa_macro_loss (iterate ppa_macro_dynamics t m0))
                 (opp (plus m0 (of_nat_R t))) (ppa_macro_loss m0)).
  - exact (id_cong (fun z => opp z)
             (ppa_iterate_macro_step of_nat_R H0 Hstep t m0)).
  - exact (@opp_le_compat RI m0 (plus m0 (of_nat_R t))
             (le_plus_nonneg_r m0 (of_nat_R t) (Hnn t))).
Defined.

(* One-step companion (the positivity of one supplies the shift premise). *)
Theorem ppa_macro_loss_one_step :
  forall m : R, le (ppa_macro_loss (ppa_macro_dynamics m)) (ppa_macro_loss m).
Proof.
  intro m.
  apply (le_id_l (ppa_macro_loss (ppa_macro_dynamics m))
                 (opp (plus m one)) (ppa_macro_loss m)).
  - exact id_refl.
  - exact (@opp_le_compat RI m (plus m one)
             (le_plus_nonneg_r m one (fa51_lt_le zero one one_pos))).
Defined.

(* Nonnegativity of entropy under positive scaling. *)
Theorem ppa_macro_entropy_scaled_nonneg :
  forall (k m : R), lt zero k -> le zero m -> le zero (mult k m).
Proof.
  intros k m Hk Hm.
  exact (le_id_l zero (mult zero m) (mult k m)           (id_sym (id_trans (mult_comm zero m) (mult_zero m)))           (le_mult_compat_weak zero k m Hm (fa51_lt_le zero k Hk))).
Defined.

End PpaPhysPred.

(* Assumption audit for the slot faces. *)
Print Assumptions ppa_physical_force_is_gradient.
Print Assumptions ppa_hamiltonian_dominates_potential.
Print Assumptions ppa_potential_scaled_strict_mono.
Print Assumptions ppa_potential_scaled_mono.
Print Assumptions ppa_dev_dynamics_zero.
Print Assumptions ppa_dev_iterate_step_zero.
Print Assumptions ppa_differentiation_attractor.
Print Assumptions ppa_attractor_lim_unique.
Print Assumptions ppa_attractor_transport.
Print Assumptions ppa_iterate_macro_step.
Print Assumptions ppa_macro_loss_monotone.
Print Assumptions ppa_macro_loss_one_step.
Print Assumptions ppa_macro_entropy_scaled_nonneg.

(* ============================ Enumerated-sum slot instantiations ============================ *)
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
Require Import UpReqSampling.
From Stdlib Require Import List.
Import ListNotations.
Import RealInterfaceEnhancedMod.

(* Instantiation 1: the bridge applied at the concrete enumerated operator. *)
Theorem sem_sum_eq_list_req_slot :
  forall (S : Set) (enum : list S) (g : S -> Real),
    real_eq (@sumd_sumf S enum g) (@sumd_list_sum S g enum).
Proof. intros S enum g. exact (@sumd_sum_eq_list S enum g). Defined.

(* Instantiation 2: the zero-machine collapse (definitional, req_refl). *)
Theorem sem_sum_eq_list_collapse :
  forall (S : Set) (enum : list S) (g : S -> Real),
    real_eq (@sumd_sumf S enum g) (@sumd_list_sum S g enum).
Proof. intros S enum g. exact (req_refl (@sumd_list_sum S g enum)). Defined.

(* Instantiation 3: slot 1 host-machine bridge (main delivery): the
   list-sum leg converts to the host machine by conversion. *)
Theorem sem_slot1_witness_upreqsampling :
  forall (S : Set) (enum : list S) (g : S -> Real),
    real_eq (@sumd_sumf S enum g) (@rsq_bs_list_sum S g enum).
Proof. intros S enum g. exact (@sumd_sum_eq_list S enum g). Defined.

(* Instantiation 4: slot 1 host-machine zero-machine collapse. *)
Theorem sem_slot1_witness_collapse :
  forall (S : Set) (enum : list S) (g : S -> Real),
    real_eq (@sumd_sumf S enum g) (@rsq_bs_list_sum S g enum).
Proof. intros S enum g. exact (req_refl (@rsq_bs_list_sum S g enum)). Defined.

(* Assumption audit. *)
Print Assumptions sem_sum_eq_list_req_slot.
Print Assumptions sem_sum_eq_list_collapse.
Print Assumptions sem_slot1_witness_upreqsampling.
Print Assumptions sem_slot1_witness_collapse.

(* ============================ Id-translation writeoff forwarders ============================ *)
(* Pure forwarding declarations of the already-proved IdSlotTranslate
   bridges: zero new machines, zero new mathematics; the four slot faces
   are verbatim restatements of the four host discharge theorems. *)

Require Import AttnDoeblin.
Require Import IdSlotTranslate.

Section SumEqListMarkWriteoff.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Local Existing Instance RI_base.

(* AttnDoeblin slot discharge forwarder. State and carrier slots are
   written as explicit projections so the host machines unify at the
   same interface heads. *)
Theorem sem_czb12_slot_attdoeblin_writeoff :
  forall (en : list (@S01_BaseRing.S RI SS)) (g : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
    Id (idt_sumf en g) (AttnDoeblin.bs_list_sum g en).
Proof. intros en g. exact (idt_slot_attdoeblin en g). Defined.

(* G01 slot discharge forwarder. *)
Theorem sem_czb12_slot_g01_writeoff :
  forall (en : list (@S01_BaseRing.S RI SS)) (g : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
    Id (idt_sumf en g) (AttnDoeblin.bs_list_sum g en).
Proof. intros en g. exact (idt_slot_g01 en g). Defined.

(* S13 slot discharge forwarder. *)
Theorem sem_czb12_slot_s13_writeoff :
  forall (en : list (@S01_BaseRing.S RI SS)) (g : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
    Id (idt_sumf en g) (S13_NLiveAudit.bs_list_sum g en).
Proof. intros en g. exact (idt_slot_s13 en g). Defined.

(* S15 slot discharge forwarder. *)
Theorem sem_czb12_slot_s15_writeoff :
  forall (en : list (@S01_BaseRing.S RI SS)) (g : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
    Id (idt_sumf en g) (S13_NLiveAudit.bs_list_sum g en).
Proof. intros en g. exact (idt_slot_s15 en g). Defined.

End SumEqListMarkWriteoff.

(* Assumption audit: all four forwarders closed. *)
Print Assumptions sem_czb12_slot_attdoeblin_writeoff.
Print Assumptions sem_czb12_slot_g01_writeoff.
Print Assumptions sem_czb12_slot_s13_writeoff.
Print Assumptions sem_czb12_slot_s15_writeoff.

(* ============================ Partition-positivity conditional faces ============================ *)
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
Require Import UpReqBranchPos.
Require Import G12_ZPosFam.
Import RealInterfaceEnhancedMod.

(* Pure instantiation at the enumerated operator (alignment sum). *)
Theorem zsf_sigmig2_Z_align_a_pos :
  forall (S : Set) (enum : list S) (reward : S -> Real) (beta : Real)
         (beta_pos : real_lt real_zero beta) (pi_ref : S -> Real)
         (pi_ref_pos : forall s : S, real_lt real_zero (pi_ref s))
         (Hne : Not (enum = nil)),
    real_lt real_zero (@UpSigMigrate2.Z_align_a_sum S (@sumd_sumf S enum)
               reward beta beta_pos pi_ref).
Proof.
  intros S enum reward beta beta_pos pi_ref pi_ref_pos Hne.
  exact (zpi2_sigmig2_Z_align_a_pos S enum reward beta beta_pos pi_ref
           pi_ref_pos Hne).
Defined.

(* Pure instantiation (iterative thermo weight). *)
Theorem zsf_iter_Z_thermo_i_pos :
  forall (S : Set) (enum : list S)
         (D : Real) (D_pos : real_lt real_zero D) (energy : S -> Real)
         (Hne : Not (enum = nil)),
    real_lt real_zero (@UpReqAttnIter.Z_thermo_i S (@sumd_sumf S enum)
               D D_pos energy).
Proof.
  intros S enum D D_pos energy Hne.
  exact (zpi2_iter_Z_thermo_i_pos S enum D D_pos energy Hne).
Defined.

(* Pure instantiation (Gibbs thermo weight). *)
Theorem zsf_gibbs_Z_thermo_r_pos :
  forall (S : Set) (enum : list S)
         (D : Real) (D_pos : real_lt real_zero D) (energy : S -> Real)
         (Hne : Not (enum = nil)),
    real_lt real_zero (@UpReqAttnGibbs.Z_thermo_r S (@sumd_sumf S enum)
               D D_pos energy).
Proof.
  intros S enum D D_pos energy Hne.
  exact (zpi2_gibbs_Z_thermo_r_pos S enum D D_pos energy Hne).
Defined.

(* Conditional face: the evicted partition is positive given a member
   kept witness (the witness rides the Set sigT of the decidable branch). *)
Theorem zsf_gibbs_evicted_partition_r_pos :
  forall (S : Set) (enum : list S) (D : Real) (D_pos : real_lt real_zero D)
         (energy : S -> Real)
         (keep : S -> Set) (keep_dec : forall s : S, Or (keep s) (Not (keep s))),
    sigT (fun s : S => prod (InT s enum) (keep s)) ->
    real_lt real_zero (@UpReqBranchPos.brp_evicted_partition_r
               S enum D D_pos energy keep keep_dec).
Proof.
  intros S enum D D_pos energy keep keep_dec Hw.
  exact (@brp_b3_evicted_partition_r_pos
           S enum D D_pos energy keep keep_dec Hw).
Defined.

(* Conditional face of carrier form: given a carrier sum agreeing with
   the enumerated operator and a kept-member witness, the branched
   boltzmann carrier sum is positive. *)
Theorem zsf_restb_req_evicted_partition_pos_of_carrier :
  forall (S : Set) (enum : list S) (D : Real) (D_pos : real_lt real_zero D)
         (energy : S -> Real)
         (keep : S -> Set) (keep_dec : forall s : S, Or (keep s) (Not (keep s)))
         (sov : (S -> Real) -> Real),
    (forall g : S -> Real, real_eq (sov g) (@sumd_sumf S enum g)) ->
    sigT (fun s : S => prod (InT s enum) (keep s)) ->
    real_lt real_zero (sov (fun s : S =>
            match keep_dec s with
            | inl _ => @UpReqBranchPos.brp_kv_boltzmann_factor
                         S D D_pos energy s
            | inr _ => real_zero
            end)).
Proof.
  intros S enum D D_pos energy keep keep_dec sov Hspec Hw.
  exact (@brp_b4_of_carrier S enum D D_pos energy keep keep_dec
           sov Hspec Hw).
Defined.

(* Closing audit: every named face one Print Assumptions line. *)
Print Assumptions zsf_sigmig2_Z_align_a_pos.
Print Assumptions zsf_iter_Z_thermo_i_pos.
Print Assumptions zsf_gibbs_Z_thermo_r_pos.
Print Assumptions zsf_gibbs_evicted_partition_r_pos.
Print Assumptions zsf_restb_req_evicted_partition_pos_of_carrier.
