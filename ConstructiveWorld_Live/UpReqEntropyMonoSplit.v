(* ========================================================================= *)
(* Module   : UpReqEntropyMonoSplit                                          *)
(* Mission. Entropy is unimodal about a pinned peak temperature.  Over a    *)
(*           state type with a positive normalized finite-sum interface and *)
(*           a constraint pin E(p_u) == E_{t*}, the entropy deficit identity *)
(*           turns the pin into KL(p_u) + S(p_u) == S_{t*}; the two KL      *)
(*           certificates (KL grows right of the peak, decays toward it     *)
(*           left of it, each up to eps) then give S(p_v) <= S(p_u) + eps   *)
(*           for t* <= u <= v and S(p_u) <= S(p_v) + eps for u <= v <= t*,  *)
(*           plus the peak bound S(p_u) <= S_{t*} + eps on the whole pinned *)
(*           slice; the split packs both branches into one pair.  A         *)
(*           concrete two-state bool carrier discharges all five sum slots  *)
(*           and supplies two peak-temperature witnesses.                   *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp, UpReqTempDefs,                *)
(*           UpReqEntropyDeficitTemp (real_entropy_deficit_kl_temp),        *)
(*           UpReqEntropyMaxTemp (real_max_entropy_is_boltzmann_temp_eps,   *)
(*           real_le_plus_nonneg_r, real_plus_neg_cancel_shift_eps);        *)
(*           supply segment UpReqSumD, ConcMixSelFeed, UpReqConcFin2;       *)
(*           Stdlib List.                                                   *)
(* References. UpReqEntropyDeficitTemp and UpReqEntropyMaxTemp (the peak-   *)
(*           entropy chain), the Gibbs inequality via the KL term bridge,   *)
(*           Bishop-style eps-relaxed inequality forms.                     *)
(* Constructivity. All statement faces are Set-carried: the Real comparison *)
(*           faces are the library's existing eps/QltT sigT-Or forms, the   *)
(*           split face is the Set-level pair And; certificate faces are    *)
(*           explicit premise-typed Definitions, and since nothing is Prop  *)
(*           every exit ends in Defined with no opaque bridge anywhere;     *)
(*           zero axioms, zero classical logic; 13 audited exits.           *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" this file.          *)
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
Require Import UpReqEntropyDeficitTemp.
Require Import UpReqEntropyMaxTemp.
Require Import UpReqSumD.
Require Import ConcMixSelFeed.
Require Import UpReqConcFin2.

(* ============================================================ *)
(* Algebra bridge (generic on the Real face).  If the pinned      *)
(* identities merge as KL_y + x == KL_w + z, then the eps-slack   *)
(* reshuffle x + ((y - w) + eps) == z + eps holds.  This is the   *)
(* order-algebra core of both monotonicity branches; the tail     *)
(* cancellation is the registered real_plus_neg_cancel_shift_eps. *)
(* ============================================================ *)
Lemma ems_split_shift_eq :
  forall (x y w z eps : Real),
    real_eq (real_plus y x) (real_plus w z) ->
    real_eq (real_plus x (real_plus (real_plus y (real_opp w)) eps))
            (real_plus z eps).
Proof.
  intros x y w z eps H.
  apply (real_eq_trans
           (real_plus x (real_plus (real_plus y (real_opp w)) eps))
           (real_plus (real_plus x (real_plus y (real_opp w))) eps)
           (real_plus z eps)).
  - exact (real_plus_assoc x (real_plus y (real_opp w)) eps).
  - apply (real_eq_trans
             (real_plus (real_plus x (real_plus y (real_opp w))) eps)
             (real_plus (real_plus (real_plus x y) (real_opp w)) eps)
             (real_plus z eps)).
    + apply (RealSetoid.real_eq_plus_compat_adapt
               (real_plus x (real_plus y (real_opp w)))
               (real_plus (real_plus x y) (real_opp w))
               eps eps
               (real_plus_assoc x y (real_opp w))
               (real_eq_refl eps)).
    + apply (real_eq_trans
               (real_plus (real_plus (real_plus x y) (real_opp w)) eps)
               (real_plus (real_plus (real_plus y x) (real_opp w)) eps)
               (real_plus z eps)).
      * apply (RealSetoid.real_eq_plus_compat_adapt
                 (real_plus (real_plus x y) (real_opp w))
                 (real_plus (real_plus y x) (real_opp w))
                 eps eps
                 (RealSetoid.real_eq_plus_compat_adapt
                    (real_plus x y) (real_plus y x)
                    (real_opp w) (real_opp w)
                    (real_plus_comm x y)
                    (real_eq_refl (real_opp w)))
                 (real_eq_refl eps)).
      * apply (real_eq_trans
                 (real_plus (real_plus (real_plus y x) (real_opp w)) eps)
                 (real_plus (real_plus (real_plus w z) (real_opp w)) eps)
                 (real_plus z eps)).
        -- apply (RealSetoid.real_eq_plus_compat_adapt
                    (real_plus (real_plus y x) (real_opp w))
                    (real_plus (real_plus w z) (real_opp w))
                    eps eps
                    (RealSetoid.real_eq_plus_compat_adapt
                       (real_plus y x) (real_plus w z)
                       (real_opp w) (real_opp w)
                       H
                       (real_eq_refl (real_opp w)))
                    (real_eq_refl eps)).
        -- (* ((w + z) + (-w)) + eps == w + ((z + (-w)) + eps) == z + eps *)
           apply (real_eq_trans
                    (real_plus (real_plus (real_plus w z) (real_opp w)) eps)
                    (real_plus w (real_plus (real_plus z (real_opp w)) eps))
                    (real_plus z eps)).
           ++ apply (real_eq_trans
                       (real_plus (real_plus (real_plus w z) (real_opp w)) eps)
                       (real_plus (real_plus w (real_plus z (real_opp w))) eps)
                       (real_plus w (real_plus (real_plus z (real_opp w)) eps))).
              ** apply (RealSetoid.real_eq_plus_compat_adapt
                          (real_plus (real_plus w z) (real_opp w))
                          (real_plus w (real_plus z (real_opp w)))
                          eps eps
                          (real_eq_sym _ _ (real_plus_assoc w z (real_opp w)))
                          (real_eq_refl eps)).
              ** exact (real_eq_sym _ _
                          (real_plus_assoc w (real_plus z (real_opp w)) eps)).
           ++ exact (real_plus_neg_cancel_shift_eps w z eps).
Defined.

(* ============================================================ *)
(* Section EmsEntropyMonoSplit: the sum interface, the peak       *)
(*   temperature T_star, and the energy field.                    *)
(* ============================================================ *)
Section EmsEntropyMonoSplit.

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

(* ---- shorthand for the temperature-scaled Gibbs family at any     ---- *)
(* ---- positive temperature u (inlined when the section discharges) ---- *)
Let ems_bt (u : Real) (Hu : real_lt real_zero u) : S -> Real :=
  real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved u Hu energy.
Let ems_bt_pos (u : Real) (Hu : real_lt real_zero u) :
  forall s : S, real_lt real_zero (ems_bt u Hu s) :=
  real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved u Hu energy.
Let ems_bt_norm (u : Real) (Hu : real_lt real_zero u) :
  real_eq (real_sum_over_S (ems_bt u Hu)) real_one :=
  real_boltzmann_dist_temp_normalized S real_sum_over_S real_sum_pos_preserved
    real_sum_over_S_ext real_sum_over_S_linear u Hu energy.
Let ems_ent (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_entropy_dist S real_sum_over_S (ems_bt u Hu) (ems_bt_pos u Hu).
Let ems_ent_star : Real :=
  real_entropy_dist S real_sum_over_S (ems_bt T_star T_star_pos)
                    (ems_bt_pos T_star T_star_pos).
Let ems_et (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved u Hu energy.
(* KL direction: in KL(p_u || p_{t*}) the distribution p_u sits in the   *)
(* first slot and p_{t*} is the reference, never swapped.                *)
Let ems_kl_peak (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_KL_temp S real_sum_over_S real_sum_pos_preserved T_star T_star_pos energy
               (ems_bt u Hu) (ems_bt_pos u Hu).

(* ---------------------------------------------------------- *)
(* The three certificate faces, as explicit premise-typed       *)
(* definitions (each is a Set-valued statement family; the      *)
(* theorems below take them as leading premises, so every exit  *)
(* is closed without any assumed constant):                     *)
(*   1. the constraint pin E(p_u) == E_{t*} for all u > 0;       *)
(*   2. the KL growth certificate right of the peak;            *)
(*   3. the KL decay certificate left of the peak.              *)
(* ---------------------------------------------------------- *)
Definition ems_pinned_face : Set :=
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq (real_sum_over_S (fun s : S => real_mult (ems_bt u Hu s) (energy s)))
            (ems_et T_star T_star_pos).
Definition ems_kl_right_face : Set :=
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le T_star u -> real_le u v ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus (real_plus (ems_kl_peak v Hv) (real_opp (ems_kl_peak u Hu))) eps).
Definition ems_kl_left_face : Set :=
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le u v -> real_le v T_star ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus (real_plus (ems_kl_peak u Hu) (real_opp (ems_kl_peak v Hv))) eps).

(* ---------------------------------------------------------- *)
(* Pinned identity: on the constrained slice, KL + S == S_{t*}.  *)
(*   Chain: the entropy deficit identity at p := p_u gives      *)
(*   S_{t*} - S(p_u) == KL(p_u), then S_{t*} - S == KL turns    *)
(*   into KL + S == S_{t*} by associativity and cancellation.   *)
(* ---------------------------------------------------------- *)
Lemma ems_pinned_kl_entropy_eq :
  forall (Hpin : ems_pinned_face) (u : Real) (Hu : real_lt real_zero u),
    real_eq (real_plus (ems_kl_peak u Hu) (ems_ent u Hu)) ems_ent_star.
Proof.
  intros Hpin u Hu.
  assert (Hdef : real_eq (real_minus_r ems_ent_star (ems_ent u Hu)) (ems_kl_peak u Hu)).
  { exact (real_entropy_deficit_kl_temp
             S real_sum_over_S real_sum_pos_preserved
             real_sum_over_S_ext real_sum_over_S_linear real_sum_over_S_add
             T_star T_star_pos energy
             (ems_bt u Hu) (ems_bt_pos u Hu) (ems_bt_norm u Hu) (Hpin u Hu)). }
  apply (real_eq_trans
           (real_plus (ems_kl_peak u Hu) (ems_ent u Hu))
           (real_plus (real_minus_r ems_ent_star (ems_ent u Hu)) (ems_ent u Hu))
           ems_ent_star).
  - apply (RealSetoid.real_eq_plus_compat_adapt
             (ems_kl_peak u Hu) (real_minus_r ems_ent_star (ems_ent u Hu))
             (ems_ent u Hu) (ems_ent u Hu)
             (real_eq_sym _ _ Hdef)
             (real_eq_refl (ems_ent u Hu))).
  - apply (real_eq_trans
             (real_plus (real_minus_r ems_ent_star (ems_ent u Hu)) (ems_ent u Hu))
             (real_plus (real_plus ems_ent_star (real_opp (ems_ent u Hu)))
                        (ems_ent u Hu))
             ems_ent_star).
    + apply (RealSetoid.real_eq_plus_compat_adapt
               (real_minus_r ems_ent_star (ems_ent u Hu))
               (real_plus ems_ent_star (real_opp (ems_ent u Hu)))
               (ems_ent u Hu) (ems_ent u Hu)
               (real_eq_refl (real_plus ems_ent_star (real_opp (ems_ent u Hu))))
               (real_eq_refl (ems_ent u Hu))).
    + apply (real_eq_trans
               (real_plus (real_plus ems_ent_star (real_opp (ems_ent u Hu)))
                          (ems_ent u Hu))
               (real_plus ems_ent_star
                          (real_plus (real_opp (ems_ent u Hu)) (ems_ent u Hu)))
               ems_ent_star).
      * exact (real_eq_sym _ _
                 (real_plus_assoc ems_ent_star (real_opp (ems_ent u Hu))
                                  (ems_ent u Hu))).
      * apply (real_eq_trans
                 (real_plus ems_ent_star
                            (real_plus (real_opp (ems_ent u Hu)) (ems_ent u Hu)))
                 (real_plus ems_ent_star real_zero)
                 ems_ent_star).
        -- apply (RealSetoid.real_eq_plus_compat_adapt
                    ems_ent_star ems_ent_star
                    (real_plus (real_opp (ems_ent u Hu)) (ems_ent u Hu)) real_zero
                    (real_eq_refl ems_ent_star)
                    (real_eq_trans (real_plus (real_opp (ems_ent u Hu)) (ems_ent u Hu))
                                   (real_plus (ems_ent u Hu) (real_opp (ems_ent u Hu)))
                                   real_zero
                                   (real_plus_comm (real_opp (ems_ent u Hu)) (ems_ent u Hu))
                                   (real_plus_opp (ems_ent u Hu)))).
        -- exact (real_plus_zero ems_ent_star).
Defined.

(* ---------------------------------------------------------- *)
(* Right branch (antitone above the peak): t* <= u <= v with an  *)
(*   eps slack gives S(p_v) <= S(p_u) + eps.  Engine: the pinned *)
(*   identity at u and v collapses KL_v - KL_u, the algebra      *)
(*   bridge reshuffles the slack, and the KL growth certificate  *)
(*   provides the nonnegative term.                              *)
(* ---------------------------------------------------------- *)
Theorem ems_entropy_temp_antitone_above :
  forall (Hpin : ems_pinned_face) (Hkl : ems_kl_right_face)
         (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le T_star u -> real_le u v ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le (ems_ent v Hv) (real_plus (ems_ent u Hu) eps).
Proof.
  intros Hpin Hkl u v Hu Hv Htu Huv eps Heps.
  assert (H0 : real_le real_zero
                 (real_plus (real_plus (ems_kl_peak v Hv) (real_opp (ems_kl_peak u Hu)))
                            eps)).
  { exact (Hkl u v Hu Hv Htu Huv eps Heps). }
  assert (H1 : real_le (ems_ent v Hv)
                 (real_plus (ems_ent v Hv)
                            (real_plus (real_plus (ems_kl_peak v Hv)
                                                  (real_opp (ems_kl_peak u Hu)))
                                       eps))).
  { exact (real_le_plus_nonneg_r (ems_ent v Hv)
             (real_plus (real_plus (ems_kl_peak v Hv) (real_opp (ems_kl_peak u Hu))) eps)
             H0). }
  assert (Hpair : real_eq (real_plus (ems_kl_peak v Hv) (ems_ent v Hv))
                          (real_plus (ems_kl_peak u Hu) (ems_ent u Hu))).
  { exact (real_eq_trans
             (real_plus (ems_kl_peak v Hv) (ems_ent v Hv))
             ems_ent_star
             (real_plus (ems_kl_peak u Hu) (ems_ent u Hu))
             (ems_pinned_kl_entropy_eq Hpin v Hv)
             (real_eq_sym _ _ (ems_pinned_kl_entropy_eq Hpin u Hu))). }
  exact (RealSetoid.real_le_id_r (ems_ent v Hv)
           (real_plus (ems_ent v Hv)
                      (real_plus (real_plus (ems_kl_peak v Hv)
                                            (real_opp (ems_kl_peak u Hu)))
                                 eps))
           (real_plus (ems_ent u Hu) eps)
           (ems_split_shift_eq (ems_ent v Hv) (ems_kl_peak v Hv)
                               (ems_kl_peak u Hu) (ems_ent u Hu) eps Hpair)
           H1).
Defined.

(* ---------------------------------------------------------- *)
(* Left branch (mono below the peak): u <= v <= t* with an eps   *)
(*   slack gives S(p_u) <= S(p_v) + eps.  Same engine with the   *)
(*   KL decay certificate.                                       *)
(* ---------------------------------------------------------- *)
Theorem ems_entropy_temp_mono_below :
  forall (Hpin : ems_pinned_face) (Hkl : ems_kl_left_face)
         (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le u v -> real_le v T_star ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le (ems_ent u Hu) (real_plus (ems_ent v Hv) eps).
Proof.
  intros Hpin Hkl u v Hu Hv Huv Hvt eps Heps.
  assert (H0 : real_le real_zero
                 (real_plus (real_plus (ems_kl_peak u Hu) (real_opp (ems_kl_peak v Hv)))
                            eps)).
  { exact (Hkl u v Hu Hv Huv Hvt eps Heps). }
  assert (H1 : real_le (ems_ent u Hu)
                 (real_plus (ems_ent u Hu)
                            (real_plus (real_plus (ems_kl_peak u Hu)
                                                  (real_opp (ems_kl_peak v Hv)))
                                       eps))).
  { exact (real_le_plus_nonneg_r (ems_ent u Hu)
             (real_plus (real_plus (ems_kl_peak u Hu) (real_opp (ems_kl_peak v Hv))) eps)
             H0). }
  assert (Hpair : real_eq (real_plus (ems_kl_peak u Hu) (ems_ent u Hu))
                          (real_plus (ems_kl_peak v Hv) (ems_ent v Hv))).
  { exact (real_eq_trans
             (real_plus (ems_kl_peak u Hu) (ems_ent u Hu))
             ems_ent_star
             (real_plus (ems_kl_peak v Hv) (ems_ent v Hv))
             (ems_pinned_kl_entropy_eq Hpin u Hu)
             (real_eq_sym _ _ (ems_pinned_kl_entropy_eq Hpin v Hv))). }
  exact (RealSetoid.real_le_id_r (ems_ent u Hu)
           (real_plus (ems_ent u Hu)
                      (real_plus (real_plus (ems_kl_peak u Hu)
                                            (real_opp (ems_kl_peak v Hv)))
                                 eps))
           (real_plus (ems_ent v Hv) eps)
           (ems_split_shift_eq (ems_ent u Hu) (ems_kl_peak u Hu)
                               (ems_kl_peak v Hv) (ems_ent v Hv) eps Hpair)
           H1).
Defined.

(* ---------------------------------------------------------- *)
(* Peak bound: on the pinned slice every entropy obeys           *)
(*   S(p_u) <= S_{t*} + eps.  One-step instance of the           *)
(*   max-entropy theorem at p := p_u with Henergy := the pin.    *)
(* ---------------------------------------------------------- *)
Theorem ems_entropy_peak_bound_above :
  forall (Hpin : ems_pinned_face) (u : Real) (Hu : real_lt real_zero u),
    forall eps : Real,
      real_lt real_zero eps ->
      real_le (ems_ent u Hu) (real_plus ems_ent_star eps).
Proof.
  intros Hpin u Hu eps Heps.
  exact (real_max_entropy_is_boltzmann_temp_eps
           S real_sum_over_S real_sum_pos_preserved
           real_sum_over_S_ext real_sum_over_S_le real_sum_over_S_linear
           real_sum_over_S_add
           T_star T_star_pos energy
           (ems_bt u Hu) (ems_bt_pos u Hu) (ems_bt_norm u Hu) (Hpin u Hu)
           eps Heps).
Defined.

(* ---------------------------------------------------------- *)
(* The split: both branches over one certificate triple, packed  *)
(*   as a Set-level pair (left branch * right branch).           *)
(* ---------------------------------------------------------- *)
Theorem ems_entropy_split_at_peak :
  forall (Hpin : ems_pinned_face) (Hr : ems_kl_right_face) (Hl : ems_kl_left_face),
    And
      (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
         real_le u v -> real_le v T_star ->
         forall eps : Real,
           real_lt real_zero eps ->
           real_le (ems_ent u Hu) (real_plus (ems_ent v Hv) eps))
      (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
         real_le T_star u -> real_le u v ->
         forall eps : Real,
           real_lt real_zero eps ->
           real_le (ems_ent v Hv) (real_plus (ems_ent u Hu) eps)).
Proof.
  intros Hpin Hr Hl.
  exact (pair (ems_entropy_temp_mono_below Hpin Hl)
              (ems_entropy_temp_antitone_above Hpin Hr)).
Defined.

End EmsEntropyMonoSplit.

(* ============================================================ *)
(* Concrete two-state carrier supply: at S := bool with the       *)
(*   enumeration true :: false :: nil, the enumerated sum         *)
(*   sumd_sumf discharges all five interface slots, and the peak  *)
(*   temperature has two concrete witnesses.                   *)
(* ============================================================ *)
Definition urems_enum : list bool := true :: false :: nil.

(* Positivity slot: a pointwise strictly positive family has a strictly *)
(* positive total (cons form of sumd_list_sum_pos_cons; the nonempty    *)
(* position is witnessed by the cons constructor itself).               *)
Theorem urems_sum_pos_supply :
  forall f : bool -> Real,
    (forall s : bool, real_lt real_zero (f s)) ->
    real_lt real_zero (sumd_sumf bool urems_enum f).
Proof.
  intros f Hpt.
  exact (sumd_list_sum_pos_cons bool f true (false :: nil) Hpt).
Defined.

(* Extensionality slot. *)
Theorem urems_sum_ext_supply :
  forall f g : bool -> Real,
    (forall s : bool, real_eq (f s) (g s)) ->
    real_eq (sumd_sumf bool urems_enum f) (sumd_sumf bool urems_enum g).
Proof.
  intros f g H.
  exact (cms_sum_ext bool urems_enum f g H).
Defined.

(* Order slot. *)
Theorem urems_sum_le_supply :
  forall f g : bool -> Real,
    (forall s : bool, real_le (f s) (g s)) ->
    real_le (sumd_sumf bool urems_enum f) (sumd_sumf bool urems_enum g).
Proof.
  intros f g H.
  exact (cms_sum_le bool urems_enum f g H).
Defined.

(* Homogeneity slot: constant factors pull out of the sum. *)
Theorem urems_sum_linear_supply :
  forall (a : Real) (f : bool -> Real),
    real_eq (sumd_sumf bool urems_enum (fun s : bool => real_mult a (f s)))
            (real_mult a (sumd_sumf bool urems_enum f)).
Proof.
  intros a f.
  exact (cms_sum_linear bool urems_enum a f).
Defined.

(* Additivity slot: the sum of a pointwise sum is the sum of the sums. *)
Theorem urems_sum_add_supply :
  forall f g : bool -> Real,
    real_eq (sumd_sumf bool urems_enum (fun s : bool => real_plus (f s) (g s)))
            (real_plus (sumd_sumf bool urems_enum f) (sumd_sumf bool urems_enum g)).
Proof.
  intros f g.
  exact (cms_sum_add bool urems_enum f g).
Defined.

(* Peak-temperature witness one: one is strictly positive. *)
Theorem urems_tstar_one_pos_supply : real_lt real_zero real_one.
Proof.
  exact real_lt_zero_one.
Defined.

(* Peak-temperature witness cf2_temp: definitionally the unit, strictly  *)
(* positive by the registered one_pos face.                              *)
Theorem urems_tstar_cf2temp_pos_supply : real_lt real_zero cf2_temp.
Proof.
  exact cf2_temp_pos.
Defined.

(* ============================================================ *)
(* Assumption audit: every exit of this piece, one line each.     *)
(* ============================================================ *)
Print Assumptions ems_split_shift_eq.
Print Assumptions ems_pinned_kl_entropy_eq.
Print Assumptions ems_entropy_temp_antitone_above.
Print Assumptions ems_entropy_temp_mono_below.
Print Assumptions ems_entropy_peak_bound_above.
Print Assumptions ems_entropy_split_at_peak.
Print Assumptions urems_sum_pos_supply.
Print Assumptions urems_sum_ext_supply.
Print Assumptions urems_sum_le_supply.
Print Assumptions urems_sum_linear_supply.
Print Assumptions urems_sum_add_supply.
Print Assumptions urems_tstar_one_pos_supply.
Print Assumptions urems_tstar_cf2temp_pos_supply.
