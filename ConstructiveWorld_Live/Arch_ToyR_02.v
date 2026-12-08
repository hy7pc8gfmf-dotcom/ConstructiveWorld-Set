(* ========================================================================== *)
(* Mission. Statement-family collection over Set-carried faces: the bool two-point *)
(*   strict-gap family pa6ul_* (closing the uniform-limit premise package at *)
(*   gamma := real_one), the enumeration-length positivity family nlp_*, the Markov-rate *)
(*   ablation family rta_* (the minorization cut, iterate contraction, strict branch, *)
(*   the tv_rpow/powb_pow bridge, power monotonicity), the KL/Jeffreys family uagfe_*, *)
(*   the sum_eq_list restatement family sef_*, and the fa57_* realization family. *)
(* Dependencies. S01_BaseRing .. S15_TailFEPUp, AttnHardLimit218, UpReqAttnUniformLimit, *)
(*   UpRealLeB, UpRealLeB2, UpRealLeB3, G07_KLWall, KLWallClosed, UpTVDoeblin, *)
(*   UpReqKLStrictB, GibbsFamilyExt, UpReqSumD, AttnDoeblin, IdSlotTranslate, *)
(*   fa51_sumpos_id, fa53_compat_abs, fa56_id_carrier, fa56b_ext, Stdlib List, *)
(*   Arith, QArith.Qring. *)
(* References. The per-family carrier forms NatLenPos.v, RateTheoryAblation.v, *)
(*   UpAblP6_GibbsFamilyExt.v, SumEqListFeed.v, fa57_ext.v; UpReqAttnUniformLimit.v; *)
(*   S13_NLiveAudit.v; UpAblAlmConsumption.v (two-point precedent). *)
(* Constructivity. Every statement face is Set-carried (S01 Id/And/Or/Not/InT; S02 *)
(*   real_eq/real_lt/real_le; zero Prop statements). The re-typed auxiliary faces (declared): *)
(*   pa6ul_eq_dec discharges its two mismatched-index arms, and pa6ul_vocab_ne the *)
(*   cons-versus-nil mismatch, by the constructor split with the index-exclusion clause *)
(*   (unreachable-branch stubs); pa6ul_gap_le_supply kills its contradictory arm by *)
(*   Empty_set elimination. Zero axioms and admits; every proof closes Defined (zero Qed); *)
(*   the tail audits every face by Print Assumptions. *)
(* Build. rocq c -native-compiler no -q -Q ConstructiveWorld_Live "" Arch_ToyR_02.v (Rocq 9.3; magic=0 gate). *)
(* ========================================================================== *)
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
Require Import AttnHardLimit218.
Require Import UpReqAttnUniformLimit.
From Stdlib Require Import List Arith.
From Stdlib Require Import List.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import G07_KLWall.
Require Import KLWallClosed.
Require Import UpTVDoeblin.
Require Import UpRealLeB3.
Require Import UpReqKLStrictB.
Require Import GibbsFamilyExt.
Require UpReqSumD.
Require Import AttnDoeblin.
Require Import IdSlotTranslate.
Require Import fa51_sumpos_id.
Require Import fa53_compat_abs.
Require Import fa56_id_carrier.
Require Import fa56b_ext.
(* ================= Sec. 1: the pa6ul two-point strict-gap family ================= *)
(* The non-parallel two-value minimal world on the bool two-point carrier. *)

(* The vocabulary: the [true; false] two-point list. *)
Definition pa6ul_vocab : list bool := true :: false :: nil.

(* The two-branch logit: the copy branch real_one, the off-copy branch
   real_zero -- a genuine-gap carrier (bool two-branch piecewise form). *)
Definition pa6ul_z (x : bool) : Real :=
  match x with
  | true => real_one
  | false => real_zero
  end.

(* The strict-tier gap constant: gamma := real_one. *)
Definition pa6ul_gamma : Real := real_one.

(* Decidable token equality: the constructor split with the index-exclusion
   clause on the two mismatched arms (each compiled to an unreachable-branch
   stub; no dependent-match value in a computable slot). *)
Definition pa6ul_eq_dec (a b : bool) : Or (Id a b) (Not (Id a b)).
Proof.
  destruct a as [ | ]; destruct b as [ | ].
  - exact (@inl _ _ (@id_refl bool true)).
  - right. intro H. inversion H.
  - right. intro H. inversion H.
  - exact (@inl _ _ (@id_refl bool false)).
Defined.

(* The vocabulary nonemptiness certificate: [true; false] differs from the
   empty list (cons-versus-nil head mismatch, index-exclusion discharge). *)
Definition pa6ul_vocab_ne : Not (Id pa6ul_vocab nil).
Proof. intro H. inversion H. Defined.

(* The copy representative m := true is in the vocabulary. *)
Definition pa6ul_m_in : InT true pa6ul_vocab :=
  @InT_here bool true (false :: nil).

(* ---- Sec. 1.1 the strict-tier gap_le supply with a genuine-gap z ----
   The upstream premise shape verbatim (UpReqAttnUniformLimit):
   gap_le : forall x : Token, Not (Id x m) ->
     real_le (real_plus (z x) gamma) (z m) --
   here Token := bool, z := pa6ul_z, m := true, gamma := pa6ul_gamma. *)
Lemma pa6ul_gap_le_supply : forall x : bool, Not (Id x true) ->
  real_le (real_plus (pa6ul_z x) pa6ul_gamma) (pa6ul_z true).
Proof.
  intros x Hx. destruct x as [ | ].
  - (* the case x = true contradicts Not (Id true true): Empty_set elimination *)
    exact (match Hx (@id_refl bool true) with end).
  - (* the case x = false: 0+1 = 1 closes at equality
       (plus-comm, plus-zero right form, eq-le decoder) *)
    exact (RealSetoid.real_eq_le
             (real_plus (pa6ul_z false) pa6ul_gamma) (pa6ul_z true)
             (real_eq_trans (real_plus (pa6ul_z false) pa6ul_gamma)
                (real_plus real_one real_zero) real_one
                (real_plus_comm (pa6ul_z false) real_one)
                (real_plus_zero real_one))).
Defined.

(* ---- Sec. 1.2 the gamma > 0 direct supply ---- *)
Lemma pa6ul_gamma_pos_supply : real_lt real_zero pa6ul_gamma.
Proof.
  exact real_lt_zero_one.
Defined.

(* ---- Sec. 1.3 the premise-package corollary: the strict-tier
        uniform-limit instance closes on the two supplies above ---- *)
Corollary pa6ul_strict_first_cut :
  forall eps : Real,
    real_lt real_zero eps ->
    sigT (fun T0 =>
      And (real_lt real_zero T0)
        (forall (T : Real) (Ht : real_lt real_zero T),
          real_lt T T0 ->
          real_le
            (real_list_sum bool
               (fun x : bool =>
                  real_abs (real_minus_r
                    (alm_uniform bool pa6ul_vocab pa6ul_eq_dec true
                       pa6ul_m_in x)
                    (S13_NLiveAudit.w_T bool pa6ul_vocab pa6ul_vocab_ne pa6ul_z T Ht x)))
               pa6ul_vocab)
            eps)).
Proof.
  intros eps Heps.
  exact (alm_uniform_limit bool pa6ul_vocab pa6ul_vocab_ne pa6ul_eq_dec           pa6ul_z true pa6ul_m_in pa6ul_gamma pa6ul_gamma_pos_supply           pa6ul_gap_le_supply eps Heps).
Defined.

(* ================= Sec. 2: the nlp enumeration-length positivity family ================= *)
Section NatLenPos.

(* ---- Support 1: the natural-to-Real embedding is non-negative (dual of
        UpKVDrift.kv_ofnat_nonneg; restated locally to avoid cross-piece
        section dependencies) ---- *)
Lemma nlp_ofnat_nonneg : forall k : nat,
  real_le real_zero (real_of_nat k).
Proof.
  intro k. induction k as [| k IH].
  - apply real_le_refl.
  - cbn [real_of_nat].
    apply (RealSetoid.real_le_id_l real_zero
             (real_plus real_zero real_zero)
             (real_plus real_one (real_of_nat k))).
    + apply real_eq_sym. apply real_plus_zero.
    + apply real_le_plus_compat.
      * apply real_le_from_lt_aux. apply real_lt_zero_one.
      * exact IH.
Defined.

(* ---- Support 2: the S k case is strictly positive (0 < 1 <= 1 + of_nat k) ---- *)
Lemma nlp_ofnat_S_pos : forall k : nat,
  real_lt real_zero (real_of_nat (Datatypes.S k)).
Proof.
  intro k. cbn [real_of_nat].
  exact (real_lt_le_trans real_zero real_one
           (real_plus real_one (real_of_nat k)) real_lt_zero_one
           (real_le_plus_nonneg_r_aux real_one (real_of_nat k)
              (nlp_ofnat_nonneg k))).
Defined.

(* ---- Main piece: the enumeration-length positivity slot (closed
        cover-witness form of the G01:284 Hpos slot) ----
   Induction on the InT derivation itself: both constructors are cons-shaped
   and the Nil branch never enters the proof term (fa57_grpo_G_pos method;
   avoids the empty-match extraction magic wrapper). *)
Theorem nlp_len_pos_cover :
  forall (G : Set) (enum : list G),
    (forall i : G, InT i enum) ->
    forall g0 : G,
      real_lt real_zero (real_of_nat (Datatypes.length enum)).
Proof.
  intros G enum cover g0.
  induction (cover g0) as [l0 | y l0 Hin IH].
  - exact (nlp_ofnat_S_pos (Datatypes.length l0)).
  - exact (nlp_ofnat_S_pos (Datatypes.length l0)).
Defined.

(* ---- Non-zero identity piece: positivity implies |G| is not zero
        (Set-level Not) ---- *)
Theorem nlp_len_nonzero :
  forall (G : Set) (enum : list G),
    real_lt real_zero (real_of_nat (Datatypes.length enum)) ->
    Not (real_eq real_zero (real_of_nat (Datatypes.length enum))).
Proof.
  intros G enum Hpos H0.
  exact (real_lt_irrefl real_zero
           (real_lt_eq_lt real_zero
                          (real_of_nat (Datatypes.length enum))
                          real_zero Hpos
                          (real_eq_sym real_zero
                             (real_of_nat (Datatypes.length enum)) H0))).
Defined.

(* ---- G01:284 interface form with all arguments determined: the closed
        assembly of the group mean (isomorphic to G01:287-289:
        inv(|G|) . sum r, Hpos supplied by the cover witness, zero residual
        premises - the slot consumption shown fully closed) ---- *)
Definition nlp_g01_mean2 (Grp2 : Set) (enum2 : list Grp2)
  (reward2 : Grp2 -> Real) (cover : forall i : Grp2, InT i enum2)
  (g0 : Grp2) : Real :=
  real_mult (real_inv_pos (real_of_nat (Datatypes.length enum2))
               (nlp_len_pos_cover Grp2 enum2 cover g0))
            (real_list_sum_g Grp2 reward2 enum2).

End NatLenPos.
(* ================= Sec. 3: the rta Markov-rate ablation family ================= *)
Import ListNotations.
From Stdlib Require Import QArith.Qring.
(* ============================================================ *)
(* Sec. 1 delta_le_one premise elimination: minorization +        *)
(*   two-sided normalization implies delta <= 1 (the first cut    *)
(*   removing the redundant delta_le_one premise at the theorem   *)
(*   4.1/4.2 interfaces)                                          *)
(* ============================================================ *)

Theorem rta_delta_le_one_of_minorization :
  forall (states : list (list Real)) (K : list Real -> list Real -> Real)
         (u : list Real -> Real) (delta : Real),
  (forall i : list Real,
     real_eq (real_list_sum (list Real) (K i) states) real_one) ->
  real_eq (real_list_sum (list Real) u states) real_one ->
  (forall i j : list Real, real_le (real_mult delta (u j)) (K i j)) ->
  real_le delta real_one.
Proof.
  intros states K u delta HKrow Hunorm Hmin.
  (* Pointwise minorization (take i := nil; K_row/Hmin hold for every i) *)
  pose proof (HKrow nil) as Hrow0.
  assert (Hpt : forall j : list Real,
           real_le (real_mult delta (u j)) (K nil j))
    by (intro j; apply Hmin).
  (* Monotonicity of the pointwise sum: sum(delta*u) <= sum(K nil) *)
  assert (Hle : real_le
                  (real_list_sum (list Real)
                     (fun j : list Real => real_mult delta (u j)) states)
                  (real_list_sum (list Real) (K nil) states)).
  { exact (@real_list_sum_le (list Real)
             (fun j : list Real => real_mult delta (u j))
             (K nil) states Hpt). }
  (* LHS: sum(delta*u) == delta*sum(u) == delta*1 == delta (scalar-linearity + setoid chain) *)
  assert (Hlhs : real_eq
                   (real_list_sum (list Real)
                      (fun j : list Real => real_mult delta (u j)) states)
                   delta).
  { apply (real_eq_trans _
             (real_mult delta (real_list_sum (list Real) u states)) _).
    - exact (@real_list_sum_linear (list Real) delta u states).
    - apply (real_eq_trans _ (real_mult delta real_one) _).
      + apply (RealSetoid.real_eq_mult_compat delta
                 (real_list_sum (list Real) u states)
                 delta real_one (real_eq_refl delta) Hunorm).
      + exact (real_mult_one delta). }
  (* Assembly: delta <= sum(delta*u) <= sum(K nil) == 1 *)
  apply (real_le_trans delta
           (real_list_sum (list Real)
              (fun j : list Real => real_mult delta (u j)) states)
           real_one).
  - apply (RealSetoid.real_eq_le _ _).
    exact (real_eq_sym _ _ Hlhs).
  - apply (real_le_trans _
             (real_list_sum (list Real) (K nil) states) _).
    + exact Hle.
    + apply (RealSetoid.real_eq_le _ _). exact Hrow0.
Defined.

(* ============================================================ *)
(* Sec. 2 Theorem 4.2 premise-thinning instance: the n-step       *)
(*   iterate contraction WITHOUT delta_le_one (hence without      *)
(*   delta_pos/K_pos/n_pos) -- delta <= 1 is derived from         *)
(*   minorization by Sec. 1 (consumes the full-argument form of   *)
(*   tv_doeblin_iter after its extraction; interface argument     *)
(*   order empirically pinned at UpTVDoeblin.v L1991)             *)
(* ============================================================ *)

Theorem rta_iter_contraction_wo_le_one :
  forall (states : list (list Real)) (K : list Real -> list Real -> Real)
         (u : list Real -> Real) (delta : Real),
  (forall i : list Real,
     real_eq (real_list_sum (list Real) (K i) states) real_one) ->
  real_eq (real_list_sum (list Real) u states) real_one ->
  (forall i j : list Real, real_le (real_mult delta (u j)) (K i j)) ->
  (forall f : list Real -> Real,
     real_le (real_abs (real_list_sum (list Real) f states))
             (real_list_sum (list Real)
                (fun w : list Real => real_abs (f w)) states)) ->
  forall (n : nat) (mu nu : list Real -> Real),
  real_eq (real_list_sum (list Real) mu states) real_one ->
  real_eq (real_list_sum (list Real) nu states) real_one ->
  real_le (tv_doeblin states
             (tv_titer states K n mu) (tv_titer states K n nu))
          (real_mult (tv_rpow (tv_omd delta) n)
                     (tv_doeblin states mu nu)).
Proof.
  intros states K u delta HKrow Hunorm Hmin Labs n mu nu Hmu Hnu.
  apply (tv_doeblin_iter states K HKrow u Hunorm delta           (rta_delta_le_one_of_minorization states K u delta              HKrow Hunorm Hmin)           Hmin Labs n mu nu Hmu Hnu).
Defined.

(* ============================================================ *)
(* Sec. 3 Real-carrier counterpart branch of Theorem 4.4: the     *)
(*   composition of a positivity certificate with the Bishop      *)
(*   contraction for 0 <= eta < 1 (klc_strict_branch is Q-carrier *)
(*   only; this piece is Real-carrier, the positivity certificate *)
(*   obtained constructively by the translation chain of real_lt  *)
(*   -- the generalized tv_omd_pos_of_lt form)                    *)
(* ============================================================ *)

Theorem rta_strict_branch_real : forall (eta : Real) (t t1 : nat),
  real_le real_zero eta -> real_lt eta real_one -> NatLe t t1 ->
  prod (real_lt real_zero (real_plus real_one (real_opp eta)))
       (real_le_b (powb_pow (real_plus real_one (real_opp eta)) t1)
                  (powb_pow (real_plus real_one (real_opp eta)) t)).
Proof.
  intros eta t t1 H0 Hlt Hle. split.
  - (* 0 < 1-eta: translation of eta < 1 + the eta+(-eta)==0 reshaping (same chain as tv_omd_pos_of_lt) *)
    apply (RealSetoid.real_lt_id_l real_zero
             (real_plus eta (real_opp eta))
             (real_plus real_one (real_opp eta))).
    + exact (real_eq_sym (real_plus eta (real_opp eta)) real_zero
               (real_plus_opp eta)).
    + exact (real_lt_plus_compat_lt_le eta real_one (real_opp eta)
               (real_opp eta) Hlt (real_le_refl (real_opp eta))).
  - (* Bishop contraction: klc_closed_powb_mono is used with 0 <= eta <= 1 *)
    exact (klc_closed_powb_mono eta t t1 H0 (inl Hlt) Hle).
Defined.

(* ============================================================ *)
(* Sec. 4 Rate-layer bridge: pointwise equality of tv_rpow (the   *)
(*   Sec. 4.2 rate carrier, UpTVDoeblin L1552) and powb_pow (the  *)
(*   Sec. 4.3 rate-algebra carrier, G07_KLWall L1025) -- an eq    *)
(*   proof of two isomorphic Fixpoints (the interface translation *)
(*   piece between the rate layer and the rate-algebra layer)     *)
(* ============================================================ *)

Lemma rta_rpow_powb_eq : forall (a : Real) (n : nat),
  real_eq (tv_rpow a n) (powb_pow a n).
Proof.
  intros a n. induction n as [| n IH].
  - cbn [tv_rpow powb_pow]. apply real_eq_refl.
  - cbn [tv_rpow powb_pow].
    apply (RealSetoid.real_eq_mult_compat a (tv_rpow a n)
             a (powb_pow a n) (real_eq_refl a) IH).
Defined.

(* ============================================================ *)
(* Sec. 5 The consumption form of Theorem 4.3 on the tv_rpow rate *)
(*   layer: Bishop monotonicity of the power sequence of the      *)
(*   Doeblin residual rate (1-delta) -- klc_closed_powb_mono is   *)
(*   carried to the rate layer via the Sec. 4 bridge (the         *)
(*   degenerate-endpoint handling of the Sec. 4.1/4.2 rate        *)
(*   algebra closes here)                                         *)
(* ============================================================ *)

Theorem rta_omd_powb_mono_b : forall (delta : Real) (n m : nat),
  real_le real_zero delta -> real_le delta real_one -> NatLe n m ->
  real_le_b (tv_rpow (tv_omd delta) m) (tv_rpow (tv_omd delta) n).
Proof.
  intros delta n m H0 H1 Hle.
  pose proof (klc_closed_powb_mono delta n m H0 H1 Hle) as Hklc.
  unfold real_le_b in *. intros eps Heps.
  apply (RealSetoid.real_lt_compat
           (powb_pow (real_plus real_one (real_opp delta)) m)
           (tv_rpow (tv_omd delta) m)
           (real_plus (powb_pow (real_plus real_one (real_opp delta)) n) eps)
           (real_plus (tv_rpow (tv_omd delta) n) eps)).
  - exact (rta_rpow_powb_eq (real_plus real_one (real_opp delta)) m).
  - apply (RealSetoid.real_eq_plus_compat
             (powb_pow (real_plus real_one (real_opp delta)) n) eps
             (tv_rpow (tv_omd delta) n) eps
             (rta_rpow_powb_eq (real_plus real_one (real_opp delta)) n)
             (real_eq_refl eps)).
  - exact (Hklc eps Heps).
Defined.
(* ================= Sec. 4: the uagfe temperature-scaled KL/Jeffreys family ================= *)
(* ============================================================ *)
(* Sec. 1 uagfe_gibbs_temp_one_B: the unit-temperature beta=1 pointwise Bishop
   upper-bound instance *)
(* ============================================================ *)

Lemma uagfe_gibbs_temp_one_B : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q),
  real_le_b (real_mult real_one (real_plus p (real_opp q)))
            (real_mult real_one (real_kl_term p q Hp Hq)).
Proof.
  intros p q Hp Hq.
  exact (gfe_gibbs_core_temp_B p q real_one Hp Hq real_lt_zero_one).
Defined.

(* ============================================================ *)
(* Sec. 2 uagfe_gibbs_temp_two_eps: the doubled-temperature beta=2 pointwise eps
   instance form *)
(* ============================================================ *)

Lemma uagfe_gibbs_temp_two_eps : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (eps : Real) (Heps : real_lt real_zero eps),
  real_le (real_mult (real_plus real_one real_one) (real_plus p (real_opp q)))
          (real_plus
             (real_mult (real_plus real_one real_one)
                        (real_kl_term p q Hp Hq))
             (real_mult (real_plus real_one real_one) (real_mult p eps))).
Proof.
  intros p q Hp Hq eps Heps.
  exact (gfe_gibbs_core_temp_eps p q (real_plus real_one real_one) Hp Hq           (gfe_le_of_lt (real_plus real_one real_one)              (real_plus_positive real_one real_one                 real_lt_zero_one real_lt_zero_one))           eps Heps).
Defined.

(* ============================================================ *)
(* Sec. 3 uagfe_le_b_mult_pos_two_temp_flat: the two-level temperature
   composition, flat form *)
(* ============================================================ *)

Lemma uagfe_le_b_mult_pos_two_temp_flat :
  forall (x y b1 b2 : Real),
  real_lt real_zero b1 -> real_lt real_zero b2 ->
  real_le_b x y ->
  real_le_b (real_mult (real_mult b1 b2) x)
            (real_mult (real_mult b1 b2) y).
Proof.
  intros x y b1 b2 Hb1 Hb2 Hxy.
  apply (gfe_le_b_eq_r (real_mult (real_mult b1 b2) x)
           (real_mult b1 (real_mult b2 y))
           (real_mult (real_mult b1 b2) y)).
  - apply (leb3_le_b_eq_l (real_mult b1 (real_mult b2 x))
             (real_mult (real_mult b1 b2) x)
             (real_mult b1 (real_mult b2 y))).
    + exact (real_mult_assoc b1 b2 x).
    + exact (gfe_le_b_mult_pos (real_mult b2 x) (real_mult b2 y) b1 Hb1
               (gfe_le_b_mult_pos x y b2 Hb2 Hxy)).
  - exact (real_mult_assoc b1 b2 y).
Defined.

(* ============================================================ *)
(* Sec. 4 uagfe_jeffreys_sym_temp_B: 0 <=_B beta*(kl(p||q)+kl(q||p)) (pointwise) *)
(* ============================================================ *)

Theorem uagfe_jeffreys_sym_temp_B : forall (p q b : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hb : real_lt real_zero b),
  real_le_b real_zero
    (real_mult b (real_plus (real_kl_term p q Hp Hq)
                            (real_kl_term q p Hq Hp))).
Proof.
  intros p q b Hp Hq Hb.
  apply (leb3_le_b_eq_l (real_mult b real_zero) real_zero
           (real_mult b (real_plus (real_kl_term p q Hp Hq)
                                   (real_kl_term q p Hq Hp)))).
  - exact (real_mult_zero b).
  - exact (gfe_le_b_mult_pos real_zero
             (real_plus (real_kl_term p q Hp Hq)
                        (real_kl_term q p Hq Hp))
             b Hb (gfe_jeffreys_sym_B p q Hp Hq)).
Defined.

(* ============================================================ *)
(* Sec. 5 uagfe_jeffreys_sym_list_temp_B (symmetric Jeffreys temperature face,
   finite sum): *)
(*   0 <=_B beta*sum_s (kl(p s||q s)+kl(q s||p s)) *)
(* ============================================================ *)

Theorem uagfe_jeffreys_sym_list_temp_B :
  forall (X : Type) (l : list X) (p q : X -> Real)
  (Hp : forall s : X, real_lt real_zero (p s))
  (Hq : forall s : X, real_lt real_zero (q s))
  (b : Real) (Hb : real_lt real_zero b),
  real_le_b real_zero
    (real_mult b (real_list_sum X
        (fun s : X => real_plus (real_kl_term (p s) (q s) (Hp s) (Hq s))
                                (real_kl_term (q s) (p s) (Hq s) (Hp s))) l)).
Proof.
  intros X l p q Hp Hq b Hb.
  apply (leb3_le_b_eq_l (real_mult b real_zero) real_zero
           (real_mult b (real_list_sum X
              (fun s : X => real_plus (real_kl_term (p s) (q s) (Hp s) (Hq s))
                                      (real_kl_term (q s) (p s) (Hq s) (Hp s)))
              l))).
  - exact (real_mult_zero b).
  - exact (gfe_le_b_mult_pos real_zero
             (real_list_sum X
                (fun s : X => real_plus (real_kl_term (p s) (q s) (Hp s) (Hq s))
                                        (real_kl_term (q s) (p s) (Hq s) (Hp s)))
                l)
             b Hb (gfe_jeffreys_sym_list_B X l p q Hp Hq)).
Defined.
(* ================= Sec. 5: the sef sum_eq_list slot restatement family ================= *)
Import ListNotations.
(* =================== Section setup: the same opening as the host BoundedSoftmax section =================== *)
(* Context {RI}{SS}{SO} + Existing Instance RI_base, and *)
(* Let le := @le RI in the host syntax. *)
Section SumEqListFeed.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.
Local Existing Instance RI_base.

Let le := @le RI.

(* =================== Section 1. Form A restatement bridges, the three AttnDoeblin use sites =================== *)
(* Host sum = AttnDoeblin.bs_list_sum; the connector = idt_slot_attdoeblin. *)

(* Use site AttnDoeblin:622 (the bs_Zrow_ge shape). *)
(* Original inference: le_id_r a (bs_list_sum g enum) (sum_over_S g) *)
(* (id_sym (sum_eq_list g)) : le a (bs_list_sum g enum) -> le a (sum_over_S g). *)
(* Restated inference: the slot leg replaced verbatim by idt_slot_attdoeblin, *)
(* the conclusion sum realized as idt_sumf. *)
Lemma sef_attn_zrow_ge : forall (en : list S01_BaseRing.S) (g : S01_BaseRing.S -> R) (a : R),
  le a (AttnDoeblin.bs_list_sum g en) -> le a (idt_sumf en g).
Proof.
  intros en g a Hle.
  exact (le_id_r a (AttnDoeblin.bs_list_sum g en) (idt_sumf en g)                   (id_sym (idt_slot_attdoeblin en g)) Hle).
Defined.

(* Use site AttnDoeblin:629 (the bs_Zrow_le shape). *)
(* Original inference: le_id_l _ _ _ (sum_eq_list g) : le (bs_list_sum g enum) b -> le (sum_over_S g) b. *)
Lemma sef_attn_zrow_le : forall (en : list S01_BaseRing.S) (g : S01_BaseRing.S -> R) (b : R),
  le (AttnDoeblin.bs_list_sum g en) b -> le (idt_sumf en g) b.
Proof.
  intros en g b Hle.
  exact (le_id_l (idt_sumf en g) (AttnDoeblin.bs_list_sum g en) b                 (idt_slot_attdoeblin en g) Hle).
Defined.

(* Use site AttnDoeblin:673 (the bs_Unif_norm shape). *)
(* Original inference: id_trans (sum_eq_list Unif) heads the following chain  --  *)
(* the slot as the first argument of id_trans. *)
Lemma sef_attn_unif_norm : forall (en : list S01_BaseRing.S) (g : S01_BaseRing.S -> R) (b : R),
  Id (AttnDoeblin.bs_list_sum g en) b -> Id (idt_sumf en g) b.
Proof.
  intros en g b Hid.
  exact (id_trans (idt_slot_attdoeblin en g) Hid).
Defined.

(* =================== Section 2. Form A restatement bridges, the three S13 use sites =================== *)
(* Host sum = S13_NLiveAudit.bs_list_sum; connector = idt_slot_s13; *)
(* the shapes are literally isomorphic to the AttnDoeblin ones, only the *)
(* host sum and connector change. *)

(* Use site S13:2813 (the bs_Zrow_ge shape; the le_id_r + id_sym slot leg). *)
Lemma sef_s13_zrow_ge : forall (en : list S01_BaseRing.S) (g : S01_BaseRing.S -> R) (a : R),
  le a (S13_NLiveAudit.bs_list_sum g en) -> le a (idt_sumf en g).
Proof.
  intros en g a Hle.
  exact (le_id_r a (S13_NLiveAudit.bs_list_sum g en) (idt_sumf en g)                   (id_sym (idt_slot_s13 en g)) Hle).
Defined.

(* Use site S13:2820 (the bs_Zrow_le shape; the le_id_l slot substituted directly). *)
Lemma sef_s13_zrow_le : forall (en : list S01_BaseRing.S) (g : S01_BaseRing.S -> R) (b : R),
  le (S13_NLiveAudit.bs_list_sum g en) b -> le (idt_sumf en g) b.
Proof.
  intros en g b Hle.
  exact (le_id_l (idt_sumf en g) (S13_NLiveAudit.bs_list_sum g en) b                 (idt_slot_s13 en g) Hle).
Defined.

(* Use site S13:2864 (the bs_Unif_norm shape; the slot as the head argument of id_trans). *)
Lemma sef_s13_unif_norm : forall (en : list S01_BaseRing.S) (g : S01_BaseRing.S -> R) (b : R),
  Id (S13_NLiveAudit.bs_list_sum g en) b -> Id (idt_sumf en g) b.
Proof.
  intros en g b Hid.
  exact (id_trans (idt_slot_s13 en g) Hid).
Defined.

(* =================== Section 3. Form B argument fillers, G01:485/:500 and S15:156/:171 =================== *)
(* Original use shape: the slot statement passed as an explicit argument to *)
(* the upstream generalized lemma bs_kernel en enum_nonempty temp temp_pos *)
(* Delta z2 z_lb expf expf_pos expf_mono_le sum_eq_list s s'. *)
(* The retyped argument = the original argument type with the realization *)
(* sum_over_S replaced by idt_sumf en  --  exactly the statement type of *)
(* idt_slot_g01 / idt_slot_s15; the fillers are definitional. *)

(* The G01:476 slot-argument restatement filler (host sum = the AttnDoeblin *)
(* exit-section definition). *)
Definition sef_g01_slot_arg (en : list S01_BaseRing.S)
  : forall g : S01_BaseRing.S -> R, Id (idt_sumf en g) (AttnDoeblin.bs_list_sum g en) :=
  idt_slot_g01 en.

(* The S15:147 slot-argument restatement filler (host sum = the S13 *)
(* exit-section definition). *)
Definition sef_s15_slot_arg (en : list S01_BaseRing.S)
  : forall g : S01_BaseRing.S -> R, Id (idt_sumf en g) (S13_NLiveAudit.bs_list_sum g en) :=
  idt_slot_s15 en.

(* Self-check of the Form B filler shapes: the fillers agree pointwise with *)
(* the connection theorems (at the eta-expansion level). *)
Lemma sef_g01_slot_arg_pt : forall (en : list S01_BaseRing.S) (g : S01_BaseRing.S -> R),
  Id (idt_sumf en g) (AttnDoeblin.bs_list_sum g en).
Proof.
  intros en g.
  exact (sef_g01_slot_arg en g).
Defined.

Lemma sef_s15_slot_arg_pt : forall (en : list S01_BaseRing.S) (g : S01_BaseRing.S -> R),
  Id (idt_sumf en g) (S13_NLiveAudit.bs_list_sum g en).
Proof.
  intros en g.
  exact (sef_s15_slot_arg en g).
Defined.

End SumEqListFeed.
(* ================= Sec. 6: the fa57 interface-slot realization family ================= *)
From Stdlib Require Import Lists.List.
Import ListNotations.
Section Fa57Ext.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
(* Usage position of the fa53 family: the one-sided strict translation family needs
   the decidable-order extension (precedent [AbsLeId.v]: feed [DO] with all arguments
   explicit via [@]); after discharge, [DO] enters only the signatures of the two
   cluster-2 lemmas  --  the honest discharged form of the UpFirewall L104 and
   UpEntropyGain L86 slots. *)
Context {DO : DecidableOrder RI}.

Let R := @R RI.
Let zero := @zero RI.
Let one := @one RI.
Let plus := @plus RI.
Let mult := @mult RI.
Let opp := @opp RI.
Let inv_pos := @inv_pos RI.
Let lt := @lt RI.

(* ==================== Cluster 1: one-shot realization package for the G02 L165-175 carrier slots ==================== *)
(* The slot statements (the abstract-carrier-parameterized section at G02_Debt.v
   L169/172/174): pos_preserved  --  pointwise positive implies positive sum; ext  -- 
   pointwise equal implies equal sums; linear  --  the sum of (a*f) equals a*(sum f).
   This package supplies the sigT witness: a list fold ([fa51_sumd]). *)

Theorem fa57_sum_carrier_realizes :
  forall (X : Set) (enum : list X),
    Not (Id enum nil) ->
    sigT (fun sumf : (X -> R) -> R =>
            And (forall f : X -> R,
                   (forall x : X, lt zero (f x)) -> lt zero (sumf f))
                (And (forall f g : X -> R,
                        (forall x : X, Id (f x) (g x)) -> Id (sumf f) (sumf g))
                     (forall (a : R) (f : X -> R),
                        Id (sumf (fun x => mult a (f x)))
                           (mult a (sumf f))))).
Proof.
  intros X enum Hne.
  exact (existT _                (fun f => fa51_sumd X f enum)                ((fun f Hf => fa51_sumd_nonnil_pos X f enum Hne Hf),                 ((fun f g Hpt => fa56b_sumd_cong X f g enum Hpt),                  (fun a f => fa56_sumd_mult_const X a f enum)))).
Defined.

(* ---- Right-factor linearity (the [fun x => mult (f x) a] variant of G02 L174):
        a three-step Id chain  --  swap ([fa56b]) x const ([fa56]) x comm. ---- *)
Lemma fa57_sumd_mult_const_r :
  forall (X : Set) (a : R) (f : X -> R) (l : list X),
    Id (fa51_sumd X (fun x => mult (f x) a) l)
       (mult (fa51_sumd X f l) a).
Proof.
  intros X a f l.
  exact (id_trans (fa56b_sumd_cong X (fun x => mult (f x) a)                                    (fun x => mult a (f x)) l                                    (fun x => mult_comm (f x) a))                  (id_trans (fa56_sumd_mult_const X a f l)                            (mult_comm a (fa51_sumd X f l)))).
Defined.

(* ==================== Cluster 2: the UpFirewall L104 lt_minus_nonneg slot ==================== *)
(* The slot statement: lt a b implies lt zero (minus b a) (minus is definitionally
   plus with opp).  Forward direction: put a + (opp a) == zero in place, then the
   fa53 one-sided strict translation. *)

Lemma fa57_lt_minus_nonneg :
  forall a b : R, lt a b -> lt zero (minus b a).
Proof.
  intros a b Hab.
  exact (lt_id_l zero (plus a (opp a)) (plus b (opp a))           (id_sym (plus_opp a))           (@fa53_lt_plus_translate_r RI DO a b (opp a) Hab)).
Defined.

(* Reverse direction (the strict counterpart of G01 L685 [le_of_minus_nonneg]):
   translate back from zero via the assoc/opp/zero identity channels. *)
Lemma fa57_minus_lt_strict :
  forall a b : R, lt zero (minus b a) -> lt a b.
Proof.
  intros a b H.
  apply (lt_id_l a (plus zero a) b
           (id_trans (id_sym (plus_zero a)) (id_sym (plus_comm zero a)))).
  apply (lt_id_r (plus zero a) (plus (plus b (opp a)) a) b).
  - exact (id_trans (id_sym (plus_assoc b (opp a) a))
                    (id_trans (id_cong (fun w => plus b w)
                                       (id_trans (plus_comm (opp a) a)
                                                 (plus_opp a)))
                              (plus_zero b))).
  - exact (@fa53_lt_plus_translate_r RI DO zero (plus b (opp a)) a H).
Defined.

(* ==================== Cluster 3: the UpGRPO L66 G_pos realization chain ==================== *)
(* The slot: G := nat_to_R_g (length group_enum) with G_pos : lt zero G originally a
   section Variable.  Realization: the cover (a universal InT witness) at any point
   g0 forces the enumeration nonempty (the nil branch is killed by the zero
   constructors of InT), length is definitionally S k, and the positivity induction
   lemma applies.  The carrier is redeclared locally because section parameters are
   not exported; UpGRPO.v L51-65 is isomorphic  --  recursion at the S position by
   plus one, induction via plus_positive/one_pos. *)

Fixpoint fa57_nat_to_R (k : nat) : R :=
  match k with
  | O => zero
  | Datatypes.S m => plus one (fa57_nat_to_R m)
  end.

Lemma fa57_nat_to_R_pos :
  forall k : nat, lt zero (fa57_nat_to_R (Datatypes.S k)).
Proof.
  intro k. induction k as [| k IH].
  - exact (lt_id_r zero one (plus one zero) (id_sym (plus_zero one)) one_pos).
  - exact (plus_positive one (fa57_nat_to_R (Datatypes.S k)) one_pos IH).
Defined.

Theorem fa57_grpo_G_pos :
  forall (Group : Set) (group_enum : list Group),
    (forall i : Group, InT i group_enum) ->
    forall g0 : Group,
      lt zero (fa57_nat_to_R (Datatypes.length group_enum)).
Proof.
  intros Group group_enum cover g0.
  (* induction on the InT derivation itself: both constructors are cons-shaped, so
     the nil branch never enters the proof term (the same method as G04
     [projp_single_le_sum]; this avoids the empty match that extraction would wrap
     in a magic cast). *)
  induction (cover g0) as [l0 | y l0 Hin IH].
  - exact (fa57_nat_to_R_pos (Datatypes.length l0)).
  - exact (fa57_nat_to_R_pos (Datatypes.length l0)).
Defined.

(* ==================== Cluster 4: the G04 W2' two-point uniform projection family ==================== *)
(* All faces of the G04_ProjFam.v L175-181/394-400 slots (I/f/idx/f_norm/f_pos/
   P_witness) are realized by the two-point uniform instance: I := bool,
   idx := [true; false], f == half, P == true.  The half normalization chain:
   half+half == half*1+half*1 == half*two == one (a four-step chain through
   distrib, mult_one, mult_comm, inv_pos_correct). *)

Definition fa57_two : R := plus one one.

Lemma fa57_two_pos : lt zero fa57_two.
Proof.
  exact (plus_positive one one one_pos one_pos).
Defined.

Definition fa57_half : R := inv_pos fa57_two fa57_two_pos.

Lemma fa57_half_pos : lt zero fa57_half.
Proof.
  exact (inv_pos_pos fa57_two fa57_two_pos).
Defined.

Lemma fa57_half_plus_half : Id (plus fa57_half fa57_half) one.
Proof.
  exact (id_trans (id_cong2 plus (id_sym (mult_one fa57_half))                                (id_sym (mult_one fa57_half)))                  (id_trans (id_sym (distrib fa57_half one one))                            (id_trans (mult_comm fa57_half fa57_two)                                      (inv_pos_correct fa57_two fa57_two_pos)))).
Defined.

(* ---- The W2' seven-slot realization package (the norm/pos/witness slots; the structural slots are discharged by the type face itself) ---- *)
Theorem fa57_W2p_uniform_two_realized :
  And (Id (fa51_sumd bool (fun _ : bool => fa57_half) [true; false]) one)
      (And (forall i : bool, lt zero ((fun _ : bool => fa57_half) i))
           (sigT (fun i : bool =>
                    And (Id ((fun _ : bool => true) i) true)
                        (InT i [true; false])))).
Proof.
  split.
  - exact (id_trans (id_cong (fun w : R => plus fa57_half w)
                             (plus_zero fa57_half))
                    fa57_half_plus_half).
  - split.
    + exact (fun _ => fa57_half_pos).
    + exact (existT (fun i : bool =>
                       And (Id ((fun _ : bool => true) i) true)
                           (InT i [true; false]))
                    true (id_refl, @InT_here bool true [false])).
Defined.

(* ==================== Cluster 5: loading the UpDPOLip L372-373 Z_align slots ==================== *)
(* The slots: Z_align : Real (bare) and Z_align_pos : lt zero Z_align (carrying its
   own positivity).  Loading: the [fa51_Z_align] realizer feeds both slots at once;
   instantiating with this realizer inside the UpDPOLip section discharges both. *)

Definition fa57_dpolip_Z_realizer :
  forall (X : Set) (enum : list X) (reward : X -> R) (beta : R)
         (beta_pos : lt zero beta) (pi_ref : X -> R),
    (forall s : X, lt zero (pi_ref s)) ->
    Not (Id enum nil) ->
    sigT (fun Z : R => And (Id Z (fa51_Z_align X enum reward beta beta_pos pi_ref))
                           (lt zero Z)).
Proof.
  intros X enum reward beta beta_pos pi_ref Href Hne.
  exact (existT _
                (fa51_Z_align X enum reward beta beta_pos pi_ref)
                (id_refl,
                 fa51_Z_align_pos X enum reward beta beta_pos pi_ref Href Hne)).
Defined.

End Fa57Ext.
(* ================= Sec. 7: assumption audit, one Print Assumptions per face ================= *)

Print Assumptions pa6ul_vocab.
Print Assumptions pa6ul_z.
Print Assumptions pa6ul_gamma.
Print Assumptions pa6ul_eq_dec.
Print Assumptions pa6ul_vocab_ne.
Print Assumptions pa6ul_m_in.
Print Assumptions pa6ul_gap_le_supply.
Print Assumptions pa6ul_gamma_pos_supply.
Print Assumptions pa6ul_strict_first_cut.
Print Assumptions nlp_ofnat_nonneg.
Print Assumptions nlp_ofnat_S_pos.
Print Assumptions nlp_len_pos_cover.
Print Assumptions nlp_len_nonzero.
Print Assumptions nlp_g01_mean2.
Print Assumptions rta_delta_le_one_of_minorization.
Print Assumptions rta_iter_contraction_wo_le_one.
Print Assumptions rta_strict_branch_real.
Print Assumptions rta_rpow_powb_eq.
Print Assumptions rta_omd_powb_mono_b.
Print Assumptions uagfe_gibbs_temp_one_B.
Print Assumptions uagfe_gibbs_temp_two_eps.
Print Assumptions uagfe_le_b_mult_pos_two_temp_flat.
Print Assumptions uagfe_jeffreys_sym_temp_B.
Print Assumptions uagfe_jeffreys_sym_list_temp_B.
Print Assumptions sef_attn_zrow_ge.
Print Assumptions sef_attn_zrow_le.
Print Assumptions sef_attn_unif_norm.
Print Assumptions sef_s13_zrow_ge.
Print Assumptions sef_s13_zrow_le.
Print Assumptions sef_s13_unif_norm.
Print Assumptions sef_g01_slot_arg.
Print Assumptions sef_s15_slot_arg.
Print Assumptions sef_g01_slot_arg_pt.
Print Assumptions sef_s15_slot_arg_pt.
Print Assumptions fa57_sum_carrier_realizes.
Print Assumptions fa57_sumd_mult_const_r.
Print Assumptions fa57_lt_minus_nonneg.
Print Assumptions fa57_minus_lt_strict.
Print Assumptions fa57_nat_to_R.
Print Assumptions fa57_nat_to_R_pos.
Print Assumptions fa57_grpo_G_pos.
Print Assumptions fa57_two.
Print Assumptions fa57_two_pos.
Print Assumptions fa57_half.
Print Assumptions fa57_half_pos.
Print Assumptions fa57_half_plus_half.
Print Assumptions fa57_W2p_uniform_two_realized.
Print Assumptions fa57_dpolip_Z_realizer.
