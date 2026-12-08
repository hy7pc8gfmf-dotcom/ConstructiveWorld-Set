(* ========================================================================= *)
(* Module   : UpAblMetaPackage                                               *)
(* Mission.  Proposition-family consortium and instantiation carrier: the    *)
(*   mtp inverse kit (inv_unique/inv_inv/antitone), the mult-inverse         *)
(*   wrench, the lo/delta-star temperature chain with its divergence         *)
(*   anchor (mtp_anchor_divergence), the mpk re-export aliases, the          *)
(*   cross-world triptych, and the TV(1)==1/2 contrast piece.                *)
(* Dependencies. S01..S15; UpReqAlgebra, UpReqDist, UpReqSampling,           *)
(*   UpAblMetaWorld3, UpAblMetaWindow; W-B lane: the frozen UpAblMetaEngine  *)
(*   monolith is replaced by leaves UpAblMetaEngine_mte_sub1/mte_sub2.       *)
(* References. Main-tree UpAblMetaPackage.v (statement faces verbatim, J8    *)
(*   declared); leaves UpAblMetaEngine_mte_sub1/mte_sub2; Arch_UpAbl_30      *)
(*   W-B precedent.                                                          *)
(* Constructivity. Statement faces Set-carried (real_lt/real_eq, And/sigT);  *)
(*   zero axioms/admits/classical logic; PA Closed for every named item.     *)
(* J8 declared deviations. (1) Require face re-pointed from the frozen       *)
(*   UpAblMetaEngine monolith to leaves mte_sub1/mte_sub2. (2) Header and    *)
(*   body comments rewritten in English. (3) After the RealInterfaceEnhanced *)
(*   Mod import, Local Notations pin req:=real_eq and lt:=real_lt (the       *)
(*   Set-tree unparameterized-interface root cure, keeper4/Window pattern);  *)
(*   statement text untouched.                                               *)
(* Build. rocq c -native-compiler no -q -Q . "" UpAblMetaPackage.v under     *)
(*   the thermal guard; vo magic 436f7121 000160bc; all items PA Closed.     *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import UpAblMetaEngine_mte_sub1.
Require Import UpAblMetaEngine_mte_sub2.
From Stdlib Require Import Setoid Morphisms.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpReqAlgebra.
Require Import UpReqDist.
Require Import UpReqSampling.
Require Import UpAblMetaWorld3.
Require Import UpAblMetaWindow.

(* ================= Section 1: the mtp_inv_unique family ================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
Import ListNotations.
From Stdlib Require Import Lia QArith.Qminmax.

(* ---------- Helper block: inverse uniqueness and reciprocal anti-monotony ---------- *)

(* Inverse uniqueness: x*u == 1 -> u == inv(x) (pure equational algebra) *)
Lemma mtp_inv_unique : forall (x : Real) (Hx : real_lt real_zero x) (u : Real),
  real_eq (real_mult x u) real_one -> real_eq u (real_inv_pos x Hx).
Proof.
  intros x Hx u Hu.
  apply (real_eq_trans u (real_mult real_one (real_inv_pos x Hx)) (real_inv_pos x Hx)).
  - (* u == one * inv x *)
    apply (real_eq_trans _ (real_mult u real_one)).
    + exact (real_eq_sym (real_mult u real_one) u (real_mult_one u)).
    + apply (real_eq_trans _ (real_mult u (real_mult x (real_inv_pos x Hx)))).
      * exact (RealSetoid.real_eq_mult_compat u real_one u
                 (real_mult x (real_inv_pos x Hx))
                 (real_eq_refl u)
                 (real_eq_sym (real_mult x (real_inv_pos x Hx)) real_one
                    (real_inv_pos_correct x Hx))).
      * apply (real_eq_trans _
                 (real_mult (real_mult u x) (real_inv_pos x Hx))).
        -- exact (real_mult_assoc u x (real_inv_pos x Hx)).
        -- apply (real_eq_trans _
                     (real_mult (real_mult x u) (real_inv_pos x Hx))).
           ++ exact (RealSetoid.real_eq_mult_compat (real_mult u x)
                        (real_inv_pos x Hx) (real_mult x u) (real_inv_pos x Hx)
                        (real_mult_comm u x) (real_eq_refl (real_inv_pos x Hx))).
           ++ exact (RealSetoid.real_eq_mult_compat (real_mult x u)
                        (real_inv_pos x Hx) real_one (real_inv_pos x Hx)
                        Hu (real_eq_refl (real_inv_pos x Hx))).
  - (* one * inv x == inv x *)
    apply (real_eq_trans _ (real_mult (real_inv_pos x Hx) real_one)).
    + exact (real_mult_comm real_one (real_inv_pos x Hx)).
    + exact (real_mult_one (real_inv_pos x Hx)).
Qed.

(* Double inverse: inv(inv x) == x *)
Lemma mtp_inv_inv : forall (x : Real) (Hx : real_lt real_zero x),
  real_eq (real_inv_pos (real_inv_pos x Hx) (real_inv_pos_pos x Hx)) x.
Proof.
  intros x Hx.
  exact (real_eq_sym x
           (real_inv_pos (real_inv_pos x Hx) (real_inv_pos_pos x Hx))
           (mtp_inv_unique (real_inv_pos x Hx) (real_inv_pos_pos x Hx) x
              (real_eq_trans (real_mult (real_inv_pos x Hx) x)
                             (real_mult x (real_inv_pos x Hx)) real_one
                             (real_mult_comm (real_inv_pos x Hx) x)
                             (real_inv_pos_correct x Hx)))).
Qed.

(* Reciprocal anti-monotony: 0<T<T0 -> inv T0 < inv T *)
Lemma mtp_inv_antitone : forall (T T0 : Real) (HT : real_lt real_zero T)
    (HT0 : real_lt real_zero T0),
  real_lt T T0 -> real_lt (real_inv_pos T0 HT0) (real_inv_pos T HT).
Proof.
  intros T T0 HT HT0 Hlt.
  assert (HinvT : real_lt real_zero (real_inv_pos T HT))
    by exact (real_inv_pos_pos T HT).
  assert (HinvT0 : real_lt real_zero (real_inv_pos T0 HT0))
    by exact (real_inv_pos_pos T0 HT0).
  assert (H1 : real_lt (real_mult T (real_inv_pos T0 HT0))
                       (real_mult T0 (real_inv_pos T0 HT0)))
    by (exact (real_mult_lt_compat T T0 (real_inv_pos T0 HT0) Hlt HinvT0)).
  assert (H2 : real_lt (real_mult T (real_inv_pos T0 HT0)) real_one)
    by (exact (real_lt_eq_lt (real_mult T (real_inv_pos T0 HT0))
                 (real_mult T0 (real_inv_pos T0 HT0)) real_one H1
                 (real_inv_pos_correct T0 HT0))).
  (* inv T0 == (T*inv T0)*inv T *)
  assert (E2 : real_eq (real_inv_pos T0 HT0)
                 (real_mult (real_mult T (real_inv_pos T0 HT0))
                            (real_inv_pos T HT))).
  { apply (real_eq_trans _ (real_mult (real_inv_pos T0 HT0) real_one)).
    - exact (real_eq_sym (real_mult (real_inv_pos T0 HT0) real_one)
               (real_inv_pos T0 HT0) (real_mult_one (real_inv_pos T0 HT0))).
    - apply (real_eq_trans _
               (real_mult (real_inv_pos T0 HT0)
                          (real_mult T (real_inv_pos T HT)))).
      + exact (RealSetoid.real_eq_mult_compat (real_inv_pos T0 HT0) real_one
                 (real_inv_pos T0 HT0) (real_mult T (real_inv_pos T HT))
                 (real_eq_refl (real_inv_pos T0 HT0))
                 (real_eq_sym (real_mult T (real_inv_pos T HT)) real_one
                    (real_inv_pos_correct T HT))).
      + apply (real_eq_trans _
                 (real_mult (real_mult (real_inv_pos T0 HT0) T)
                            (real_inv_pos T HT))).
        * exact (real_mult_assoc (real_inv_pos T0 HT0) T (real_inv_pos T HT)).
        * exact (RealSetoid.real_eq_mult_compat
                   (real_mult (real_inv_pos T0 HT0) T) (real_inv_pos T HT)
                   (real_mult T (real_inv_pos T0 HT0)) (real_inv_pos T HT)
                   (real_mult_comm (real_inv_pos T0 HT0) T)
                   (real_eq_refl (real_inv_pos T HT))).
  }
  apply (real_lt_eq_lt (real_inv_pos T0 HT0)
           (real_mult real_one (real_inv_pos T HT))).
  - exact (real_eq_lt_lt (real_inv_pos T0 HT0)
             (real_mult (real_mult T (real_inv_pos T0 HT0)) (real_inv_pos T HT))
             (real_mult real_one (real_inv_pos T HT)) E2
             (real_mult_lt_compat (real_mult T (real_inv_pos T0 HT0)) real_one
                (real_inv_pos T HT) H2 HinvT)).
  - apply (real_eq_trans _ (real_mult (real_inv_pos T HT) real_one)).
    + exact (real_mult_comm real_one (real_inv_pos T HT)).
    + exact (real_mult_one (real_inv_pos T HT)).
Qed.

(* Mult-inverse wrench, forward: 0<w, u*w < v -> u < v*inv(w) *)
Lemma mtp_mult_inv_fwd : forall (u v w : Real) (Hw : real_lt real_zero w),
  real_lt (real_mult u w) v -> real_lt u (real_mult v (real_inv_pos w Hw)).
Proof.
  intros u v w Hw Hlt.
  assert (Hinv : real_lt real_zero (real_inv_pos w Hw))
    by exact (real_inv_pos_pos w Hw).
  apply (real_eq_lt_lt u
           (real_mult (real_mult u w) (real_inv_pos w Hw))
           (real_mult v (real_inv_pos w Hw))).
  - exact (real_eq_sym (real_mult (real_mult u w) (real_inv_pos w Hw)) u
             (real_eq_trans (real_mult (real_mult u w) (real_inv_pos w Hw))
                (real_mult u (real_mult w (real_inv_pos w Hw))) u
                (real_eq_sym _ _ (real_mult_assoc u w (real_inv_pos w Hw)))
                (real_eq_trans (real_mult u (real_mult w (real_inv_pos w Hw)))
                   (real_mult u real_one) u
                   (RealSetoid.real_eq_mult_compat u
                      (real_mult w (real_inv_pos w Hw)) u real_one
                      (real_eq_refl u)
                      (real_inv_pos_correct w Hw))
                   (real_mult_one u)))).
  - exact (real_mult_lt_compat (real_mult u w) v (real_inv_pos w Hw) Hlt Hinv).
Qed.

(* Mult-inverse wrench, backward: 0<w, u < v*w -> u*inv(w) < v *)
Lemma mtp_lt_inv_rw : forall (u v w : Real) (Hw : real_lt real_zero w),
  real_lt u (real_mult v w) -> real_lt (real_mult u (real_inv_pos w Hw)) v.
Proof.
  intros u v w Hw Hlt.
  assert (Hinv : real_lt real_zero (real_inv_pos w Hw))
    by exact (real_inv_pos_pos w Hw).
  apply (real_lt_eq_lt (real_mult u (real_inv_pos w Hw))
           (real_mult (real_mult v w) (real_inv_pos w Hw))).
  - exact (real_mult_lt_compat u (real_mult v w) (real_inv_pos w Hw) Hlt Hinv).
  - exact (real_eq_trans (real_mult (real_mult v w) (real_inv_pos w Hw))
             (real_mult v (real_mult w (real_inv_pos w Hw))) v
             (real_eq_sym _ _ (real_mult_assoc v w (real_inv_pos w Hw)))
             (real_eq_trans (real_mult v (real_mult w (real_inv_pos w Hw)))
                (real_mult v real_one) v
                (RealSetoid.real_eq_mult_compat v (real_mult w (real_inv_pos w Hw))
                   v real_one (real_eq_refl v)
                   (real_inv_pos_correct w Hw))
                (real_mult_one v))).
Qed.

(* ---------- Piece 1: the temperature-delta-star chain ---------- *)

(* Low Boltzmann factor lo(T) := e^(-D/T) (cauchy_real_exp at the negated exponent) *)
Definition mtp_lo (delta T : Real) (Hd : real_lt real_zero delta)
  (HT : real_lt real_zero T) : Real :=
  cauchy_real_exp (real_opp (real_mult delta (real_inv_pos T HT))).

(* delta*(T) := lo(T)*lo(T) = e^(-2D/T) *)
Definition mtp_delta_star (delta T : Real) (Hd : real_lt real_zero delta)
  (HT : real_lt real_zero T) : Real :=
  real_mult (mtp_lo delta T Hd HT) (mtp_lo delta T Hd HT).

(* lo*e^(D/T) == 1 (mutual-inverse identity) *)
Lemma mtp_lo_mult_cancel : forall (delta T : Real) (Hd : real_lt real_zero delta)
    (HT : real_lt real_zero T),
  real_eq (real_mult (mtp_lo delta T Hd HT)
                     (cauchy_real_exp (real_mult delta (real_inv_pos T HT))))
          real_one.
Proof.
  intros delta T Hd HT.
  apply (real_eq_trans _
           (cauchy_real_exp (real_plus (real_opp (real_mult delta (real_inv_pos T HT)))
                                       (real_mult delta (real_inv_pos T HT))))).
  - exact (real_eq_sym _ _
             (cauchy_real_exp_plus (real_opp (real_mult delta (real_inv_pos T HT)))
                                   (real_mult delta (real_inv_pos T HT)))).
  - apply (real_eq_trans _ (cauchy_real_exp real_zero)).
    + apply cauchy_real_exp_wd.
      apply (real_eq_trans _
               (real_plus (real_mult delta (real_inv_pos T HT))
                          (real_opp (real_mult delta (real_inv_pos T HT))))).
      * exact (real_plus_comm (real_opp (real_mult delta (real_inv_pos T HT)))
                              (real_mult delta (real_inv_pos T HT))).
      * exact (real_plus_opp (real_mult delta (real_inv_pos T HT))).
    + exact cauchy_real_exp_zero.
Qed.

(* lo(T) > 0 *)
Lemma mtp_lo_pos : forall (delta T : Real) (Hd : real_lt real_zero delta)
    (HT : real_lt real_zero T),
  real_lt real_zero (mtp_lo delta T Hd HT).
Proof.
  intros delta T Hd HT. apply cauchy_real_exp_pos.
Qed.

(* delta*(T) > 0 *)
Lemma mtp_ds_pos : forall (delta T : Real) (Hd : real_lt real_zero delta)
    (HT : real_lt real_zero T),
  real_lt real_zero (mtp_delta_star delta T Hd HT).
Proof.
  intros delta T Hd HT. unfold mtp_delta_star.
  apply real_mult_pos_compat.
  - exact (mtp_lo_pos delta T Hd HT).
  - exact (mtp_lo_pos delta T Hd HT).
Qed.

(* lo(T) < 1 (e^(-x)<1 for x>0: the reverse of the M1 2b chain, via cauchy_real_exp_gt_one) *)
Lemma mtp_lo_lt_one : forall (delta T : Real) (Hd : real_lt real_zero delta)
    (HT : real_lt real_zero T),
  real_lt (mtp_lo delta T Hd HT) real_one.
Proof.
  intros delta T Hd HT.
  assert (Hx : real_lt real_zero (real_mult delta (real_inv_pos T HT)))
    by (exact (real_mult_pos_compat delta (real_inv_pos T HT) Hd
                 (real_inv_pos_pos T HT))).
  assert (Hb : real_lt real_one (cauchy_real_exp (real_mult delta (real_inv_pos T HT))))
    by (exact (cauchy_real_exp_gt_one (real_mult delta (real_inv_pos T HT)) Hx)).
  assert (Hlo : real_lt real_zero (mtp_lo delta T Hd HT))
    by exact (mtp_lo_pos delta T Hd HT).
  apply (real_lt_eq_lt (mtp_lo delta T Hd HT)
           (real_mult (mtp_lo delta T Hd HT)
                      (cauchy_real_exp (real_mult delta (real_inv_pos T HT))))).
  - exact (real_eq_lt_lt (mtp_lo delta T Hd HT)
             (real_mult (mtp_lo delta T Hd HT) real_one)
             (real_mult (mtp_lo delta T Hd HT)
                        (cauchy_real_exp (real_mult delta (real_inv_pos T HT))))
             (real_eq_sym (real_mult (mtp_lo delta T Hd HT) real_one)
                (mtp_lo delta T Hd HT) (real_mult_one (mtp_lo delta T Hd HT)))
             (real_mult_lt_compat_l real_one
                (cauchy_real_exp (real_mult delta (real_inv_pos T HT)))
                (mtp_lo delta T Hd HT) Hb Hlo)).
  - exact (mtp_lo_mult_cancel delta T Hd HT).
Qed.

(* delta*(T) < 1 *)
Lemma mtp_ds_lt_one : forall (delta T : Real) (Hd : real_lt real_zero delta)
    (HT : real_lt real_zero T),
  real_lt (mtp_delta_star delta T Hd HT) real_one.
Proof.
  intros delta T Hd HT. unfold mtp_delta_star.
  assert (Hlo1 : real_lt (mtp_lo delta T Hd HT) real_one)
    by exact (mtp_lo_lt_one delta T Hd HT).
  assert (Hlo0 : real_lt real_zero (mtp_lo delta T Hd HT))
    by exact (mtp_lo_pos delta T Hd HT).
  apply (real_lt_trans (real_mult (mtp_lo delta T Hd HT) (mtp_lo delta T Hd HT))
           (mtp_lo delta T Hd HT)).
  - apply (real_lt_eq_lt _ (real_mult real_one (mtp_lo delta T Hd HT))).
    + exact (real_mult_lt_compat (mtp_lo delta T Hd HT) real_one
               (mtp_lo delta T Hd HT) Hlo1 Hlo0).
    + exact (real_eq_trans (real_mult real_one (mtp_lo delta T Hd HT))
               (real_mult (mtp_lo delta T Hd HT) real_one)
               (mtp_lo delta T Hd HT)
               (real_mult_comm real_one (mtp_lo delta T Hd HT))
               (real_mult_one (mtp_lo delta T Hd HT))).
  - exact Hlo1.
Qed.

(* Piece 1 main statement: 0 < delta*(T) < 1 (conjunction-witness form, Set layer) *)
Theorem mtp_ds_temp : forall (delta T : Real) (Hd : real_lt real_zero delta)
    (HT : real_lt real_zero T),
  And (real_lt real_zero (mtp_delta_star delta T Hd HT))
      (real_lt (mtp_delta_star delta T Hd HT) real_one).
Proof.
  intros delta T Hd HT. split.
  - exact (mtp_ds_pos delta T Hd HT).
  - exact (mtp_ds_lt_one delta T Hd HT).
Qed.

(* ---------- Piece 2: the temperature-modulus divergence theorem (witness form) ---------- *)

(* anchor(T) := V*inv(delta*(T)*b) -- a mix_pow_budget-style mixing-modulus reference (Real form) *)
Definition mtp_anchor (delta V b : Real) (Hd : real_lt real_zero delta)
  (HV : real_lt real_zero V) (Hb : real_lt real_zero b)
  (T : Real) (HT : real_lt real_zero T) : Real :=
  real_mult V (real_inv_pos (real_mult (mtp_delta_star delta T Hd HT) b)
    (real_mult_pos_compat (mtp_delta_star delta T Hd HT) b
       (mtp_ds_pos delta T Hd HT) Hb)).

Theorem mtp_anchor_divergence :
  forall (delta V b : Real) (Hd : real_lt real_zero delta)
         (HV : real_lt real_zero V) (Hb : real_lt real_zero b) (M : nat),
  sigT (fun T0 => And (real_lt real_zero T0)
         (forall (T : Real) (HT : real_lt real_zero T), real_lt T T0 ->
            real_lt (mte_nat_to_R M)
                    (mtp_anchor delta V b Hd HV Hb T HT))).
Proof.
  intros delta V b Hd HV Hb M.
  (* large-exponent generator a2 := D+D > 0 *)
  assert (Ha2 : real_lt real_zero (real_plus delta delta)).
  { exact (real_eq_lt_lt real_zero (real_plus real_zero real_zero)
             (real_plus delta delta)
             (real_eq_sym _ _ (real_plus_zero real_zero))
             (real_lt_plus_compat real_zero delta real_zero delta Hd Hd)). }
  assert (HVinv : real_lt real_zero (real_inv_pos V HV))
    by exact (real_inv_pos_pos V HV).
  destruct M as [| M].
  - (* M = 0: anchor is positive everywhere; pick T0 := one *)
    exists real_one. split.
    + exact real_lt_zero_one.
    + intros T HT HT0. unfold mtp_anchor.
      apply (real_eq_lt_lt real_zero (mte_nat_to_R 0)
               (real_mult V
                  (real_inv_pos (real_mult (mtp_delta_star delta T Hd HT) b)
                     (real_mult_pos_compat (mtp_delta_star delta T Hd HT) b
                        (mtp_ds_pos delta T Hd HT) Hb)))).
      * exact (real_eq_refl real_zero).
      * exact (real_mult_pos_compat V
                  (real_inv_pos (real_mult (mtp_delta_star delta T Hd HT) b)
                     (real_mult_pos_compat (mtp_delta_star delta T Hd HT) b
                        (mtp_ds_pos delta T Hd HT) Hb))
                  HV
                  (real_inv_pos_pos (real_mult (mtp_delta_star delta T Hd HT) b)
                     (real_mult_pos_compat (mtp_delta_star delta T Hd HT) b
                        (mtp_ds_pos delta T Hd HT) Hb))).
  - (* M >= 1: the main chain *)
    assert (HMpos : real_lt real_zero (mte_nat_to_R (Datatypes.S M)))
      by exact (mte_nat_to_R_S_pos M).
    assert (Hwpos : real_lt real_zero
                      (real_mult (mte_nat_to_R (Datatypes.S M)) b))
      by (exact (real_mult_pos_compat (mte_nat_to_R (Datatypes.S M)) b HMpos Hb)).
    (* w*invV < n_0 (transport via real_arch + mte_nat_const_eq) *)
    destruct (real_arch (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                                   (real_inv_pos V HV))) as [n0 [_ HBlt]].
    assert (HB2 : real_lt (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                                (real_inv_pos V HV))
                          (mte_nat_to_R n0))
      by (exact (real_lt_eq_lt _
                   (real_const (Z.of_nat n0 # 1)%Q) _
                   HBlt
                   (real_eq_sym (mte_nat_to_R n0)
                      (real_const (Z.of_nat n0 # 1)%Q)
                      (mte_nat_const_eq n0)))).
    assert (Hnlt : real_lt (mte_nat_to_R n0) (mte_nat_to_R (Datatypes.S n0)))
      by exact (mte_lt_plus_one (mte_nat_to_R n0)).
    (* e^(a2*n_k) diverges: pick N with n_(S n0) < (e^a2)^(S N) *)
    destruct (mte_exp_divergence (real_plus delta delta) Ha2
                (Datatypes.S n0)) as [N Hpow].
    assert (Hk : Nat.le N (Datatypes.S N)) by apply Nat.le_succ_diag_r.
    assert (Hpowk : real_lt (mte_nat_to_R (Datatypes.S n0))
                            (mte_rpow (cauchy_real_exp (real_plus delta delta))
                                      (Datatypes.S N)))
      by (exact (Hpow (Datatypes.S N) Hk)).
    assert (Hkpos : real_lt real_zero (mte_nat_to_R (Datatypes.S N)))
      by exact (mte_nat_to_R_S_pos N).
    exists (real_inv_pos (mte_nat_to_R (Datatypes.S N)) Hkpos). split.
    + exact (real_inv_pos_pos (mte_nat_to_R (Datatypes.S N)) Hkpos).
    + intros T HT HT0.
      set (iT0 := real_inv_pos (real_inv_pos (mte_nat_to_R (Datatypes.S N)) Hkpos)
                  (real_inv_pos_pos (mte_nat_to_R (Datatypes.S N)) Hkpos)).
      set (iT := real_inv_pos T HT).
      set (xT0 := real_mult delta iT0).
      set (xT := real_mult delta iT).
      set (E0x := cauchy_real_exp (real_plus xT0 xT0)).
      set (ETx := cauchy_real_exp (real_plus xT xT)).
      (* inv T0 == n_(S N) (double inverse) *)
      assert (ET0 : real_eq iT0 (mte_nat_to_R (Datatypes.S N)))
        by exact (mtp_inv_inv (mte_nat_to_R (Datatypes.S N)) Hkpos).
      (* E0 == e^(a2*n_(S N)) == (e^a2)^(S N) *)
      assert (Eexp0 : real_eq (real_plus xT0 xT0)
                        (real_mult (real_plus delta delta)
                                   (mte_nat_to_R (Datatypes.S N)))).
      { assert (ExT0 : real_eq xT0 (real_mult delta (mte_nat_to_R (Datatypes.S N))))
          by (exact (RealSetoid.real_eq_mult_compat delta iT0 delta
                       (mte_nat_to_R (Datatypes.S N))
                       (real_eq_refl delta) ET0)).
        assert (Fdist : real_eq (real_mult (real_plus delta delta)
                                  (mte_nat_to_R (Datatypes.S N)))
                           (real_plus (real_mult delta (mte_nat_to_R (Datatypes.S N)))
                                      (real_mult delta (mte_nat_to_R (Datatypes.S N))))).
        { apply (real_eq_trans _
                   (real_mult (mte_nat_to_R (Datatypes.S N)) (real_plus delta delta))).
          - exact (real_mult_comm (real_plus delta delta)
                     (mte_nat_to_R (Datatypes.S N))).
          - apply (real_eq_trans _
                     (real_plus (real_mult (mte_nat_to_R (Datatypes.S N)) delta)
                                (real_mult (mte_nat_to_R (Datatypes.S N)) delta))).
            + exact (real_distrib (mte_nat_to_R (Datatypes.S N)) delta delta).
            + exact (RealSetoid.real_eq_plus_compat
                       (real_mult (mte_nat_to_R (Datatypes.S N)) delta)
                       (real_mult (mte_nat_to_R (Datatypes.S N)) delta)
                       (real_mult delta (mte_nat_to_R (Datatypes.S N)))
                       (real_mult delta (mte_nat_to_R (Datatypes.S N)))
                       (real_mult_comm (mte_nat_to_R (Datatypes.S N)) delta)
                       (real_mult_comm (mte_nat_to_R (Datatypes.S N)) delta)). }
        exact (real_eq_trans (real_plus xT0 xT0)
                 (real_plus (real_mult delta (mte_nat_to_R (Datatypes.S N)))
                            (real_mult delta (mte_nat_to_R (Datatypes.S N))))
                 (real_mult (real_plus delta delta)
                            (mte_nat_to_R (Datatypes.S N)))
                 (RealSetoid.real_eq_plus_compat xT0 xT0
                    (real_mult delta (mte_nat_to_R (Datatypes.S N)))
                    (real_mult delta (mte_nat_to_R (Datatypes.S N))) ExT0 ExT0)
                 (real_eq_sym
                    (real_mult (real_plus delta delta)
                       (mte_nat_to_R (Datatypes.S N)))
                    (real_plus (real_mult delta (mte_nat_to_R (Datatypes.S N)))
                               (real_mult delta (mte_nat_to_R (Datatypes.S N))))
                    Fdist)). }
      assert (HE0pow : real_eq E0x
                        (mte_rpow (cauchy_real_exp (real_plus delta delta))
                                  (Datatypes.S N)))
        by (exact (real_eq_trans E0x
                     (cauchy_real_exp (real_mult (real_plus delta delta)
                                (mte_nat_to_R (Datatypes.S N))))
                     (mte_rpow (cauchy_real_exp (real_plus delta delta))
                        (Datatypes.S N))
                     (cauchy_real_exp_wd _ _ Eexp0)
                     (mte_exp_pow_iter (real_plus delta delta)
                        (Datatypes.S N)))).
      (* Window order: E0 < E(T) (reciprocal anti-monotony + positive-factor mult + strict exp monotony) *)
      assert (HiT0T : real_lt iT0 iT)
        by (exact (mtp_inv_antitone T (real_inv_pos (mte_nat_to_R (Datatypes.S N)) Hkpos)
                     HT (real_inv_pos_pos (mte_nat_to_R (Datatypes.S N)) Hkpos) HT0)).
      assert (Hxx : real_lt (real_plus xT0 xT0) (real_plus xT xT))
        by (exact (real_lt_plus_compat xT0 xT xT0 xT
                     (real_mult_lt_compat_l iT0 iT delta HiT0T Hd)
                     (real_mult_lt_compat_l iT0 iT delta HiT0T Hd))).
      assert (HE : real_lt E0x ETx) by exact (cauchy_real_exp_mono _ _ Hxx).
      (* delta*(T) == inv(E(T)): E*delta* == 1 plus inverse uniqueness *)
      assert (HdsInv : real_eq (mtp_delta_star delta T Hd HT)
                         (real_inv_pos ETx (cauchy_real_exp_pos (real_plus xT xT)))).
      { assert (Eal : real_eq (real_mult (cauchy_real_exp xT)
                                 (mtp_lo delta T Hd HT)) real_one)
          by (exact (real_eq_trans
                       (real_mult (cauchy_real_exp xT) (mtp_lo delta T Hd HT))
                       (real_mult (mtp_lo delta T Hd HT) (cauchy_real_exp xT))
                       real_one
                       (real_mult_comm (cauchy_real_exp xT) (mtp_lo delta T Hd HT))
                       (mtp_lo_mult_cancel delta T Hd HT))).
        unfold mtp_delta_star.
        apply (mtp_inv_unique ETx (cauchy_real_exp_pos (real_plus xT xT))
                 (real_mult (mtp_lo delta T Hd HT) (mtp_lo delta T Hd HT))).
        apply (real_eq_trans _
                 (real_mult (real_mult (cauchy_real_exp xT) (cauchy_real_exp xT))
                            (real_mult (mtp_lo delta T Hd HT)
                                       (mtp_lo delta T Hd HT)))).
        - exact (RealSetoid.real_eq_mult_compat ETx
                   (real_mult (mtp_lo delta T Hd HT) (mtp_lo delta T Hd HT))
                   (real_mult (cauchy_real_exp xT) (cauchy_real_exp xT))
                   (real_mult (mtp_lo delta T Hd HT) (mtp_lo delta T Hd HT))
                   (cauchy_real_exp_plus xT xT)
                   (real_eq_refl (real_mult (mtp_lo delta T Hd HT)
                                       (mtp_lo delta T Hd HT)))).
        - apply (real_eq_trans _
                   (real_mult (real_mult (real_mult (cauchy_real_exp xT)
                                            (cauchy_real_exp xT))
                                       (mtp_lo delta T Hd HT))
                              (mtp_lo delta T Hd HT))).
          + exact (real_mult_assoc
                     (real_mult (cauchy_real_exp xT) (cauchy_real_exp xT))
                     (mtp_lo delta T Hd HT) (mtp_lo delta T Hd HT)).
          + apply (real_eq_trans _
                     (real_mult (real_mult (cauchy_real_exp xT)
                                  (real_mult (cauchy_real_exp xT) (mtp_lo delta T Hd HT)))
                                (mtp_lo delta T Hd HT))).
            * exact (RealSetoid.real_eq_mult_compat
                       (real_mult (real_mult (cauchy_real_exp xT) (cauchy_real_exp xT))
                          (mtp_lo delta T Hd HT))
                       (mtp_lo delta T Hd HT)
                       (real_mult (cauchy_real_exp xT)
                          (real_mult (cauchy_real_exp xT) (mtp_lo delta T Hd HT)))
                       (mtp_lo delta T Hd HT)
                       (real_eq_sym _ _
                          (real_mult_assoc (cauchy_real_exp xT) (cauchy_real_exp xT)
                             (mtp_lo delta T Hd HT)))
                       (real_eq_refl (mtp_lo delta T Hd HT))).
            * apply (real_eq_trans _
                       (real_mult (real_mult (cauchy_real_exp xT) real_one)
                                  (mtp_lo delta T Hd HT))).
              -- exact (RealSetoid.real_eq_mult_compat
                           (real_mult (cauchy_real_exp xT)
                              (real_mult (cauchy_real_exp xT) (mtp_lo delta T Hd HT)))
                           (mtp_lo delta T Hd HT)
                           (real_mult (cauchy_real_exp xT) real_one)
                           (mtp_lo delta T Hd HT)
                           (RealSetoid.real_eq_mult_compat (cauchy_real_exp xT)
                              (real_mult (cauchy_real_exp xT) (mtp_lo delta T Hd HT))
                              (cauchy_real_exp xT) real_one
                              (real_eq_refl (cauchy_real_exp xT)) Eal)
                           (real_eq_refl (mtp_lo delta T Hd HT))).
              -- apply (real_eq_trans _
                           (real_mult (cauchy_real_exp xT) (mtp_lo delta T Hd HT))).
                 ++ exact (RealSetoid.real_eq_mult_compat
                              (real_mult (cauchy_real_exp xT) real_one)
                              (mtp_lo delta T Hd HT)
                              (cauchy_real_exp xT) (mtp_lo delta T Hd HT)
                              (real_mult_one (cauchy_real_exp xT))
                              (real_eq_refl (mtp_lo delta T Hd HT))).
                 ++ exact Eal.
      }
      (* Endgame algebra: w*invV < E0 -> w < V*E0 -> w*inv(E0) < V -> chain closes *)
      assert (HA : real_lt (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                                  (real_inv_pos V HV))
                          (mte_rpow (cauchy_real_exp (real_plus delta delta))
                                    (Datatypes.S N)))
        by (exact (real_lt_trans
                     (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                        (real_inv_pos V HV))
                     (mte_nat_to_R n0)
                     (mte_rpow (cauchy_real_exp (real_plus delta delta))
                        (Datatypes.S N))
                     HB2
                     (real_lt_trans (mte_nat_to_R n0)
                        (mte_nat_to_R (Datatypes.S n0))
                        (mte_rpow (cauchy_real_exp (real_plus delta delta))
                           (Datatypes.S N)) Hnlt Hpowk))).
      assert (HA2 : real_lt (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                                  (real_inv_pos V HV)) E0x)
        by (exact (real_lt_eq_lt _
                     (mte_rpow (cauchy_real_exp (real_plus delta delta))
                               (Datatypes.S N)) _ HA
                     (real_eq_sym E0x
                        (mte_rpow (cauchy_real_exp (real_plus delta delta))
                           (Datatypes.S N)) HE0pow))).
      assert (HwVE0 : real_lt (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                              (real_mult V E0x)).
      { assert (Hlt1 : real_lt (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                                 (real_mult E0x
                                    (real_inv_pos (real_inv_pos V HV)
                                       (real_inv_pos_pos V HV))))
          by (exact (mtp_mult_inv_fwd (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                        E0x (real_inv_pos V HV) (real_inv_pos_pos V HV) HA2)).
        exact (real_lt_eq_lt (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                 (real_mult E0x (real_inv_pos (real_inv_pos V HV)
                            (real_inv_pos_pos V HV)))
                 (real_mult V E0x) Hlt1
                 (real_eq_trans
                    (real_mult E0x (real_inv_pos (real_inv_pos V HV)
                               (real_inv_pos_pos V HV)))
                    (real_mult E0x V)
                    (real_mult V E0x)
                    (RealSetoid.real_eq_mult_compat E0x
                       (real_inv_pos (real_inv_pos V HV) (real_inv_pos_pos V HV))
                       E0x V
                       (real_eq_refl E0x)
                       (mtp_inv_inv V HV))
                    (real_mult_comm E0x V))). }
      assert (Hc : real_lt (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                                  (real_inv_pos E0x
                                     (cauchy_real_exp_pos (real_plus xT0 xT0))))
                          V)
        by (exact (mtp_lt_inv_rw (real_mult (mte_nat_to_R (Datatypes.S M)) b) V E0x
                     (cauchy_real_exp_pos (real_plus xT0 xT0)) HwVE0)).
      (* Assembly *)
      unfold mtp_anchor.
      apply (mtp_mult_inv_fwd (mte_nat_to_R (Datatypes.S M)) V
               (real_mult (mtp_delta_star delta T Hd HT) b)
               (real_mult_pos_compat (mtp_delta_star delta T Hd HT) b
                  (mtp_ds_pos delta T Hd HT) Hb)).
      apply (real_eq_lt_lt
               (real_mult (mte_nat_to_R (Datatypes.S M))
                          (real_mult (mtp_delta_star delta T Hd HT) b))
               (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                          (real_inv_pos ETx (cauchy_real_exp_pos (real_plus xT xT))))
               V).
      * exact (real_eq_trans
                 (real_mult (mte_nat_to_R (Datatypes.S M))
                            (real_mult (mtp_delta_star delta T Hd HT) b))
                 (real_mult (mte_nat_to_R (Datatypes.S M))
                            (real_mult b (mtp_delta_star delta T Hd HT)))
                 (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                            (real_inv_pos ETx (cauchy_real_exp_pos (real_plus xT xT))))
                 (RealSetoid.real_eq_mult_compat
                    (mte_nat_to_R (Datatypes.S M))
                    (real_mult (mtp_delta_star delta T Hd HT) b)
                    (mte_nat_to_R (Datatypes.S M))
                    (real_mult b (mtp_delta_star delta T Hd HT))
                    (real_eq_refl (mte_nat_to_R (Datatypes.S M)))
                    (real_mult_comm (mtp_delta_star delta T Hd HT) b))
                 (real_eq_trans
                    (real_mult (mte_nat_to_R (Datatypes.S M))
                               (real_mult b (mtp_delta_star delta T Hd HT)))
                    (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                               (mtp_delta_star delta T Hd HT))
                    (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                               (real_inv_pos ETx (cauchy_real_exp_pos (real_plus xT xT))))
                    (real_mult_assoc (mte_nat_to_R (Datatypes.S M)) b
                       (mtp_delta_star delta T Hd HT))
                    (RealSetoid.real_eq_mult_compat
                       (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                       (mtp_delta_star delta T Hd HT)
                       (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                       (real_inv_pos ETx (cauchy_real_exp_pos (real_plus xT xT)))
                       (real_eq_refl (real_mult (mte_nat_to_R (Datatypes.S M)) b))
                       HdsInv))).
      * exact (real_lt_trans
                 (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                            (real_inv_pos ETx (cauchy_real_exp_pos (real_plus xT xT))))
                 (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                            (real_inv_pos E0x (cauchy_real_exp_pos (real_plus xT0 xT0))))
                 V
                 (real_mult_lt_compat_l (real_inv_pos ETx
                                            (cauchy_real_exp_pos (real_plus xT xT)))
                    (real_inv_pos E0x (cauchy_real_exp_pos (real_plus xT0 xT0)))
                    (real_mult (mte_nat_to_R (Datatypes.S M)) b)
                    (mtp_inv_antitone E0x ETx
                       (cauchy_real_exp_pos (real_plus xT0 xT0))
                       (cauchy_real_exp_pos (real_plus xT xT)) HE)
                    Hwpos)
                 Hc).
Qed.

(* ---------- Audit prints: the whole file closes axiom-free (G2 gate evidence) ---------- *)
Print Assumptions mtp_inv_unique.
Print Assumptions mtp_inv_inv.
Print Assumptions mtp_inv_antitone.
Print Assumptions mtp_mult_inv_fwd.
Print Assumptions mtp_lt_inv_rw.
Print Assumptions mtp_lo_mult_cancel.
Print Assumptions mtp_lo_pos.
Print Assumptions mtp_lo_lt_one.
Print Assumptions mtp_ds_pos.
Print Assumptions mtp_ds_lt_one.
Print Assumptions mtp_ds_temp.
Print Assumptions mtp_anchor_divergence.
(* ================= Section 2: the mpk_window_two_sided family ================= *)
Import RealInterfaceEnhancedMod.

(* Set-tree root cure (keeper4/Window pattern): the interface class in this
   tree is unparameterized and the global instance RealEnhancedReal assigns
   the concrete informative carriers; the Local Notations below pin req/lt
   to real_eq/real_lt so every statement elaborates to the concrete face
   (extraction-clean). Statement text is untouched. *)
Local Notation req := real_eq.
Local Notation lt := real_lt.

(* Section-1 re-export aliases (transparent Definition aliases matching the donor true names, zero statement drift) *)

Definition mpk_window_two_sided := mtw_window_two_sided.
Definition mpk_collapse_generic := mwi_collapse_row_equal.
Definition mpk_degenerate_flatten := mwi_degenerate_collapse_uniform.
Definition mpk_world3_power_law := mtw_tv_exact_iter.
Definition mpk_world3_budget_lower := mtw_no_mixing_below.
Definition mpk_world3_tv_lower := mtw_tv_lower.
Definition mpk_temp_divergence := mtp_anchor_divergence.

(* Section 2: single-conjunction cross-world contrast (five nested And limbs, each closed by exact on the donor true name) *)

Theorem mpk_cross_world_triptych :
  And
    (* A. degenerate side (generic): a row-stochastic kernel with identical rows gives one-step TV == 0 *)
    (forall K : bool -> bool -> Real,
       (forall s : bool, req (plus (K s true) (K s false)) one) ->
       (forall s s' : bool, req (K s s') (K true s')) ->
       req (mtw_tv (mwi_step K mtw_mu0) (mwi_step K mtw_nu0)) zero)
    (And
       (* A'. degenerate instance: the uniform kernel (identical rows) collapses to exact zero in one step *)
       (req (mtw_tv (mwi_step mwi_Kunif mtw_mu0) (mwi_step mwi_Kunif mtw_nu0)) zero)
       (And
          (* B. non-degenerate side: TV(n) == (1/2)^n * TV0, the exact power law *)
          (forall n : nat,
             req (mtw_tv (mtw_titer n mtw_mu0) (mtw_titer n mtw_nu0))
                 (mult (req_r_pow mtw_half n) (mtw_tv mtw_mu0 mtw_nu0)))
          (And
             (* B'. budget lower bound: budget < (1/2)^n * TV0 -> budget < TV(n) *)
             (forall (n : nat) (B : Real),
                lt B (mult (req_r_pow mtw_half n) (mtw_tv mtw_mu0 mtw_nu0)) ->
                lt B (mtw_tv (mtw_titer n mtw_mu0) (mtw_titer n mtw_nu0)))
             (* C. temperature-modulus divergence: for all M there is T0>0 with M < anchor(T) for all T in (0,T0) *)
             (forall (delta V b : Real) (Hd : real_lt real_zero delta)
                     (HV : real_lt real_zero V) (Hb : real_lt real_zero b)
                     (M : nat),
                sigT (fun T0 => And (real_lt real_zero T0)
                       (forall (T : Real) (HT : real_lt real_zero T),
                          real_lt T T0 ->
                          real_lt (mte_nat_to_R M)
                                  (mtp_anchor delta V b Hd HV Hb T HT))))))).
Proof.
  split.
  - exact mwi_collapse_row_equal.
  - split.
    + exact mwi_degenerate_collapse_uniform.
    + split.
      * exact mtw_tv_exact_iter.
      * split.
        -- exact mtw_no_mixing_below.
        -- exact mtp_anchor_divergence.
Defined.

(* Section 3 contrast piece: in the non-degenerate world TV after one step equals 1/2 exactly *)
(*   read together with Section 2 A' (the degenerate instance lands on exact zero): same statement *)
(*   shape, different world data, half versus zero -- non-degeneracy of the world data is the key *)
(*   lemma for the lower-edge semantics of the mixing window. *)
(*   Instantiation chain (all base/donor lemmas, zero new mathematics): *)
(*   mtw_tv_step_exact 0 (TV(1) == (1/2)*TV(0)) *)
(*   + mtw_tv0_one (TV(0) == one) lifted to the product via req_mult_compat *)
(*   + mult_one ((1/2)*one == 1/2). *)

Theorem mpk_world3_tv1_half :
  req (mtw_tv (mtw_titer (Datatypes.S 0) mtw_mu0) (mtw_titer (Datatypes.S 0) mtw_nu0))
      mtw_half.
Proof.
  apply (req_trans
           (mtw_tv (mtw_titer (Datatypes.S 0) mtw_mu0)
                   (mtw_titer (Datatypes.S 0) mtw_nu0))
           (mult mtw_half (mtw_tv (mtw_titer 0 mtw_mu0) (mtw_titer 0 mtw_nu0)))
           mtw_half).
  - exact (mtw_tv_step_exact 0).
  - apply (req_trans
             (mult mtw_half (mtw_tv (mtw_titer 0 mtw_mu0) (mtw_titer 0 mtw_nu0)))
             (mult mtw_half one)
             mtw_half).
    + exact (req_mult_compat mtw_half mtw_half
               (mtw_tv (mtw_titer 0 mtw_mu0) (mtw_titer 0 mtw_nu0)) one
               (req_refl mtw_half)
               mtw_tv0_one).
    + exact (mult_one mtw_half).
Defined.

(* Section 4 four-way self-check: the whole packaged family + Print Assumptions on three donor representatives *)

Print Assumptions mpk_window_two_sided.
Print Assumptions mpk_collapse_generic.
Print Assumptions mpk_degenerate_flatten.
Print Assumptions mpk_world3_power_law.
Print Assumptions mpk_world3_budget_lower.
Print Assumptions mpk_world3_tv_lower.
Print Assumptions mpk_temp_divergence.
Print Assumptions mpk_cross_world_triptych.
Print Assumptions mpk_world3_tv1_half.
Print Assumptions mtw_tv_exact_iter.
Print Assumptions mtw_no_mixing_below.
Print Assumptions mtw_window_two_sided.
Print Assumptions mwi_degenerate_collapse_uniform.
Print Assumptions mtp_anchor_divergence.
