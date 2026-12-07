(* ========================================================================= *)
(* Module   : abl_redischarge_fdiv2_half                                     *)
(* Mission. Canonical-argument instance of the generic two-point            *)
(*            f-divergence skeleton: q := 1/2 (inv_pos(1+1)), s := 3/2       *)
(*            (1 + 1/2), s' := 1/2; Pearson chi-square generator             *)
(*            f(u) := (u-1)^2 as f-data (fa := f(3/2), fb := f(1/2),         *)
(*            f1 := 0) and zero care-slope cdown := cup := 0 (the square     *)
(*            has tangent slope 0 at u = 1).  Two closed zero-argument      *)
(*            corollaries: df2_half_j_nonneg (J_f >=_B 0) and                *)
(*            df2_half_j_le_cs (excess <=_B ratio-form chi-square).          *)
(* Dependencies. S02_CauchyComplete (real_* setoid ring/order, QeqT/QltT),   *)
(*            S03_QExp (real_inv_pos family), S07_RealSetoidExpLog           *)
(*            (RealSetoid compat/lifting), PinskerTwoPoint (p2_one_minus),   *)
(*            UpRealLeB/UpRealLeB3 (real_le_b, leb3 transports),             *)
(*            UpKVDrift_P2 (kv_two_R_pos/kv_one_mult_l/kv_distrib_r),        *)
(*            abl_div_fdiv2_skeleton (skeleton + chi-square instance).       *)
(* References. Csiszar f-divergence; two-point Pearson chi-square instance.  *)
(* Constructivity. Statement face entirely Set-sorted: real_eq/real_lt are   *)
(*            the library's Set-level Cauchy relations over decidable        *)
(*            QeqT/QltT, real_le_b the Bishop Set-level forall; zero Prop    *)
(*            statements.  The only sigT/And embeds are the library's        *)
(*            existing mirror forms (Real := sigT cauchy, And := Set         *)
(*            product), declared here; no new Prop enters a Set carrier.     *)
(*            Every proof closes with Defined (no opaque closure exists      *)
(*            here: no pure-Prop bridge face); proofs are explicit           *)
(*            certificate terms over concrete Real specializations; zero    *)
(*            external assumptions and zero classical logic.                 *)
(* Build. rocq c -native-compiler no -q -Q <library-root> ""                 *)
(*            abl_redischarge_fdiv2_half.v                                   *)
(* ========================================================================= *)

Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import PinskerTwoPoint.
Require Import UpRealLeB.
Require Import UpRealLeB3.
Require Import UpKVDrift_P2.
Require Import abl_div_fdiv2_skeleton.

(* ============================================================ *)
(* Section 0: canonical constants q := 1/2, s := 3/2, s' := 1/2              *)
(* ============================================================ *)

Definition bp_half : Real :=
  real_inv_pos (real_plus real_one real_one) kv_two_R_pos.

Definition bp_sp : Real := real_plus real_one bp_half.

Lemma bp_half_pos : real_lt real_zero bp_half.
Proof. exact (real_inv_pos_pos (real_plus real_one real_one) kv_two_R_pos). Defined.

Lemma bp_sp_pos : real_lt real_zero bp_sp.
Proof.
  apply (RealSetoid.real_lt_id_l real_zero
           (real_plus real_zero real_zero) bp_sp).
  - apply real_eq_sym. apply real_plus_zero.
  - apply real_lt_plus_compat.
    + exact real_lt_zero_one.
    + exact bp_half_pos.
Defined.

(* ============================================================ *)
(* Section 1: half-algebra trio (normalization fuel at the canonical data)   *)
(* ============================================================ *)

(* (i) half + half == 1 *)
Lemma bp_half_sum_one : real_eq (real_plus bp_half bp_half) real_one.
Proof.
  apply (real_eq_trans
           (real_plus bp_half bp_half)
           (real_mult (real_plus real_one real_one) bp_half)
           real_one).
  - apply (real_eq_trans
             (real_plus bp_half bp_half)
             (real_plus (real_mult real_one bp_half)
                        (real_mult real_one bp_half))
             (real_mult (real_plus real_one real_one) bp_half)).
    + apply (RealSetoid.real_eq_plus_compat bp_half bp_half
               (real_mult real_one bp_half) (real_mult real_one bp_half)
               (real_eq_sym (real_mult real_one bp_half) bp_half
                  (kv_one_mult_l bp_half))
               (real_eq_sym (real_mult real_one bp_half) bp_half
                  (kv_one_mult_l bp_half))).
    + apply real_eq_sym. exact (kv_distrib_r real_one real_one bp_half).
  - exact (real_inv_pos_correct (real_plus real_one real_one) kv_two_R_pos).
Defined.

(* (ii) half == half^2 + half^2 *)
Lemma bp_half_sq2 :
  real_eq bp_half
          (real_plus (real_mult bp_half bp_half) (real_mult bp_half bp_half)).
Proof.
  apply (real_eq_trans bp_half
           (real_mult bp_half (real_plus bp_half bp_half))
           (real_plus (real_mult bp_half bp_half) (real_mult bp_half bp_half))).
  - apply real_eq_sym.
    apply (real_eq_trans
             (real_mult bp_half (real_plus bp_half bp_half))
             (real_mult bp_half real_one)
             bp_half).
    + apply (RealSetoid.real_eq_mult_compat bp_half
               (real_plus bp_half bp_half) bp_half real_one
               (real_eq_refl bp_half) bp_half_sum_one).
    + apply (real_eq_trans (real_mult bp_half real_one)
               (real_mult real_one bp_half) bp_half
               (real_mult_comm bp_half real_one)
               (kv_one_mult_l bp_half)).
  - exact (real_distrib bp_half bp_half bp_half).
Defined.

(* (iii) 1 - half == half *)
Lemma bp_one_minus_half : real_eq (p2_one_minus bp_half) bp_half.
Proof.
  apply (real_eq_trans
           (real_plus real_one (real_opp bp_half))
           (real_plus (real_plus bp_half bp_half) (real_opp bp_half))
           bp_half).
  - apply (RealSetoid.real_eq_plus_compat real_one
             (real_opp bp_half)
             (real_plus bp_half bp_half) (real_opp bp_half)
             (real_eq_sym (real_plus bp_half bp_half) real_one
                bp_half_sum_one)
             (real_eq_refl (real_opp bp_half))).
  - apply (real_eq_trans
             (real_plus (real_plus bp_half bp_half) (real_opp bp_half))
             (real_plus bp_half (real_plus bp_half (real_opp bp_half)))
             bp_half).
    + apply real_eq_sym. apply real_plus_assoc.
    + apply (real_eq_trans
               (real_plus bp_half (real_plus bp_half (real_opp bp_half)))
               (real_plus bp_half real_zero)
               bp_half).
      * apply (RealSetoid.real_eq_plus_compat bp_half
                 (real_plus bp_half (real_opp bp_half)) bp_half real_zero
                 (real_eq_refl bp_half) (real_plus_opp bp_half)).
      * apply real_plus_zero.
Defined.

Lemma bp_half_one_minus_pos : real_lt real_zero (p2_one_minus bp_half).
Proof.
  apply (RealSetoid.real_lt_id_r real_zero bp_half (p2_one_minus bp_half)
           (real_eq_sym (p2_one_minus bp_half) bp_half bp_one_minus_half)
           bp_half_pos).
Defined.

(* ============================================================ *)
(* Section 2: normalization identity q*s + (1-q)*s' == 1, i.e.               *)
(*   (1/2)*(3/2) + (1/2)*(1/2) == 3/4 + 1/4 == 1 at the canonical data.      *)
(* ============================================================ *)

Lemma bp_norm_half :
  real_eq
    (real_plus (real_mult bp_half bp_sp)
               (real_mult (p2_one_minus bp_half) bp_half))
    real_one.
Proof.
  apply (real_eq_trans
           (real_plus (real_mult bp_half bp_sp)
                      (real_mult (p2_one_minus bp_half) bp_half))
           (real_plus (real_plus bp_half (real_mult bp_half bp_half))
                      (real_mult bp_half bp_half))
           real_one).
  - (* reshape each summand: half*(1+half) == half + half^2 and
       (1-half)*half == half*half (multiplication by 1 - half == half) *)
    apply (RealSetoid.real_eq_plus_compat
             (real_mult bp_half bp_sp)
             (real_mult (p2_one_minus bp_half) bp_half)
             (real_plus bp_half (real_mult bp_half bp_half))
             (real_mult bp_half bp_half)).
    + apply (real_eq_trans
               (real_mult bp_half bp_sp)
               (real_plus (real_mult bp_half real_one)
                          (real_mult bp_half bp_half))
               (real_plus bp_half (real_mult bp_half bp_half))).
      * exact (real_distrib bp_half real_one bp_half).
      * apply (RealSetoid.real_eq_plus_compat
                 (real_mult bp_half real_one) (real_mult bp_half bp_half)
                 bp_half (real_mult bp_half bp_half)
                 (real_eq_trans (real_mult bp_half real_one)
                    (real_mult real_one bp_half) bp_half
                    (real_mult_comm bp_half real_one)
                    (kv_one_mult_l bp_half))
                 (real_eq_refl (real_mult bp_half bp_half))).
    + apply (RealSetoid.real_eq_mult_compat
               (p2_one_minus bp_half) bp_half bp_half bp_half
               bp_one_minus_half (real_eq_refl bp_half)).
  - (* (half + half^2) + half^2 == half + (half^2 + half^2) == half + half == 1 *)
    apply (real_eq_trans
             (real_plus (real_plus bp_half (real_mult bp_half bp_half))
                        (real_mult bp_half bp_half))
             (real_plus bp_half (real_plus (real_mult bp_half bp_half)
                                           (real_mult bp_half bp_half)))
             real_one).
    + apply real_eq_sym. apply real_plus_assoc.
    + apply (real_eq_trans
               (real_plus bp_half
                  (real_plus (real_mult bp_half bp_half)
                             (real_mult bp_half bp_half)))
               (real_plus bp_half bp_half)
               real_one).
      * apply (RealSetoid.real_eq_plus_compat bp_half
                 (real_plus (real_mult bp_half bp_half)
                            (real_mult bp_half bp_half))
                 bp_half bp_half
                 (real_eq_refl bp_half)
                 (real_eq_sym bp_half
                    (real_plus (real_mult bp_half bp_half)
                               (real_mult bp_half bp_half))
                    bp_half_sq2)).
      * exact bp_half_sum_one.
Defined.

(* ============================================================ *)
(* Section 3: chi-square canonical f-data and zero-slope certificates        *)
(* ============================================================ *)

Definition bp_fa : Real := df2_inst_chisq_fa bp_sp.
Definition bp_fb : Real := df2_inst_chisq_fa bp_half.

(* Lower support pair: 0*(u-1) == 0 <=_B (u-1)^2 (direct chi-square cite). *)
Lemma bp_Hlow_s :
  real_le_b
    (real_mult real_zero (real_plus bp_sp (real_opp real_one)))
    bp_fa.
Proof. exact (df2_inst_chisq_hlow bp_sp). Defined.

Lemma bp_Hlow_s1 :
  real_le_b
    (real_mult real_zero (real_plus bp_half (real_opp real_one)))
    bp_fb.
Proof. exact (df2_inst_chisq_hlow bp_half). Defined.

(* Upper support pair (cup := 0): X - half*(0*(u-1)) == X implies <=_B X,
   via the tail cancellation df2_sub_zero_r and left equation transport. *)
Lemma bp_Hup_s :
  real_le_b
    (real_plus (real_mult bp_half bp_fa)
               (real_opp (real_mult bp_half
                  (real_mult real_zero
                     (real_plus bp_sp (real_opp real_one))))))
    (real_mult bp_half
       (real_mult (real_plus bp_sp (real_opp real_one))
                  (real_plus bp_sp (real_opp real_one)))).
Proof.
  apply (leb3_le_b_eq_l
           (real_mult bp_half bp_fa)
           (real_plus (real_mult bp_half bp_fa)
              (real_opp (real_mult bp_half
                 (real_mult real_zero
                    (real_plus bp_sp (real_opp real_one))))))
           (real_mult bp_half
              (real_mult (real_plus bp_sp (real_opp real_one))
                         (real_plus bp_sp (real_opp real_one))))).
  - exact (real_eq_sym
             (real_plus (real_mult bp_half bp_fa)
                (real_opp (real_mult bp_half
                   (real_mult real_zero
                      (real_plus bp_sp (real_opp real_one))))))
             (real_mult bp_half bp_fa)
             (df2_sub_zero_r (real_mult bp_half bp_fa) bp_half
                (real_plus bp_sp (real_opp real_one)))).
  - exact (leb3_le_b_refl (real_mult bp_half bp_fa)).
Defined.

Lemma bp_Hup_s1 :
  real_le_b
    (real_plus (real_mult (p2_one_minus bp_half) bp_fb)
               (real_opp (real_mult (p2_one_minus bp_half)
                  (real_mult real_zero
                     (real_plus bp_half (real_opp real_one))))))
    (real_mult (p2_one_minus bp_half)
       (real_mult (real_plus bp_half (real_opp real_one))
                  (real_plus bp_half (real_opp real_one)))).
Proof.
  apply (leb3_le_b_eq_l
           (real_mult (p2_one_minus bp_half) bp_fb)
           (real_plus (real_mult (p2_one_minus bp_half) bp_fb)
              (real_opp (real_mult (p2_one_minus bp_half)
                 (real_mult real_zero
                    (real_plus bp_half (real_opp real_one))))))
           (real_mult (p2_one_minus bp_half)
              (real_mult (real_plus bp_half (real_opp real_one))
                         (real_plus bp_half (real_opp real_one))))).
  - exact (real_eq_sym
             (real_plus (real_mult (p2_one_minus bp_half) bp_fb)
                (real_opp (real_mult (p2_one_minus bp_half)
                   (real_mult real_zero
                      (real_plus bp_half (real_opp real_one))))))
             (real_mult (p2_one_minus bp_half) bp_fb)
             (df2_sub_zero_r (real_mult (p2_one_minus bp_half) bp_fb)
                (p2_one_minus bp_half)
                (real_plus bp_half (real_opp real_one)))).
  - exact (leb3_le_b_refl (real_mult (p2_one_minus bp_half) bp_fb)).
Defined.

(* ============================================================ *)
(* Section 4: closed zero-argument corollaries (canonical data fully        *)
(*   resolved; conclusions are concrete Real-carrier statements)             *)
(* ============================================================ *)

(* J_f >=_B 0 at the chi-square canonical data:
   J = (1/2)*f(3/2) + (1/2)*f(1/2) >=_B 0. *)
Theorem df2_half_j_nonneg :
  real_le_b real_zero (df2_j bp_half bp_fa bp_fb).
Proof.
  exact (df2_j_nonneg bp_half bp_sp bp_half
           bp_half_pos bp_half_one_minus_pos bp_norm_half
           bp_fa bp_fb real_zero bp_Hlow_s bp_Hlow_s1).
Defined.

(* Excess <=_B ratio-form chi-square divergence at the canonical data
   (cup := 0 tail-cancelled form). *)
Theorem df2_half_j_le_cs :
  real_le_b
    (real_plus
       (real_plus (real_mult bp_half bp_fa)
                  (real_opp (real_mult bp_half
                     (real_mult real_zero
                        (real_plus bp_sp (real_opp real_one))))))
       (real_plus (real_mult (p2_one_minus bp_half) bp_fb)
                  (real_opp (real_mult (p2_one_minus bp_half)
                     (real_mult real_zero
                        (real_plus bp_half (real_opp real_one)))))))
    (df2_cs_inst bp_half bp_sp bp_half).
Proof.
  exact (df2_j_le_cs bp_half bp_sp bp_half bp_fa bp_fb real_zero
           bp_Hup_s bp_Hup_s1).
Defined.

(* ============================================================ *)
(* Section 5: assumption audit (every theorem and lemma of this file)        *)
(* ============================================================ *)

Print Assumptions bp_half_pos.
Print Assumptions bp_sp_pos.
Print Assumptions bp_half_sum_one.
Print Assumptions bp_half_sq2.
Print Assumptions bp_one_minus_half.
Print Assumptions bp_half_one_minus_pos.
Print Assumptions bp_norm_half.
Print Assumptions bp_Hlow_s.
Print Assumptions bp_Hlow_s1.
Print Assumptions bp_Hup_s.
Print Assumptions bp_Hup_s1.
Print Assumptions df2_half_j_nonneg.
Print Assumptions df2_half_j_le_cs.
