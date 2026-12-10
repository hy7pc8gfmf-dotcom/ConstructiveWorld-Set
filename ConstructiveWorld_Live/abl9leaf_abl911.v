(* ============================================================================================ *)
(* Module : abl9leaf_abl911                                                                     *)
(* Mission. Section E1 closed-form main identity of the A2 arctangent difference module: for x  *)
(* on the closed unit domain (all coordinates |x_n| <= 1) and a step h with |h| < 1/4 keeping x *)
(* + h in the domain, arctan(x + h) - arctan(x) equals the clamped-weight arctan value          *)
(* cauchy_real_arctan over the w sequence abl9b_wc x h with its clamp-domain witness and no     *)
(* residual tail.                                                                               *)
(* Dependencies. S01_BaseRing (NatLe, NatLe_lift, NatLe_drop); S02_CauchyComplete (Real,        *)
(* real_plus, real_opp, real_mult, real_const, real_lt, real_eq, QleT', QltT, qltT helpers);    *)
(* S03_QExp (real_abs, real_abs_proj); S11_TP3B5 (cauchy_real_arctan, arctan_partial,           *)
(* arctan_real_proj, atan_third_sum, b3/b5 arithmetic lemmas); abl_arctan_diff_20               *)
(* (abl9_Qlt_transfer_l, abl9_Qlt_transfer_r, abl9_Qabs_wd); abl9b_skeleton_30 (abl9b_wc,       *)
(* abl9b_w, abl9b_dom_pos, abl9b_w_clamp_dom, abl9b_h_abs_tail); abl9b_ext_chain_54 (abl9b_ext  *)
(* projection and conversion chain); abl9b_rhs_chain_59 (abl9b_rhs clamp chain); Stdlib QArith, *)
(* Arith, List, Bool, Setoid, Morphisms, Lia, Qminmax, GenericMinMax, Qfield, ZArith,           *)
(* Extraction; earlier leaves abl9leaf_abl903 (abl9b2_qle_transfer_l), abl9leaf_abl909          *)
(* (abl9b2_inpoint_formula), abl9leaf_abl910 (abl9b2_ws_dom_eq, abl9b2_quad_split).             *)
(* References. Source module abl9_atan_diff_a2_56.v, Section E1 statement face (verbatim        *)
(* slice); assembly route per the scaling triangle over the Section D interior-point formula    *)
(* and the Section E0 tail contract.                                                            *)
(* Constructivity. All conclusions live in Set; proofs are constructive, ending Defined;        *)
(* premise-free, assumption-free, no unsafe cast, no classical extensions.                      *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <leaf dir> "" abl9leaf_abl911.v        *)
(* ============================================================================================ *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S11_TP3B5.
Require Import abl_arctan_diff_20.
Require Import abl9b_skeleton_30.
Require Import abl9b_ext_chain_54.
Require Import abl9b_rhs_chain_59.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.
Require Import abl9leaf_abl903.
Require Import abl9leaf_abl909.
Require Import abl9leaf_abl910.

(* ======================================================================== *)
(* Section E1. Closed-form main identity of the A2 arctangent difference    *)
(*   module: on the closed unit domain with the quarter-domain step, the   *)
(*   projected arctangent difference at the pair (x, h) equals the         *)
(*   clamped-weight arctangent value, with no residual tail. The proof     *)
(*   assembles the scaling triangle |L - Z| <= |L - S| + |S - W| + |W - Z| *)
(*   at the fixed scale index m0 := max(ML, MR, 1): the left leg is the    *)
(*   cv_to_tail conversion certificate, the right leg substitutes the      *)
(*   ws_conv certificate into the rhs_close abstract slot, and the middle  *)
(*   leg is the interior-point formula instantiated at the scaled pair     *)
(*   (xsc m0 x, xsc m0 h), whose tail witness is independent of m once m0  *)
(*   is fixed.                                                             *)
(* ======================================================================== *)
Lemma abl9_atan_diff_formula :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).
Proof.
  intros x Hx h Hh4 Hxh.
  destruct (abl9b_h_abs_tail h Hh4) as [N4 HN4].
  pose proof Hh4 as Hh4c. destruct Hh4c as [e4 [He40 [N4' HN4']]].
  assert (HN4q : forall n : nat, NatLe N4 n ->
                   Qlt (Qabs (projT1 h n)) (1 # 4)).
  { intros n Hn. exact (QltT_to_Qlt _ _ (HN4 n Hn)). }
  intros eps Heps.
  assert (Ht : QltT 0 (eps / 3)) by (apply (qltT_div_pos eps 3 Heps qltT_0_3)).
  assert (Htq : Qlt 0 (eps / 3)) by (apply QltT_to_Qlt; exact Ht).
  (* Three-leg witness extraction: the left leg via cv_to_tail; the      *)
  (* right leg substitutes the ws_conv certificate into the rhs_close     *)
  (* abstract slot.                                                       *)
  destruct (abl9b_ext_cv_to_tail (abl9b_ext_lhs_pt x h Hx Hxh)
              (fun m : nat => abl9b_ext_lhs_sm m x h Hx Hxh)
              (abl9b_ext_lhs_conv x h Hx Hxh) (eps / 3) Htq) as [ML [NL HML]].
  assert (Hconv : forall d : Q, QltT 0 d ->
            sigT (fun M : nat => sigT (fun Nv : nat =>
              forall m : nat, (M <= m)%nat -> forall n : nat, (Nv <= n)%nat ->
              QleT' (Qabs (projT1 (abl9b_ext_ws m x h N4 HN4q Hx Hxh) n
                          - projT1 (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)) n))
                d))).
  { intros d Hd.
    destruct (abl9b_ext_ws_conv x h N4 HN4q Hx Hxh
                 (abl9b_dom_pos x h Hx Hh4) d (QltT_to_Qlt _ _ Hd))
      as [M1 [Nv HM]].
    exists M1. exists Nv. intros m Hm n Hn.
    exact (HM m Hm n Hn). }
  assert (HconvL : forall d : Q, QltT 0 d ->
    {M : nat & {Nv : nat & forall m : nat, NatLe M m -> forall n : nat, NatLe Nv n ->
      QleT' (Qabs (projT1 (abl9b_ext_ws m x h N4 HN4q Hx Hxh) n -
                   projT1 (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)) n)) d}}).
  { intros d Hd. destruct (Hconv d Hd) as [M [Nv H]].
    exists M, Nv. intros m Hm n Hn.
    exact (H m (NatLe_lift_le M m Hm) n (NatLe_lift_le Nv n Hn)). }
  destruct (abl9b_rhs_close (fun m : nat => abl9b_ext_ws m x h N4 HN4q Hx Hxh)
              (abl9b_w x h (abl9b_dom_pos x h Hx Hh4))
              HconvL (eps / 3) Ht) as [MR [NR HMR]].
  assert (HML0 : (ML <= Nat.max (Nat.max ML MR) 1)%nat) by lia.
  assert (HMR0 : (MR <= Nat.max (Nat.max ML MR) 1)%nat) by lia.
  assert (Hm01 : NatLe 1 (Nat.max (Nat.max ML MR) 1)) by (apply NatLe_lift; lia).
  (* Strict band for k := km (S m0) in (0,1): m0 >= 1 gives S m0 >= 2,    *)
  (* hence 1/t in (0, 1/2].                                               *)
  assert (Ht0pos : Qlt 0
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)
    by (unfold Qlt; simpl; lia).
  assert (Hbinvq : Qlt 0 (1 * Qinv
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)).
  { apply (Qmult_lt_0_compat 1
             (Qinv ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)).
    - unfold Qlt. simpl. lia.
    - apply Qinv_lt_0_compat. exact Ht0pos. }
  assert (Hb0le : Qle 0 (1 * Qinv
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)).
  { assert (Hm01S : NatLe 1 (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
      by (apply NatLe_lift; lia).
    apply QleT'_to_Qle. unfold Qdiv. apply abl9b_ext_km_pos. exact Hm01S. }
  assert (Hbinv2 : Qle (1 * Qinv
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) (1 # 2))
    by (apply QleT'_to_Qle; apply (b5n_xinv_le 1
               ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q 2);
        [exact Ht0pos | unfold Qlt; simpl; lia | unfold Qle; simpl; lia]).
  assert (Hblt1 : Qlt (1 * Qinv
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) 1).
  { apply (Qle_lt_trans (1 * Qinv
               ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)
               (1 # 2) 1).
    - exact Hbinv2.
    - unfold Qlt. simpl. lia. }
  assert (Hk0 : Qlt 0 (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))))
    by (unfold abl9b_ext_km, Qdiv;
        exact (proj1 (Qlt_minus_iff
                 (1 * Qinv ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) 1)
                 Hblt1)).
  assert (Hk0le : Qle 0 (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))))
    by (apply Qlt_le_weak; exact Hk0).
  assert (Hk1 : Qle (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))) 1).
  { unfold abl9b_ext_km, Qdiv.
    apply (proj2 (Qle_minus_iff (1 - 1 * Qinv
                  ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) 1)).
    apply (Qle_trans 0
             (1 * Qinv ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)
             (1 + - (1 - 1 * Qinv
                  ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q))).
    - exact Hb0le.
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
  assert (Hk1s : Qlt (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))) 1).
  { unfold abl9b_ext_km, Qdiv.
    apply (proj2 (Qlt_minus_iff (1 - 1 * Qinv
                  ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) 1)).
    apply (Qlt_le_trans 0
             (1 * Qinv ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)
             (1 + - (1 - 1 * Qinv
                  ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q))).
    - exact Hbinvq.
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
  (* Quarter-domain certificate of the scaled-pair h: the e4 slack        *)
  (* propagates along k <= 1.                                             *)
  assert (Hh4s : real_lt (real_abs (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h))
                   (real_const (1 # 4))).
  { unfold real_lt. exists e4. split.
    - exact He40.
    - exists (Nat.max N4' N4). intros n Hn.
      apply NatLe_drop in Hn.
      assert (Hn4' : NatLe N4' n) by (apply NatLe_lift; lia).
      assert (Hn4 : NatLe N4 n) by (apply NatLe_lift; lia).
      assert (Hehq : Qlt e4 ((1 # 4) - Qabs (projT1 h n))).
      { apply QltT_to_Qlt.
        apply (qltT_eq_compat_r ((1 # 4) - Qabs (projT1 h n))
                 (projT1 (real_const (1 # 4)) n - projT1 (real_abs h) n) e4).
        - apply qeq_imp_qeqT.
          rewrite (qeqT_imp_qeq _ _ (real_const_proj (1 # 4) n)).
          rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)).
          reflexivity.
        - exact (HN4' n Hn4'). }
      assert (Habsk : Qabs (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                              * projT1 h n)
                      == abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                         * Qabs (projT1 h n)).
      { rewrite Qabs_Qmult.
        rewrite (Qabs_pos (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                   Hk0le).
        reflexivity. }
      { apply (qltT_eq_compat_r
               (projT1 (real_const (1 # 4)) n
                - projT1 (real_abs (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) n)
               ((1 # 4)
                - Qabs (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                        * projT1 h n))
               e4).
        - apply qeq_imp_qeqT.
          rewrite (qeqT_imp_qeq _ _ (real_const_proj (1 # 4) n)).
          rewrite (qeqT_imp_qeq _ _ (real_abs_proj _ n)).
          rewrite (qeqT_imp_qeq _ _
                     (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) h n)).
          rewrite Habsk. reflexivity.
        - apply (abl9_Qlt_transfer_r e4
                 (((1 # 4) - Qabs (projT1 h n))
                  + (Qabs (projT1 h n)
                     - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                       * Qabs (projT1 h n)))
                 ((1 # 4)
                  - Qabs (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                          * projT1 h n))).
        + rewrite Habsk. ring.
        + apply (Qlt_le_trans e4 ((1 # 4) - Qabs (projT1 h n))
                   (((1 # 4) - Qabs (projT1 h n))
                    + (Qabs (projT1 h n)
                       - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                         * Qabs (projT1 h n))) Hehq).
          apply (Qle_trans ((1 # 4) - Qabs (projT1 h n))
                   ((1 # 4) - Qabs (projT1 h n) + 0)
                   ((1 # 4) - Qabs (projT1 h n)
                    + (Qabs (projT1 h n)
                       - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                         * Qabs (projT1 h n)))).
          * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
          * apply (Qplus_le_compat ((1 # 4) - Qabs (projT1 h n))
                     ((1 # 4) - Qabs (projT1 h n)) 0
                     (Qabs (projT1 h n)
                      - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                        * Qabs (projT1 h n))).
            -- apply Qle_refl.
            -- apply (Qle_trans 0
                         ((1 - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                          * Qabs (projT1 h n))
                         (Qabs (projT1 h n)
                          - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                            * Qabs (projT1 h n))).
               ++ apply (Qmult_le_0_compat
                           (1 - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                           (Qabs (projT1 h n))).
                  ** apply (proj1 (Qle_minus_iff
                                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                                     1)).
                     exact Hk1.
                  ** apply Qabs_nonneg.
               ++ apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. } }
  (* Premises of the interior-point formula at the scaled pair (the       *)
  (* three pointwise k bounds).                                           *)
  assert (Hky : forall n : nat,
            Qle (Qabs (projT1 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x) n))
                (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))).
  { intros n.
    rewrite (qeqT_imp_qeq _ _
               (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) x n)).
    rewrite Qabs_Qmult.
    rewrite (Qabs_pos (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
               Hk0le).
    apply (Qle_trans _
             (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)) * 1) _).
    - apply QleT'_to_Qle.
      apply (b3_qmult_le_l (Qabs (projT1 x n)) 1
               (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))));
        [exact Hk0le | apply QleT'_to_Qle; apply (Hx n)].
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
  assert (Hkyh : forall n : nat,
            Qle (Qabs (projT1 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x) n
                       + projT1 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h) n))
                (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))).
  { intros n.
    rewrite (qeqT_imp_qeq _ _
               (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) x n)).
    rewrite (qeqT_imp_qeq _ _
               (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) h n)).
    assert (Hsum : abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                   * projT1 x n
                   + abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                   * projT1 h n
                   == abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * (projT1 x n + projT1 h n)) by ring.
    rewrite Hsum.
    rewrite Qabs_Qmult.
    rewrite (Qabs_pos (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
               Hk0le).
    apply (Qle_trans _
             (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)) * 1) _).
    - apply QleT'_to_Qle.
      apply (b3_qmult_le_l (Qabs (projT1 x n + projT1 h n)) 1
               (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))).
      + exact Hk0le.
      + assert (Hxx : Qle (Qabs (projT1 (real_plus x h) n)) 1)
          by (apply QleT'_to_Qle; apply (Hxh n)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)) in Hxx. exact Hxx.
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
  assert (Hxh_s : forall n : nat,
            QleT' (Qabs (projT1 (real_plus
                             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) n)) 1).
  { intros n. apply Qle_to_QleT'.
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                  (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h) n)).
    rewrite (qeqT_imp_qeq _ _
               (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) x n)).
    rewrite (qeqT_imp_qeq _ _
               (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) h n)).
    assert (Hsum2 : abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                    * projT1 x n
                    + abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                    * projT1 h n
                    == abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                       * (projT1 x n + projT1 h n)) by ring.
    rewrite Hsum2.
    rewrite Qabs_Qmult.
    rewrite (Qabs_pos (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
               Hk0le).
    apply (Qle_trans _
             (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))) 1).
    - apply (Qle_trans _
               (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)) * 1) _).
      + apply QleT'_to_Qle.
        apply (b3_qmult_le_l (Qabs (projT1 x n + projT1 h n)) 1
                 (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))).
        * exact Hk0le.
        * assert (Hxx : Qle (Qabs (projT1 (real_plus x h) n)) 1)
            by (apply QleT'_to_Qle; apply (Hxh n)).
          rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)) in Hxx. exact Hxx.
      + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
    - exact Hk1. }
  (* Middle leg: interior-point formula at the scaled pair, via real_eq   *)
  (* to the tail form.                                                    *)
  assert (Hreq : real_eq
            (real_plus
               (cauchy_real_arctan
                  (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) Hxh_s)
               (real_opp
                  (cauchy_real_arctan (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx))))
            (cauchy_real_arctan
               (abl9b_wc (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                  (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                  (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) Hh4s))
               (abl9b_w_clamp_dom
                  (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                        (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                        (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                        Hh4s))))).
  { apply (abl9b2_inpoint_formula
             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
             (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h) Hh4s Hxh_s
             (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
             Hk0 Hk1s Hky Hkyh). }
  destruct (abl9b2_ws_dom_eq (Nat.max (Nat.max ML MR) 1) x h Hx Hxh Hh4s N4 HN4q)
    as [Nd Hwdeq].
  destruct (abl9b_ext_req_to_tail _ _ Hreq (eps / 3) Htq) as [MM [NM HMmid]].
  (* Tail witness expansion. *)
  exists (Nat.max NL (Nat.max NM (Nat.max NR (Nat.max N4 Nd)))).
  intros n Hn.
  apply NatLe_drop in Hn.
  assert (HnNL : (NL <= n)%nat) by lia.
  assert (HnNM : (NM <= n)%nat) by lia.
  assert (HnNR : (NR <= n)%nat) by lia.
  assert (HnN4 : (N4 <= n)%nat) by lia.
  assert (HnNd : (Nd <= n)%nat) by lia.
  assert (Hnmax : (Nat.max N4 Nd <= n)%nat) by lia.
  (* The four projection identities (transport material for the middle    *)
  (* leg; arctan_real_proj is definitional).                              *)
  assert (HSM : projT1 (abl9b_ext_lhs_sm (Nat.max (Nat.max ML MR) 1) x h Hx Hxh) n
                == arctan_partial n
                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * (projT1 x n + projT1 h n))
                   - arctan_partial n
                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * projT1 x n)).
  { unfold abl9b_ext_lhs_sm.
    rewrite (qeqT_imp_qeq _ _
              (real_plus_proj
                 (cauchy_real_arctan
                    (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))))
                               (real_plus x h))
                    (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) (real_plus x h) Hxh))
                 (real_opp
                    (cauchy_real_arctan
                       (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))) x)
                       (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx))) n)).
    rewrite (qeqT_imp_qeq _ _
              (real_opp_proj
                 (cauchy_real_arctan
                    (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))) x)
                    (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)) n)).
    rewrite (qeqT_imp_qeq _ _
              (arctan_real_proj
                 (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))))
                    (real_plus x h))
                 (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) (real_plus x h) Hxh) n)).
    rewrite (qeqT_imp_qeq _ _
              (arctan_real_proj
                 (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))) x)
                 (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_scx_proj (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                 (real_plus x h) n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_scx_proj (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))) x n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)). reflexivity. }
  assert (HZM : projT1 (cauchy_real_arctan
                          (abl9b_rhs_clamp1
                             (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))
                          (abl9b_rhs_dom1
                             (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))) n
                == arctan_partial n
                     (Qmin (Qmax (projT1 (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh) n)
                            (-1)) 1)).
  { rewrite (qeqT_imp_qeq _ _
              (arctan_real_proj
                 (abl9b_rhs_clamp1
                    (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))
                 (abl9b_rhs_dom1
                    (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh)) n)).
    rewrite (qeqT_imp_qeq _ _
               (b5c_arctan_partial_wd n _ _
                  (qeqT_imp_qeq _ _
                     (abl9b_rhs_clamp1_proj
                        (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh) n)))).
    reflexivity. }
  assert (HRK : projT1 (cauchy_real_arctan
                          (abl9b_wc (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                             (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                                Hh4s))
                          (abl9b_w_clamp_dom
                             (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                   (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                   (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                                   Hh4s)))) n
                == arctan_partial n
                     (Qmin (Qmax (projT1 (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh) n)
                            (-1)) 1)).
  { rewrite (qeqT_imp_qeq _ _
              (arctan_real_proj
                 (abl9b_wc (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                  (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                  (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) Hh4s))
               (abl9b_w_clamp_dom
                  (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                        (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                        (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                        Hh4s))) n)).
    rewrite (qeqT_imp_qeq _ _
               (abl9b_rhs_wc_clamp1 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                  (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                  (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) Hh4s) n)).
    rewrite (qeqT_imp_qeq _ _
               (abl9b_rhs_clamp1_proj
                  (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                        (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                        (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) Hh4s)) n)).
    rewrite (Hwdeq n Hnmax). reflexivity. }
  assert (HLK : projT1 (real_plus
                          (cauchy_real_arctan
                             (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h))
                             Hxh_s)
                          (real_opp
                             (cauchy_real_arctan
                                (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)))) n
                == arctan_partial n
                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * projT1 x n
                      + abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * projT1 h n)
                   - arctan_partial n
                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * projT1 x n)).
  { rewrite (qeqT_imp_qeq _ _
              (real_plus_proj
                 (cauchy_real_arctan
                    (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                       (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) Hxh_s)
                 (real_opp
                    (cauchy_real_arctan (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                       (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx))) n)).
    rewrite (qeqT_imp_qeq _ _
              (real_opp_proj
                 (cauchy_real_arctan (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                    (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)) n)).
    rewrite (qeqT_imp_qeq _ _
              (arctan_real_proj
                 (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) Hxh_s n)).
    rewrite (qeqT_imp_qeq _ _
              (arctan_real_proj (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                 (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) n)).
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                  (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h) n)).
    rewrite (qeqT_imp_qeq _ _
               (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) x n)).
    rewrite (qeqT_imp_qeq _ _
               (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) h n)).
    reflexivity. }
  (* The three legs in raw form: a = |S - L|, b = |S - W|, c = |W - Z|. *)
  pose proof (HML (Nat.max (Nat.max ML MR) 1) HML0 n HnNL) as HMLleg.
  pose proof (HMR (Nat.max (Nat.max ML MR) 1)
                (NatLe_lift MR (Nat.max (Nat.max ML MR) 1) HMR0) n
                (NatLe_lift NR n HnNR)) as HMRlegT.
  pose proof (QltT_to_Qlt _ _ HMRlegT) as HMRleg.
  assert (HmM : (MM <= MM)%nat) by (apply Nat.le_refl).
  pose proof (HMmid MM HmM n HnNM) as HMlegQ.
  pose proof (QleT'_to_Qle _ _ HMlegQ) as HMleg.
  (* Leg-b transport: |LHS_k - RHS_k| <= t rewrites along the projection  *)
  (* identities into |S - W| <= t.                                        *)
  assert (Hble : Qle (Qabs (projT1 (abl9b_ext_lhs_sm (Nat.max (Nat.max ML MR) 1) x h Hx Hxh) n
                              - projT1 (cauchy_real_arctan
                                          (abl9b_rhs_clamp1
                                             (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))
                                          (abl9b_rhs_dom1
                                             (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))) n))
                     (eps / 3)).
  { assert (Harg : (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                    * (projT1 x n + projT1 h n))
                   == (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                       * projT1 x n
                       + abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                       * projT1 h n)) by ring.
    apply QleT'_to_Qle.
    apply (abl9b2_qle_transfer_l
             (Qabs (projT1 (abl9b_ext_lhs_sm (Nat.max (Nat.max ML MR) 1) x h Hx Hxh) n
                     - projT1 (cauchy_real_arctan
                                 (abl9b_rhs_clamp1
                                    (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))
                                 (abl9b_rhs_dom1
                                    (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))) n))
             (Qabs (projT1 (real_plus
                              (cauchy_real_arctan
                                 (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) Hxh_s)
                              (real_opp
                                 (cauchy_real_arctan
                                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                    (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)))) n
                     - projT1 (cauchy_real_arctan
                                 (abl9b_wc (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                    (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                       (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                       (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                                       Hh4s))
                                 (abl9b_w_clamp_dom
                                    (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                       (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                       (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                          (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                          (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                                          Hh4s)))) n))
             (eps / 3)).
    - apply qeqT_imp_qeq. apply abl9_Qabs_wd.
      rewrite HSM. rewrite HLK. rewrite HZM. rewrite HRK.
      rewrite (qeqT_imp_qeq _ _ (b5c_arctan_partial_wd n _ _ Harg)).
      reflexivity.
    - exact HMleg. }
  (* Final assembly: Hsplit2 decomposition, direct Qabs_triangle          *)
  (* matching, then strict numeric closure. Folding the four arm names    *)
  (* gives the short-form assembly.                                       *)
  set (La := projT1 (real_plus (cauchy_real_arctan (real_plus x h) Hxh) (real_opp (cauchy_real_arctan x Hx))) n).
  set (Za := projT1 (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4)) (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))) n).
  set (Sa := projT1 (abl9b_ext_lhs_sm (Nat.max (Nat.max ML MR) 1) x h Hx Hxh) n).
  set (Wa := projT1 (cauchy_real_arctan (abl9b_rhs_clamp1 (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh)) (abl9b_rhs_dom1 (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))) n).
  set (SL := Sa - La). set (SW := Sa - Wa). set (WZ := Wa - Za).
  pose proof (abl9b2_quad_split La Sa Wa Za) as Hsplitf.
  pose proof (Qabs_triangle (- SL) (SW + WZ)) as Htri1raw.
  assert (Hm1 : Qle (Qabs (- SL)) (eps / 3)).
  { apply (Qle_trans _ (Qabs SL) (eps / 3)).
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. apply Qabs_opp.
    - exact (QleT'_to_Qle _ _ HMLleg). }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ (Qabs (- SL) + Qabs (SW + WZ)) eps).
  + apply QleT'_to_Qle.
    apply (abl9b2_qle_transfer_l (Qabs (La - Za))
             (Qabs (- SL + (SW + WZ)))
             (Qabs (- SL) + Qabs (SW + WZ))).
    * apply qeqT_imp_qeq. apply abl9_Qabs_wd. exact Hsplitf.
    * exact Htri1raw.
  + apply (Qle_lt_trans _ (eps / 3 + (eps / 3 + Qabs WZ)) eps).
    apply (Qplus_le_compat (Qabs (- SL)) (eps / 3) (Qabs (SW + WZ)) (eps / 3 + Qabs WZ)).
    * exact Hm1.
    * apply (Qle_trans _ (Qabs SW + Qabs WZ) (eps / 3 + Qabs WZ)).
      -- apply Qabs_triangle.
      -- apply (Qplus_le_compat (Qabs SW) (eps / 3) (Qabs WZ) (Qabs WZ)).
         ++ exact Hble.
         ++ apply Qle_refl.
    * refine (QltT_to_Qlt _ _
                (abl9_Qlt_transfer_l ((eps / 3 + eps / 3) + Qabs WZ)
                   (eps / 3 + (eps / 3 + Qabs WZ)) eps _ _)).
      -- ring.
      -- refine (QltT_to_Qlt _ _
                   (abl9_Qlt_transfer_r ((eps / 3 + eps / 3) + Qabs WZ)
                      (eps / 3 + (eps / 3 + eps / 3)) eps _ _)).
         ++ exact (qeqT_imp_qeq _ _ (atan_third_sum eps)).
         ++ refine (QltT_to_Qlt _ _
                      (abl9_Qlt_transfer_r ((eps / 3 + eps / 3) + Qabs WZ)
                         ((eps / 3 + eps / 3) + (eps / 3))
                         (eps / 3 + (eps / 3 + eps / 3)) _ _)).
            ** ring.
            ** exact (proj2 (Qplus_lt_r (Qabs WZ) (eps / 3) (eps / 3 + eps / 3)) HMRleg).
Defined.

Print Assumptions abl9_atan_diff_formula.
