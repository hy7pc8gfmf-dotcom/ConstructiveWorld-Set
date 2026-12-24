(* Mission.  Certify the Stirling remainder bracket tlS_hyp_stirling at the
     rational test points 3/2, 5/2, and 7/2 (floors 1, 2, and 3) using
     depth-30 artanh bounds.
   Dependencies.  Stdlib (QArith, Qround, Qfield, ZArith, Lia, Lqa),
     cwb_cp89_lnkit, tlS_r3_wallis_def, tlS_r3_wallis_w,
     tlS_r3_wallis_wpins, and tlS_r3_wallis_wfaces.
   References.  J. Wallis (1656), Arithmetica Infinitorum; H. Robbins (1955),
     A remark on Stirling's formula, Amer. Math. Monthly 62(1):26-29.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" tlS_r3_wallis_pts.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.
Require Import tlS_r3_wallis_w.
Require Import tlS_r3_wallis_wpins.
Require Import tlS_r3_wallis_wfaces.

Open Scope Q_scope.

(* ==================== the order side conditions at each point ==================== *)

(* These order conditions come first because the six endpoint bridges below use them. *)

Lemma tlR_at2_pos : (0 < tlS_at (inject_Z 2))%Q.
Proof. change (0 < (1 # 3))%Q. lra. Qed.

Lemma tlR_at2_qle0 : QleT' 0 (tlS_at (inject_Z 2)).
Proof. apply le_imp_qleT. apply Qlt_le_weak. exact tlR_at2_pos. Qed.

Lemma tlR_at2_qlt1 : QltT (tlS_at (inject_Z 2)) 1.
Proof. apply qlt_imp_qltT. change ((1 # 3) < 1)%Q. lra. Qed.

Lemma tlR_at2_le1 : (tlS_at (inject_Z 2) <= 1)%Q.
Proof. apply Qlt_le_weak. apply qltT_imp_lt. exact tlR_at2_qlt1. Qed.

Lemma tlR_at3_pos : (0 < tlS_at (inject_Z 3))%Q.
Proof. change (0 < (1 # 2))%Q. lra. Qed.

Lemma tlR_at3_qle0 : QleT' 0 (tlS_at (inject_Z 3)).
Proof. apply le_imp_qleT. apply Qlt_le_weak. exact tlR_at3_pos. Qed.

Lemma tlR_at3_qlt1 : QltT (tlS_at (inject_Z 3)) 1.
Proof. apply qlt_imp_qltT. change ((1 # 2) < 1)%Q. lra. Qed.

Lemma tlR_at3_le1 : (tlS_at (inject_Z 3) <= 1)%Q.
Proof. apply Qlt_le_weak. apply qltT_imp_lt. exact tlR_at3_qlt1. Qed.

Lemma tlR_at6_pos : (0 < tlS_at (inject_Z 6))%Q.
Proof. change (0 < (5 # 7))%Q. lra. Qed.

Lemma tlR_at6_qle0 : QleT' 0 (tlS_at (inject_Z 6)).
Proof. apply le_imp_qleT. apply Qlt_le_weak. exact tlR_at6_pos. Qed.

Lemma tlR_at6_qlt1 : QltT (tlS_at (inject_Z 6)) 1.
Proof. apply qlt_imp_qltT. change ((5 # 7) < 1)%Q. lra. Qed.

Lemma tlR_at6_le1 : (tlS_at (inject_Z 6) <= 1)%Q.
Proof. apply Qlt_le_weak. apply qltT_imp_lt. exact tlR_at6_qlt1. Qed.

(* ==================== the six endpoint bridges ==================== *)

(* Each bridge transports a fixed rational endpoint from its depth-16 equality
   in tlS_r3_wallis_wpins to the depth-30 form needed at the test points, using
   the monotonicity lemmas of cwb_cp89_lnkit and the depth-14 increment. *)

(* Tight partial-sum increment bound: d steps add at most d copies of the
   depth-K tail.  The upper-chain lemma in cwb_cp89_lnkit keeps one extra tail
   term so that its base case remains positive, which would double-count
   against the depth-30 tail bound; the bridges therefore use this tighter form. *)
Lemma tlR_pts_sum_tight :
  forall (t : Q) (K d : nat), QleT' 0 t -> QltT t 1 ->
    (atanhQ_sum (K + d) t
     <= atanhQ_sum K t + inject_Z (Z.of_nat d) * atanhQ_tail K t)%Q.
Proof.
  intros t K d H0 H1.
  pose proof (qleT_imp_le _ _ H0) as H0p.
  pose proof (qltT_imp_lt _ _ H1) as H1p.
  induction d as [|d IH].
  - rewrite Nat.add_0_r.
    assert (E0 : (inject_Z (Z.of_nat 0) == 0)%Q) by reflexivity.
    rewrite E0. lra.
  - replace (K + S d)%nat with (S (K + d))%nat by lia.
    pose proof (qleT_imp_le _ _ (ln_atanh_upper t (K + d) H0 H1)) as Hstep.
    pose proof (tlR_atanhQ_tail_dec t K d H0p H1p) as Htd.
    assert (Hz : Z.of_nat (S d) = (Z.of_nat d + 1)%Z) by apply Nat2Z.inj_succ.
    assert (Ed : (inject_Z (Z.of_nat (S d)) == inject_Z (Z.of_nat d) + 1)%Q).
    { rewrite Hz. rewrite inject_Z_plus.
      assert (E1 : (inject_Z 1 == 1)%Q) by reflexivity.
      rewrite E1. reflexivity. }
    rewrite Ed.
    assert (Edist : ((inject_Z (Z.of_nat d) + 1) * atanhQ_tail K t
                     == inject_Z (Z.of_nat d) * atanhQ_tail K t
                        + atanhQ_tail K t)%Q) by ring.
    rewrite Edist.
    apply Qle_trans with (atanhQ_sum (K + d) t + atanhQ_tail (K + d) t).
    + exact Hstep.
    + apply Qle_trans with (atanhQ_sum (K + d) t + atanhQ_tail K t).
      * apply Qplus_le_compat; [apply Qle_refl | exact Htd].
      * apply Qle_trans with
          ((atanhQ_sum K t + inject_Z (Z.of_nat d) * atanhQ_tail K t)
           + atanhQ_tail K t).
        -- apply Qplus_le_compat; [exact IH | apply Qle_refl].
        -- rewrite Qplus_assoc. apply Qle_refl.
Qed.

Lemma tlR_lo2_lit_le : (tlR_lo2_lit
  <= 2 * atanhQ_sum 30 (tlS_at (inject_Z 2)))%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_lo2_lit_eq) as E.
  pose proof (qleT_imp_le _ _
               (cp89_atanhQ_mono (tlS_at (inject_Z 2)) 16 14
                 (Qlt_le_weak 0 (tlS_at (inject_Z 2))
                   tlR_at2_pos))) as Hm.
  replace (16 + 14)%nat with 30%nat in Hm by lia.
  rewrite E. lra.
Qed.

Lemma tlR_hi2_lit_ge : (2 * (atanhQ_sum 30 (tlS_at (inject_Z 2))
                             + atanhQ_tail 30 (tlS_at (inject_Z 2)))
                         <= tlR_hi2_lit)%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_hi2_lit_eq) as E.
  pose proof (tlR_pts_sum_tight (tlS_at (inject_Z 2)) 16 14
                tlR_at2_qle0 tlR_at2_qlt1) as Hs.
  replace (inject_Z (Z.of_nat 14)) with 14%Q in Hs by reflexivity.
  replace (16 + 14)%nat with 30%nat in Hs by lia.
  pose proof (tlR_atanhQ_tail_dec (tlS_at (inject_Z 2)) 16 14
                (qleT_imp_le _ _ tlR_at2_qle0)
                (qltT_imp_lt _ _ tlR_at2_qlt1)) as Ht.
  replace (16 + 14)%nat with 30%nat in Ht by lia.
  rewrite E. lra.
Qed.

Lemma tlR_lo3_lit_le : (tlR_lo3_lit
  <= 2 * atanhQ_sum 30 (tlS_at (inject_Z 3)))%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_lo3_lit_eq) as E.
  pose proof (qleT_imp_le _ _
               (cp89_atanhQ_mono (tlS_at (inject_Z 3)) 16 14
                 (Qlt_le_weak 0 (tlS_at (inject_Z 3))
                   tlR_at3_pos))) as Hm.
  replace (16 + 14)%nat with 30%nat in Hm by lia.
  rewrite E. lra.
Qed.

Lemma tlR_hi3_lit_ge : (2 * (atanhQ_sum 30 (tlS_at (inject_Z 3))
                             + atanhQ_tail 30 (tlS_at (inject_Z 3)))
                         <= tlR_hi3_lit)%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_hi3_lit_eq) as E.
  pose proof (tlR_pts_sum_tight (tlS_at (inject_Z 3)) 16 14
                tlR_at3_qle0 tlR_at3_qlt1) as Hs.
  replace (inject_Z (Z.of_nat 14)) with 14%Q in Hs by reflexivity.
  replace (16 + 14)%nat with 30%nat in Hs by lia.
  pose proof (tlR_atanhQ_tail_dec (tlS_at (inject_Z 3)) 16 14
                (qleT_imp_le _ _ tlR_at3_qle0)
                (qltT_imp_lt _ _ tlR_at3_qlt1)) as Ht.
  replace (16 + 14)%nat with 30%nat in Ht by lia.
  rewrite E. lra.
Qed.

Lemma tlR_lo6_lit_le : (tlR_lo6_lit
  <= 2 * atanhQ_sum 30 (tlS_at (inject_Z 6)))%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_lo6_lit_eq) as E.
  pose proof (qleT_imp_le _ _
               (cp89_atanhQ_mono (tlS_at (inject_Z 6)) 16 14
                 (Qlt_le_weak 0 (tlS_at (inject_Z 6))
                   tlR_at6_pos))) as Hm.
  replace (16 + 14)%nat with 30%nat in Hm by lia.
  rewrite E. lra.
Qed.

Lemma tlR_hi6_lit_ge : (2 * (atanhQ_sum 30 (tlS_at (inject_Z 6))
                             + atanhQ_tail 30 (tlS_at (inject_Z 6)))
                         <= tlR_hi6_lit)%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_hi6_lit_eq) as E.
  pose proof (tlR_pts_sum_tight (tlS_at (inject_Z 6)) 16 14
                tlR_at6_qle0 tlR_at6_qlt1) as Hs.
  replace (inject_Z (Z.of_nat 14)) with 14%Q in Hs by reflexivity.
  replace (16 + 14)%nat with 30%nat in Hs by lia.
  pose proof (tlR_atanhQ_tail_dec (tlS_at (inject_Z 6)) 16 14
                (qleT_imp_le _ _ tlR_at6_qle0)
                (qltT_imp_lt _ _ tlR_at6_qlt1)) as Ht.
  replace (16 + 14)%nat with 30%nat in Ht by lia.
  rewrite E. lra.
Qed.

(* ==================== the two bracket-endpoint bridges ==================== *)

Lemma tlR_w_lo_lit : QltT tlR_L_lit tlR_w_lo.
Proof.
  pose proof (qltT_imp_lt _ _ tlR_w_lo_lower) as H.
  pose proof (qeqT_imp_qeq _ _ tlR_L_lit_eq) as E.
  rewrite <- E in H.
  apply qlt_imp_qltT. exact H.
Qed.

Lemma tlR_w_hi_lit : QltT tlR_w_hi tlR_U_lit.
Proof.
  pose proof (qltT_imp_lt _ _ tlR_w_hi_upper) as H.
  pose proof (qeqT_imp_qeq _ _ tlR_U_lit_eq) as E.
  rewrite <- E in H.
  apply qlt_imp_qltT. exact H.
Qed.

(* ==================== the three test-point theorems ==================== *)

(* The lower bound at floor(3/2) = 1 stays above the lower bracket endpoint. *)
Lemma tlR_hyp_stirling_h1 :
  tlS_hyp_stirling (tlS_lb 30) (tlS_ub 30) tlR_w_lo tlR_w_hi (3 # 2).
Proof.
  unfold tlS_hyp_stirling, tlS_fl, tlS_fact, tlS_factN, tlS_main_hi, tlS_main_lo.
  (* Eo : factorial evaluation at floor(3/2) = 1. *)
  assert (Eo : (tlS_factN (Z.to_nat (Qfloor (3 # 2)))
                == inject_Z (Qfloor (3 # 2)))%Q) by reflexivity.
  (* Ea, Es, Et : the zero chain, all closed by kernel computation. *)
  assert (Ea : (tlS_at (inject_Z 1) == 0)%Q) by (vm_compute; reflexivity).
  assert (Es : (atanhQ_sum 30 (tlS_at (inject_Z 1)) == 0)%Q)
    by (vm_compute; reflexivity).
  assert (Et : (atanhQ_tail 30 (tlS_at (inject_Z 1)) == 0)%Q)
    by (vm_compute; reflexivity).
  (* Ef : floor-point evaluation at inject_Z 1. *)
  assert (Ef : (inject_Z (Qfloor (3 # 2)) == inject_Z 1)%Q) by reflexivity.
  pose proof (qltT_imp_lt _ _ tlR_w_lo_lit) as HLo.
  pose proof (qltT_imp_lt _ _ tlR_w_hi_lit) as HU.
  unfold tlR_L_lit, tlR_U_lit in HLo, HU.
  split.
  - apply qlt_imp_qltT.
    change (0 < 2 * atanhQ_sum 30 (tlS_at (inject_Z 1))
            - ((1 + (1 # 2))
               * (2 * (atanhQ_sum 30 (tlS_at (inject_Z 1))
                       + atanhQ_tail 30 (tlS_at (inject_Z 1))))
               - 1 + (1 # 2) * tlR_w_hi))%Q.
    rewrite Es, Et.
    lra.
  - apply qlt_imp_qltT.
    change (2 * (atanhQ_sum 30 (tlS_at (inject_Z 1))
                 + atanhQ_tail 30 (tlS_at (inject_Z 1)))
            - ((1 + (1 # 2)) * (2 * atanhQ_sum 30 (tlS_at (inject_Z 1)))
               - 1 + (1 # 2) * tlR_w_lo)
            < (1 # 4))%Q.
    rewrite Es, Et.
    lra.
Qed.

(* The value at floor(5/2) = 2 stays inside the rational bracket. *)
Lemma tlR_hyp_stirling_h2 :
  tlS_hyp_stirling (tlS_lb 30) (tlS_ub 30) tlR_w_lo tlR_w_hi (5 # 2).
Proof.
  unfold tlS_hyp_stirling, tlS_fl, tlS_fact, tlS_factN, tlS_main_hi, tlS_main_lo.
  (* Eo : factorial evaluation at floor(5/2) = 2. *)
  assert (Eo : (tlS_factN (Z.to_nat (Qfloor (5 # 2)))
                == inject_Z (Qfloor (5 # 2)))%Q) by reflexivity.
  (* Ef : floor-point evaluation at inject_Z 2 matching tlS_r3_wallis_wpins. *)
  assert (Ef : (inject_Z (Qfloor (5 # 2)) == inject_Z 2)%Q) by reflexivity.
  pose proof (qltT_imp_lt _ _ tlR_w_lo_lit) as HLo.
  pose proof (qltT_imp_lt _ _ tlR_w_hi_lit) as HU.
  unfold tlR_L_lit, tlR_U_lit in HLo, HU.
  pose proof tlR_lo2_lit_le as HA.
  pose proof tlR_hi2_lit_ge as HB.
  unfold tlR_lo2_lit, tlR_hi2_lit in HA, HB.
  split.
  - apply qlt_imp_qltT.
    change (0 < 2 * atanhQ_sum 30 (tlS_at (inject_Z 2))
            - ((2 + (1 # 2))
               * (2 * (atanhQ_sum 30 (tlS_at (inject_Z 2))
                       + atanhQ_tail 30 (tlS_at (inject_Z 2))))
               - 2 + (1 # 2) * tlR_w_hi))%Q.
    lra.
  - apply qlt_imp_qltT.
    change (2 * (atanhQ_sum 30 (tlS_at (inject_Z 2))
                 + atanhQ_tail 30 (tlS_at (inject_Z 2)))
            - ((2 + (1 # 2)) * (2 * atanhQ_sum 30 (tlS_at (inject_Z 2)))
               - 2 + (1 # 2) * tlR_w_lo)
            < (1 # 8))%Q.
    lra.
Qed.

(* The values at floor(7/2) = 3 and 3! = 6 stay inside their respective
   rational brackets. *)
Lemma tlR_hyp_stirling_h3 :
  tlS_hyp_stirling (tlS_lb 30) (tlS_ub 30) tlR_w_lo tlR_w_hi (7 # 2).
Proof.
  unfold tlS_hyp_stirling, tlS_fl, tlS_fact, tlS_factN, tlS_main_hi, tlS_main_lo.
  (* Eo : factorial evaluation at floor(7/2) = 3, with 3! = 6. *)
  assert (Eo : (tlS_factN (Z.to_nat (Qfloor (7 # 2)))
                == inject_Z 6)%Q) by reflexivity.
  (* Ef : floor-point evaluation at inject_Z 3 matching tlS_r3_wallis_wpins. *)
  assert (Ef : (inject_Z (Qfloor (7 # 2)) == inject_Z 3)%Q) by reflexivity.
  pose proof (qltT_imp_lt _ _ tlR_w_lo_lit) as HLo.
  pose proof (qltT_imp_lt _ _ tlR_w_hi_lit) as HU.
  unfold tlR_L_lit, tlR_U_lit in HLo, HU.
  pose proof tlR_lo6_lit_le as HA6.
  pose proof tlR_hi6_lit_ge as HB6.
  pose proof tlR_lo3_lit_le as HA3.
  pose proof tlR_hi3_lit_ge as HB3.
  unfold tlR_lo6_lit, tlR_hi6_lit in HA6, HB6.
  unfold tlR_lo3_lit, tlR_hi3_lit in HA3, HB3.
  split.
  - apply qlt_imp_qltT.
    change (0 < 2 * atanhQ_sum 30 (tlS_at (inject_Z 6))
            - ((3 + (1 # 2))
               * (2 * (atanhQ_sum 30 (tlS_at (inject_Z 3))
                       + atanhQ_tail 30 (tlS_at (inject_Z 3))))
               - 3 + (1 # 2) * tlR_w_hi))%Q.
    lra.
  - apply qlt_imp_qltT.
    change (2 * (atanhQ_sum 30 (tlS_at (inject_Z 6))
                 + atanhQ_tail 30 (tlS_at (inject_Z 6)))
            - ((3 + (1 # 2)) * (2 * atanhQ_sum 30 (tlS_at (inject_Z 3)))
               - 3 + (1 # 2) * tlR_w_lo)
            < (1 # 12))%Q.
    lra.
Qed.
