(* ===================================================================== *)
(* Module        : uaq2_qfd_ucl                                          *)
(* Mission.      : fifteen Qabs-triangle corollaries for the S10 call    *)
(*               sites (uaq2_s10 series), Q-layer floor-depth archimedean*)
(*               witnesses (qfd_arch_inv_core, qfd_arch_inv_instT,       *)
(*               qfd_pi_margin_absT, qfd_pi_four_marginT), and the       *)
(*               harmonic-sequence completeness face with limit zero     *)
(*               (ucl_harm cluster).                                     *)
(* Source        : verbatim copy of ConstructiveWorld_Live/UpAblMetaEngine*)
(*               .v lines 2350-2807 (all fixes included; no statement or *)
(*               proof edits; byte-identical body).                      *)
(* Dependencies. : S01_BaseRing through S15_TailFEPUp, then              *)
(*               UpAblAbsSumLeB2, UpAblAbsQFeed (world modules).         *)
(* Constructivity. : axiom-free; all 27 Print Assumptions faces print    *)
(*               "Closed under the global context".                      *)
(* Build.        : rocq c -native-compiler no -Q <Live-tree> "" wrapped  *)
(*               in the thermal guard; gate = rc 0 + PA Closed x27 + vo  *)
(*               magic 436f7121 000160bc + extraction probe Obj.magic    *)
(*               0/0.                                                    *)
(* Custodian     : leaf seat uaq2_qfd_ucl, leafification run 345,        *)
(*               Dec 7 2026.                                             *)
(* ===================================================================== *)
(* ---- second Qabs-family absolute-value triangle dependency module for the fifteen S10 call sites ---- *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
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
Require Import UpAblAbsQFeed.

Check QleT'. Check Qabs. Check Qplus. Check Qminus. Check Qopp.
Check uaq_abs_triangle_plus.

Corollary uaq2_s10_6282_band : forall xs ys : Q,
  QleT' (Qabs (xs + ys)) (Qabs xs + Qabs ys).
Proof.
  intros xs ys.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_7633_mid_err : forall x q : Q,
  QleT' (Qabs ((x - q) + q)) (Qabs (x - q) + Qabs q).
Proof. intros x q. apply uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_8224_inv_pt : forall a b c : Q,
  QleT' (Qabs ((a - c) + (c - b))) (Qabs (a - c) + Qabs (c - b)).
Proof.
  intros a b c.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_8485_root_cauchy : forall p m z : Q,
  QleT' (Qabs ((p - m) + (m - z))) (Qabs (p - m) + Qabs (m - z)).
Proof.
  intros p m z.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_10642_h4 : forall b1 b2 b3 b4 : Q,
  QleT' (Qabs (((b1 + b2) + b3) + b4)) (Qabs ((b1 + b2) + b3) + Qabs b4).
Proof.
  intros b1 b2 b3 b4.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_10643_h3 : forall b1 b2 b3 : Q,
  QleT' (Qabs ((b1 + b2) + b3)) (Qabs (b1 + b2) + Qabs b3).
Proof. intros b1 b2 b3. apply uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_10644_h2 : forall b1 b2 : Q,
  QleT' (Qabs (b1 + b2)) (Qabs b1 + Qabs b2).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_10852_bands : forall up r : Q,
  QleT' (Qabs (up + r)) (Qabs up + Qabs r).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11009_d1d2 : forall d1 d2 : Q,
  QleT' (Qabs (d1 + d2)) (Qabs d1 + Qabs d2).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11195_seq_plus : forall un vn : Q,
  QleT' (Qabs (un + vn)) (Qabs un + Qabs vn).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11220_split : forall e1 e2 : Q,
  QleT' (Qabs (e1 + e2)) (Qabs e1 + Qabs e2).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11938_outer : forall dc ds an : Q,
  QleT' (Qabs ((dc - ds) + an)) (Qabs (dc - ds) + Qabs an).
Proof.
  intros dc ds an.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_11944_inner : forall dc ds : Q,
  QleT' (Qabs (dc + Qopp ds)) (Qabs dc + Qabs (Qopp ds)).
Proof.
  intros dc ds.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_12138_seq_plus : forall un vn : Q,
  QleT' (Qabs (un + vn)) (Qabs un + Qabs vn).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_12168_split : forall e1 e2 : Q,
  QleT' (Qabs (e1 + e2)) (Qabs e1 + Qabs e2).
Proof. exact uaq_abs_triangle_plus. Qed.

Print Assumptions uaq2_s10_6282_band.
Print Assumptions uaq2_s10_7633_mid_err.
Print Assumptions uaq2_s10_8224_inv_pt.
Print Assumptions uaq2_s10_8485_root_cauchy.
Print Assumptions uaq2_s10_10642_h4.
Print Assumptions uaq2_s10_10643_h3.
Print Assumptions uaq2_s10_10644_h2.
Print Assumptions uaq2_s10_10852_bands.
Print Assumptions uaq2_s10_11009_d1d2.
Print Assumptions uaq2_s10_11195_seq_plus.
Print Assumptions uaq2_s10_11220_split.
Print Assumptions uaq2_s10_11938_outer.
Print Assumptions uaq2_s10_11944_inner.
Print Assumptions uaq2_s10_12138_seq_plus.
Print Assumptions uaq2_s10_12168_split.

(* ---- Q-layer floor-depth archimedean witnesses: unit fractions 1/(N+2)#1 approaching any positive rational ---- *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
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
Require Import UpAblAbsSumLeB2.
Require Import UpAblAbsQFeed.

Check QltT. Check QleT'.
Check QltT_to_Qlt. Check Qlt_to_QltT. Check Qle_to_QleT'.
Check qltT_eq_compat_l. Check qleT'_ltT_ltT. Check qeq_le.
Check Qeq_sym. Check Qeq_trans. Check Qabs_wd. Check Qabs_pos.
Check Qle_trans.
Check uabS4b_arch_N. Check uabS4b_null_lt. Check uabS4b_null_mono.
Check uabS4b_null_nonneg. Check uabS4b_pos_succ_Z.
Check uaq_qfloor_abs_margin.
Check NatLe_drop.
Check Qmult_lt_0_compat. Check Qinv_lt_0_compat.
Check q_arch_inv. Check q_arch_geom. Check arch_decay.
Check lp_four. Check sc_lp_four_pos. Check sc_lp_four_arch_lt.

Lemma qfd_arch_inv_core : forall u : Q, QltT 0 u ->
  QltT (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)) u.
Proof.
  intros u Hu.
  assert (Hzk : Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2)
                = Z.pos (Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1))).
  { rewrite uabS4b_pos_succ_Z. lia. }
  assert (Hstep : 1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)
                  == (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))%Q).
  { rewrite Hzk. reflexivity. }
  apply (qltT_eq_compat_l
           (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))
           (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1))
           u
           (qeq_imp_qeqT _ _ (Qeq_sym _ _ Hstep))).
  apply (qleT'_ltT_ltT
           (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))
           (1#(Pos.of_succ_nat (uabS4b_arch_N u)))
           u).
  - apply Qle_to_QleT'. apply uabS4b_null_mono. generalize (uabS4b_arch_N u) as n. intro n. apply le_S. induction n as [| n IHn]. + apply le_S. apply le_n. + apply le_n_S. exact IHn.
  - exact (uabS4b_null_lt u Hu).
Qed.

Corollary qfd_arch_inv_instT : forall u : Q, QltT 0 u ->
  sigT (fun N : nat => QltT (1 / (Z.of_nat (N + 2) # 1)) u).
Proof.
  intros u Hu.
  exists (Datatypes.S (uabS4b_arch_N u)).
  apply qfd_arch_inv_core.
  exact Hu.
Qed.

Corollary qfd_pi_margin_absT : forall u : Q, QltT 0 u ->
  QltT (Qabs (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1))) u.
Proof.
  intros u Hu.
  assert (Hstep : QleT' (Qabs (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)))
                        (Qabs (1#(Pos.of_succ_nat (uabS4b_arch_N u))))).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))).
    - apply QleT'_to_Qle.
      apply qeq_le.
      apply qeq_imp_qeqT.
      apply (Qeq_trans _ (Qabs (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1))))).
      + apply Qabs_wd.
        assert (Hzk1 : 1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)
                       == (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))%Q).
        { assert (Hzk : Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2)
                        = Z.pos (Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1))).
          { rewrite uabS4b_pos_succ_Z. lia. }
          rewrite Hzk. reflexivity. }
        exact Hzk1.
      + apply Qabs_pos. apply uabS4b_null_nonneg.
    - apply (Qle_trans _ (1#(Pos.of_succ_nat (uabS4b_arch_N u)))).
      + apply uabS4b_null_mono. generalize (uabS4b_arch_N u) as n. intro n. apply le_S. induction n as [| n IHn]. * apply le_S. apply le_n. * apply le_n_S. exact IHn.
      + apply QleT'_to_Qle.
        apply qeq_le.
        apply qeq_imp_qeqT.
        apply (Qeq_sym (Qabs (1#(Pos.of_succ_nat (uabS4b_arch_N u))))
                       (1#(Pos.of_succ_nat (uabS4b_arch_N u)))).
        apply Qabs_pos. apply uabS4b_null_nonneg. }
  apply (qleT'_ltT_ltT
           (Qabs (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)))
           (Qabs (1#(Pos.of_succ_nat (uabS4b_arch_N u))))
           u).
  - exact Hstep.
  - exact (uaq_qfloor_abs_margin u Hu).
Qed.

Corollary qfd_pi_four_marginT : forall eps : Q, QltT 0 eps ->
  QltT (lp_four * (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N (eps / lp_four)) + 2) # 1))) eps.
Proof.
  intros eps Hep.
  assert (Hq4 : QltT 0 (eps / lp_four)).
  { apply Qlt_to_QltT. unfold Qdiv.
    apply (Qmult_lt_0_compat eps (Qinv lp_four)).
    - apply QltT_to_Qlt. exact Hep.
    - apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact sc_lp_four_pos. }
  apply (sc_lp_four_arch_lt eps (Datatypes.S (uabS4b_arch_N (eps / lp_four)))).
  - exact (QltT_to_Qlt _ _ Hep).
  - apply QltT_to_Qlt. apply (qfd_arch_inv_core (eps / lp_four) Hq4).
Qed.

Print Assumptions qfd_arch_inv_core.
Print Assumptions qfd_arch_inv_instT.
Print Assumptions qfd_pi_margin_absT.
Print Assumptions qfd_pi_four_marginT.

(* ---- completeness of the harmonic-type sequence with limit zero: nontrivial concrete input instance for the real_lim face ---- *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import Setoid.
From Stdlib Require Import Arith.PeanoNat.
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

Definition ucl_harm (n : nat) : Q := (1 / (Z.of_nat (n + 2) # 1))%Q.

Definition ucl_harm_seq : nat -> Real := fun n => real_const (ucl_harm n).

Lemma ucl_harm_pos : forall n : nat, Qlt 0 (ucl_harm n).
Proof. intro n. exact (QltT_to_Qlt _ _ (q_arch_inv_pos n)). Qed.

Lemma ucl_harm_mono : forall n m : nat, (n <= m)%nat -> Qle (ucl_harm m) (ucl_harm n).
Proof.
  intros n m Hle.
  destruct (Nat.eq_dec n m) as [Heq | Hne].
  - subst. apply Qle_refl.
  - assert (Hlt : (n < m)%nat) by lia.
    apply Qlt_le_weak.
    setoid_replace (ucl_harm m) with (/ (Z.of_nat (m + 2) # 1))
      by (unfold ucl_harm, Qdiv; apply Qmult_1_l).
    setoid_replace (ucl_harm n) with (/ (Z.of_nat (n + 2) # 1))
      by (unfold ucl_harm, Qdiv; apply Qmult_1_l).
    assert (HposN : Qlt 0 (Z.of_nat (n + 2) # 1)) by (unfold Qlt; simpl; lia).
    assert (HposM : Qlt 0 (Z.of_nat (m + 2) # 1)) by (unfold Qlt; simpl; lia).
    apply (proj1 (Qinv_lt_contravar (Z.of_nat (n + 2) # 1) (Z.of_nat (m + 2) # 1)
                  HposN HposM)).
    unfold Qlt. simpl. lia.
Qed.

Lemma ucl_harm_tail_lt : forall (eps : Q) (N n : nat),
  (N <= n)%nat -> Qlt (ucl_harm N) eps -> Qlt (ucl_harm n) eps.
Proof.
  intros eps N n Hn Hlt.
  apply (Qle_lt_trans (ucl_harm n) (ucl_harm N) eps).
  - apply ucl_harm_mono. exact Hn.
  - exact Hlt.
Qed.

Lemma ucl_harm_diff_abs_lt : forall (a b e : Q),
  Qlt 0 e -> Qle 0 a -> Qle 0 b -> Qlt a e -> Qlt b e -> Qlt (Qabs (a - b)) e.
Proof.
  intros a b e He Hap Hbp Hae Hbe.
  apply QltT_to_Qlt.
  apply (q_abs_lt_two_sided (a - b) e (Qlt_to_QltT _ _ He)).
  - 
    assert (H1 : Qlt (- e) (- b)) by (apply Qopp_lt_compat; exact Hbe).
    assert (H2 : Qle ((- b) + 0) ((- b) + a)).
    { apply (Qplus_le_compat (- b) (- b) 0 a).
      - apply Qle_refl.
      - exact Hap. }
    setoid_replace ((- b) + 0) with (- b) in H2 by ring.
    setoid_replace ((- b) + a) with (a - b) in H2 by ring.
    exact (Qlt_to_QltT _ _ (Qlt_le_trans (- e) (- b) (a - b) H1 H2)).
  - 
    assert (H3 : Qle ((- b) + 0) ((- b) + b)).
    { apply (Qplus_le_compat (- b) (- b) 0 b).
      - apply Qle_refl.
      - exact Hbp. }
    setoid_replace ((- b) + 0) with (- b) in H3 by ring.
    setoid_replace ((- b) + b) with 0 in H3 by ring.
    assert (H4 : Qle (a + (- b)) (a + 0)).
    { apply (Qplus_le_compat a a (- b) 0).
      - apply Qle_refl.
      - exact H3. }
    setoid_replace (a + (- b)) with (a - b) in H4 by ring.
    setoid_replace (a + 0) with a in H4 by ring.
    exact (Qlt_to_QltT _ _ (Qle_lt_trans (a - b) a e H4 Hae)).
Qed.

Corollary ucl_harm_cauchy :
  forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m n : nat,
      (N <= m)%nat -> (N <= n)%nat ->
      And (real_lt (real_plus (ucl_harm_seq m) (real_opp (ucl_harm_seq n))) (real_const eps))
          (real_lt (real_plus (ucl_harm_seq n) (real_opp (ucl_harm_seq m))) (real_const eps))).
Proof.
  intros eps Heps.
  assert (Heps2 : QltT 0 (eps / 2)%Q).
  { apply Qlt_to_QltT. apply Qlt_shift_div_l.
    - reflexivity.
    - simpl. apply QltT_to_Qlt. exact Heps. }
  assert (Hepsq : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Heps2q : Qlt 0 (eps / 2)) by (apply QltT_to_Qlt; exact Heps2).
  destruct (q_arch_inv (eps / 2)%Q Heps2) as [N0 HN0].
  exists N0.
  intros m n Hm Hn.
  assert (Hmb : Qlt (ucl_harm m) (eps / 2)%Q)
    by (apply (ucl_harm_tail_lt (eps / 2)%Q N0 m Hm (QltT_to_Qlt _ _ HN0))).
  assert (Hnb : Qlt (ucl_harm n) (eps / 2)%Q)
    by (apply (ucl_harm_tail_lt (eps / 2)%Q N0 n Hn (QltT_to_Qlt _ _ HN0))).
  assert (Hmpos : Qle 0 (ucl_harm m)) by (apply Qlt_le_weak; apply ucl_harm_pos).
  assert (Hnpos : Qle 0 (ucl_harm n)) by (apply Qlt_le_weak; apply ucl_harm_pos).
  assert (Habs : Qlt (Qabs (ucl_harm m - ucl_harm n)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt (ucl_harm m) (ucl_harm n) (eps / 2)%Q
               Heps2q Hmpos Hnpos Hmb Hnb)).
  assert (Habs2 : Qlt (Qabs (ucl_harm n - ucl_harm m)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt (ucl_harm n) (ucl_harm m) (eps / 2)%Q
               Heps2q Hnpos Hmpos Hnb Hmb)).
  split.
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (real_plus (ucl_harm_seq m) (real_opp (ucl_harm_seq n))) k)
        with (ucl_harm m - ucl_harm n)%Q.
      change (projT1 (real_const eps) k) with eps.
      apply Qlt_to_QltT.
      setoid_replace (eps - (ucl_harm m - ucl_harm n))
        with ((ucl_harm n - ucl_harm m) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (ucl_harm n - ucl_harm m) eps Heps
              (Qlt_to_QltT _ _ Habs2))).
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (real_plus (ucl_harm_seq n) (real_opp (ucl_harm_seq m))) k)
        with (ucl_harm n - ucl_harm m)%Q.
      change (projT1 (real_const eps) k) with eps.
      apply Qlt_to_QltT.
      setoid_replace (eps - (ucl_harm n - ucl_harm m))
        with ((ucl_harm m - ucl_harm n) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (ucl_harm m - ucl_harm n) eps Heps
              (Qlt_to_QltT _ _ Habs))).
Qed.

Corollary ucl_harm_complete :
  sigT (fun l : Real => real_lim ucl_harm_seq l).
Proof. exact (real_cauchy_complete ucl_harm_seq ucl_harm_cauchy). Qed.

Corollary ucl_harm_lim_zero : real_lim ucl_harm_seq (real_const 0).
Proof.
  intros eps Heps.
  assert (Heps2 : QltT 0 (eps / 2)%Q).
  { apply Qlt_to_QltT. apply Qlt_shift_div_l.
    - reflexivity.
    - simpl. apply QltT_to_Qlt. exact Heps. }
  assert (Hepsq : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Heps2q : Qlt 0 (eps / 2)) by (apply QltT_to_Qlt; exact Heps2).
  destruct (q_arch_inv (eps / 2)%Q Heps2) as [N0 HN0].
  exists N0.
  intros n Hn.
  assert (Hnb : Qlt (ucl_harm n) (eps / 2)%Q)
    by (apply (ucl_harm_tail_lt (eps / 2)%Q N0 n Hn (QltT_to_Qlt _ _ HN0))).
  assert (Hnpos : Qle 0 (ucl_harm n)) by (apply Qlt_le_weak; apply ucl_harm_pos).
  assert (HabsC : Qlt (Qabs (ucl_harm n - 0)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt (ucl_harm n) 0 (eps / 2)%Q
               Heps2q Hnpos (Qle_refl 0) Hnb Heps2q)).
  assert (HabsC2 : Qlt (Qabs (0 - ucl_harm n)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt 0 (ucl_harm n) (eps / 2)%Q
               Heps2q (Qle_refl 0) Hnpos Heps2q Hnb)).
  split.
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (ucl_harm_seq n) k) with (ucl_harm n).
      change (projT1 (real_plus (real_const 0) (real_const eps)) k) with (0 + eps)%Q.
      apply Qlt_to_QltT.
      setoid_replace ((0 + eps) - ucl_harm n) with ((0 - ucl_harm n) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (0 - ucl_harm n) eps Heps
              (Qlt_to_QltT _ _ HabsC2))).
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (ucl_harm_seq n) k) with (ucl_harm n).
      change (projT1 (real_plus (real_const 0) (real_opp (real_const eps))) k)
        with (0 + - eps)%Q.
      apply Qlt_to_QltT.
      setoid_replace (ucl_harm n - (0 + - eps))
        with ((ucl_harm n - 0) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (ucl_harm n - 0) eps Heps
              (Qlt_to_QltT _ _ HabsC))).
Qed.

Corollary ucl_harm_limit_eq_zero :
  real_eq (projT1 ucl_harm_complete) (real_const 0).
Proof.
  exact (real_lim_unique ucl_harm_seq (projT1 ucl_harm_complete) (real_const 0)
         (projT2 ucl_harm_complete) ucl_harm_lim_zero).
Qed.

Print Assumptions ucl_harm_pos.
Print Assumptions ucl_harm_mono.
Print Assumptions ucl_harm_tail_lt.
Print Assumptions ucl_harm_diff_abs_lt.
Print Assumptions ucl_harm_cauchy.
Print Assumptions ucl_harm_complete.
Print Assumptions ucl_harm_lim_zero.
Print Assumptions ucl_harm_limit_eq_zero.
