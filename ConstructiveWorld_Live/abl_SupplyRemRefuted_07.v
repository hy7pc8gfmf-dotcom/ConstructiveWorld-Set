(* ========================================================================= *)
(* Module   : abl_SupplyRemRefuted_07                                       *)
(* Mission. Born-clean Set carrier for the supply-gap refutation: the       *)
(*           conditional interface sa_supply_rem (integer slot B_n plus the *)
(*           two real-face limbs over the fixed gears sa_A, sa_theta = 1/2, *)
(*           sa_clo = lne_B) has no resident.  For 40 <= k the Q window     *)
(*           keeps 1008*x_k in (1397/2, 2795/4) with |1008*x_k - z| > 1/4   *)
(*           for every integer z, while the n = 3 upper limb forces         *)
(*           |1008*x_k - B_3| < 1/4 at k = max(K,40).  Refutation face:     *)
(*           any resident maps to an element of the empty QltT (1/4) (1/4).*)
(* Dependencies. S01_BaseRing (NatLe), S02_CauchyComplete (QltT/QeqT/       *)
(*           QleT', real_const/_proj), S03_QExp (q_pow), UpReqLn2Irrational *)
(*           (ln2i_x/p2/gsum, mono/x_add/gsum_lt/abs_sub), BeukersIdentity  *)
(*           (bi_qlt_eq), Ln2Bridge (ln2b_line/_pt/le_pt_slack),            *)
(*           SupplyAssembly (sa_A/sa_theta/sa_supply_rem); Stdlib           *)
(*           QArith+Qabs (Qabs_Qminus)/ZArith/Arith/Lia/Extraction.         *)
(* References. Main abl_SupplyRemRefuted_07.v (t0_* family, washed);        *)
(*           Arch_PA_02 :921 (sa_supply_rem face here); PintMono :331       *)
(*           (empty-QltT closing); stdlib Qabs.v :115 (Qabs_Qminus).        *)
(* Constructivity. Every theorem face is Set (QltT/QeqT/NatLe/And); all     *)
(*           proofs end Defined, no Qed in this file, so all faces stay     *)
(*           transparent and extractable.  Prop derivations (Qlt/Qle and    *)
(*           the Z-order case split) appear only inside proof bodies and    *)
(*           cross the face through QltT_to_Qlt/Qlt_to_QltT and the         *)
(*           qeq_imp_qeqT/qeqT_imp_qeq/NatLe_lift(_le) bridges; zero        *)
(*           axioms/admits/classical logic; vm_compute only at the four     *)
(*           concrete numeric pins (n = 3, k = 15).                         *)
(* Build. python3 -I r237_compile.py abl_SupplyRemRefuted_07.v              *)
(*           (rocq c -native-compiler no -q -Q <Set Live root> "").         *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith.
From Stdlib Require Import Arith.Arith Setoid Morphisms Lia Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import UpReqLn2Irrational.
Require Import BeukersIdentity.
Require Import Ln2Bridge.
Require Import SupplyAssembly.

(* ============================================================ *)
(* Section A: the two numeric pins at n = 3 (A_3 = 1008, theta^3 = 1/8)     *)
(* ============================================================ *)

Lemma srr_saA3 : QeqT ((sa_A 3) # 1)%Q (1008 # 1)%Q.
Proof. apply qeq_imp_qeqT. unfold sa_A. vm_compute. reflexivity. Defined.

Lemma srr_theta3 : QeqT (q_pow sa_theta 3) (1 # 8)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma srr_eps8 : QltT 0 (1 # 8)%Q.
Proof. apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia. Defined.

(* ============================================================ *)
(* Section B: the two window pins at k = 15 (x_15 = 31972079/46126080;      *)
(* lower margin 0.19, upper margin 0.0287)                                  *)
(* ============================================================ *)

Lemma srr_x15_lo : QltT (1397 # 2)%Q ((1008 # 1)%Q * ln2i_x 15)%Q.
Proof. apply Qlt_to_QltT. vm_compute. reflexivity. Defined.

Lemma srr_x15_hi :
  QltT ((1008 # 1)%Q * (ln2i_x 15 + Qinv (ln2i_p2 15))%Q)%Q (2795 # 4)%Q.
Proof. apply Qlt_to_QltT. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section C: the window lemma  40 <= k  =>  1008*x_k in (1397/2, 2795/4)   *)
(* ============================================================ *)

Theorem srr_win : forall k : nat, NatLe 40 k ->
  And (QltT (1397 # 2)%Q ((1008 # 1)%Q * ln2i_x k)%Q)
      (QltT ((1008 # 1)%Q * ln2i_x k)%Q (2795 # 4)%Q).
Proof.
  intros k Hk.
  pose proof (NatLe_lift_le 40 k Hk) as Hk'.
  pose proof (ln2i_gsum_lt 15 (k - 15)%nat) as Hg.
  assert (E1 : k = (15 + (k - 15))%nat) by lia.
  pose proof (ln2i_x_add 15%nat (k - 15)%nat) as H1.
  rewrite <- E1 in H1.
  (* H1 : ln2i_x k == ln2i_x 15 + ln2i_gsum 15 (k - 15) *)
  assert (HxltT : QltT (ln2i_x k) (ln2i_x 15 + Qinv (ln2i_p2 15))%Q).
  { apply (bi_qlt_eq (ln2i_x 15 + ln2i_gsum 15 (k - 15))%Q
             (ln2i_x 15 + Qinv (ln2i_p2 15))%Q
             (ln2i_x k) (ln2i_x 15 + Qinv (ln2i_p2 15))%Q).
    - apply Qlt_to_QltT.
      exact (proj2 (Qplus_lt_r (ln2i_gsum 15 (k - 15))
                 (Qinv (ln2i_p2 15)) (ln2i_x 15)) Hg).
    - apply qeq_imp_qeqT. exact (Qeq_sym _ _ H1).
    - apply qeq_imp_qeqT. reflexivity. }
  pose proof (QltT_to_Qlt _ _ HxltT) as Hxlt.
  assert (Hlo : Qlt (1397 # 2)%Q ((1008 # 1)%Q * ln2i_x k)%Q).
  { apply (Qlt_le_trans (1397 # 2)%Q ((1008 # 1)%Q * ln2i_x 15)%Q
             ((1008 # 1)%Q * ln2i_x k)%Q).
    - exact (QltT_to_Qlt _ _ srr_x15_lo).
    - rewrite (Qmult_comm (1008 # 1)%Q (ln2i_x 15)).
      rewrite (Qmult_comm (1008 # 1)%Q (ln2i_x k)).
      apply (Qmult_le_compat_r (ln2i_x 15) (ln2i_x k) (1008 # 1)%Q).
      + apply ln2i_mono. lia.
      + unfold Qle. cbn [Qnum Qden]. lia. }
  assert (Hhi : Qlt ((1008 # 1)%Q * ln2i_x k)%Q (2795 # 4)%Q).
  { apply (Qlt_trans _ ((1008 # 1)%Q
                          * (ln2i_x 15 + Qinv (ln2i_p2 15))%Q)%Q _).
    - rewrite (Qmult_comm (1008 # 1)%Q (ln2i_x k)).
      rewrite (Qmult_comm (1008 # 1)%Q
                (ln2i_x 15 + Qinv (ln2i_p2 15))%Q).
      apply (Qmult_lt_compat_r (ln2i_x k)
               (ln2i_x 15 + Qinv (ln2i_p2 15))%Q (1008 # 1)%Q);
        [unfold Qlt; cbn [Qnum Qden]; lia | exact Hxlt].
    - exact (QltT_to_Qlt _ _ srr_x15_hi). }
  split.
  - apply Qlt_to_QltT. exact Hlo.
  - apply Qlt_to_QltT. exact Hhi.
Defined.

(* ============================================================ *)
(* Section D: the off-integer distance  40 <= k  =>                         *)
(*   |1008*x_k - z| > 1/4 for every integer z (two Z-order branches)        *)
(* ============================================================ *)

Theorem srr_offint : forall k : nat, NatLe 40 k -> forall z : Z,
  QltT (1 # 4)%Q (Qabs ((((1008 # 1)%Q) * ln2i_x k - (z # 1)%Q)%Q)).
Proof.
  intros k Hk z.
  pose proof (NatLe_lift_le 40 k Hk) as Hk'.
  pose proof (QltT_to_Qlt _ _ (fst (srr_win k Hk))) as Hwlo.
  pose proof (QltT_to_Qlt _ _ (snd (srr_win k Hk))) as Hwhi.
  destruct (Z_le_gt_dec z 698%Z) as [Hz | Hz].
  - (* z <= 698: abs takes the positive branch, u - z >= u - 698 > 1/2 > 1/4 *)
    assert (Hface : Qlt (1 # 4)%Q
              (Qabs ((((1008 # 1)%Q) * ln2i_x k - (z # 1)%Q)%Q))).
    { assert (HzQ : Qle ((z # 1)%Q) ((698 # 1)%Q))
        by (unfold Qle; cbn [Qnum Qden]; lia).
      assert (Hpos : Qle ((z # 1)%Q) ((1008 # 1)%Q * ln2i_x k)%Q).
      { apply (Qle_trans (z # 1)%Q (698 # 1)%Q _); [exact HzQ |].
        apply (Qle_trans (698 # 1)%Q (1397 # 2)%Q _).
        - unfold Qle. cbn [Qnum Qden]. lia.
        - apply Qlt_le_weak. exact Hwlo. }
      rewrite (ln2i_abs_sub _ _ Hpos).
      apply (Qlt_trans (1 # 4)%Q (1 # 2)%Q _).
      + unfold Qlt. cbn [Qnum Qden]. lia.
      + assert (Hneg : Qle (Qopp (698 # 1)) (Qopp (z # 1)))
          by (apply (Qopp_le_compat (z # 1) (698 # 1)); exact HzQ).
        assert (H1 : Qlt (((1397 # 2)%Q + Qopp (698 # 1))%Q)
                         (((1008 # 1)%Q * ln2i_x k + Qopp (698 # 1))%Q))
          by (apply (proj2 (Qplus_lt_l (1397 # 2)%Q
                      ((1008 # 1)%Q * ln2i_x k)%Q (Qopp (698 # 1))));
              exact Hwlo).
        assert (H2 : Qle (((1008 # 1)%Q * ln2i_x k + Qopp (698 # 1))%Q)
                         (((1008 # 1)%Q * ln2i_x k + Qopp (z # 1))%Q))
          by (apply (Qplus_le_compat ((1008 # 1)%Q * ln2i_x k)%Q
                      ((1008 # 1)%Q * ln2i_x k)%Q
                      (Qopp (698 # 1)) (Qopp (z # 1)));
              [apply Qle_refl | exact Hneg]).
        assert (Hr : ((1397 # 2)%Q + Qopp (698 # 1))%Q == (1 # 2)%Q)
          by reflexivity.
        rewrite Hr in H1.
        exact (Qlt_le_trans (1 # 2)%Q _ _ H1 H2). }
    apply Qlt_to_QltT. exact Hface.
  - (* z >= 699: abs takes the negative branch, z - u >= z - 2795/4 > 1/4 *)
    assert (Hface : Qlt (1 # 4)%Q
              (Qabs ((((1008 # 1)%Q) * ln2i_x k - (z # 1)%Q)%Q))).
    { assert (Huz : Qle ((1008 # 1)%Q * ln2i_x k)%Q ((z # 1)%Q)).
      { apply (Qle_trans _ (2795 # 4)%Q _).
        - apply Qlt_le_weak. exact Hwhi.
        - apply (Qle_trans (2795 # 4)%Q (699 # 1)%Q _).
          + unfold Qle. cbn [Qnum Qden]. lia.
          + unfold Qle. cbn [Qnum Qden]. lia. }
      rewrite (Qabs_Qminus _ _).
      rewrite (ln2i_abs_sub (z # 1) _ Huz).
      assert (Hbase : Qle ((1 # 4)%Q)
                       (((z # 1)%Q + Qopp ((2795 # 4)%Q))%Q)).
      { apply (Qle_trans (1 # 4)%Q
                 ((699 # 1)%Q + Qopp ((2795 # 4)%Q))%Q _).
        - unfold Qle, Qplus, Qopp. cbn [Qnum Qden]. lia.
        - apply (Qplus_le_compat (699 # 1) (z # 1) (Qopp (2795 # 4))
                   (Qopp (2795 # 4)));
            [unfold Qle; cbn [Qnum Qden]; lia | apply Qle_refl]. }
      assert (Hstrict : Qlt ((z # 1)%Q + Qopp ((2795 # 4)%Q))%Q
                             ((z # 1)%Q + Qopp ((1008 # 1)%Q
                                * ln2i_x k)%Q)%Q).
      { apply (proj2 (Qplus_lt_r (Qopp (2795 # 4))
                 (Qopp ((1008 # 1)%Q * ln2i_x k)) (z # 1))).
        apply (Qopp_lt_compat _ _). exact Hwhi. }
      exact (Qle_lt_trans (1 # 4)%Q _ _ Hbase Hstrict). }
    apply Qlt_to_QltT. exact Hface.
Defined.

(* ============================================================ *)
(* Section E: the refutation face -- every resident of sa_supply_rem        *)
(* yields an element of the explicitly empty type QltT (1/4) (1/4)          *)
(* ============================================================ *)

Theorem srr_absent : forall Hm : sa_supply_rem, QltT (1 # 4)%Q (1 # 4)%Q.
Proof.
  intros [B [Hlow Hup]].
  destruct (ln2b_le_pt_slack (ln2b_line sa_A B 3)
             (real_const (q_pow sa_theta 3)) (Hup 3%nat)
             ((1 # 8)%Q) srr_eps8) as [K HK].
  specialize (HK (Nat.max K 40%nat) (Nat.le_max_l _ _)).
  pose proof (QltT_to_Qlt _ _ HK) as HKq.
  rewrite (qeqT_imp_qeq _ _
             (real_const_proj (q_pow sa_theta 3) (Nat.max K 40))) in HKq.
  rewrite (qeqT_imp_qeq _ _ srr_theta3) in HKq.
  rewrite (qeqT_imp_qeq _ _ (ln2b_line_pt sa_A B 3 (Nat.max K 40))) in HKq.
  rewrite (qeqT_imp_qeq _ _ srr_saA3) in HKq.
  pose proof (srr_offint (Nat.max K 40%nat)
               (NatLe_lift 40 (Nat.max K 40%nat) (Nat.le_max_r K 40))
               (B 3%nat)) as Hdist.
  pose proof (QltT_to_Qlt _ _ Hdist) as Hdistq.
  assert (Hs : ((1 # 8)%Q + (1 # 8)%Q)%Q == (1 # 4)%Q) by reflexivity.
  rewrite Hs in HKq.
  apply Qlt_to_QltT.
  exact (Qlt_trans (1 # 4)%Q
           (Qabs (((1008 # 1)%Q * ln2i_x (Nat.max K 40)
                    - (B 3%nat # 1))%Q))
           (1 # 4)%Q Hdistq HKq).
Defined.

(* ============================================================ *)
(* Section F: extraction recheck and the assumption audit                   *)
(* ============================================================ *)

Separate Extraction srr_absent srr_win srr_offint.
Print Assumptions srr_saA3.
Print Assumptions srr_theta3.
Print Assumptions srr_eps8.
Print Assumptions srr_x15_lo.
Print Assumptions srr_x15_hi.
Print Assumptions srr_win.
Print Assumptions srr_offint.
Print Assumptions srr_absent.
