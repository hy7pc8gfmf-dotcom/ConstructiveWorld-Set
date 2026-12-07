(* ========================================================================= *)
(* Module   : abl_ln2_final                                                  *)
(* Mission.  Final assembly of the ln2 rational-approximation separation     *)
(*   chain: (1) lnt5_uniform_separation, an explicit positive separator      *)
(*   f(v) over the denominators under cm_pade_supply, the Qcompare minimum   *)
(*   of the mid constant (clo_{n0}/2)*inv|A_{n0}| with n0 := 8*floor v and   *)
(*   the closed constant ((1/v-(4/5)^{n0})/2)*inv|A_{n0}|, giving            *)
(*   |u/v - x_k| >= f(v) for all integers u and all k >= K (fork by          *)
(*   Z.eq_dec; the minimum step is new); (2) lnt5_bound_final, the engine    *)
(*   conclusion along cm_pade_of_supply; (3) lnt5_irrational_final and       *)
(*   lnt5_irrational_ireal_face, explicit positive distance to each q        *)
(*   (real_lt face, Set-carried ln2 <> q); ln2b_X and ri_real equal reals.   *)
(* Dependencies. Stdlib QArith/Qabs/Arith/ZArith/Lia; S01_BaseRing;          *)
(*   S02_CauchyComplete (QeqT/QltT/QleT', Real/real_lt/real_eq); S03_QExp;   *)
(*   UpReqLn2Irrational; UpReqIrrationalCriterion; RealIdentity; Ln2Bridge;  *)
(*   chain modules abl_ln2_theta_total, abl_ln2_assembly, abl_ln2_ireal,     *)
(*   abl_ln2_conv_core, abl_ln2_conv_mesh.                                   *)
(* References. Ln2Bridge ln2b_delta_of_supply, the pointwise separation      *)
(*   constant shape specialized here to per-denominator uniform form.        *)
(* Constructivity. Zero axioms, zero admits; statement faces all             *)
(*   Set-carried (sigT/And/QeqT/QltT/QleT'/real_lt/real_eq), no raw-Prop     *)
(*   component inside any carrier; Z.eq_dec forks, Qcompare minimum, no      *)
(*   LPO; Set-face theorems end Defined so the extraction units              *)
(*   lnt5_qmin/lnt5_f/lnt5_uniform_separation/lnt5_irrational_final carry    *)
(*   code; Qed only on the pure-Prop Qle faces lnt5_qmin_le_l,               *)
(*   lnt5_qmin_le_r, lnt5_anchor_f1 (outside extraction units); the only     *)
(*   vm_compute is the concrete pin q_pow (4/5) 1 == 4/5.                    *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   abl_ln2_final.v, chain modules first, single shot.                      *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith ZArith.ZArith Lia.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import UpReqLn2Irrational UpReqIrrationalCriterion RealIdentity Ln2Bridge.
Require Import abl_ln2_theta_total abl_ln2_assembly abl_ln2_ireal
  abl_ln2_conv_core abl_ln2_conv_mesh.

Open Scope nat_scope.

(* ============================================================ *)
(* Section A: binary rational minimum (Qcompare carrier, Set-extractable). *)
(* ============================================================ *)

(* Pick the smaller element by Qcompare: Gt takes b, otherwise a. *)
Definition lnt5_qmin (a b : Q) : Q :=
  match Qcompare a b with
  | Gt => b
  | _ => a
  end.

(* The minimum is below the left element (Prop bridge face). *)
Lemma lnt5_qmin_le_l : forall a b : Q, Qle (lnt5_qmin a b) a.
Proof.
  intros a b. unfold lnt5_qmin.
  destruct (Qcompare a b) eqn:E.
  - apply Qle_refl.
  - apply Qle_refl.
  - apply Qlt_le_weak.
    apply (proj2 (Qlt_alt b a)).
    rewrite <- (Qcompare_antisym a b). rewrite E. reflexivity.
Qed.

(* The minimum is below the right element (Prop bridge face). *)
Lemma lnt5_qmin_le_r : forall a b : Q, Qle (lnt5_qmin a b) b.
Proof.
  intros a b. unfold lnt5_qmin.
  destruct (Qcompare a b) eqn:E.
  - apply (proj2 (Qle_alt a b)). rewrite E. discriminate.
  - apply (proj2 (Qle_alt a b)). rewrite E. discriminate.
  - apply Qle_refl.
Qed.

(* Both elements positive implies the minimum positive. *)
Lemma lnt5_qmin_pos : forall a b : Q, QltT 0 a -> QltT 0 b -> QltT 0 (lnt5_qmin a b).
Proof.
  intros a b Ha Hb. unfold lnt5_qmin. destruct (Qcompare a b).
  - exact Ha.
  - exact Ha.
  - exact Hb.
Defined.

(* ============================================================ *)
(* Section B: explicit separation constants (closed data; the window index *)
(* n0 := 8*floor v is carried by Z.to_nat on the positive denominator).    *)
(* ============================================================ *)

Definition lnt5_n0 (v : positive) : nat := 8 * Z.to_nat (Z.pos v).

(* Mid constant: (clo at n0)/2 times the inverse of the absolute numerator. *)
Definition lnt5_c1 (clo : nat -> Q) (v : positive) : Q :=
  ((clo (lnt5_n0 v)) * (1 # 2)%Q) * Qinv (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q).

(* Other constant: ((1/v - (4/5)^{n0})/2) times the same inverse, fully closed. *)
Definition lnt5_c2 (v : positive) : Q :=
  (((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q)
    * Qinv (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q).

(* Per-denominator separator: the minimum of the two constants. *)
Definition lnt5_f (clo : nat -> Q) (v : positive) : Q :=
  lnt5_qmin (lnt5_c1 clo v) (lnt5_c2 v).

(* Mid constant positive: clo positivity (supply leg) and |A| positivity. *)
Lemma lnt5_c1_pos : forall (clo : nat -> Q) (v : positive),
  (forall n : nat, QltT 0 (clo n)) -> QltT 0 (lnt5_c1 clo v).
Proof.
  intros clo v Hclo. unfold lnt5_c1.
  apply qmult_ltT_0_compat.
  - apply qmult_ltT_0_compat.
    + apply (Hclo (lnt5_n0 v)).
    + apply Qlt_to_QltT. unfold Qlt. cbn. lia.
  - apply Qlt_to_QltT. apply Qinv_lt_0_compat.
    exact (QltT_to_Qlt _ _ (cm_A_pos (lnt5_n0 v))).
Defined.

(* Other constant positive: the band window (4/5) below 1/v at n0
   (conv_core) and |A| positivity. *)
Lemma lnt5_c2_pos : forall v : positive, QltT 0 (lnt5_c2 v).
Proof.
  intro v. unfold lnt5_c2.
  apply qmult_ltT_0_compat.
  - apply qmult_ltT_0_compat.
    + apply Qlt_to_QltT. apply lic_qlt_0_minus.
      apply QltT_to_Qlt. exact (cc_band_v v).
    + apply Qlt_to_QltT. unfold Qlt. cbn. lia.
  - apply Qlt_to_QltT. apply Qinv_lt_0_compat.
    exact (QltT_to_Qlt _ _ (cm_A_pos (lnt5_n0 v))).
Defined.

(* ============================================================ *)
(* Section C: the ratio pin and the supply repack.                         *)
(* ============================================================ *)

(* The ratio is below one: the theta-budget piece at n = 1 (the power at
   exponent 1 reduces to 4/5 by the concrete numeric pin). *)
Theorem lnt5_theta_lt1 : QltT (4 # 5)%Q (1 # 1)%Q.
Proof.
  pose proof (lnt4_theta_budget_lt 1%nat (le_n 1)) as Hb.
  apply Qlt_to_QltT.
  assert (Heq : q_pow (4 # 5)%Q 1 == (4 # 5)%Q) by (vm_compute; reflexivity).
  rewrite <- Heq. exact (QltT_to_Qlt _ _ Hb).
Defined.

(* Supply repack: the pool-face supply type (A/B/theta fixed to the
   canonical data) folds into the generic five-leg supply interface
   (A := lna_Amod, B := lna_Bmod, theta := 4/5, all legs matched). *)
Theorem lnt5_pade_repack : cm_pade_supply -> ln2i_pade_supply.
Proof.
  intros [clo [Hth1 [HA [Hclo [Hlo Hup]]]]].
  exists lna_Amod. exists lna_Bmod. exists clo. exists (4 # 5)%Q.
  split.
  - exact Hth1.
  - split.
    + exact HA.
    + split.
      * exact Hclo.
      * split.
        -- exact Hlo.
        -- exact Hup.
Defined.

(* ============================================================ *)
(* Section D: the per-denominator uniform separation main theorem.         *)
(* ============================================================ *)

(* Under the supply interface there is a separator f depending only on the
   denominator v such that |u/v - x_k| >= f(v) for all integers u and all
   k >= K.  At n0 := 8*floor v the proof forks on whether the integer
   determinant u*A_n0 - v*B_n0 vanishes (Z.eq_dec, no LPO): the hit
   branch combines the eventual slack form of the lower limb with the hit
   identity for the mid constant; the miss branch runs the triangle
   inequality chain with the band window for the closed constant; the
   Qcompare minimum folds the two constants into one function f. *)
Theorem lnt5_uniform_separation : forall (Hs : cm_pade_supply),
  sigT (fun f : positive -> Q =>
    And (forall v : positive, QltT 0 (f v))
      (forall (u : Z) (v : positive),
        sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
          QleT' (f v) (Qabs (((u # v)%Q - ln2i_x k)%Q))))).
Proof.
  intros [clo [Hth1 [HA [Hclo [Hlo Hup]]]]].
  exists (lnt5_f clo). split.
  - intro v. apply lnt5_qmin_pos.
    + apply (lnt5_c1_pos clo v Hclo).
    + apply lnt5_c2_pos.
  - intros u v.
    destruct (Z.eq_dec (u * lna_Amod (lnt5_n0 v))
                        (Z.pos v * lna_Bmod (lnt5_n0 v))) as [Hhit | Hmiss].
    + (* Hit branch: u/v is a zero of A_n0*X - B_n0. *)
      assert (HhitQ : (((lna_Amod (lnt5_n0 v)) # 1)%Q * ((u # v)%Q)
                        - ((lna_Bmod (lnt5_n0 v)) # 1)%Q)%Q == 0%Q).
      { rewrite (qeqT_imp_qeq _ _
                  (ln2b_line_q (lna_Amod (lnt5_n0 v)) (lna_Bmod (lnt5_n0 v)) u v)).
        rewrite Hhit.
        unfold Qeq. cbn [Qnum Qden Pos.mul]. lia. }
      assert (HepsN : QltT 0 ((clo (lnt5_n0 v)) * (1 # 2)%Q)%Q).
      { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
        - apply QltT_to_Qlt. apply (Hclo (lnt5_n0 v)).
        - unfold Qlt. cbn. lia. }
      destruct (ln2b_le_pt_slack (real_const (clo (lnt5_n0 v)))
                  (ln2b_line lna_Amod lna_Bmod (lnt5_n0 v)) (Hlo (lnt5_n0 v))
                  ((clo (lnt5_n0 v)) * (1 # 2)%Q)%Q HepsN) as [Kl HKl].
      exists Kl. intros k Hk.
      pose proof (HKl k Hk) as HKlq0.
      pose proof (QltT_to_Qlt _ _ HKlq0) as HKlq.
      rewrite (qeqT_imp_qeq _ _ (real_const_proj (clo (lnt5_n0 v)) k)) in HKlq.
      pose proof (ln2b_half_lt (clo (lnt5_n0 v))
                    (projT1 (ln2b_line lna_Amod lna_Bmod (lnt5_n0 v)) k) HKlq)
        as HlowkT.
      pose proof (QltT_to_Qlt _ _ HlowkT) as Hlowk.
      rewrite (qeqT_imp_qeq _ _
                 (ln2b_line_pt lna_Amod lna_Bmod (lnt5_n0 v) k)) in Hlowk.
      rewrite (qeqT_imp_qeq _ _
                 (ln2b_hit_line (lna_Amod (lnt5_n0 v)) (lna_Bmod (lnt5_n0 v))
                    ((u # v)%Q) k HhitQ)) in Hlowk.
      apply Qle_to_QleT'.
      apply Qlt_le_weak.
      apply (Qle_lt_trans (lnt5_f clo v) (lnt5_c1 clo v)
               (Qabs (((u # v)%Q - ln2i_x k)%Q))).
      * apply lnt5_qmin_le_l.
      * rewrite (Qabs_Qminus (u # v)%Q (ln2i_x k)).
        apply QltT_to_Qlt.
        apply (ln2b_div_lt_of ((clo (lnt5_n0 v)) * (1 # 2)%Q)
                 (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q)
                 (Qabs ((ln2i_x k - (u # v)%Q)%Q))).
        -- exact (HA (lnt5_n0 v)).
        -- exact Hlowk.
    + (* Miss branch: the integer determinant is nonzero; triangle chain. *)
      assert (Hw0 : (u * lna_Amod (lnt5_n0 v)
                     - Z.pos v * lna_Bmod (lnt5_n0 v))%Z <> 0%Z)
        by (intro E; apply Hmiss; lia).
      assert (Hbook : (((lna_Amod (lnt5_n0 v)) # 1)%Q * ((u # v)%Q)
                        - ((lna_Bmod (lnt5_n0 v)) # 1)%Q)%Q
                      == ((u * lna_Amod (lnt5_n0 v)
                           - Z.pos v * lna_Bmod (lnt5_n0 v)) # v)%Q)
        by (apply qeqT_imp_qeq; apply ln2b_line_q).
      assert (Hdelta0 : QltT 0 (((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v))
                                 * (1 # 2)%Q)%Q).
      { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
        - apply lic_qlt_0_minus. apply QltT_to_Qlt. exact (cc_band_v v).
        - unfold Qlt. cbn. lia. }
      destruct (ln2b_le_pt_slack (ln2b_line lna_Amod lna_Bmod (lnt5_n0 v))
                  (real_const (q_pow (4 # 5)%Q (lnt5_n0 v))) (Hup (lnt5_n0 v))
                  (((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q)%Q
                  Hdelta0) as [Ku HKu].
      exists Ku. intros k Hk.
      pose proof (HKu k Hk) as HKuq0.
      pose proof (QltT_to_Qlt _ _ HKuq0) as HKuq.
      rewrite (qeqT_imp_qeq _ _
                 (real_const_proj (q_pow (4 # 5)%Q (lnt5_n0 v)) k)) in HKuq.
      assert (Hmid : (q_pow (4 # 5)%Q (lnt5_n0 v)
                       + ((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q)%Q
                     == ((1 # v)%Q
                         - ((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q)%Q)
        by ring.
      rewrite Hmid in HKuq.
      assert (Hsplit : (((lna_Amod (lnt5_n0 v)) # 1)%Q * ((u # v)%Q)
                         - ((lna_Bmod (lnt5_n0 v)) # 1)%Q)%Q
                       == (((lna_Amod (lnt5_n0 v)) # 1)%Q
                           * ((u # v)%Q - ln2i_x k)%Q
                           + (((lna_Amod (lnt5_n0 v)) # 1)%Q * ln2i_x k
                              - ((lna_Bmod (lnt5_n0 v)) # 1)%Q))%Q)
        by ring.
      assert (Hleg1 : Qle (Qabs ((u * lna_Amod (lnt5_n0 v)
                                  - Z.pos v * lna_Bmod (lnt5_n0 v)) # v)%Q)
                        (Qabs (((lna_Amod (lnt5_n0 v)) # 1)%Q * ((u # v)%Q)
                               - ((lna_Bmod (lnt5_n0 v)) # 1)%Q))).
      { apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
        apply Qeq_sym. apply Qabs_wd. exact Hbook. }
      assert (Hleg2 : Qle (Qabs (((lna_Amod (lnt5_n0 v)) # 1)%Q * ((u # v)%Q)
                                  - ((lna_Bmod (lnt5_n0 v)) # 1)%Q))
                        (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                         * Qabs (((u # v)%Q - ln2i_x k)%Q)
                         + projT1 (ln2b_line lna_Amod lna_Bmod (lnt5_n0 v)) k)%Q).
      { assert (Hleg2a : Qle (Qabs (((lna_Amod (lnt5_n0 v)) # 1)%Q * ((u # v)%Q)
                                      - ((lna_Bmod (lnt5_n0 v)) # 1)%Q))
                              (Qabs (((lna_Amod (lnt5_n0 v)) # 1)%Q
                                     * ((u # v)%Q - ln2i_x k)%Q
                                     + (((lna_Amod (lnt5_n0 v)) # 1)%Q * ln2i_x k
                                        - ((lna_Bmod (lnt5_n0 v)) # 1)%Q)))).
        { apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
          apply Qabs_wd. exact Hsplit. }
        pose proof (Qabs_triangle (((lna_Amod (lnt5_n0 v)) # 1)%Q
                                     * ((u # v)%Q - ln2i_x k)%Q)
                      (((lna_Amod (lnt5_n0 v)) # 1)%Q * ln2i_x k
                       - ((lna_Bmod (lnt5_n0 v)) # 1)%Q)) as HT.
        assert (HE : (Qabs (((lna_Amod (lnt5_n0 v)) # 1)%Q
                              * ((u # v)%Q - ln2i_x k)%Q)
                      + Qabs (((lna_Amod (lnt5_n0 v)) # 1)%Q * ln2i_x k
                              - ((lna_Bmod (lnt5_n0 v)) # 1)%Q))%Q
                     == (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                         * Qabs (((u # v)%Q - ln2i_x k)%Q)
                         + projT1 (ln2b_line lna_Amod lna_Bmod (lnt5_n0 v)) k)%Q).
        { rewrite Qabs_Qmult.
          rewrite <- (qeqT_imp_qeq _ _
                        (ln2b_line_pt lna_Amod lna_Bmod (lnt5_n0 v) k)).
          reflexivity. }
        pose proof (Qle_trans _ _ _ HT
                      (QleT'_to_Qle _ _
                         (qeq_le _ _ (qeq_imp_qeqT _ _ HE)))) as Hcomb.
        exact (Qle_trans _ _ _ Hleg2a Hcomb).
      }
      pose proof (Qle_trans _ _ _ Hleg1 Hleg2) as Htri.
      assert (Hge : Qle (1 # v)%Q
                      (Qabs ((u * lna_Amod (lnt5_n0 v)
                              - Z.pos v * lna_Bmod (lnt5_n0 v)) # v)%Q)).
      { unfold Qle, Qabs. cbn [Qnum Qden]. nia. }
      pose proof (Qle_trans _ _ _ Hge Htri) as Hchain2.
      assert (Hchain3 : Qlt (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                              * Qabs (((u # v)%Q - ln2i_x k)%Q)
                              + projT1 (ln2b_line lna_Amod lna_Bmod (lnt5_n0 v)) k)%Q
                              (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                               * Qabs (((u # v)%Q - ln2i_x k)%Q)
                               + ((1 # v)%Q - ((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v))
                                   * (1 # 2)%Q))%Q)
        by (apply (lic_qlt_add_l (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                                    * Qabs (((u # v)%Q - ln2i_x k)%Q)));
            exact HKuq).
      assert (Hpre : Qlt (1 # v)%Q
                       (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                        * Qabs (((u # v)%Q - ln2i_x k)%Q)
                        + ((1 # v)%Q - ((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v))
                            * (1 # 2)%Q))%Q).
      { apply (Qle_lt_trans (1 # v)%Q
                 (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                  * Qabs (((u # v)%Q - ln2i_x k)%Q)
                  + projT1 (ln2b_line lna_Amod lna_Bmod (lnt5_n0 v)) k)%Q).
        - exact Hchain2.
        - exact Hchain3. }
      assert (Hchain : Qlt (((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q)
                         (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                          * Qabs (((u # v)%Q - ln2i_x k)%Q))).
      { pose proof (proj1 (Qlt_minus_iff (1 # v)%Q
                             (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                              * Qabs (((u # v)%Q - ln2i_x k)%Q)
                              + ((1 # v)%Q - ((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v))
                                  * (1 # 2)%Q))%Q) Hpre) as Hm.
        assert (Hring : ((Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                           * Qabs (((u # v)%Q - ln2i_x k)%Q)
                           + ((1 # v)%Q - ((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v))
                               * (1 # 2)%Q))%Q
                          - (1 # v)%Q)%Q
                        == (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                            * Qabs (((u # v)%Q - ln2i_x k)%Q)
                            - ((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q)%Q)
          by ring.
        rewrite Hring in Hm.
        assert (Hring2 : ((((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q)
                            + (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                               * Qabs (((u # v)%Q - ln2i_x k)%Q)
                               - ((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q))%Q
                         == (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                             * Qabs (((u # v)%Q - ln2i_x k)%Q)))
          by ring.
        apply (lic_qlt_comp_r
                 _ (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q
                    * Qabs (((u # v)%Q - ln2i_x k)%Q))
                 (((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q)
                 Hring2 (lic_qlt_lt_add_r _ _ Hm)).
      }
      apply Qle_to_QleT'.
      apply Qlt_le_weak.
      apply (Qle_lt_trans (lnt5_f clo v) (lnt5_c2 v)
               (Qabs (((u # v)%Q - ln2i_x k)%Q))).
      * apply lnt5_qmin_le_r.
      * apply QltT_to_Qlt.
        apply (ln2b_div_lt_of (((1 # v)%Q - q_pow (4 # 5)%Q (lnt5_n0 v)) * (1 # 2)%Q)
                 (Qabs ((lna_Amod (lnt5_n0 v)) # 1)%Q)
                 (Qabs (((u # v)%Q - ln2i_x k)%Q))).
        -- exact (HA (lnt5_n0 v)).
        -- exact Hchain.
Defined.

(* ============================================================ *)
(* Section E: the separation engine conclusion along the supply projection. *)
(* ============================================================ *)

(* Engine face: through the supply projection (five legs folded to three)
   the separation engine conclusion follows directly: for every rational
   u/v an explicit positive constant c and an index K with
   c <= |u/v - x_k| for all k >= K. *)
Theorem lnt5_bound_final : forall (Hs : cm_pade_supply) (u : Z) (v : positive),
  sigT (fun c : Q => And (QltT 0 c)
    (sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
      QleT' c (Qabs (((u # v)%Q - ln2i_x k)%Q))))).
Proof.
  intros Hs u v. exact (cm_bound (cm_pade_of_supply Hs) u v).
Defined.

(* ============================================================ *)
(* Section F: the irrationality end form and the Cauchy-limit name identity. *)
(* ============================================================ *)

(* Irrationality end form (supply-conditioned): for each rational q an
   explicit positive distance, i.e. the Set-carried statement form of
   ln2 <> q carried by the real_lt face. *)
Theorem lnt5_irrational_final : forall (Hs : cm_pade_supply) (q : Q),
  sigT (fun c : Q => And (QltT 0 c)
    (real_lt (real_const c) (real_metric ln2b_X (real_const q)))).
Proof.
  intros Hs q. exact (ln2b_irrational_from_supply (lnt5_pade_repack Hs) q).
Defined.

(* The two Cauchy-limit names of ln2 read pointwise the same, hence
   realize the same real. *)
Lemma lnt5_carrier_dock : real_eq ln2b_X ri_real.
Proof.
  apply real_eq_of_zero_diff. intro k.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (ln2b_X_proj k)). rewrite ri_real_proj.
  ring.
Defined.

(* Line-object identity: the line over the supply legs and the canonical
   line over ri_real read pointwise the same. *)
Lemma lnt5_line_carrier_dock : forall n : nat,
  real_eq (ln2b_line lna_Amod lna_Bmod n)
          (real_abs (real_plus (real_mult (real_const (lnr_lA n)) ri_real)
                               (real_opp (real_const (lnr_lB n))))).
Proof.
  intro n. apply real_eq_of_zero_diff. intro k.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (ln2b_line_pt lna_Amod lna_Bmod n k)),
          (qeqT_imp_qeq _ _ (real_abs_proj _ k)),
          (qeqT_imp_qeq _ _ (real_plus_proj _ _ k)),
          (qeqT_imp_qeq _ _ (real_mult_proj _ _ k)),
          (qeqT_imp_qeq _ _ (real_opp_proj _ k)),
          (qeqT_imp_qeq _ _ (real_const_proj _ k)),
          (qeqT_imp_qeq _ _ (real_const_proj _ k)),
          ri_real_proj.
  assert (HE : Qabs ((lnr_lA n * ln2i_x k + -(lnr_lB n))%Q)
             == Qabs (((lna_Amod n) # 1)%Q * ln2i_x k
                      - ((lna_Bmod n) # 1)%Q)).
  { apply Qabs_wd.
    rewrite (qeqT_imp_qeq _ _ (lna_lA_z n)).
    rewrite (qeqT_imp_qeq _ _ (lna_lB_z n)).
    ring. }
  rewrite HE. ring.
Defined.

(* The ri_real-face transcription of the irrationality end form: the same
   separation constant works over the other Cauchy-limit name. *)
Theorem lnt5_irrational_ireal_face : forall (Hs : cm_pade_supply) (q : Q),
  sigT (fun c : Q => And (QltT 0 c)
    (real_lt (real_const c) (real_metric ri_real (real_const q)))).
Proof.
  intros Hs q. destruct (lnt5_irrational_final Hs q) as [c [Hc0 Hlt]].
  exists c. split.
  - exact Hc0.
  - destruct Hlt as [eps [Heps0 [N HN]]].
    exists eps. split.
    + exact Heps0.
    + exists N. intros n Hn. exact (HN n Hn).
Defined.

(* ============================================================ *)
(* Section G: numeric anchors.                                             *)
(* ============================================================ *)

(* Band anchor: at v = 2 the window (4/5) at exponent 16 is below 1/2
   (conv_core instance). *)
Theorem lnt5_anchor_band2 : QltT (q_pow (4 # 5)%Q (lnt5_n0 2%positive))
                                 ((1 # 2)%Q).
Proof. exact (cc_band_v 2%positive). Defined.

(* Other-constant positivity anchor (v = 1 instance). *)
Theorem lnt5_anchor_c2_1 : QltT 0 (lnt5_c2 1%positive).
Proof. exact (lnt5_c2_pos 1%positive). Defined.

(* Minimum anchor: f(v) is the minimum of the two constants, so at v = 1
   it does not exceed the closed constant (Prop bridge face). *)
Theorem lnt5_anchor_f1 : forall clo : nat -> Q,
  Qle (lnt5_f clo 1%positive) (lnt5_c2 1%positive).
Proof. intro clo. apply lnt5_qmin_le_r. Qed.

(* ============================================================ *)
(* Extraction and assumption audit (closedness recheck).                   *)
(* ============================================================ *)

Separate Extraction lnt5_qmin lnt5_f lnt5_uniform_separation
  lnt5_irrational_final.

Print Assumptions lnt5_qmin_le_l.
Print Assumptions lnt5_qmin_le_r.
Print Assumptions lnt5_qmin_pos.
Print Assumptions lnt5_theta_lt1.
Print Assumptions lnt5_c1_pos.
Print Assumptions lnt5_c2_pos.
Print Assumptions lnt5_pade_repack.
Print Assumptions lnt5_uniform_separation.
Print Assumptions lnt5_bound_final.
Print Assumptions lnt5_irrational_final.
Print Assumptions lnt5_carrier_dock.
Print Assumptions lnt5_line_carrier_dock.
Print Assumptions lnt5_irrational_ireal_face.
Print Assumptions lnt5_anchor_band2.
Print Assumptions lnt5_anchor_c2_1.
Print Assumptions lnt5_anchor_f1.
