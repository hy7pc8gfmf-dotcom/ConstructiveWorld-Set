(* ========================================================================= *)
(* Mission. Quantitative torus shadowing spine for the digit-stream        *)
(*   normality pipeline: the ShadowingModulus carrier, the linear adapter, *)
(*   the delta = eps/4 closed modulus shadow_modulus_N0, the transfer      *)
(*   theorem shadowing_preserves_equidist, and the corollary               *)
(*   shadowed_orbit_implies_normal.                                        *)
(* Dependencies. Rocq Stdlib (Bool PArith NArith ZArith QArith Qpower      *)
(*   Qabs Qround Qminmax Lia Lqa) plus C0_SetOrderQ, C0_DigitStream,       *)
(*   C0_EquidistNormal.                                                    *)
(* References. Architecture specification, section 2.1, block V-C0-3.           *)
(* Constructivity. Premise-free; zero Prop statement faces; monadic        *)
(*   BoolEq reflection carriers; sigT witnesses over N only; every        *)
(*   definition and proof ends in Defined.                                 *)
(* Build. coqc -native-compiler no -bytecode-compiler yes                  *)
(*   -Q <sandbox> "" C0_Shadowing.v                                        *)
(* ========================================================================= *)
From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Qminmax Lia Lqa.
Require Import C0_ShadowKit.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import C0_EquidistNormal.
(* ------------------------------------------------------------------------ *)
(* Section 3. The canonical shadowing carrier and the closed modulus.       *)
(* ------------------------------------------------------------------------ *)

Record ShadowingModulus (x y : N -> Q) : Set := mkShadowingModulus {
  sm_cut   : Q -> N;
  sm_bound : forall (delta : Q), QltS 0 delta ->
    forall (n : N), NleS (sm_cut delta) n ->
      QleS (Qdist_torus (x n) (y n)) delta
}.

Definition linear_to_torus_shadowing (x y : N -> Q) (cut : Q -> N)
  (Hlin : forall (delta : Q), QltS 0 delta ->
    forall (n : N), NleS (cut delta) n -> QleS (Qabs (x n - y n)) delta)
  : ShadowingModulus x y.
Proof. refine (mkShadowingModulus x y cut _).
  intros delta Hd n Hn. hyp_Qle (Hlin delta Hd n Hn) Pab.
  apply QleS_trans with (Qabs (x n - y n)).
  - apply Qdist_torus_le_abs.
  - apply Qle_QleS. exact Pab. Defined.

Definition shadow_modulus_N0 (em_x : Q -> N) (sm_xy : Q -> N) (eps : Q) : N :=
  if Qle_bool 1 eps then 1%N
  else N.max 1%N (N.max (em_x ((1 # 8) * eps))
                        (Qceil_ratio_N (sm_xy ((1 # 4) * eps)) eps)).

(* ------------------------------------------------------------------------ *)
(* Section 5. The closed modulus and the equidistribution transfer.         *)
(* ------------------------------------------------------------------------ *)

Lemma qplus_le_cancel_r : forall x y z : Q, (y + z <= x + z)%Q -> (y <= x)%Q.
Proof. intros x y z H. unfold Qle, Qplus in H. cbn [Qnum Qden] in H.
  unfold Qle. cbn [Qnum Qden].
  assert (Hdz : (0 < Z.pos (Qden z))%Z) by apply Pos2Z.is_pos.
  assert (Hdx : (0 < Z.pos (Qden x))%Z) by apply Pos2Z.is_pos.
  assert (Hdy : (0 < Z.pos (Qden y))%Z) by apply Pos2Z.is_pos.
  nia. Defined.

Lemma qplus_lt_compat_r : forall x y z : Q, (x < y)%Q -> (x + z < y + z)%Q.
Proof. intros x y z H.
  destruct (Qlt_le_dec (x + z) (y + z)) as [Hdone | Hge].
  - exact Hdone.
  - exfalso. apply Qlt_not_le in H.
    apply H. apply (qplus_le_cancel_r x y z Hge). Defined.

Lemma qltS_of_prop : forall x y : Q, (x < y)%Q -> QltS x y.
Proof. intros x y H. unfold QltS.
  destruct (Qle_bool y x) eqn:E; [| exact (booleq_refl true)].
  exfalso. apply Qle_bool_iff in E. lra. Defined.

Lemma qdiv_ge0 : forall X Z : Q, (0 < Z)%Q -> (0 <= X)%Q -> (0 <= X / Z)%Q.
Proof. intros X Z Hp Hx. pose proof (Qinv_lt_0_compat Z Hp) as Hi.
  pose proof (Qmult_le_0_compat X (/ Z) Hx (Qlt_le_weak _ _ Hi)) as H.
  change (X / Z) with (X * / Z). exact H. Defined.

Lemma qeq_minus_l : forall x y z : Q, (x == y)%Q -> ((x - z) == (y - z))%Q.
Proof. intros x y z H. rewrite H. reflexivity. Defined.

Lemma qmul_ge_div : forall W X Z : Q, (0 < Z)%Q -> (W * Z <= X)%Q -> (W <= X / Z)%Q.
Proof. intros W X Z Hp H. assert (Hnz : (~ Z == 0)%Q) by (intro Hc; exfalso; lra).
  assert (Hp2 : (0 <= / Z)%Q).
  { apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hp. }
  pose proof (Qmult_le_compat_r (W * Z) X (/ Z) H Hp2) as H2.
  assert (Hr : ((W * Z) * / Z == W)%Q).
  { rewrite <- (Qmult_assoc W Z (/ Z)), (Qmult_inv_r Z Hnz), Qmult_1_r. reflexivity. }
  rewrite Hr in H2. change (W <= X / Z) with (W <= X * / Z). exact H2. Defined.

Lemma injN_le : forall a b : N, (a <= b)%N ->
  (inject_Z (Z.of_N a) <= inject_Z (Z.of_N b))%Q.
Proof. intros a b H. pose proof (ZofN_le a b (Nle_le_NleS a b H)) as Hzz. hyp_Zle Hzz Hzzp.
  unfold Qle, inject_Z. cbn [Qnum Qden]. lia. Defined.

Lemma ratio_le_one : forall (u : N -> Q) (N0 : N) (t : Q), (1 <= N0)%N ->
  NleS (count_lt u N0 t) N0 ->
  QleS (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0)) 1.
Proof. intros u N0 t HN0 Hle.
  assert (Pn0 : (0 < inject_Z (Z.of_N N0))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  hyp_Nle Hle Hlep.
  assert (H1 : (inject_Z (Z.of_N (count_lt u N0 t))
              <= (1 # 1) * inject_Z (Z.of_N N0))%Q).
  { exact (Qle_trans _ _ _ (injN_le _ _ Hlep)
      (qeq_le_r _ _ (Qeq_sym _ _ (Qmult_1_l (inject_Z (Z.of_N N0)))))). }
  apply Qle_QleS. exact (qmul_le_div _ _ _ Pn0 H1). Defined.

Lemma qminus_le_mono_r : forall w b z : Q, (w <= b)%Q -> ((z - b) <= (z - w))%Q.
Proof. intros w b z H. pose proof (Qopp_le_compat w b H) as H1.
  exact (Qplus_le_compat z z (- b) (- w) (Qle_refl z) H1). Defined.

Lemma ceil4_ratio : forall (M Z : N) (eps : Q), QltS 0 eps -> (1 <= Z)%N ->
  NleS (Qceil_ratio_N M eps) Z ->
  QleS (inject_Z (Z.of_N M) / inject_Z (Z.of_N Z)) ((1 # 4) * eps).
Proof. intros M Z eps Heps HZ Hq. hyp_Qlt Heps Peps.
  assert (Pn0 : (0 < inject_Z (Z.of_N Z))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  pose proof (Qceil_ratio_N_spec M eps Heps) as Ps. hyp_Qle Ps Psle.
  assert (Pw : (0 <= (1 # 4) * eps)%Q) by (apply Qlt_le_weak; lra).
  assert (Pw4 : (0 <= (1 # 4))%Q) by lra.
  pose proof (Qmult_le_compat_r ((4 # 1) * inject_Z (Z.of_N M))
    (inject_Z (Z.of_N (Qceil_ratio_N M eps)) * eps) (1 # 4) Psle Pw4) as Hm4.
  assert (Hr4 : (((4 # 1) * inject_Z (Z.of_N M)) * (1 # 4)
               == inject_Z (Z.of_N M))%Q) by ring.
  assert (Hc1 : (inject_Z (Z.of_N M)
              <= inject_Z (Z.of_N (Qceil_ratio_N M eps)) * eps * (1 # 4))%Q).
  { exact (Qle_trans _ _ _ (qeq_le_r _ _ (Qeq_sym _ _ Hr4)) Hm4). }
  assert (Hc2 : (inject_Z (Z.of_N (Qceil_ratio_N M eps)) * eps * (1 # 4)
              == inject_Z (Z.of_N (Qceil_ratio_N M eps)) * ((1 # 4) * eps))%Q) by ring.
  assert (Hc3 : (inject_Z (Z.of_N (Qceil_ratio_N M eps)) * ((1 # 4) * eps)
              <= inject_Z (Z.of_N Z) * ((1 # 4) * eps))%Q).
  { hyp_Nle Hq Hqp.
    exact (Qmult_le_compat_r (inject_Z (Z.of_N (Qceil_ratio_N M eps)))
      (inject_Z (Z.of_N Z)) ((1 # 4) * eps) (injN_le _ _ Hqp) Pw). }
  assert (Hcomm : (inject_Z (Z.of_N Z) * ((1 # 4) * eps)
                == ((1 # 4) * eps) * inject_Z (Z.of_N Z))%Q) by ring.
  assert (Hbig : (inject_Z (Z.of_N M) <= ((1 # 4) * eps) * inject_Z (Z.of_N Z))%Q).
  { exact (Qle_trans _ _ _ Hc1 (Qle_trans _ _ _ (qeq_le_r _ _ Hc2)
      (Qle_trans _ _ _ Hc3 (qeq_le_r _ _ Hcomm)))). }
  apply Qle_QleS. exact (qmul_le_div _ _ _ Pn0 Hbig). Defined.

Theorem shadowing_preserves_equidist : forall (x y : N -> Q),
  QOrbitOk x -> QOrbitOk y ->
  EquidistModulus x -> ShadowingModulus x y ->
  EquidistModulus y.
Proof. intros x y Hx Hy Ex Sxy.
  refine (mkEquidistModulus y (shadow_modulus_N0 (em_mod x Ex) (sm_cut x y Sxy)) _ _).
  - intros eps Heps. unfold shadow_modulus_N0.
    destruct (Qle_bool 1 eps); apply Nle_le_NleS; lia.
  - intros eps Heps N0 HN0 t Ht0 Ht1.
    hyp_Qlt Heps Peps. hyp_Qle Ht0 Pt0. hyp_Qle Ht1 Pt1.
    unfold shadow_modulus_N0 in HN0.
    destruct (Qle_bool 1 eps) eqn:E1.
    + cbn in HN0. hyp_Nle HN0 Hn01.
      assert (Pn0 : (0 < inject_Z (Z.of_N N0))%Q)
        by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
      assert (Pn0S : QltS 0 (inject_Z (Z.of_N N0))) by (apply qltS_of_prop; exact Pn0).
      injZ_nonneg (count_lt y N0 t) Hc0. hyp_Qle Hc0 Hc0p.
      apply Qle_bool_iff in E1.
      assert (Hle : NleS (count_lt y N0 t) N0).
      { change (count_lt y N0 t) with
          (peano_count (fun k => negb (Qle_bool t (y k))) N0). apply pc_le_N0. }
      pose proof (ratio_le_one y N0 t Hn01 Hle) as Hr1. hyp_Qle Hr1 Hr1p.
      pose proof (qdiv_ge0 (inject_Z (Z.of_N (count_lt y N0 t)))
        (inject_Z (Z.of_N N0)) Pn0 Hc0p) as Hr0.
      apply Qle_QleS. apply (proj2 (Qabs_Qle_condition _ eps)). split; lra.
    + pose proof (qle_false_lt 1 eps E1) as PepsLt.
      cbn in HN0. hyp_Nle HN0 HN0p.
      assert (He1m : NleS (em_mod x Ex ((1 # 8) * eps)) N0) by (apply Nle_le_NleS; lia).
      assert (Hqc : NleS (Qceil_ratio_N (sm_cut x y Sxy ((1 # 4) * eps)) eps) N0)
        by (apply Nle_le_NleS; lia).
      assert (Hn01 : NleS 1%N N0) by (apply Nle_le_NleS; lia).
      assert (Pn0 : (0 < inject_Z (Z.of_N N0))%Q)
        by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
      assert (Pn0S : QltS 0 (inject_Z (Z.of_N N0))) by (apply qltS_of_prop; exact Pn0).
      assert (Pd : (0 < (1 # 4) * eps)%Q) by lra.
      assert (Pe8 : (0 < (1 # 8) * eps)%Q) by lra.
      assert (HdS : QltS 0 ((1 # 4) * eps)) by (apply qltS_of_prop; exact Pd).
      assert (He1S : QltS 0 ((1 # 8) * eps)) by (apply qltS_of_prop; exact Pe8).
      hyp_Nle Hn01 Hn01p.
      pose proof (ceil4_ratio (sm_cut x y Sxy ((1 # 4) * eps)) N0 eps Heps Hn01p Hqc)
        as Hcr. hyp_Qle Hcr Hcrp.
      pose proof (qdiv_le_l (inject_Z (Z.of_N (sm_cut x y Sxy ((1 # 4) * eps))))
        ((1 # 4) * eps) (inject_Z (Z.of_N N0)) Pn0 Hcrp) as HMS.
      assert (Hle : NleS (count_lt y N0 t) N0).
      { change (count_lt y N0 t) with
          (peano_count (fun k => negb (Qle_bool t (y k))) N0). apply pc_le_N0. }
      injZ_nonneg (count_lt y N0 t) Hc0. hyp_Qle Hc0 Hc0p.
      assert (Ptd0 : (0 <= t + (1 # 4) * eps)%Q) by lra.
      assert (P0d : (0 <= 1 - (1 # 4) * eps)%Q) by lra.
      assert (P1d : (1 - (1 # 4) * eps <= 1)%Q) by (apply Qlt_le_weak; lra).
      assert (Pd1 : ((1 # 4) * eps <= 1)%Q) by (apply Qlt_le_weak; lra).
      assert (Hup : (inject_Z (Z.of_N (count_lt y N0 t))
                  / inject_Z (Z.of_N N0) - t <= eps)%Q).
      { destruct (Qlt_le_dec (t + 2 * ((1 # 4) * eps)) 1) as [Hnd|Hdg].
        - assert (Ptd1 : (t + (1 # 4) * eps <= 1)%Q) by lra.
          pose proof (cnt_up x y t ((1 # 4) * eps) N0
            (sm_cut x y Sxy ((1 # 4) * eps)) HdS Hy
            (fun k Hk => sm_bound x y Sxy ((1 # 4) * eps) HdS k Hk)) as Hcu.
          hyp_Nle Hcu Hcup. pose proof (injN_le _ _ Hcup) as HcuQ.
          pose proof (em_sandwich x Ex N0 (t + (1 # 4) * eps) ((1 # 8) * eps)
            He1S He1m (Qle_QleS _ _ Ptd0) (Qle_QleS _ _ Ptd1)) as [EAlo EAhi].
          pose proof (qdiv_le_l (inject_Z (Z.of_N (count_lt x N0 (t + (1 # 4) * eps))))
            (t + (1 # 4) * eps + (1 # 8) * eps) (inject_Z (Z.of_N N0)) Pn0 EAhi) as HAS.
          pose proof (em_sandwich x Ex N0 (1 - (1 # 4) * eps) ((1 # 8) * eps)
            He1S He1m (Qle_QleS _ _ P0d) (Qle_QleS _ _ P1d)) as [EBlo EBhi].
          pose proof (qdiv_ge_l (inject_Z (Z.of_N (count_lt x N0 (1 - (1 # 4) * eps))))
            ((1 - (1 # 4) * eps) - (1 # 8) * eps) (inject_Z (Z.of_N N0)) Pn0 EBlo) as HBS.
          assert (HrB : (inject_Z (Z.of_N N0)
                      - ((1 - (1 # 4) * eps) - (1 # 8) * eps) * inject_Z (Z.of_N N0)
                   == ((1 # 4) * eps + (1 # 8) * eps) * inject_Z (Z.of_N N0))%Q) by ring.
          pose proof (qminus_le_mono_r (((1 - (1 # 4) * eps) - (1 # 8) * eps)
            * inject_Z (Z.of_N N0))
            (inject_Z (Z.of_N (count_lt x N0 (1 - (1 # 4) * eps))))
            (inject_Z (Z.of_N N0)) HBS) as HBS0.
          assert (HBS2 : (inject_Z (Z.of_N N0)
                        - inject_Z (Z.of_N (count_lt x N0 (1 - (1 # 4) * eps)))
                     <= ((1 # 4) * eps + (1 # 8) * eps) * inject_Z (Z.of_N N0))%Q).
          { exact (Qle_trans _ _ _ HBS0 (qeq_le_r _ _ HrB)). }
          assert (Hble : NleS (count_lt x N0 (1 - (1 # 4) * eps)) N0).
          { change (count_lt x N0 (1 - (1 # 4) * eps)) with
              (peano_count
                (fun k => negb (Qle_bool (1 - (1 # 4) * eps) (x k))) N0).
            apply pc_le_N0. }
          hyp_Nle Hble Hblep.
          assert (HBD : (count_lt x N0 (1 - (1 # 4) * eps)
                       + (N0 - count_lt x N0 (1 - (1 # 4) * eps))%N = N0%N)%N) by lia.
          assert (HinjD : (inject_Z (Z.of_N N0)
                        - inject_Z (Z.of_N (count_lt x N0 (1 - (1 # 4) * eps)))
                     == inject_Z (Z.of_N (N0 - count_lt x N0 (1 - (1 # 4) * eps))))%Q).
          { pose proof (injZ_add (count_lt x N0 (1 - (1 # 4) * eps))
              (N0 - count_lt x N0 (1 - (1 # 4) * eps))%N) as Hq2. hyp_QeqS Hq2 Hq2p.
            rewrite HBD in Hq2p.
            assert (HrD : ((inject_Z (Z.of_N (count_lt x N0 (1 - (1 # 4) * eps)))
                         + inject_Z (Z.of_N (N0 - count_lt x N0 (1 - (1 # 4) * eps))))
                        - inject_Z (Z.of_N (count_lt x N0 (1 - (1 # 4) * eps)))
                     == inject_Z (Z.of_N (N0 - count_lt x N0 (1 - (1 # 4) * eps))))%Q) by ring.
            exact (Qeq_trans _ _ _ (qeq_minus_l _ _ _ Hq2p) HrD). }
          assert (Hinj3 : (inject_Z (Z.of_N (sm_cut x y Sxy ((1 # 4) * eps)
                       + (count_lt x N0 (t + (1 # 4) * eps)
                          + (N0 - count_lt x N0 (1 - (1 # 4) * eps)))%N)%N)
                    == inject_Z (Z.of_N (sm_cut x y Sxy ((1 # 4) * eps)))
                       + inject_Z (Z.of_N (count_lt x N0 (t + (1 # 4) * eps)))
                       + (inject_Z (Z.of_N N0) - inject_Z (Z.of_N (count_lt x N0 (1 - (1 # 4) * eps)))))%Q).
          { pose proof (injZ_add (sm_cut x y Sxy ((1 # 4) * eps))
              (count_lt x N0 (t + (1 # 4) * eps)
               + (N0 - count_lt x N0 (1 - (1 # 4) * eps))%N)%N) as Hq1.
            hyp_QeqS Hq1 Hq1p. rewrite Hq1p.
            pose proof (injZ_add (count_lt x N0 (t + (1 # 4) * eps))
              (N0 - count_lt x N0 (1 - (1 # 4) * eps))%N) as Hq2. hyp_QeqS Hq2 Hq2p.
            rewrite Hq2p. rewrite <- HinjD. ring. }
          assert (Hcut : (inject_Z (Z.of_N (count_lt y N0 t))
                       <= inject_Z (Z.of_N (sm_cut x y Sxy ((1 # 4) * eps)))
                          + inject_Z (Z.of_N (count_lt x N0 (t + (1 # 4) * eps)))
                          + (inject_Z (Z.of_N N0) - inject_Z (Z.of_N (count_lt x N0 (1 - (1 # 4) * eps)))))%Q).
          { exact (Qle_trans _ _ _ HcuQ (qeq_le_r _ _ Hinj3)). }
          assert (Hscale : (inject_Z (Z.of_N (count_lt y N0 t))
                         <= ((1 # 4) * eps) * inject_Z (Z.of_N N0)
                            + (t + (1 # 4) * eps + (1 # 8) * eps) * inject_Z (Z.of_N N0)
                            + ((1 # 4) * eps + (1 # 8) * eps) * inject_Z (Z.of_N N0))%Q) by lra.
          assert (HrU : (((1 # 4) * eps) * inject_Z (Z.of_N N0)
                      + (t + (1 # 4) * eps + (1 # 8) * eps) * inject_Z (Z.of_N N0)
                      + ((1 # 4) * eps + (1 # 8) * eps) * inject_Z (Z.of_N N0)
                   == inject_Z (Z.of_N N0) * (t + eps))%Q) by ring.
          assert (Hbigup : (inject_Z (Z.of_N (count_lt y N0 t))
                         <= inject_Z (Z.of_N N0) * (t + eps))%Q).
          { exact (Qle_trans _ _ _ Hscale (qeq_le_r _ _ HrU)). }
          assert (Hcomm2 : (inject_Z (Z.of_N N0) * (t + eps)
                         == (t + eps) * inject_Z (Z.of_N N0))%Q) by ring.
          assert (HrU2 : (inject_Z (Z.of_N (count_lt y N0 t))
                        / inject_Z (Z.of_N N0) <= t + eps)%Q)
            by (apply (qmul_le_div _ _ _ Pn0
                 (Qle_trans _ _ _ Hbigup (qeq_le_r _ _ Hcomm2)))).
          lra.
        - assert (Hr1 : NleS (count_lt y N0 t) N0).
          { change (count_lt y N0 t) with
              (peano_count (fun k => negb (Qle_bool t (y k))) N0). apply pc_le_N0. }
          pose proof (ratio_le_one y N0 t Hn01p Hr1) as Hr1p. hyp_Qle Hr1p Hr1pp.
          lra.
      }
      assert (Hlo : (t - inject_Z (Z.of_N (count_lt y N0 t))
                  / inject_Z (Z.of_N N0) <= eps)%Q).
      { destruct (Qlt_le_dec (2 * ((1 # 4) * eps)) t) as [Hnd|Hdg].
        - assert (Pdd : ((1 # 4) * eps <= t - (1 # 4) * eps)%Q) by lra.
          assert (Ptd2 : (0 <= t - (1 # 4) * eps)%Q) by lra.
          assert (Ptd3 : (t - (1 # 4) * eps <= 1)%Q) by lra.
          assert (Pdd0 : (0 <= (1 # 4) * eps)%Q) by (apply Qlt_le_weak; exact Pd).
          pose proof (cnt_dn x y t ((1 # 4) * eps) N0
            (sm_cut x y Sxy ((1 # 4) * eps)) HdS Pdd Hy
            (fun k Hk => sm_bound x y Sxy ((1 # 4) * eps) HdS k Hk)) as Hcd.
          hyp_Nle Hcd Hcdp. pose proof (injN_le _ _ Hcdp) as HcdQ.
          pose proof (em_sandwich x Ex N0 (t - (1 # 4) * eps) ((1 # 8) * eps)
            He1S He1m (Qle_QleS _ _ Ptd2) (Qle_QleS _ _ Ptd3)) as [EClo EChi].
          pose proof (qdiv_ge_l (inject_Z (Z.of_N (count_lt x N0 (t - (1 # 4) * eps))))
            (t - (1 # 4) * eps - (1 # 8) * eps) (inject_Z (Z.of_N N0)) Pn0 EClo) as HCS.
          pose proof (em_sandwich x Ex N0 ((1 # 4) * eps) ((1 # 8) * eps)
            He1S He1m (Qle_QleS _ _ Pdd0) (Qle_QleS _ _ Pd1)) as [EDlo EDhi].
          pose proof (qdiv_le_l (inject_Z (Z.of_N (count_lt x N0 ((1 # 4) * eps))))
            ((1 # 4) * eps + (1 # 8) * eps) (inject_Z (Z.of_N N0)) Pn0 EDhi) as HDS.
          assert (Hmono : ((1 # 4) * eps <= t - (1 # 4) * eps)%Q) by lra.
          pose proof (count_lt_mono x N0 ((1 # 4) * eps) (t - (1 # 4) * eps)
            (Qle_QleS _ _ Hmono)) as Hcm2. hyp_Nle Hcm2 Hcm2p.
          assert (Hne : (count_lt x N0 ((1 # 4) * eps)
                       + (count_lt x N0 (t - (1 # 4) * eps)
                          - count_lt x N0 ((1 # 4) * eps))%N
                    = count_lt x N0 (t - (1 # 4) * eps))%N) by lia.
          assert (Hlink : (inject_Z (Z.of_N (count_lt x N0 (t - (1 # 4) * eps)))
                        - inject_Z (Z.of_N (count_lt x N0 ((1 # 4) * eps)))
                     == inject_Z (Z.of_N (count_lt x N0 (t - (1 # 4) * eps)
                                          - count_lt x N0 ((1 # 4) * eps))))%Q).
          { pose proof (injZ_add (count_lt x N0 ((1 # 4) * eps))
              (count_lt x N0 (t - (1 # 4) * eps)
               - count_lt x N0 ((1 # 4) * eps))%N) as Hq3. hyp_QeqS Hq3 Hq3p.
            rewrite Hne in Hq3p.
            assert (HrD2 : ((inject_Z (Z.of_N (count_lt x N0 ((1 # 4) * eps)))
                          + inject_Z (Z.of_N (count_lt x N0 (t - (1 # 4) * eps)
                                               - count_lt x N0 ((1 # 4) * eps))))
                        - inject_Z (Z.of_N (count_lt x N0 ((1 # 4) * eps)))
                     == inject_Z (Z.of_N (count_lt x N0 (t - (1 # 4) * eps)
                                          - count_lt x N0 ((1 # 4) * eps))))%Q) by ring.
            exact (Qeq_trans _ _ _ (Qeq_sym _ _ (qeq_minus_l _ _ _ (Qeq_sym _ _ Hq3p))) HrD2). }
          assert (PMS : (((t - (1 # 4) * eps) - (1 # 8) * eps) * inject_Z (Z.of_N N0)
                      <= inject_Z (Z.of_N (count_lt x N0 (t - (1 # 4) * eps))))%Q)
            by (apply (qdiv_ge_l _ _ _ Pn0 EClo)).
          assert (HinjM : (inject_Z (Z.of_N (count_lt y N0 t
                       + sm_cut x y Sxy ((1 # 4) * eps)))
                    == inject_Z (Z.of_N (count_lt y N0 t))
                       + inject_Z (Z.of_N (sm_cut x y Sxy ((1 # 4) * eps))))%Q).
          { pose proof (injZ_add (count_lt y N0 t)
              (sm_cut x y Sxy ((1 # 4) * eps))) as Hq4. hyp_QeqS Hq4 Hq4p.
            exact Hq4p. }
          assert (Hlow : (((t - (1 # 4) * eps) - (1 # 8) * eps) * inject_Z (Z.of_N N0)
                       - ((1 # 4) * eps + (1 # 8) * eps) * inject_Z (Z.of_N N0)
                       - ((1 # 4) * eps) * inject_Z (Z.of_N N0)
                    <= inject_Z (Z.of_N (count_lt y N0 t)))%Q) by lra.
          assert (HrL : ((((t - (1 # 4) * eps) - (1 # 8) * eps) * inject_Z (Z.of_N N0)
                       - ((1 # 4) * eps + (1 # 8) * eps) * inject_Z (Z.of_N N0)
                       - ((1 # 4) * eps) * inject_Z (Z.of_N N0))
                    == (t - eps) * inject_Z (Z.of_N N0))%Q) by ring.
          assert (HfinL : ((t - eps) * inject_Z (Z.of_N N0)
                        <= inject_Z (Z.of_N (count_lt y N0 t)))%Q).
          { exact (Qle_trans _ _ _ (qeq_le_r _ _ (Qeq_sym _ _ HrL)) Hlow). }
          assert (Hlo2 : (t - eps <= inject_Z (Z.of_N (count_lt y N0 t))
                       / inject_Z (Z.of_N N0))%Q)
            by (apply (qmul_ge_div _ _ _ Pn0 HfinL)).
          lra.
        - pose proof (qdiv_ge0 (inject_Z (Z.of_N (count_lt y N0 t)))
            (inject_Z (Z.of_N N0)) Pn0 Hc0p) as Hr0b.
          lra. }
      apply Qle_QleS. apply (proj2 (Qabs_Qle_condition _ eps)). split; lra. Defined.

(* ------------------------------------------------------------------------ *)
(* Section 6. Cell mismatch strips and the normality corollary.             *)
(* ------------------------------------------------------------------------ *)

Lemma qeq_lt_l : forall x y z : Q, (x == y)%Q -> (x < z)%Q -> (y < z)%Q.
Proof. intros x y z H Hlt. unfold Qlt, Qeq in *. cbn [Qnum Qden] in *.
  assert (Hdx : (0 < Z.pos (Qden x))%Z) by apply Pos2Z.is_pos.
  assert (Hdy : (0 < Z.pos (Qden y))%Z) by apply Pos2Z.is_pos.
  assert (Hdz : (0 < Z.pos (Qden z))%Z) by apply Pos2Z.is_pos.
  nia. Defined.

Lemma qeq_le_l : forall x y w : Q, (x == y)%Q -> (x <= w)%Q -> (y <= w)%Q.
Proof. intros x y w H Hle.
  exact (Qle_trans _ _ _ (qeq_le_r _ _ (Qeq_sym _ _ H)) Hle). Defined.

Lemma cell_bad_strip : forall (y0 fn lo hi s' : Q),
  QltS 0 s' -> QleS 0 fn -> QltS fn 1 ->
  QleS (Qdist_torus y0 fn) s' ->
  BoolEq (andb (Qle_bool lo fn) (negb (Qle_bool hi fn))) true ->
  (y0 < lo)%Q \/ (hi <= y0)%Q ->
  orb (negb (Qle_bool s' y0))
      (orb (Qle_bool (1 - s') y0)
           (orb (andb (Qle_bool (lo - s') y0) (negb (Qle_bool (lo + s') y0)))
                (andb (Qle_bool (hi - s') y0) (negb (Qle_bool (hi + s') y0)))))
    = true.
Proof. intros y0 fn lo hi s' Hs Hf0 Hf1 Hdist Hword Hout.
  assert (Hb1 : Qle_bool lo fn = true).
  { destruct (Qle_bool lo fn) eqn:Ea1; [| exfalso].
    - reflexivity.
    - exact (match BoolEq_false_true_empty Hword with end). }
  assert (Hb2 : Qle_bool hi fn = false).
  { destruct (Qle_bool hi fn) eqn:Ea2; [| reflexivity]. exfalso.
    rewrite Bool.andb_false_r in Hword.
    exact (match BoolEq_false_true_empty Hword with end). }
  apply Qle_bool_iff in Hb1. pose proof (qle_false_lt _ _ Hb2) as Pfh.
  destruct (dtor_dist_cases y0 fn s' Hdist) as [Hlin | Hwrap].
  - abs_split (Qle_QleS _ _ Hlin) (QltS_leS 0 s' Hs) (y0 - fn) s' L1 L2 L1p L2p.
    destruct Hout as [Ylo | Yhi].
    + assert (HP1 : ((lo - s') <= y0)%Q) by lra.
      assert (HP2 : (y0 < lo + s')%Q).
      { hyp_Qlt Hs Hsp.
        apply (Qlt_le_trans y0 lo (lo + s') Ylo).
        apply (Qle_trans lo (lo + 0) (lo + s')).
        - lra.
        - lra. }
      assert (HQ1 : Qle_bool (lo - s') y0 = true) by (apply Qle_bool_iff; exact HP1).
      assert (HQ2 : Qle_bool (lo + s') y0 = false) by (apply qlt_false; exact HP2).
      rewrite HQ1, HQ2. cbn [andb negb].
      rewrite Bool.orb_true_l, Bool.orb_true_r, Bool.orb_true_r. reflexivity.
    + assert (HP3 : ((hi - s') <= y0)%Q) by lra.
      assert (HP4 : (y0 < hi + s')%Q).
      { apply (Qle_lt_trans y0 (fn + s') (hi + s')).
        - pose proof (Qplus_le_compat (y0 - fn) s' fn fn L2p (Qle_refl fn)) as Hq1.
          assert (Hb : ((y0 - fn) + fn == y0)%Q) by ring.
          assert (Hsfr : ((s' + fn) == (fn + s'))%Q) by ring.
          exact (Qle_trans _ _ _ (qeq_le_l _ _ _ Hb Hq1) (qeq_le_r _ _ Hsfr)).
        - apply (qplus_lt_compat_r fn hi s' Pfh). }
      assert (HQ3 : Qle_bool (hi - s') y0 = true) by (apply Qle_bool_iff; exact HP3).
      assert (HQ4 : Qle_bool (hi + s') y0 = false) by (apply qlt_false; exact HP4).
      rewrite HQ3, HQ4. cbn [andb negb].
      rewrite Bool.orb_true_r, Bool.orb_true_r, Bool.orb_true_r. reflexivity.
  - destruct (Qlt_le_dec y0 fn) as [Ylt | Yge].
    + assert (Hle0 : (y0 - fn <= 0)%Q) by lra.
      pose proof (Qabs_neg (y0 - fn) Hle0) as Hab.
      pose proof (qeq_minus_r (Qabs (y0 - fn)) (- (y0 - fn)) 1 Hab) as Hcm.
      pose proof (qeq_le_l _ _ _ Hcm Hwrap) as Hw2.
      hyp_Qlt Hf1 Hf1p.
      assert (HP0 : (y0 <= (fn - 1 + s'))%Q) by lra.
      assert (HP1 : (y0 < s')%Q).
      { apply (Qle_lt_trans y0 (fn - 1 + s') s' HP0).
        pose proof (qplus_lt_compat_r fn 1 (s' - 1) Hf1p) as Hcp.
        assert (HrA : ((fn - 1 + s') == (fn + (s' - 1)))%Q) by ring.
        assert (HrB : ((1 + (s' - 1)) == s')%Q) by ring.
        exact (qeq_lt_r _ _ _ HrB (qeq_lt_l _ _ _ (Qeq_sym _ _ HrA) Hcp)). }
      assert (HQ1 : Qle_bool s' y0 = false) by (apply qlt_false; exact HP1).
      rewrite HQ1. cbn [negb]. apply Bool.orb_true_l.
    + assert (Hge0 : (0 <= y0 - fn)%Q) by lra.
      pose proof (Qabs_pos (y0 - fn) Hge0) as Hab.
      pose proof (qeq_minus_r (Qabs (y0 - fn)) (y0 - fn) 1 Hab) as Hcm.
      pose proof (qeq_le_l _ _ _ Hcm Hwrap) as Hw2.
      hyp_Qle Hf0 Hf0p.
      assert (HP2 : ((1 - s') <= y0)%Q) by lra.
      assert (HQ2 : Qle_bool (1 - s') y0 = true) by (apply Qle_bool_iff; exact HP2).
      rewrite HQ2. rewrite Bool.orb_true_l. apply Bool.orb_true_r. Defined.

(* Section 6. The normality corollary. *)


