(* ConstructiveWorld-Set - complex-plane eta-zeta limit and denominator bound. *)
(** * GaC2_08_EtaLimit: node C2-08 complex-plane completion.

    Mission.  Completes node C2-08 on the complex plane: (1) unifies the
    two [2^(1-s)] carriers [ec_two_pow_1ms] and [two_pow_1ms] ([eta_two_pow_1ms_bridge]);
    (2) extends the finite factor difference to odd [2M+1] and general [N]
    ([ec_eta_zeta_factor_diff_odd], [ec_eta_zeta_factor_diff_gen]);
    (3) proves the denominator lower bound [denom_lower_bound]
    [|1 - 2^(1-s)|^2 >= (2^(1-sigma) - 1)^2]; (4) discharges the complex
    n-fold triangle inequality [c_tail_norm_sq_le_b] and proves the limit
    identity [eta_zeta_limit]: [eta(s) = (1 - 2^(1-s)) * zeta(s)] for
    [Re(s) > 1].

    Dependencies.  [S01_BaseRing], [S02_CauchyComplete], [S03_QExp],
    [S07_RealSetoidExpLog], [GaC1_Iface_Cx], [GaC1_Iface_Real],
    [GaC1_RB01_RealLeB], [GaC1_RB02_RealLeToLeB], [GaC2_01_DirichletPartialSum],
    [GaC2_02_AbsConvTailBound_a], [GaC2_02_AbsConvTailBound_b],
    [GaC2_02_AbsConvTailBound_c], [GaC2_02_AbsConvTailBound],
    [GaC2_08_EtaConv], [GaC2_09_DenomZeroSet_b]; Stdlib [QArith], [Arith], [Lia].

    References.  cards_C2.md C2.08 and C2.17; Titchmarsh Ch.1 (eta-zeta
    identity and denominator lower bound, statement shape only).

    Constructivity.  Every named construction lives in [Set]; predicates are
    Set-sorted ([real_le_b], [real_lt], [real_eq], [c_eq], [NatLe], [QltT]);
    zero open premise slots ([nat_real_pos] discharges [Hnpos]); all proofs
    transparent ([Defined]) and closed under the global context.

    Build.  [coqc -native-compiler no -q -Q . "" GaC2_08_EtaLimit.v] (flat
    root, pinned Rocq 9.3.0 toolchain, thermal guard wrapper). *)

Require S01_BaseRing.
Import S01_BaseRing (NatLe, NatLe_lift, NatLe_drop, And, Or).
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S10_KVQuantTrig.
Require Import GaC1_Iface_Cx.
Require Import GaC1_Iface_Real.
Require Import GaC1_RB01_RealLeB.
Require Import GaC1_RB02_RealLeToLeB.
Require Import GaC2_01_DirichletPartialSum.
Require Import GaC2_02_AbsConvTailBound_a.
Require Import GaC2_02_AbsConvTailBound_b.
Require Import GaC2_02_AbsConvTailBound_c.
Require Import GaC2_02_AbsConvTailBound.
Require Import GaC2_06_AltMonoFace.
Require Import GaC2_07_DirichletTestAbel.
Require Import GaC2_08_EtaAlg.
Require Import GaC2_08_EtaConv.
Require Import GaC2_09_DenomZeroSet_b.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.

Local Open Scope Q_scope.

(* ===================================================================== *)
(* Section 1. Complex-plane limit face and L9 carrier bridge.            *)
(* ===================================================================== *)

(* Componentwise complex limit carrier in Set. *)
Definition c_lim (u : nat -> Cx) (L : Cx) : Set :=
  And (real_lim (fun n => cRe (u n)) (cRe L))
      (real_lim (fun n => cIm (u n)) (cIm L)).

(* Real equality between nat_real 2 and real_const 2. *)
Lemma el_nat_real_two_eq : real_eq (nat_real 2) (real_const (2#1)).
Proof.
  apply real_eq_of_zero_diff. intro n.
  cbn [nat_real projT1 real_const fst snd real_plus real_one real_zero].
  apply qeq_imp_qeqT.
  ring.
Defined.

(* Log compatibility: real_log (nat_real 2) == d09_ln2. *)
Lemma el_log_two_eq :
  real_eq (real_log (nat_real 2) (nat_real_pos 2 (NatLe_one_S 1))) d09_ln2.
Proof.
  unfold d09_ln2, cw_log.
  exact (real_log_wd (nat_real 2) (real_const (2#1))
           (nat_real_pos 2 (NatLe_one_S 1)) d09_two_pos el_nat_real_two_eq).
Defined.

(* Real exponential of d09_ln2 equals real_const 2. *)
Lemma el_exp_ln2_eq_two : real_eq (cauchy_real_exp d09_ln2) (real_const (2#1)).
Proof.
  unfold d09_ln2.
  exact (cw_log_exp_right (real_const (2#1)) d09_two_pos).
Defined.

(* Complex exponential on the real axis: c_exp (c_of_real x) == c_of_real (exp x). *)
Lemma el_c_exp_of_real : forall x : Real,
  c_eq (c_exp (c_of_real x)) (c_of_real (cauchy_real_exp x)).
Proof.
  intro x. unfold c_exp, c_of_real.
  split.
  - cbn [cRe fst].
    apply (real_eq_trans _ (real_mult (cauchy_real_exp x) real_one)).
    + exact (RealSetoid.real_eq_mult_compat _ _ _ _ (real_eq_refl _) real_cos_one).
    + apply real_eq_of_zero_diff; intro n; destruct (cauchy_real_exp x) as [u Hu];
        cbn [projT1 real_mult real_one fst snd]; apply qeq_imp_qeqT; ring.
  - cbn [cIm snd].
    apply (real_eq_trans _ (real_mult (cauchy_real_exp x) real_zero)).
    + exact (RealSetoid.real_eq_mult_compat _ _ _ _ (real_eq_refl _) real_sin_zero).
    + apply real_eq_of_zero_diff; intro n; destruct (cauchy_real_exp x) as [u Hu];
        cbn [projT1 real_mult real_zero fst snd]; apply qeq_imp_qeqT; ring.
Defined.

(* c_scale (real_const 2) z == c_mult (c_exp (c_of_real d09_ln2)) z. *)
Lemma el_c_scale_two_eq_exp_mult : forall z : Cx,
  c_eq (c_scale (real_const (2#1)) z)
       (c_mult (c_exp (c_of_real d09_ln2)) z).
Proof.
  intro z.
  apply (c_eq_trans _ (c_mult (c_of_real (real_const (2#1))) z)).
  - split; apply real_eq_of_zero_diff; intro n;
      destruct z as [[u Hu] [v Hv]];
      cbn [projT1 cRe cIm c_scale c_mult c_of_real real_const real_zero
           real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
  - apply c_mult_congr; [| apply c_eq_refl].
    apply (c_eq_trans _ (c_of_real (cauchy_real_exp d09_ln2))).
    + exact (c_of_real_wd _ _ (real_eq_sym _ _ el_exp_ln2_eq_two)).
    + exact (c_eq_sym _ _ (el_c_exp_of_real d09_ln2)).
Defined.

(* Argument identity: c_of_real d09_ln2 + (-1) * (s * c_of_real ln2) == d09_ln2 * (1 - s). *)
Lemma el_two_pow_arg_eq : forall s : Cx,
  c_eq (c_plus (c_of_real d09_ln2)
               (c_scale (real_opp real_one)
                        (c_mult s (c_of_real (real_log (nat_real 2) (nat_real_pos 2 (NatLe_one_S 1)))))))
       (c_scale d09_ln2 (c_plus c_one (c_opp s))).
Proof.
  intro s.
  apply (c_eq_trans _
           (c_plus (c_of_real d09_ln2)
                   (c_scale (real_opp real_one)
                            (c_mult s (c_of_real d09_ln2))))).
  - apply c_plus_congr; [apply c_eq_refl |].
    apply c_scale_wd. apply c_mult_congr; [apply c_eq_refl |].
    exact (c_of_real_wd _ _ el_log_two_eq).
  - split; apply real_eq_of_zero_diff; intro n;
      destruct s as [[u Hu] [v Hv]]; destruct d09_ln2 as [l Hl];
      cbn [projT1 cRe cIm c_plus c_opp c_one c_scale c_mult c_of_real
           real_plus real_opp real_one real_zero real_mult fst snd]; apply qeq_imp_qeqT; ring.
Defined.

(* L9 bridge: unification of ec_two_pow_1ms and two_pow_1ms. *)
Theorem eta_two_pow_1ms_bridge : forall s : Cx,
  c_eq (ec_two_pow_1ms nat_real_pos s) (two_pow_1ms s).
Proof.
  intro s.
  unfold ec_two_pow_1ms, two_pow_1ms, c_powq.
  apply (c_eq_trans _
           (c_mult (c_exp (c_of_real d09_ln2))
                   (c_exp (c_scale (real_opp real_one)
                             (c_mult s (c_of_real (real_log (nat_real 2) (nat_real_pos 2 (NatLe_one_S 1))))))))).
  - exact (el_c_scale_two_eq_exp_mult _).
  - apply (c_eq_trans _
             (c_exp (c_plus (c_of_real d09_ln2)
                            (c_scale (real_opp real_one)
                               (c_mult s (c_of_real (real_log (nat_real 2) (nat_real_pos 2 (NatLe_one_S 1))))))))).
    + exact (c_eq_sym _ _ (c_exp_plus _ _)).
    + apply c_exp_wd. exact (el_two_pow_arg_eq s).
Defined.

(* ===================================================================== *)
(* Section 2. Odd-index and general-index eta-zeta factor difference.    *)
(* ===================================================================== *)

(* Odd-index factor difference identity:
   eta_{2M+1}(s) - (1 - 2^(1-s)) * zeta_{2M+1}(s) == 2^(1-s) * c_tail M (2M+1) s. *)
Theorem ec_eta_zeta_factor_diff_odd : forall (M : nat) (s : Cx),
  c_eq (c_plus (eta_part nat_real_pos (S (2 * M)) s)
               (c_opp (c_mult (c_plus c_one (c_opp (ec_two_pow_1ms nat_real_pos s)))
                              (c_zeta_part nat_real_pos (S (2 * M)) s))))
       (c_mult (ec_two_pow_1ms nat_real_pos s)
               (c_tail nat_real_pos M (S (2 * M)) s)).
Proof.
  intros M s.
  apply (c_eq_trans _
           (c_plus (c_plus (c_zeta_part nat_real_pos (S (2 * M)) s)
                           (c_opp (c_mult (ec_two_pow_1ms nat_real_pos s)
                                          (c_zeta_part nat_real_pos M s))))
                   (c_opp (c_mult (c_plus c_one (c_opp (ec_two_pow_1ms nat_real_pos s)))
                                  (c_zeta_part nat_real_pos (S (2 * M)) s))))).
  - apply c_plus_congr; [exact (ec_eta_zeta_odd_id nat_real_pos M s) | apply c_eq_refl].
  - apply (c_eq_trans _
             (c_mult (ec_two_pow_1ms nat_real_pos s)
                     (c_plus (c_zeta_part nat_real_pos (S (2 * M)) s)
                             (c_opp (c_zeta_part nat_real_pos M s))))).
    + exact (ec_c_factor_rearrange
               (c_zeta_part nat_real_pos (S (2 * M)) s)
               (c_zeta_part nat_real_pos M s)
               (ec_two_pow_1ms nat_real_pos s)).
    + apply c_mult_congr; [apply c_eq_refl |].
      assert (HM : (M <= S (2 * M))%nat) by lia.
      exact (c_zeta_part_tail_eq nat_real_pos M (S (2 * M)) s (NatLe_lift M (S (2 * M)) HM)).
Defined.

(* Even/odd decomposition of any natural number via Nat.div2. *)
Lemma el_nat_even_odd_div2 : forall N : nat,
  Or (eq N (2 * Nat.div2 N)%nat) (eq N (S (2 * Nat.div2 N))).
Proof.
  intro N.
  destruct (Nat.even N) eqn:Hev.
  - left. apply Nat.even_spec in Hev. destruct Hev as [k Hk].
    rewrite Hk. rewrite Nat.div2_double. reflexivity.
  - right.
    assert (Hodd : Nat.odd N = true).
    { unfold Nat.odd. rewrite Hev. reflexivity. }
    apply Nat.odd_spec in Hodd. destruct Hodd as [k Hk].
    rewrite Hk.
    replace (2 * k + 1)%nat with (S (2 * k)) by lia.
    rewrite Nat.div2_succ_double. reflexivity.
Defined.

(* General-index factor difference identity over ec_two_pow_1ms. *)
Theorem ec_eta_zeta_factor_diff_gen : forall (N : nat) (s : Cx),
  c_eq (c_plus (eta_part nat_real_pos N s)
               (c_opp (c_mult (c_plus c_one (c_opp (ec_two_pow_1ms nat_real_pos s)))
                              (c_zeta_part nat_real_pos N s))))
       (c_mult (ec_two_pow_1ms nat_real_pos s)
               (c_tail nat_real_pos (Nat.div2 N) N s)).
Proof.
  intros N s.
  destruct (el_nat_even_odd_div2 N) as [Hev | Hodd];
    set (M := Nat.div2 N) in *.
  - rewrite Hev. exact (ec_eta_zeta_factor_diff nat_real_pos M s).
  - rewrite Hodd. exact (ec_eta_zeta_factor_diff_odd M s).
Defined.

(* General-index factor difference identity over the unified denominator d09_denom. *)
Theorem eta_zeta_factor_diff_gen : forall (N : nat) (s : Cx),
  c_eq (c_plus (eta_part nat_real_pos N s)
               (c_opp (c_mult (d09_denom s) (c_zeta_part nat_real_pos N s))))
       (c_mult (two_pow_1ms s) (c_tail nat_real_pos (Nat.div2 N) N s)).
Proof.
  intros N s.
  apply (c_eq_trans _
           (c_plus (eta_part nat_real_pos N s)
                   (c_opp (c_mult (c_plus c_one (c_opp (ec_two_pow_1ms nat_real_pos s)))
                                  (c_zeta_part nat_real_pos N s))))).
  - apply c_plus_congr; [apply c_eq_refl |].
    apply ec_c_opp_wd.
    apply c_mult_congr; [| apply c_eq_refl].
    unfold d09_denom.
    apply c_plus_congr; [apply c_eq_refl |].
    apply ec_c_opp_wd.
    exact (c_eq_sym _ _ (eta_two_pow_1ms_bridge s)).
  - apply (c_eq_trans _
             (c_mult (ec_two_pow_1ms nat_real_pos s)
                     (c_tail nat_real_pos (Nat.div2 N) N s))).
    + exact (ec_eta_zeta_factor_diff_gen N s).
    + apply c_mult_congr; [exact (eta_two_pow_1ms_bridge s) | apply c_eq_refl].
Defined.

(* ===================================================================== *)
(* Section 3. Denominator lower bound |1 - 2^(1-s)|^2 >= (2^(1-sig)-1)^2.*)
(* ===================================================================== *)

(* Nonnegative real radius R(s) = 2^(1 - Re s) = exp(ln 2 * (1 - Re s)). *)
Definition two_pow_1ms_rad (s : Cx) : Real :=
  cauchy_real_exp (cRe (d09_carrier_arg s)).

(* Positivity of the radius R(s). *)
Lemma el_rad_pos : forall s : Cx, real_lt real_zero (two_pow_1ms_rad s).
Proof.
  intro s. unfold two_pow_1ms_rad.
  exact (cauchy_real_exp_pos (cRe (d09_carrier_arg s))).
Defined.

(* Squared radius equals c_norm_sq (two_pow_1ms s). *)
Lemma el_rad_sq_eq_norm : forall s : Cx,
  real_eq (real_mult (two_pow_1ms_rad s) (two_pow_1ms_rad s))
          (c_norm_sq (two_pow_1ms s)).
Proof.
  intro s.
  apply (real_eq_trans _
           (cauchy_real_exp (real_plus (cRe (d09_carrier_arg s))
                                       (cRe (d09_carrier_arg s))))).
  - unfold two_pow_1ms_rad.
    exact (real_eq_sym _ _ (cauchy_real_exp_plus _ _)).
  - exact (real_eq_sym _ _ (d09_carrier_norm s)).
Defined.

(* Helper: strictly positive rational scaling by 1/8. *)
Lemma el_q_pos_eighth : forall eps : Q, QltT 0 eps -> QltT 0 (eps * (1#8)).
Proof.
  intros eps Heps.
  apply Qlt_to_QltT. apply QltT_to_Qlt in Heps.
  assert (H18 : (0 < 1#8)%Q) by (unfold Qlt; simpl; lia).
  exact (Qmult_lt_0_compat eps (1#8) Heps H18).
Defined.

(* Cotransitivity of real_lt: x < y -> (x < z) + (z < y). *)
Lemma el_real_lt_cotrans : forall x y z : Real,
  real_lt x y -> Or (real_lt x z) (real_lt z y).
Proof.
  intros x y z Hxy.
  destruct Hxy as [eps [Heps [N HN]]].
  assert (He8 : QltT 0 (eps * (1#8))) by exact (el_q_pos_eighth eps Heps).
  destruct x as [ux Hcx]. destruct y as [uy Hcy]. destruct z as [uz Hcz].
  destruct (Hcx (eps * (1#8)) He8) as [Nx HNx].
  destruct (Hcy (eps * (1#8)) He8) as [Ny HNy].
  destruct (Hcz (eps * (1#8)) He8) as [Nz HNz].
  set (M := Nat.max N (Nat.max Nx (Nat.max Ny Nz))).
  assert (HMN : (N <= M)%nat) by lia.
  assert (HMNx : (Nx <= M)%nat) by lia.
  assert (HMNy : (Ny <= M)%nat) by lia.
  assert (HMNz : (Nz <= M)%nat) by lia.
  assert (Hgap : (eps < uy M - ux M)%Q) by (apply QltT_to_Qlt; exact (HN M (NatLe_lift N M HMN))).
  assert (Heps_q : (0 < eps)%Q) by (apply QltT_to_Qlt; exact Heps).
  destruct (Qlt_le_dec (eps * (1#2)) (uz M - ux M)) as [Hleft | Hright].
  - left. exists (eps * (1#8)). split; [exact He8 |].
    exists M. intros n Hn.
    apply Qlt_to_QltT.
    assert (Hn_le : (M <= n)%nat) by exact (NatLe_drop M n Hn).
    assert (Hdx : (Qabs (ux n - ux M) < eps * (1#8))%Q).
    { apply QltT_to_Qlt. apply HNx; apply NatLe_lift; lia. }
    assert (Hdz : (Qabs (uz n - uz M) < eps * (1#8))%Q).
    { apply QltT_to_Qlt. apply HNz; apply NatLe_lift; lia. }
    apply Qabs_Qlt_condition in Hdx. destruct Hdx as [_ Hdx2].
    apply Qabs_Qlt_condition in Hdz. destruct Hdz as [Hdz1 _].
    assert (Hstep : (uz n - ux n == (uz M - ux M) + (uz n - uz M) + (-(ux n - ux M)))%Q) by ring.
    rewrite Hstep.
    assert (H1 : (eps * (1#8) < eps * (1#2) + -(eps * (1#8)) + -(eps * (1#8)))%Q).
    { assert (Heq : (eps * (1#2) + -(eps * (1#8)) + -(eps * (1#8)) - eps * (1#8) == eps * (1#8))%Q) by ring.
      apply Qlt_minus_iff. rewrite Heq. apply QltT_to_Qlt. exact He8. }
    apply Qlt_trans with (eps * (1#2) + -(eps * (1#8)) + -(eps * (1#8)))%Q; [exact H1 |].
    apply Qplus_lt_le_compat.
    + apply Qplus_lt_le_compat; [exact Hleft | apply Qlt_le_weak; exact Hdz1].
    + apply Qlt_le_weak. apply Qopp_lt_compat. exact Hdx2.
  - right. exists (eps * (1#8)). split; [exact He8 |].
    exists M. intros n Hn.
    apply Qlt_to_QltT.
    assert (Hn_le : (M <= n)%nat) by exact (NatLe_drop M n Hn).
    assert (Hdy : (Qabs (uy n - uy M) < eps * (1#8))%Q).
    { apply QltT_to_Qlt. apply HNy; apply NatLe_lift; lia. }
    assert (Hdz : (Qabs (uz n - uz M) < eps * (1#8))%Q).
    { apply QltT_to_Qlt. apply HNz; apply NatLe_lift; lia. }
    apply Qabs_Qlt_condition in Hdy. destruct Hdy as [Hdy1 _].
    apply Qabs_Qlt_condition in Hdz. destruct Hdz as [_ Hdz2].
    assert (Hgap2 : (eps * (1#2) < uy M - uz M)%Q).
    { assert (Heq : (uy M - uz M == (uy M - ux M) + (-(uz M - ux M)))%Q) by ring.
      rewrite Heq.
      assert (Heq2 : (eps * (1#2) == eps + -(eps * (1#2)))%Q) by ring.
      rewrite Heq2.
      apply Qplus_lt_le_compat; [exact Hgap | apply Qopp_le_compat; exact Hright]. }
    assert (Hstep : (uy n - uz n == (uy M - uz M) + (uy n - uy M) + (-(uz n - uz M)))%Q) by ring.
    rewrite Hstep.
    assert (H1 : (eps * (1#8) < eps * (1#2) + -(eps * (1#8)) + -(eps * (1#8)))%Q).
    { assert (Heq : (eps * (1#2) + -(eps * (1#8)) + -(eps * (1#8)) - eps * (1#8) == eps * (1#8))%Q) by ring.
      apply Qlt_minus_iff. rewrite Heq. apply QltT_to_Qlt. exact He8. }
    apply Qlt_trans with (eps * (1#2) + -(eps * (1#8)) + -(eps * (1#8)))%Q; [exact H1 |].
    apply Qplus_lt_le_compat.
    + apply Qplus_lt_le_compat; [exact Hgap2 | apply Qlt_le_weak; exact Hdy1].
    + apply Qlt_le_weak. apply Qopp_lt_compat. exact Hdz2.
Defined.

(* Irreflexivity of real_lt. *)
Lemma el_real_lt_irrefl : forall x : Real, real_lt x x -> Empty_set.
Proof.
  intros x Hlt.
  destruct Hlt as [eps [Heps [N HN]]].
  assert (Hgap : (eps < projT1 x N - projT1 x N)%Q)
    by (apply QltT_to_Qlt; exact (HN N (NatLe_lift N N (Nat.le_refl N)))).
  assert (Heps_q : (0 < eps)%Q) by (apply QltT_to_Qlt; exact Heps).
  assert (Hz : (projT1 x N - projT1 x N == 0)%Q) by ring.
  rewrite Hz in Hgap.
  assert (H0 : (0 < 0)%Q) by exact (Qlt_trans 0 eps 0 Heps_q Hgap).
  exact (match Qlt_irrefl 0 H0 with end).
Defined.

(* Equivalence between Bishop order real_le_b and negated strict order. *)
Lemma el_le_b_to_not_lt : forall x y : Real,
  real_le_b x y -> real_lt y x -> Empty_set.
Proof.
  intros x y Hle Hyx.
  assert (Hd : real_lt real_zero (real_plus x (real_opp y))).
  { apply (RealSetoid.real_lt_compat
             (real_plus y (real_opp y)) real_zero
             (real_plus x (real_opp y)) (real_plus x (real_opp y))
             (ec_r_diff_zero y) (real_eq_refl _)).
    exact (real_lt_plus_compat_lt_le y x (real_opp y) (real_opp y) Hyx (real_le_refl _)). }
  assert (Hxx : real_lt x x).
  { apply (RealSetoid.real_lt_compat x x (real_plus y (real_plus x (real_opp y))) x
             (real_eq_refl _)).
    - apply real_eq_of_zero_diff; intro n; destruct x as [ux Hux]; destruct y as [uy Huy];
        cbn [projT1 real_plus real_opp fst snd]; apply qeq_imp_qeqT; ring.
    - exact (Hle (real_plus x (real_opp y)) Hd). }
  exact (el_real_lt_irrefl x Hxx).
Defined.

Lemma el_not_lt_to_le_b : forall x y : Real,
  (real_lt y x -> Empty_set) -> real_le_b x y.
Proof.
  intros x y Hnot eps Heps.
  assert (Hy_lt : real_lt y (real_plus y eps)).
  { apply (RealSetoid.real_lt_compat
             (real_plus y real_zero) y
             (real_plus y eps) (real_plus y eps)).
    - apply real_eq_of_zero_diff; intro n; destruct y as [uy Huy];
        cbn [projT1 real_plus real_zero fst snd]; apply qeq_imp_qeqT; ring.
    - apply real_eq_refl.
    - exact (real_lt_plus_compat_le_lt y y real_zero eps (real_le_refl y) Heps). }
  destruct (el_real_lt_cotrans y (real_plus y eps) x Hy_lt) as [Hyx | Hx_ye].
  - exact (match Hnot Hyx with end).
  - exact Hx_ye.
Defined.

(* Every real square is nonnegative in Bishop order real_le_b. *)
Lemma el_sq_nonneg_b : forall x : Real, real_le_b real_zero (real_mult x x).
Proof.
  intro x. apply el_not_lt_to_le_b. intro Hlt.
  destruct Hlt as [eps [Heps [N HN]]].
  assert (Hgap : (eps < projT1 real_zero N - projT1 (real_mult x x) N)%Q)
    by (apply QltT_to_Qlt; exact (HN N (NatLe_lift N N (Nat.le_refl N)))).
  assert (Heps_q : (0 < eps)%Q) by (apply QltT_to_Qlt; exact Heps).
  destruct x as [ux Hcx]. cbn [projT1 real_zero real_mult fst snd] in Hgap.
  assert (Hsq : (0 <= ux N * ux N)%Q).
  { destruct (Qlt_le_dec (ux N) 0) as [Hneg | Hnonneg].
    - assert (Hopp : (0 < - ux N)%Q) by (apply Qopp_lt_compat in Hneg; exact Hneg).
      assert (Heq : (ux N * ux N == (- ux N) * (- ux N))%Q) by ring.
      rewrite Heq. apply Qlt_le_weak. exact (Qmult_lt_0_compat _ _ Hopp Hopp).
    - exact (Qmult_le_0_compat _ _ Hnonneg Hnonneg). }
  assert (Hcontra : (0 < - (ux N * ux N))%Q).
  { apply Qlt_trans with eps; [exact Heps_q |].
    assert (Heq : (0 - ux N * ux N == - (ux N * ux N))%Q) by ring.
    rewrite <- Heq. exact Hgap. }
  apply Qlt_not_le in Hcontra.
  assert (Heq : (- (ux N * ux N) <= 0)%Q) by (apply Qopp_le_compat in Hsq; exact Hsq).
  exact (match Hcontra Heq with end).
Defined.

(* Bishop order lemma: if x^2 <=_b y^2 and 0 <=_b y then x <=_b y. *)
Lemma el_sq_le_b_imp_le_b : forall x y : Real,
  real_le_b real_zero y ->
  real_le_b (real_mult x x) (real_mult y y) ->
  real_le_b x y.
Proof.
  intros x y Hy0 Hsq. apply el_not_lt_to_le_b. intro Hyx.
  assert (Hx0 : real_lt real_zero x).
  { destruct (el_real_lt_cotrans y x real_zero Hyx) as [Hy_lt_0 | H0_lt_x].
    - exact (match el_le_b_to_not_lt _ _ Hy0 Hy_lt_0 with end).
    - exact H0_lt_x. }
  assert (Hdiff_pos : real_lt real_zero (real_plus x (real_opp y))).
  { apply (RealSetoid.real_lt_compat
             (real_plus y (real_opp y)) real_zero
             (real_plus x (real_opp y)) (real_plus x (real_opp y))
             (ec_r_diff_zero y) (real_eq_refl _)).
    exact (real_lt_plus_compat_lt_le y x (real_opp y) (real_opp y) Hyx (real_le_refl _)). }
  assert (Hsum_pos : real_lt real_zero (real_plus x y)).
  { destruct (el_real_lt_cotrans real_zero x (real_opp y) Hx0) as [H0_ny | Hny_x].
    - assert (Hylt0 : real_lt y real_zero).
      { apply (RealSetoid.real_lt_compat
                 (real_plus real_zero y) y
                 (real_plus (real_opp y) y) real_zero).
        + apply real_eq_of_zero_diff; intro n; destruct y as [u Hu];
            cbn [projT1 real_plus real_zero fst snd]; apply qeq_imp_qeqT; ring.
        + apply real_eq_of_zero_diff; intro n; destruct y as [u Hu];
            cbn [projT1 real_plus real_opp real_zero fst snd]; apply qeq_imp_qeqT; ring.
        + exact (real_lt_plus_compat_lt_le real_zero (real_opp y) y y H0_ny (real_le_refl _)). }
      exact (match el_le_b_to_not_lt _ _ Hy0 Hylt0 with end).
    - apply (RealSetoid.real_lt_compat
               (real_plus (real_opp y) y) real_zero
               (real_plus x y) (real_plus x y)).
      + apply real_eq_of_zero_diff; intro n; destruct y as [u Hu];
          cbn [projT1 real_plus real_opp real_zero fst snd]; apply qeq_imp_qeqT; ring.
      + apply real_eq_refl.
      + exact (real_lt_plus_compat_lt_le (real_opp y) x y y Hny_x (real_le_refl _)). }
  assert (Hprod_pos : real_lt real_zero (real_mult (real_plus x (real_opp y)) (real_plus x y)))
    by exact (real_mult_positive _ _ Hdiff_pos Hsum_pos).
  apply (el_le_b_to_not_lt _ _ Hsq).
  apply (RealSetoid.real_lt_compat
           (real_plus real_zero (real_mult y y)) (real_mult y y)
           (real_plus (real_mult (real_plus x (real_opp y)) (real_plus x y)) (real_mult y y))
           (real_mult x x)).
  - apply real_eq_of_zero_diff; intro n; destruct y as [u Hu];
      cbn [projT1 real_plus real_zero real_mult fst snd]; apply qeq_imp_qeqT; ring.
  - apply real_eq_of_zero_diff; intro n; destruct x as [ux Hux]; destruct y as [uy Huy];
      cbn [projT1 real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
  - exact (real_lt_plus_compat_lt_le _ _ (real_mult y y) (real_mult y y) Hprod_pos (real_le_refl _)).
Defined.

(* Real part of any complex number is bounded above by its radius in real_le_b. *)
Lemma el_cRe_le_b_rad : forall (w : Cx) (R : Real),
  real_le_b real_zero R ->
  real_eq (c_norm_sq w) (real_mult R R) ->
  real_le_b (cRe w) R.
Proof.
  intros w R HR0 Hnorm.
  apply (el_sq_le_b_imp_le_b (cRe w) R HR0).
  apply el_not_lt_to_le_b. intro Hlt.
  assert (Hneg : real_lt (real_mult (cIm w) (cIm w)) real_zero).
  { apply (RealSetoid.real_lt_compat
             (real_plus (c_norm_sq w) (real_opp (real_mult (cRe w) (cRe w))))
             (real_mult (cIm w) (cIm w))
             (real_plus (real_mult (cRe w) (cRe w)) (real_opp (real_mult (cRe w) (cRe w))))
             real_zero).
    - apply real_eq_of_zero_diff; intro n; destruct w as [[u Hu] [v Hv]];
        cbn [projT1 cRe cIm c_norm_sq real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
    - exact (ec_r_diff_zero _).
    - apply (real_lt_plus_compat_lt_le (c_norm_sq w) (real_mult (cRe w) (cRe w))
               (real_opp (real_mult (cRe w) (cRe w))) (real_opp (real_mult (cRe w) (cRe w)))).
      + exact (RealSetoid.real_lt_compat (real_mult R R) (c_norm_sq w)
                 (real_mult (cRe w) (cRe w)) (real_mult (cRe w) (cRe w))
                 (real_eq_sym _ _ Hnorm) (real_eq_refl _) Hlt).
      + apply real_le_refl. }
  exact (el_le_b_to_not_lt _ _ (el_sq_nonneg_b (cIm w)) Hneg).
Defined.

(* Denominator lower bound: |1 - 2^(1-s)|^2 >=_b (2^(1-Re s) - 1)^2 for all s : Cx. *)
Theorem denom_lower_bound : forall s : Cx,
  real_le_b (real_mult (real_plus (two_pow_1ms_rad s) (real_opp real_one))
                       (real_plus (two_pow_1ms_rad s) (real_opp real_one)))
            (c_norm_sq (d09_denom s)).
Proof.
  intro s.
  set (w := two_pow_1ms s).
  set (R := two_pow_1ms_rad s).
  assert (HR0 : real_le_b real_zero R).
  { apply real_le_to_le_b. left. exact (el_rad_pos s). }
  assert (Hw_le_R : real_le_b (cRe w) R).
  { exact (el_cRe_le_b_rad w R HR0 (real_eq_sym _ _ (el_rad_sq_eq_norm s))). }
  apply el_not_lt_to_le_b. intro Hlt.
  (* c_norm_sq (1 - w) - (R - 1)^2 == 2 * (R - cRe w). *)
  assert (Hdiff_eq : real_eq
            (real_plus (c_norm_sq (d09_denom s))
                       (real_opp (real_mult (real_plus R (real_opp real_one))
                                            (real_plus R (real_opp real_one)))))
            (real_mult (real_const (2#1)) (real_plus R (real_opp (cRe w))))).
  { apply (real_eq_trans _
             (real_plus (real_plus (real_plus real_one (real_opp (real_mult (real_const (2#1)) (cRe w))))
                                   (c_norm_sq w))
                        (real_opp (real_mult (real_plus R (real_opp real_one))
                                             (real_plus R (real_opp real_one)))))).
    - apply RealSetoid.real_eq_plus_compat; [| apply real_eq_refl].
      unfold d09_denom. fold w.
      apply real_eq_of_zero_diff; intro n; destruct w as [[u Hu] [v Hv]];
        cbn [projT1 cRe cIm c_norm_sq c_plus c_opp c_one real_plus real_opp
             real_one real_zero real_const real_mult fst snd]; apply qeq_imp_qeqT; ring.
    - apply (real_eq_trans _
               (real_plus (real_plus (real_plus real_one (real_opp (real_mult (real_const (2#1)) (cRe w))))
                                     (real_mult R R))
                          (real_opp (real_mult (real_plus R (real_opp real_one))
                                               (real_plus R (real_opp real_one)))))).
      + apply RealSetoid.real_eq_plus_compat; [| apply real_eq_refl].
        apply RealSetoid.real_eq_plus_compat; [apply real_eq_refl |].
        exact (real_eq_sym _ _ (el_rad_sq_eq_norm s)).
      + apply real_eq_of_zero_diff; intro n; destruct w as [[u Hu] [v Hv]]; destruct R as [r Hr];
          cbn [projT1 cRe real_plus real_opp real_one real_const real_mult fst snd]; apply qeq_imp_qeqT; ring. }
  assert (H2_neg : real_lt (real_mult (real_const (2#1)) (real_plus R (real_opp (cRe w)))) real_zero).
  { apply (RealSetoid.real_lt_compat
             (real_plus (c_norm_sq (d09_denom s))
                        (real_opp (real_mult (real_plus R (real_opp real_one))
                                             (real_plus R (real_opp real_one)))))
             (real_mult (real_const (2#1)) (real_plus R (real_opp (cRe w))))
             (real_plus (real_mult (real_plus R (real_opp real_one))
                                   (real_plus R (real_opp real_one)))
                        (real_opp (real_mult (real_plus R (real_opp real_one))
                                             (real_plus R (real_opp real_one)))))
             real_zero
             Hdiff_eq (ec_r_diff_zero _)).
    exact (real_lt_plus_compat_lt_le _ _ _ _ Hlt (real_le_refl _)). }
  (* Multiply by 1/2 > 0 to get R - cRe w < 0, i.e., R < cRe w, contradicting Hw_le_R. *)
  assert (Hhalf_pos : real_lt real_zero (real_const (1#2))).
  { apply real_const_lt. reflexivity. }
  assert (HR_lt_w : real_lt R (cRe w)).
  { apply (RealSetoid.real_lt_compat
             (real_plus (real_mult (real_const (1#2))
                           (real_mult (real_const (2#1)) (real_plus R (real_opp (cRe w)))))
                        (cRe w))
             R
             (real_plus (real_mult (real_const (1#2)) real_zero) (cRe w))
             (cRe w)).
    - apply real_eq_of_zero_diff; intro n; destruct w as [[u Hu] [v Hv]]; destruct R as [r Hr];
        cbn [projT1 cRe real_plus real_opp real_const real_mult fst snd]; apply qeq_imp_qeqT; ring.
    - apply real_eq_of_zero_diff; intro n; destruct w as [[u Hu] [v Hv]];
        cbn [projT1 cRe real_plus real_zero real_const real_mult fst snd]; apply qeq_imp_qeqT; ring.
    - apply (real_lt_plus_compat_lt_le _ _ (cRe w) (cRe w)); [| apply real_le_refl].
      exact (real_lt_mult_compat _ _ _ Hhalf_pos H2_neg). }
  exact (el_le_b_to_not_lt _ _ Hw_le_R HR_lt_w).
Defined.

(* ===================================================================== *)
(* Section 4. Complex n-fold triangle inequality and eta-zeta limit.     *)
(* ===================================================================== *)

(* Transitivity and compatibility helpers for real_le_b. *)
Lemma el_le_b_trans : forall a b c : Real,
  real_le_b a b -> real_le_b b c -> real_le_b a c.
Proof.
  intros a b c Hab Hbc.
  apply el_not_lt_to_le_b. intro Hca.
  destruct (el_real_lt_cotrans c a b Hca) as [Hcb | Hba].
  - exact (el_le_b_to_not_lt _ _ Hbc Hcb).
  - exact (el_le_b_to_not_lt _ _ Hab Hba).
Defined.

Lemma el_le_b_compat : forall a a' b b' : Real,
  real_eq a a' -> real_eq b b' -> real_le_b a b -> real_le_b a' b'.
Proof.
  intros a a' b b' Ha Hb Hab.
  apply el_not_lt_to_le_b. intro Hlt.
  apply (el_le_b_to_not_lt _ _ Hab).
  exact (RealSetoid.real_lt_compat b' b a' a (real_eq_sym _ _ Hb) (real_eq_sym _ _ Ha) Hlt).
Defined.

Lemma el_le_b_plus_compat : forall a b c d : Real,
  real_le_b a b -> real_le_b c d -> real_le_b (real_plus a c) (real_plus b d).
Proof.
  intros a b c d Hab Hcd.
  intros eps Heps.
  assert (Hhalf_pos : real_lt real_zero (real_mult (real_const (1#2)) eps)).
  { apply real_mult_positive; [apply real_const_lt; reflexivity | exact Heps]. }
  assert (H1 : real_lt a (real_plus b (real_mult (real_const (1#2)) eps)))
    by exact (Hab _ Hhalf_pos).
  assert (H2 : real_lt c (real_plus d (real_mult (real_const (1#2)) eps)))
    by exact (Hcd _ Hhalf_pos).
  apply (RealSetoid.real_lt_compat
           (real_plus a c) (real_plus a c)
           (real_plus (real_plus b (real_mult (real_const (1#2)) eps))
                      (real_plus d (real_mult (real_const (1#2)) eps)))
           (real_plus (real_plus b d) eps)
           (real_eq_refl _)).
  - apply real_eq_of_zero_diff; intro n;
      destruct b as [ub Hub]; destruct d as [ud Hud]; destruct eps as [ue Hue];
      cbn [projT1 real_plus real_mult real_const fst snd]; apply qeq_imp_qeqT; ring.
  - exact (real_lt_plus_compat _ _ _ _ H1 H2).
Defined.

(* Positive scaling preserves real_le_b. *)
Lemma el_le_b_mult_pos : forall a b c : Real,
  real_lt real_zero c -> real_le_b a b -> real_le_b (real_mult a c) (real_mult b c).
Proof.
  intros a b c Hc Hab eps Heps.
  set (inv_c := real_inv_pos c Hc).
  assert (Hinv_pos : real_lt real_zero inv_c) by exact (real_inv_pos_pos c Hc).
  assert (Heps_c : real_lt real_zero (real_mult eps inv_c))
    by exact (real_mult_positive eps inv_c Heps Hinv_pos).
  assert (Hstep : real_lt a (real_plus b (real_mult eps inv_c)))
    by exact (Hab _ Heps_c).
  apply (RealSetoid.real_lt_compat
           (real_mult c a) (real_mult a c)
           (real_mult c (real_plus b (real_mult eps inv_c)))
           (real_plus (real_mult b c) eps)).
  - apply real_mult_comm.
  - apply (real_eq_trans _ (real_plus (real_mult c b) (real_mult c (real_mult eps inv_c)))).
    + apply real_eq_of_zero_diff; intro n;
        destruct c as [uc Huc]; destruct b as [ub Hub];
        destruct eps as [ue Hue]; destruct inv_c as [ui Hui];
        cbn [projT1 real_plus real_mult fst snd]; apply qeq_imp_qeqT; ring.
    + apply RealSetoid.real_eq_plus_compat; [apply real_mult_comm |].
      apply (real_eq_trans _ (real_mult eps (real_mult c inv_c))).
      * apply real_eq_of_zero_diff; intro n;
          destruct c as [uc Huc]; destruct eps as [ue Hue]; destruct inv_c as [ui Hui];
          cbn [projT1 real_mult fst snd]; apply qeq_imp_qeqT; ring.
      * apply (real_eq_trans _ (real_mult eps real_one)).
        -- exact (RealSetoid.real_eq_mult_compat _ _ _ _ (real_eq_refl _)
                    (real_inv_pos_correct c Hc)).
        -- apply real_eq_of_zero_diff; intro n; destruct eps as [ue Hue];
             cbn [projT1 real_mult real_one fst snd]; apply qeq_imp_qeqT; ring.
  - exact (real_lt_mult_compat _ _ _ Hc Hstep).
Defined.

(* Upper bound of any real number by a positive real: exist M > 0 with x < M. *)
Lemma el_real_lt_pos_bound : forall x : Real,
  sigT (fun M : Real => And (real_lt real_zero M) (real_lt x M)).
Proof.
  intro x.
  destruct (real_arch x) as [K [HK2 HK]].
  set (M := real_const (Z.of_nat K # 1)).
  exists M. split.
  - pose proof (S01_BaseRing.NatLe_drop_le 2 K HK2) as HK2le.
    apply real_const_lt. apply Qlt_to_QltT. unfold Qlt. simpl. lia.
  - exact HK.
Defined.

(* Nonnegative scaling preserves real_le_b. *)
Lemma el_le_b_mult_nonneg : forall a b c : Real,
  real_le_b real_zero c -> real_le_b a b -> real_le_b (real_mult a c) (real_mult b c).
Proof.
  intros a b c Hc0 Hab eps Heps.
  destruct (el_real_lt_pos_bound (real_plus b (real_opp a))) as [M [HM0 Hba_M]].
  assert (Hhalf_pos : real_lt real_zero (real_mult (real_const (1#2)) eps)).
  { apply real_mult_positive; [apply real_const_lt; reflexivity | exact Heps]. }
  set (d := real_mult (real_mult (real_const (1#2)) eps) (real_inv_pos M HM0)).
  assert (Hd_pos : real_lt real_zero d)
    by exact (real_mult_positive _ _ Hhalf_pos (real_inv_pos_pos M HM0)).
  assert (Hcd_pos : real_lt real_zero (real_plus c d)) by exact (Hc0 d Hd_pos).
  (* Step 1: a * (c + d) < b * (c + d) + eps/2. *)
  assert (H1 : real_lt (real_mult a (real_plus c d))
                       (real_plus (real_mult b (real_plus c d)) (real_mult (real_const (1#2)) eps)))
    by exact (el_le_b_mult_pos a b (real_plus c d) Hcd_pos Hab _ Hhalf_pos).
  (* Step 2: (b - a) * d < M * d == eps/2. *)
  assert (H2 : real_lt (real_mult (real_plus b (real_opp a)) d)
                       (real_mult (real_const (1#2)) eps)).
  { apply (RealSetoid.real_lt_compat
             (real_mult d (real_plus b (real_opp a)))
             (real_mult (real_plus b (real_opp a)) d)
             (real_mult d M)
             (real_mult (real_const (1#2)) eps)).
    - apply real_mult_comm.
    - unfold d.
      apply (real_eq_trans _ (real_mult (real_mult (real_const (1#2)) eps)
                                        (real_mult M (real_inv_pos M HM0)))).
      + apply real_eq_of_zero_diff; intro n;
          destruct (real_inv_pos M HM0) as [ui Hui];
          destruct eps as [ue Hue]; destruct M as [um Hum];
          cbn [projT1 real_mult real_const fst snd]; apply qeq_imp_qeqT; ring.
      + apply (real_eq_trans _ (real_mult (real_mult (real_const (1#2)) eps) real_one)).
        * exact (RealSetoid.real_eq_mult_compat _ _ _ _ (real_eq_refl _)
                   (real_inv_pos_correct M HM0)).
        * apply real_eq_of_zero_diff; intro n; destruct eps as [ue Hue];
            cbn [projT1 real_mult real_one real_const fst snd]; apply qeq_imp_qeqT; ring.
    - exact (real_lt_mult_compat _ _ _ Hd_pos Hba_M). }
  (* Combine: a*c = a*(c+d) + (b-a)*d - b*d < b*(c+d) + eps/2 + eps/2 - b*d = b*c + eps. *)
  apply (RealSetoid.real_lt_compat
           (real_plus (real_plus (real_mult a (real_plus c d))
                                 (real_mult (real_plus b (real_opp a)) d))
                      (real_opp (real_mult b d)))
           (real_mult a c)
           (real_plus (real_plus (real_plus (real_mult b (real_plus c d))
                                            (real_mult (real_const (1#2)) eps))
                                 (real_mult (real_const (1#2)) eps))
                      (real_opp (real_mult b d)))
           (real_plus (real_mult b c) eps)).
  - apply real_eq_of_zero_diff; intro n;
      destruct a as [ua Hua]; destruct b as [ub Hub];
      destruct c as [uc Huc]; destruct d as [ud Hud];
      cbn [projT1 real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
  - apply real_eq_of_zero_diff; intro n;
      destruct b as [ub Hub]; destruct c as [uc Huc];
      destruct d as [ud Hud]; destruct eps as [ue Hue];
      cbn [projT1 real_plus real_opp real_mult real_const fst snd]; apply qeq_imp_qeqT; ring.
  - apply (real_lt_plus_compat_lt_le _ _ (real_opp (real_mult b d)) (real_opp (real_mult b d)));
      [| apply real_le_refl].
    exact (real_lt_plus_compat _ _ _ _ H1 H2).
Defined.

(* Complex triangle inequality in squared-modulus Bishop order:
   if |u|^2 <=_b r1^2 and |v|^2 <=_b r2^2 with 0 <=_b r1, r2, then |u+v|^2 <=_b (r1+r2)^2. *)
Lemma el_c_norm_sq_add_le_b : forall (u v : Cx) (r1 r2 : Real),
  real_le_b real_zero r1 ->
  real_le_b real_zero r2 ->
  real_le_b (c_norm_sq u) (real_mult r1 r1) ->
  real_le_b (c_norm_sq v) (real_mult r2 r2) ->
  real_le_b (c_norm_sq (c_plus u v)) (real_mult (real_plus r1 r2) (real_plus r1 r2)).
Proof.
  intros u v r1 r2 Hr1 Hr2 Hu Hv.
  set (D := real_plus (real_mult (cRe u) (cRe v)) (real_mult (cIm u) (cIm v))).
  assert (Hr1r2 : real_le_b real_zero (real_mult r1 r2)).
  { apply (el_le_b_compat (real_mult real_zero r2) real_zero
             (real_mult r1 r2) (real_mult r1 r2)).
    - apply real_eq_of_zero_diff; intro n; destruct r2 as [u2 Hu2];
        cbn [projT1 real_mult real_zero fst snd]; apply qeq_imp_qeqT; ring.
    - apply real_eq_refl.
    - exact (el_le_b_mult_nonneg real_zero r1 r2 Hr2 Hr1). }
  (* Step 1: Cauchy-Schwarz D^2 <=_b |u|^2 * |v|^2. *)
  assert (Hcs : real_le_b (real_mult D D) (real_mult (c_norm_sq u) (c_norm_sq v))).
  { set (cross := real_plus (real_mult (cRe u) (cIm v))
                            (real_opp (real_mult (cIm u) (cRe v)))).
    apply (el_le_b_compat
             (real_plus (real_mult D D) real_zero) (real_mult D D)
             (real_plus (real_mult D D) (real_mult cross cross))
             (real_mult (c_norm_sq u) (c_norm_sq v))).
    - apply real_eq_of_zero_diff; intro n; destruct D as [ud Hud];
        cbn [projT1 real_plus real_zero real_mult fst snd]; apply qeq_imp_qeqT; ring.
    - unfold D, cross.
      apply real_eq_of_zero_diff; intro n;
        destruct u as [[u1 Hu1] [u2 Hu2]]; destruct v as [[v1 Hv1] [v2 Hv2]];
        cbn [projT1 cRe cIm c_norm_sq real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
    - apply el_le_b_plus_compat.
      + apply real_le_to_le_b. apply real_le_refl.
      + exact (el_sq_nonneg_b cross). }
  (* Step 2: |u|^2 * |v|^2 <=_b (r1 * r2)^2. *)
  assert (Huv_le : real_le_b (real_mult (c_norm_sq u) (c_norm_sq v))
                             (real_mult (real_mult r1 r2) (real_mult r1 r2))).
  { assert (Hu0 : real_le_b real_zero (c_norm_sq u)).
    { unfold c_norm_sq.
      apply (el_le_b_compat (real_plus real_zero real_zero) real_zero
               (real_plus (real_mult (cRe u) (cRe u)) (real_mult (cIm u) (cIm u)))
               (real_plus (real_mult (cRe u) (cRe u)) (real_mult (cIm u) (cIm u)))).
      - apply real_eq_of_zero_diff; intro n; cbn [projT1 real_plus real_zero fst snd]; apply qeq_imp_qeqT; ring.
      - apply real_eq_refl.
      - exact (el_le_b_plus_compat _ _ _ _ (el_sq_nonneg_b (cRe u)) (el_sq_nonneg_b (cIm u))). }
    assert (Hr2sq0 : real_le_b real_zero (real_mult r2 r2)) by exact (el_sq_nonneg_b r2).
    apply (el_le_b_trans _ (real_mult (c_norm_sq u) (real_mult r2 r2))).
    - apply (el_le_b_compat
               (real_mult (c_norm_sq v) (c_norm_sq u)) (real_mult (c_norm_sq u) (c_norm_sq v))
               (real_mult (real_mult r2 r2) (c_norm_sq u)) (real_mult (c_norm_sq u) (real_mult r2 r2))
               (real_mult_comm _ _) (real_mult_comm _ _)).
      exact (el_le_b_mult_nonneg _ _ _ Hu0 Hv).
    - apply (el_le_b_compat
               (real_mult (c_norm_sq u) (real_mult r2 r2)) (real_mult (c_norm_sq u) (real_mult r2 r2))
               (real_mult (real_mult r1 r1) (real_mult r2 r2))
               (real_mult (real_mult r1 r2) (real_mult r1 r2))
               (real_eq_refl _)).
      + apply real_eq_of_zero_diff; intro n; destruct r1 as [u1 Hu1]; destruct r2 as [u2 Hu2];
          cbn [projT1 real_mult fst snd]; apply qeq_imp_qeqT; ring.
      + exact (el_le_b_mult_nonneg _ _ _ Hr2sq0 Hu). }
  (* Step 3: D <=_b r1 * r2. *)
  assert (HD_le : real_le_b D (real_mult r1 r2))
    by exact (el_sq_le_b_imp_le_b D (real_mult r1 r2) Hr1r2 (el_le_b_trans _ _ _ Hcs Huv_le)).
  (* Step 4: |u+v|^2 = |u|^2 + |v|^2 + 2*D <=_b r1^2 + r2^2 + 2*r1*r2 = (r1+r2)^2. *)
  apply (el_le_b_compat
           (real_plus (real_plus (c_norm_sq u) (c_norm_sq v))
                      (real_plus D D))
           (c_norm_sq (c_plus u v))
           (real_plus (real_plus (real_mult r1 r1) (real_mult r2 r2))
                      (real_plus (real_mult r1 r2) (real_mult r1 r2)))
           (real_mult (real_plus r1 r2) (real_plus r1 r2))).
  - unfold D.
    apply real_eq_of_zero_diff; intro n;
      destruct u as [[u1 Hu1] [u2 Hu2]]; destruct v as [[v1 Hv1] [v2 Hv2]];
      cbn [projT1 cRe cIm c_norm_sq c_plus real_plus real_mult fst snd]; apply qeq_imp_qeqT; ring.
  - apply real_eq_of_zero_diff; intro n; destruct r1 as [u1 Hu1]; destruct r2 as [u2 Hu2];
      cbn [projT1 real_plus real_mult fst snd]; apply qeq_imp_qeqT; ring.
  - apply el_le_b_plus_compat.
    + exact (el_le_b_plus_compat _ _ _ _ Hu Hv).
    + exact (el_le_b_plus_compat _ _ _ _ HD_le HD_le).
Defined.

(* Squared modulus of a single Dirichlet term n^(-s) equals (n^(-Re s))^2. *)
Lemma el_c_powq_norm_sq : forall (n : nat) (Hn : NatLe 1 n) (s : Cx),
  real_eq (c_norm_sq (c_powq nat_real_pos n Hn s))
          (real_mult (GaC2_02_AbsConvTailBound_b.r_npow nat_real_pos (cRe s) n Hn)
                     (GaC2_02_AbsConvTailBound_b.r_npow nat_real_pos (cRe s) n Hn)).
Proof.
  intros n Hn s.
  unfold c_powq, GaC2_02_AbsConvTailBound_b.r_npow, r_ln.
  apply (real_eq_trans _
           (cauchy_real_exp
              (real_plus (cRe (c_scale (real_opp real_one)
                                 (c_mult s (c_of_real (real_log (nat_real n) (nat_real_pos n Hn))))))
                         (cRe (c_scale (real_opp real_one)
                                 (c_mult s (c_of_real (real_log (nat_real n) (nat_real_pos n Hn))))))))).
  - exact (gaC1_16_norm_sq_exp _).
  - apply (real_eq_trans _
             (cauchy_real_exp
                (real_plus (real_mult (real_opp (cRe s)) (real_log (nat_real n) (nat_real_pos n Hn)))
                           (real_mult (real_opp (cRe s)) (real_log (nat_real n) (nat_real_pos n Hn)))))).
    + apply cauchy_real_exp_wd.
      assert (Harg : real_eq
                (cRe (c_scale (real_opp real_one)
                        (c_mult s (c_of_real (real_log (nat_real n) (nat_real_pos n Hn))))))
                (real_mult (real_opp (cRe s)) (real_log (nat_real n) (nat_real_pos n Hn)))).
      { apply real_eq_of_zero_diff; intro k;
          destruct s as [[u Hu] [v Hv]];
          destruct (real_log (nat_real n) (nat_real_pos n Hn)) as [l Hl];
          cbn [projT1 cRe cIm c_scale c_mult c_of_real real_opp real_one real_zero
               real_plus real_mult fst snd]; apply qeq_imp_qeqT; ring. }
      exact (RealSetoid.real_eq_plus_compat _ _ _ _ Harg Harg).
    + exact (cauchy_real_exp_plus _ _).
Defined.

(* Complex n-fold triangle inequality for the Dirichlet tail (discharges Hnormtri). *)
Theorem c_tail_norm_sq_le_b : forall (M N : nat) (s : Cx),
  real_le_b (c_norm_sq (c_tail nat_real_pos M N s))
            (real_mult (r_tsum nat_real_pos (cRe s) M N)
                       (r_tsum nat_real_pos (cRe s) M N)).
Proof.
  intros M N s.
  induction N as [|m IH].
  - cbn [c_tail r_tsum].
    apply (el_le_b_compat real_zero (c_norm_sq c_zero) real_zero (real_mult real_zero real_zero)).
    + apply real_eq_of_zero_diff; intro k;
        cbn [projT1 c_norm_sq c_zero cRe cIm real_plus real_mult real_zero fst snd]; apply qeq_imp_qeqT; ring.
    + apply real_eq_of_zero_diff; intro k;
        cbn [projT1 real_mult real_zero fst snd]; apply qeq_imp_qeqT; ring.
    + apply real_le_to_le_b. apply real_le_refl.
  - cbn [c_tail r_tsum].
    assert (Htsum0 : real_le_b real_zero (r_tsum nat_real_pos (cRe s) M m)).
    { apply real_le_to_le_b. exact (r_tsum_ge0 nat_real_pos (cRe s) M m). }
    destruct (Nat.ltb M (S m)) eqn:Hlt.
    + apply (el_c_norm_sq_add_le_b _ _ _ _ Htsum0).
      * apply real_le_to_le_b. left. unfold GaC2_02_AbsConvTailBound_b.r_npow.
        apply cauchy_real_exp_pos.
      * exact IH.
      * apply (el_le_b_compat _ _ _ _ (real_eq_sym _ _ (el_c_powq_norm_sq (S m) (NatLe_one_S m) s))
                 (real_eq_refl _)).
        apply real_le_to_le_b. apply real_le_refl.
    + apply (el_c_norm_sq_add_le_b _ _ _ _ Htsum0).
      * apply real_le_to_le_b. apply real_le_refl.
      * exact IH.
      * apply (el_le_b_compat real_zero (c_norm_sq c_zero) real_zero (real_mult real_zero real_zero)).
        -- apply real_eq_of_zero_diff; intro k;
             cbn [projT1 c_norm_sq c_zero cRe cIm real_plus real_mult real_zero fst snd]; apply qeq_imp_qeqT; ring.
        -- apply real_eq_of_zero_diff; intro k;
             cbn [projT1 real_mult real_zero fst snd]; apply qeq_imp_qeqT; ring.
        -- apply real_le_to_le_b. apply real_le_refl.
Defined.

(* If |a - b| < eps for every positive rational eps, then real_eq a b. *)
Lemma el_real_eq_of_eps_band : forall a b : Real,
  (forall eps : Q, QltT 0 eps ->
    And (real_lt (real_plus a (real_opp b)) (real_const eps))
        (real_lt (real_plus b (real_opp a)) (real_const eps))) ->
  real_eq a b.
Proof.
  intros a b Hband eps Heps.
  destruct (Hband eps Heps) as [Hab Hba].
  destruct Hab as [d1 [Hd1 [N1 HN1]]].
  destruct Hba as [d2 [Hd2 [N2 HN2]]].
  exists (Nat.max N1 N2). intros n Hn.
  assert (Hn1 : NatLe N1 n) by (apply NatLe_lift; pose proof (NatLe_drop _ _ Hn); lia).
  assert (Hn2 : NatLe N2 n) by (apply NatLe_lift; pose proof (NatLe_drop _ _ Hn); lia).
  assert (H1 : (d1 < projT1 (real_const eps) n - projT1 (real_plus a (real_opp b)) n)%Q)
    by (apply QltT_to_Qlt; exact (HN1 n Hn1)).
  assert (H2 : (d2 < projT1 (real_const eps) n - projT1 (real_plus b (real_opp a)) n)%Q)
    by (apply QltT_to_Qlt; exact (HN2 n Hn2)).
  assert (Hd1q : (0 < d1)%Q) by (apply QltT_to_Qlt; exact Hd1).
  assert (Hd2q : (0 < d2)%Q) by (apply QltT_to_Qlt; exact Hd2).
  destruct a as [ua Hua]. destruct b as [ub Hub].
  cbn [projT1 real_const real_plus real_opp fst snd] in H1, H2 |- *.
  apply Qlt_to_QltT. apply Qabs_Qlt_condition. split.
  - assert (Hlt : (0 < eps - (ub n + - ua n))%Q) by exact (Qlt_trans _ _ _ Hd2q H2).
    assert (Heq : (ua n - ub n - - eps == eps - (ub n + - ua n))%Q) by ring.
    apply Qlt_minus_iff. rewrite Heq. exact Hlt.
  - assert (Hlt : (0 < eps - (ua n + - ub n))%Q) by exact (Qlt_trans _ _ _ Hd1q H1).
    assert (Heq : (eps - (ua n - ub n) == eps - (ua n + - ub n))%Q) by ring.
    apply Qlt_minus_iff. rewrite Heq. exact Hlt.
Defined.

(* Component bounds from squared-modulus bound |z|^2 <=_b R^2 with 0 <=_b R. *)
Lemma el_c_norm_sq_le_b_comp : forall (z : Cx) (R : Real),
  real_le_b real_zero R ->
  real_le_b (c_norm_sq z) (real_mult R R) ->
  And (And (real_le_b (cRe z) R) (real_le_b (real_opp (cRe z)) R))
      (And (real_le_b (cIm z) R) (real_le_b (real_opp (cIm z)) R)).
Proof.
  intros z R HR0 Hnorm.
  assert (Hre_sq : real_le_b (real_mult (cRe z) (cRe z)) (c_norm_sq z)).
  { unfold c_norm_sq.
    apply (el_le_b_compat
             (real_plus (real_mult (cRe z) (cRe z)) real_zero) (real_mult (cRe z) (cRe z))
             (real_plus (real_mult (cRe z) (cRe z)) (real_mult (cIm z) (cIm z)))
             (real_plus (real_mult (cRe z) (cRe z)) (real_mult (cIm z) (cIm z)))).
    - apply real_eq_of_zero_diff; intro k; destruct z as [[u Hu] [v Hv]];
        cbn [projT1 cRe real_plus real_zero real_mult fst snd]; apply qeq_imp_qeqT; ring.
    - apply real_eq_refl.
    - apply el_le_b_plus_compat; [apply real_le_to_le_b; apply real_le_refl | exact (el_sq_nonneg_b (cIm z))]. }
  assert (Him_sq : real_le_b (real_mult (cIm z) (cIm z)) (c_norm_sq z)).
  { unfold c_norm_sq.
    apply (el_le_b_compat
             (real_plus real_zero (real_mult (cIm z) (cIm z))) (real_mult (cIm z) (cIm z))
             (real_plus (real_mult (cRe z) (cRe z)) (real_mult (cIm z) (cIm z)))
             (real_plus (real_mult (cRe z) (cRe z)) (real_mult (cIm z) (cIm z)))).
    - apply real_eq_of_zero_diff; intro k; destruct z as [[u Hu] [v Hv]];
        cbn [projT1 cIm real_plus real_zero real_mult fst snd]; apply qeq_imp_qeqT; ring.
    - apply real_eq_refl.
    - apply el_le_b_plus_compat; [exact (el_sq_nonneg_b (cRe z)) | apply real_le_to_le_b; apply real_le_refl]. }
  assert (Hre_R : real_le_b (real_mult (cRe z) (cRe z)) (real_mult R R))
    by exact (el_le_b_trans _ _ _ Hre_sq Hnorm).
  assert (Him_R : real_le_b (real_mult (cIm z) (cIm z)) (real_mult R R))
    by exact (el_le_b_trans _ _ _ Him_sq Hnorm).
  split; split.
  - exact (el_sq_le_b_imp_le_b (cRe z) R HR0 Hre_R).
  - apply (el_sq_le_b_imp_le_b (real_opp (cRe z)) R HR0).
    apply (el_le_b_compat (real_mult (cRe z) (cRe z)) (real_mult (real_opp (cRe z)) (real_opp (cRe z)))
             (real_mult R R) (real_mult R R)); [| apply real_eq_refl | exact Hre_R].
    apply real_eq_of_zero_diff; intro k; destruct z as [[u Hu] [v Hv]];
      cbn [projT1 cRe real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
  - exact (el_sq_le_b_imp_le_b (cIm z) R HR0 Him_R).
  - apply (el_sq_le_b_imp_le_b (real_opp (cIm z)) R HR0).
    apply (el_le_b_compat (real_mult (cIm z) (cIm z)) (real_mult (real_opp (cIm z)) (real_opp (cIm z)))
             (real_mult R R) (real_mult R R)); [| apply real_eq_refl | exact Him_R].
    apply real_eq_of_zero_diff; intro k; destruct z as [[u Hu] [v Hv]];
      cbn [projT1 cIm real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
Defined.

(* Bridge: r_m1sig M equals r_npow0 (r_sub1 sig) M. *)
Lemma el_r_m1sig_eq_npow0 : forall (sig : Real) (M : nat) (HM : NatLe 1 M),
  real_eq (r_m1sig nat_real_pos sig M HM)
          (r_npow0 (r_sub1 sig) nat_real_pos M HM).
Proof.
  intros sig M HM.
  unfold r_m1sig, r_ln.
  apply (real_eq_sym _ _).
  exact (mn_slice_exp0 (r_sub1 sig) nat_real_pos M HM).
Defined.

(* Helper: real_le_b x y and real_lt y z imply real_lt x z. *)
Lemma el_le_b_lt_trans : forall x y z : Real,
  real_le_b x y -> real_lt y z -> real_lt x z.
Proof.
  intros x y z Hxy Hyz.
  destruct (el_real_lt_cotrans y z x Hyz) as [Hyx | Hxz].
  - exact (match el_le_b_to_not_lt _ _ Hxy Hyx with end).
  - exact Hxz.
Defined.

(* Helper: real_lt (real_plus a (real_opp b)) c from a < b + c. *)
Lemma el_lt_diff_of_plus : forall a b c : Real,
  real_lt a (real_plus b c) -> real_lt (real_plus a (real_opp b)) c.
Proof.
  intros a b c H.
  apply (RealSetoid.real_lt_compat
           (real_plus a (real_opp b)) (real_plus a (real_opp b))
           (real_plus (real_plus b c) (real_opp b)) c
           (real_eq_refl _)).
  - apply real_eq_of_zero_diff; intro k; destruct b as [ub Hub]; destruct c as [uc Huc];
      cbn [projT1 real_plus real_opp fst snd]; apply qeq_imp_qeqT; ring.
  - exact (real_lt_plus_compat_lt_le _ _ (real_opp b) (real_opp b) H (real_le_refl _)).
Defined.

(* Helper: real_lt (real_plus b (real_opp a)) c from b - c < a. *)
Lemma el_lt_diff_of_minus : forall a b c : Real,
  real_lt (real_plus b (real_opp c)) a -> real_lt (real_plus b (real_opp a)) c.
Proof.
  intros a b c H.
  apply (RealSetoid.real_lt_compat
           (real_plus (real_plus b (real_opp c)) (real_plus c (real_opp a)))
           (real_plus b (real_opp a))
           (real_plus a (real_plus c (real_opp a)))
           c).
  - apply real_eq_of_zero_diff; intro k;
      destruct a as [ua Hua]; destruct b as [ub Hub]; destruct c as [uc Huc];
      cbn [projT1 real_plus real_opp fst snd]; apply qeq_imp_qeqT; ring.
  - apply real_eq_of_zero_diff; intro k;
      destruct a as [ua Hua]; destruct c as [uc Huc];
      cbn [projT1 real_plus real_opp fst snd]; apply qeq_imp_qeqT; ring.
  - exact (real_lt_plus_compat_lt_le _ _ (real_plus c (real_opp a)) (real_plus c (real_opp a))
             H (real_le_refl _)).
Defined.

(* Helper: if -B < x and x < B with 0 < B, then x^2 <=_b B^2. *)
Lemma el_band_to_sq_le_b : forall x B : Real,
  real_lt real_zero B ->
  real_lt (real_opp B) x ->
  real_lt x B ->
  real_le_b (real_mult x x) (real_mult B B).
Proof.
  intros x B HB0 Hlo Hhi.
  assert (H1 : real_lt real_zero (real_plus B (real_opp x))).
  { apply (RealSetoid.real_lt_compat (real_plus x (real_opp x)) real_zero
             (real_plus B (real_opp x)) (real_plus B (real_opp x))
             (ec_r_diff_zero x) (real_eq_refl _)).
    exact (real_lt_plus_compat_lt_le x B (real_opp x) (real_opp x) Hhi (real_le_refl _)). }
  assert (H2 : real_lt real_zero (real_plus B x)).
  { apply (RealSetoid.real_lt_compat (real_plus B (real_opp B)) real_zero
             (real_plus B x) (real_plus B x)
             (ec_r_diff_zero B) (real_eq_refl _)).
    exact (real_lt_plus_compat_le_lt B B (real_opp B) x (real_le_refl B) Hlo). }
  assert (Hprod : real_lt real_zero (real_mult (real_plus B (real_opp x)) (real_plus B x)))
    by exact (real_mult_positive _ _ H1 H2).
  apply real_le_to_le_b. left.
  apply (RealSetoid.real_lt_compat
           (real_plus (real_mult x x) real_zero) (real_mult x x)
           (real_plus (real_mult x x) (real_mult (real_plus B (real_opp x)) (real_plus B x)))
           (real_mult B B)).
  - apply real_eq_of_zero_diff; intro k; destruct x as [ux Hux];
      cbn [projT1 real_plus real_zero real_mult fst snd]; apply qeq_imp_qeqT; ring.
  - apply real_eq_of_zero_diff; intro k; destruct x as [ux Hux]; destruct B as [ub Hub];
      cbn [projT1 real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
  - exact (real_lt_plus_compat_le_lt _ _ _ _ (real_le_refl _) Hprod).
Defined.

(* Helper: if |Re z| < B and |Im z| < B with 0 < B, then |z|^2 <=_b (2*B)^2. *)
Lemma el_comp_band_to_norm_sq : forall (z : Cx) (B : Real),
  real_lt real_zero B ->
  real_lt (real_opp B) (cRe z) -> real_lt (cRe z) B ->
  real_lt (real_opp B) (cIm z) -> real_lt (cIm z) B ->
  real_le_b (c_norm_sq z) (real_mult (real_plus B B) (real_plus B B)).
Proof.
  intros z B HB0 Hre1 Hre2 Him1 Him2.
  assert (Hre_sq : real_le_b (real_mult (cRe z) (cRe z)) (real_mult B B))
    by exact (el_band_to_sq_le_b (cRe z) B HB0 Hre1 Hre2).
  assert (Him_sq : real_le_b (real_mult (cIm z) (cIm z)) (real_mult B B))
    by exact (el_band_to_sq_le_b (cIm z) B HB0 Him1 Him2).
  apply (el_le_b_trans _ (real_plus (real_mult B B) (real_mult B B))).
  - unfold c_norm_sq. exact (el_le_b_plus_compat _ _ _ _ Hre_sq Him_sq).
  - apply (el_le_b_compat
             (real_plus (real_plus (real_mult B B) (real_mult B B)) real_zero)
             (real_plus (real_mult B B) (real_mult B B))
             (real_plus (real_plus (real_mult B B) (real_mult B B))
                        (real_plus (real_mult B B) (real_mult B B)))
             (real_mult (real_plus B B) (real_plus B B))).
    + apply real_eq_of_zero_diff; intro k; destruct B as [ub Hub];
        cbn [projT1 real_plus real_zero real_mult fst snd]; apply qeq_imp_qeqT; ring.
    + apply real_eq_of_zero_diff; intro k; destruct B as [ub Hub];
        cbn [projT1 real_plus real_mult fst snd]; apply qeq_imp_qeqT; ring.
    + apply el_le_b_plus_compat; [apply real_le_to_le_b; apply real_le_refl |].
      apply (el_le_b_compat (real_plus real_zero real_zero) real_zero
               (real_plus (real_mult B B) (real_mult B B))
               (real_plus (real_mult B B) (real_mult B B))).
      * apply real_eq_of_zero_diff; intro k; cbn [projT1 real_plus real_zero fst snd]; apply qeq_imp_qeqT; ring.
      * apply real_eq_refl.
      * exact (el_le_b_plus_compat _ _ _ _ (el_sq_nonneg_b B) (el_sq_nonneg_b B)).
Defined.

(* Helper: product squared-modulus bound from factor bounds. *)
Lemma el_cmult_norm_sq_le_b : forall (u v : Cx) (R1 R2 : Real),
  real_le_b real_zero R1 -> real_le_b real_zero R2 ->
  real_le_b (c_norm_sq u) (real_mult R1 R1) ->
  real_le_b (c_norm_sq v) (real_mult R2 R2) ->
  real_le_b (c_norm_sq (c_mult u v)) (real_mult (real_mult R1 R2) (real_mult R1 R2)).
Proof.
  intros u v R1 R2 HR1 HR2 Hu Hv.
  assert (Hu0 : real_le_b real_zero (c_norm_sq u)).
  { unfold c_norm_sq.
    apply (el_le_b_compat (real_plus real_zero real_zero) real_zero
             (real_plus (real_mult (cRe u) (cRe u)) (real_mult (cIm u) (cIm u)))
             (real_plus (real_mult (cRe u) (cRe u)) (real_mult (cIm u) (cIm u)))).
    - apply real_eq_of_zero_diff; intro k; cbn [projT1 real_plus real_zero fst snd]; apply qeq_imp_qeqT; ring.
    - apply real_eq_refl.
    - exact (el_le_b_plus_compat _ _ _ _ (el_sq_nonneg_b (cRe u)) (el_sq_nonneg_b (cIm u))). }
  assert (HR2sq0 : real_le_b real_zero (real_mult R2 R2)) by exact (el_sq_nonneg_b R2).
  apply (el_le_b_compat (real_mult (c_norm_sq u) (c_norm_sq v)) (c_norm_sq (c_mult u v))
           (real_mult (real_mult R1 R2) (real_mult R1 R2))
           (real_mult (real_mult R1 R2) (real_mult R1 R2))
           (real_eq_sym _ _ (c_norm_sq_mul u v)) (real_eq_refl _)).
  apply (el_le_b_trans _ (real_mult (c_norm_sq u) (real_mult R2 R2))).
  - apply (el_le_b_compat
             (real_mult (c_norm_sq v) (c_norm_sq u)) (real_mult (c_norm_sq u) (c_norm_sq v))
             (real_mult (real_mult R2 R2) (c_norm_sq u)) (real_mult (c_norm_sq u) (real_mult R2 R2))
             (real_mult_comm _ _) (real_mult_comm _ _)).
    exact (el_le_b_mult_nonneg _ _ _ Hu0 Hv).
  - apply (el_le_b_compat
             (real_mult (c_norm_sq u) (real_mult R2 R2)) (real_mult (c_norm_sq u) (real_mult R2 R2))
             (real_mult (real_mult R1 R1) (real_mult R2 R2))
             (real_mult (real_mult R1 R2) (real_mult R1 R2))
             (real_eq_refl _)).
    + apply real_eq_of_zero_diff; intro k; destruct R1 as [u1 Hu1]; destruct R2 as [u2 Hu2];
        cbn [projT1 real_mult fst snd]; apply qeq_imp_qeqT; ring.
    + exact (el_le_b_mult_nonneg _ _ _ HR2sq0 Hu).
Defined.

(* Complex eta-zeta limit identity on Re(s) > 1:
   if eta_N(s) -> eta_s and zeta_N(s) -> zeta_s, then eta_s == (1 - 2^(1-s)) * zeta_s. *)
Theorem eta_zeta_limit : forall (s eta_s zeta_s : Cx),
  real_lt real_one (cRe s) ->
  c_lim (fun N => eta_part nat_real_pos N s) eta_s ->
  c_lim (fun N => c_zeta_part nat_real_pos N s) zeta_s ->
  c_eq eta_s (c_mult (d09_denom s) zeta_s).
Proof.
  intros s eta_s zeta_s Hsig1 [Heta_re Heta_im] [Hzeta_re Hzeta_im].
  set (d := d09_denom s).
  set (sig := cRe s).
  set (sig_m1 := r_sub1 sig).
  assert (Hsig_m1 : real_lt real_zero sig_m1).
  { unfold sig_m1, r_sub1.
    apply (RealSetoid.real_lt_compat
             (real_plus real_one (real_opp real_one)) real_zero
             (real_plus sig (real_opp real_one)) (real_plus sig (real_opp real_one))
             (ec_r_diff_zero real_one) (real_eq_refl _)).
    exact (real_lt_plus_compat_lt_le real_one sig (real_opp real_one) (real_opp real_one)
             Hsig1 (real_le_refl _)). }
  (* Rational upper bound Bd_q >= 2 for |cRe d| and |cIm d|. *)
  destruct (real_arch (cRe d)) as [K1 [HK1_2 HK1]].
  destruct (real_arch (real_opp (cRe d))) as [K2 [HK2_2 HK2]].
  destruct (real_arch (cIm d)) as [K3 [HK3_2 HK3]].
  destruct (real_arch (real_opp (cIm d))) as [K4 [HK4_2 HK4]].
  set (Kd := S (Nat.max K1 (Nat.max K2 (Nat.max K3 K4)))).
  set (Bd_q := (Z.of_nat Kd # 1)).
  assert (HBd_q_pos : QltT 0 Bd_q).
  { apply Qlt_to_QltT. unfold Bd_q, Kd, Qlt. simpl. lia. }
  assert (HBd_R_pos : real_lt real_zero (real_const Bd_q))
    by (apply real_const_lt; exact HBd_q_pos).
  assert (Hd_re_ub : real_lt (cRe d) (real_const Bd_q)).
  { apply (real_lt_trans _ (real_const (Z.of_nat K1 # 1)) _ HK1).
    apply real_const_lt. apply Qlt_to_QltT. unfold Bd_q, Kd, Qlt. simpl. lia. }
  assert (Hd_re_lb : real_lt (real_opp (real_const Bd_q)) (cRe d)).
  { apply (RealSetoid.real_lt_compat
             (real_opp (real_const Bd_q)) (real_opp (real_const Bd_q))
             (real_opp (real_opp (cRe d))) (cRe d)
             (real_eq_refl _) (r_opp_invol _)).
    apply real_opp_lt_compat.
    apply (real_lt_trans _ (real_const (Z.of_nat K2 # 1)) _ HK2).
    apply real_const_lt. apply Qlt_to_QltT. unfold Bd_q, Kd, Qlt. simpl. lia. }
  assert (Hd_im_ub : real_lt (cIm d) (real_const Bd_q)).
  { apply (real_lt_trans _ (real_const (Z.of_nat K3 # 1)) _ HK3).
    apply real_const_lt. apply Qlt_to_QltT. unfold Bd_q, Kd, Qlt. simpl. lia. }
  assert (Hd_im_lb : real_lt (real_opp (real_const Bd_q)) (cIm d)).
  { apply (RealSetoid.real_lt_compat
             (real_opp (real_const Bd_q)) (real_opp (real_const Bd_q))
             (real_opp (real_opp (cIm d))) (cIm d)
             (real_eq_refl _) (r_opp_invol _)).
    apply real_opp_lt_compat.
    apply (real_lt_trans _ (real_const (Z.of_nat K4 # 1)) _ HK4).
    apply real_const_lt. apply Qlt_to_QltT. unfold Bd_q, Kd, Qlt. simpl. lia. }
  assert (Hd_norm : real_le_b (c_norm_sq d)
                      (real_mult (real_plus (real_const Bd_q) (real_const Bd_q))
                                 (real_plus (real_const Bd_q) (real_const Bd_q))))
    by exact (el_comp_band_to_norm_sq d (real_const Bd_q) HBd_R_pos
                Hd_re_lb Hd_re_ub Hd_im_lb Hd_im_ub).
  (* Rational upper bound B2_q >= 2 for R2 = two_pow_1ms_rad s. *)
  destruct (real_arch (two_pow_1ms_rad s)) as [K2r [HK2r_2 HK2r]].
  set (B2_q := (Z.of_nat K2r # 1)).
  assert (HB2_q_pos : QltT 0 B2_q).
  { pose proof (S01_BaseRing.NatLe_drop_le 2 K2r HK2r_2) as HK2r_le.
    apply Qlt_to_QltT. unfold B2_q, Qlt. simpl. lia. }
  assert (HR2_lt_B2 : real_lt (two_pow_1ms_rad s) (real_const B2_q)) by exact HK2r.
  (* Helper: for any eps > 0, both real and imag parts of eta_s - d * zeta_s lie in (-eps, eps). *)
  assert (Hboth : forall eps : Q, QltT 0 eps ->
    And (And (real_lt (real_plus (cRe eta_s) (real_opp (cRe (c_mult d zeta_s)))) (real_const eps))
             (real_lt (real_plus (cRe (c_mult d zeta_s)) (real_opp (cRe eta_s))) (real_const eps)))
        (And (real_lt (real_plus (cIm eta_s) (real_opp (cIm (c_mult d zeta_s)))) (real_const eps))
             (real_lt (real_plus (cIm (c_mult d zeta_s)) (real_opp (cIm eta_s))) (real_const eps)))).
  { intros eps Heps.
    set (eps3 := (eps * (1#3))%Q).
    assert (Heps3 : QltT 0 eps3).
    { apply Qlt_to_QltT. apply QltT_to_Qlt in Heps.
      assert (H13 : (0 < 1#3)%Q) by (unfold Qlt; simpl; lia).
      exact (Qmult_lt_0_compat eps (1#3) Heps H13). }
    set (eps_z := (eps3 * (1#4) * / Bd_q)%Q).
    assert (Heps_z : QltT 0 eps_z).
    { apply Qlt_to_QltT. apply QltT_to_Qlt in Heps3. apply QltT_to_Qlt in HBd_q_pos.
      assert (H14 : (0 < 1#4)%Q) by (unfold Qlt; simpl; lia).
      apply Qmult_lt_0_compat.
      - exact (Qmult_lt_0_compat eps3 (1#4) Heps3 H14).
      - exact (Qinv_lt_0_compat Bd_q HBd_q_pos). }
    set (eps_t := (eps3 * / B2_q)%Q).
    assert (Heps_t : QltT 0 eps_t).
    { apply Qlt_to_QltT. apply QltT_to_Qlt in Heps3. apply QltT_to_Qlt in HB2_q_pos.
      exact (Qmult_lt_0_compat eps3 (/ B2_q) Heps3 (Qinv_lt_0_compat B2_q HB2_q_pos)). }
    destruct (Heta_re eps3 Heps3) as [N1 HN1].
    destruct (Heta_im eps3 Heps3) as [N2 HN2].
    destruct (Hzeta_re eps_z Heps_z) as [N3 HN3].
    destruct (Hzeta_im eps_z Heps_z) as [N4 HN4].
    destruct (r_npow0_eps_modulus sig_m1 Hsig_m1 nat_real_pos eps_t Heps_t) as [M1 HM1].
    set (M := Nat.max (Nat.max 1 M1) (Nat.max (Nat.max N1 N2) (Nat.max N3 N4))).
    set (N := (2 * M)%nat).
    assert (HM1_le : NatLe 1 M) by (apply NatLe_lift; lia).
    assert (HM_M1 : NatLe M1 M) by (apply NatLe_lift; lia).
    assert (HN_ge1 : (N1 <= N)%nat) by lia.
    assert (HN_ge2 : (N2 <= N)%nat) by lia.
    assert (HN_ge3 : (N3 <= N)%nat) by lia.
    assert (HN_ge4 : (N4 <= N)%nat) by lia.
    (* 1. |eta_N - eta_s| < eps3 *)
    destruct (HN1 N HN_ge1) as [He_re1 He_re2].
    destruct (HN2 N HN_ge2) as [He_im1 He_im2].
    (* 2. |d * (zeta_N - zeta_s)| <=_b eps3 *)
    destruct (HN3 N HN_ge3) as [Hz_re1 Hz_re2].
    destruct (HN4 N HN_ge4) as [Hz_im1 Hz_im2].
    set (dz := c_plus (c_zeta_part nat_real_pos N s) (c_opp zeta_s)).
    assert (Heps_z_R : real_lt real_zero (real_const eps_z))
      by (apply real_const_lt; exact Heps_z).
    assert (Hdz_norm : real_le_b (c_norm_sq dz)
                         (real_mult (real_plus (real_const eps_z) (real_const eps_z))
                                    (real_plus (real_const eps_z) (real_const eps_z)))).
    { apply (el_comp_band_to_norm_sq dz (real_const eps_z) Heps_z_R).
      - apply (RealSetoid.real_lt_compat
                 (real_opp (real_const eps_z)) (real_opp (real_const eps_z))
                 (real_opp (real_plus (cRe zeta_s) (real_opp (cRe (c_zeta_part nat_real_pos N s)))))
                 (cRe dz) (real_eq_refl _)).
        + unfold dz. apply real_eq_of_zero_diff; intro k;
            destruct zeta_s as [[u1 Hu1] [v1 Hv1]];
            destruct (c_zeta_part nat_real_pos N s) as [[u2 Hu2] [v2 Hv2]];
            cbn [projT1 cRe c_plus c_opp real_plus real_opp fst snd]; apply qeq_imp_qeqT; ring.
        + apply real_opp_lt_compat. exact (el_lt_diff_of_minus _ _ _ Hz_re2).
      - exact (el_lt_diff_of_plus _ _ _ Hz_re1).
      - apply (RealSetoid.real_lt_compat
                 (real_opp (real_const eps_z)) (real_opp (real_const eps_z))
                 (real_opp (real_plus (cIm zeta_s) (real_opp (cIm (c_zeta_part nat_real_pos N s)))))
                 (cIm dz) (real_eq_refl _)).
        + unfold dz. apply real_eq_of_zero_diff; intro k;
            destruct zeta_s as [[u1 Hu1] [v1 Hv1]];
            destruct (c_zeta_part nat_real_pos N s) as [[u2 Hu2] [v2 Hv2]];
            cbn [projT1 cIm c_plus c_opp real_plus real_opp fst snd]; apply qeq_imp_qeqT; ring.
        + apply real_opp_lt_compat. exact (el_lt_diff_of_minus _ _ _ Hz_im2).
      - exact (el_lt_diff_of_plus _ _ _ Hz_im1). }
    assert (Hddz_norm : real_le_b (c_norm_sq (c_mult d dz))
                          (real_mult (real_const eps3) (real_const eps3))).
    { assert (Hprod_eq : real_eq
                (real_mult (real_plus (real_const Bd_q) (real_const Bd_q))
                           (real_plus (real_const eps_z) (real_const eps_z)))
                (real_const eps3)).
      { apply real_eq_of_zero_diff; intro k; cbn [projT1 real_plus real_mult real_const fst snd].
        unfold eps_z.
        apply qeq_imp_qeqT.
        assert (Hnz : ~ (Bd_q == 0)%Q) by (apply QltT_to_Qlt in HBd_q_pos; intro Hz; rewrite Hz in HBd_q_pos; exact (Qlt_irrefl 0 HBd_q_pos)).
        field. exact Hnz. }
      apply (el_le_b_compat (c_norm_sq (c_mult d dz)) (c_norm_sq (c_mult d dz))
               (real_mult (real_mult (real_plus (real_const Bd_q) (real_const Bd_q))
                                     (real_plus (real_const eps_z) (real_const eps_z)))
                          (real_mult (real_plus (real_const Bd_q) (real_const Bd_q))
                                     (real_plus (real_const eps_z) (real_const eps_z))))
               (real_mult (real_const eps3) (real_const eps3))
               (real_eq_refl _)
               (RealSetoid.real_eq_mult_compat _ _ _ _ Hprod_eq Hprod_eq)).
      apply (el_cmult_norm_sq_le_b d dz _ _).
      - apply real_le_to_le_b. left.
        apply (real_lt_trans real_zero (real_const Bd_q) _ HBd_R_pos).
        apply (RealSetoid.real_lt_compat (real_plus (real_const Bd_q) real_zero) (real_const Bd_q)
                 (real_plus (real_const Bd_q) (real_const Bd_q))
                 (real_plus (real_const Bd_q) (real_const Bd_q))).
        + apply real_eq_of_zero_diff; intro k; cbn [projT1 real_plus real_zero real_const fst snd]; apply qeq_imp_qeqT; ring.
        + apply real_eq_refl.
        + exact (real_lt_plus_compat_le_lt _ _ _ _ (real_le_refl _) HBd_R_pos).
      - apply real_le_to_le_b. left.
        apply (real_lt_trans real_zero (real_const eps_z) _ Heps_z_R).
        apply (RealSetoid.real_lt_compat (real_plus (real_const eps_z) real_zero) (real_const eps_z)
                 (real_plus (real_const eps_z) (real_const eps_z))
                 (real_plus (real_const eps_z) (real_const eps_z))).
        + apply real_eq_of_zero_diff; intro k; cbn [projT1 real_plus real_zero real_const fst snd]; apply qeq_imp_qeqT; ring.
        + apply real_eq_refl.
        + exact (real_lt_plus_compat_le_lt _ _ _ _ (real_le_refl _) Heps_z_R).
      - exact Hd_norm.
      - exact Hdz_norm. }
    assert (Heps3_R : real_lt real_zero (real_const eps3))
      by (apply real_const_lt; exact Heps3).
    assert (Heps3_b0 : real_le_b real_zero (real_const eps3))
      by (apply real_le_to_le_b; left; exact Heps3_R).
    destruct (el_c_norm_sq_le_b_comp (c_mult d dz) (real_const eps3) Heps3_b0 Hddz_norm)
      as [[Hddz_re1 Hddz_re2] [Hddz_im1 Hddz_im2]].
    (* 3. |two_pow_1ms s * c_tail M (2*M) s| <=_b eps3 *)
    assert (Htail_le_et : real_le_b (r_tsum nat_real_pos sig M N) (real_const eps_t)).
    { apply real_le_to_le_b. left.
      apply (real_le_lt_trans _ (r_m1sig nat_real_pos sig M HM1_le)).
      - unfold N.
        apply (RealSetoid.real_le_compat
                 (r_tail nat_real_pos sig M (2 * M)) (r_tsum nat_real_pos sig M (2 * M))
                 (r_m1sig nat_real_pos sig M HM1_le) (r_m1sig nat_real_pos sig M HM1_le)
                 (real_eq_sym _ _ (r_tsum_r_tail nat_real_pos sig M (2 * M)))
                 (real_eq_refl _)).
        exact (r_block_le nat_real_pos sig Hsig1
                 (fun m n Hm Hn Hlt => gaC1_01_log_lt_mono (nat_real m) (nat_real n) Hm Hn Hlt)
                 M HM1_le).
      - apply (RealSetoid.real_lt_compat
                 (r_npow0 sig_m1 nat_real_pos M HM1_le) (r_m1sig nat_real_pos sig M HM1_le)
                 (real_const eps_t) (real_const eps_t)
                 (real_eq_sym _ _ (el_r_m1sig_eq_npow0 sig M HM1_le))
                 (real_eq_refl _)).
        exact (HM1 M HM1_le HM_M1). }
    assert (Htail_sq : real_le_b (c_norm_sq (c_tail nat_real_pos M N s))
                                 (real_mult (real_const eps_t) (real_const eps_t))).
    { apply (el_le_b_trans _ (real_mult (r_tsum nat_real_pos sig M N) (r_tsum nat_real_pos sig M N))).
      - exact (c_tail_norm_sq_le_b M N s).
      - assert (Htsum0 : real_le_b real_zero (r_tsum nat_real_pos sig M N))
          by (apply real_le_to_le_b; exact (r_tsum_ge0 nat_real_pos sig M N)).
        assert (Het0 : real_le_b real_zero (real_const eps_t))
          by (apply real_le_to_le_b; left; apply real_const_lt; exact Heps_t).
        apply (el_le_b_trans _ (real_mult (r_tsum nat_real_pos sig M N) (real_const eps_t))).
        + apply (el_le_b_compat
                   (real_mult (r_tsum nat_real_pos sig M N) (r_tsum nat_real_pos sig M N))
                   (real_mult (r_tsum nat_real_pos sig M N) (r_tsum nat_real_pos sig M N))
                   (real_mult (real_const eps_t) (r_tsum nat_real_pos sig M N))
                   (real_mult (r_tsum nat_real_pos sig M N) (real_const eps_t))
                   (real_eq_refl _) (real_mult_comm _ _)).
          exact (el_le_b_mult_nonneg _ _ _ Htsum0 Htail_le_et).
        + exact (el_le_b_mult_nonneg _ _ _ Het0 Htail_le_et). }
    assert (H2p_sq : real_le_b (c_norm_sq (two_pow_1ms s))
                               (real_mult (real_const B2_q) (real_const B2_q))).
    { apply (el_le_b_compat (real_mult (two_pow_1ms_rad s) (two_pow_1ms_rad s))
               (c_norm_sq (two_pow_1ms s))
               (real_mult (real_const B2_q) (real_const B2_q))
               (real_mult (real_const B2_q) (real_const B2_q))
               (el_rad_sq_eq_norm s) (real_eq_refl _)).
      assert (HR2_0 : real_le_b real_zero (two_pow_1ms_rad s))
        by (apply real_le_to_le_b; left; exact (el_rad_pos s)).
      assert (HB2_0 : real_le_b real_zero (real_const B2_q))
        by (apply real_le_to_le_b; left; apply real_const_lt; exact HB2_q_pos).
      assert (HR2_b : real_le_b (two_pow_1ms_rad s) (real_const B2_q))
        by (apply real_le_to_le_b; left; exact HR2_lt_B2).
      apply (el_le_b_trans _ (real_mult (two_pow_1ms_rad s) (real_const B2_q))).
      - apply (el_le_b_compat _ _ (real_mult (real_const B2_q) (two_pow_1ms_rad s))
                 (real_mult (two_pow_1ms_rad s) (real_const B2_q))
                 (real_eq_refl _) (real_mult_comm _ _)).
        exact (el_le_b_mult_nonneg _ _ _ HR2_0 HR2_b).
      - exact (el_le_b_mult_nonneg _ _ _ HB2_0 HR2_b). }
    set (rem := c_mult (two_pow_1ms s) (c_tail nat_real_pos M N s)).
    assert (Hrem_norm : real_le_b (c_norm_sq rem) (real_mult (real_const eps3) (real_const eps3))).
    { assert (Hpeq : real_eq (real_mult (real_const B2_q) (real_const eps_t)) (real_const eps3)).
      { apply real_eq_of_zero_diff; intro k; cbn [projT1 real_mult real_const fst snd].
        unfold eps_t.
        apply qeq_imp_qeqT.
        assert (Hnz : ~ (B2_q == 0)%Q) by (apply QltT_to_Qlt in HB2_q_pos; intro Hz; rewrite Hz in HB2_q_pos; exact (Qlt_irrefl 0 HB2_q_pos)).
        field. exact Hnz. }
      apply (el_le_b_compat (c_norm_sq rem) (c_norm_sq rem)
               (real_mult (real_mult (real_const B2_q) (real_const eps_t))
                          (real_mult (real_const B2_q) (real_const eps_t)))
               (real_mult (real_const eps3) (real_const eps3))
               (real_eq_refl _) (RealSetoid.real_eq_mult_compat _ _ _ _ Hpeq Hpeq)).
      apply (el_cmult_norm_sq_le_b (two_pow_1ms s) (c_tail nat_real_pos M N s)
               (real_const B2_q) (real_const eps_t)).
      - apply real_le_to_le_b; left; apply real_const_lt; exact HB2_q_pos.
      - apply real_le_to_le_b; left; apply real_const_lt; exact Heps_t.
      - exact H2p_sq.
      - exact Htail_sq. }
    destruct (el_c_norm_sq_le_b_comp rem (real_const eps3) Heps3_b0 Hrem_norm)
      as [[Hrem_re1 Hrem_re2] [Hrem_im1 Hrem_im2]].
    (* Factor difference identity at N = 2 * M: eta_N - d * zeta_N == rem. *)
    assert (Hfac : c_eq (c_plus (eta_part nat_real_pos N s)
                                (c_opp (c_mult d (c_zeta_part nat_real_pos N s))))
                        rem).
    { unfold rem, d, N.
      assert (Hdiv : Nat.div2 (2 * M) = M) by exact (Nat.div2_double M).
      pose proof (eta_zeta_factor_diff_gen (2 * M) s) as Hfg.
      rewrite Hdiv in Hfg. exact Hfg. }
    destruct Hfac as [Hfac_re Hfac_im].
    (* Combine the three bounds: eps3 + eps3 + eps3 == eps. *)
    assert (H3e : real_eq (real_plus (real_plus (real_const eps3) (real_const eps3)) (real_const eps3))
                          (real_const eps)).
    { apply real_eq_of_zero_diff; intro k; cbn [projT1 real_plus real_const fst snd].
      unfold eps3. apply qeq_imp_qeqT. ring. }
    assert (Hsum_lt : forall x y z : Real,
              real_lt x (real_const eps3) ->
              real_le_b y (real_const eps3) ->
              real_le_b z (real_const eps3) ->
              real_lt (real_plus (real_plus x y) z) (real_const eps)).
    { intros x y z Hx Hy Hz.
      apply (RealSetoid.real_lt_compat _ _ _ (real_const eps) (real_eq_refl _) H3e).
      apply (el_le_b_lt_trans _ (real_plus (real_plus x (real_const eps3)) (real_const eps3))).
      - apply el_le_b_plus_compat; [| exact Hz].
        apply el_le_b_plus_compat; [apply real_le_to_le_b; apply real_le_refl | exact Hy].
      - apply (real_lt_plus_compat_lt_le _ _ (real_const eps3) (real_const eps3)); [| apply real_le_refl].
        exact (real_lt_plus_compat_lt_le _ _ (real_const eps3) (real_const eps3) Hx (real_le_refl _)). }
    split; split.
    - (* Re(eta_s) - Re(d*zeta_s) = (Re(eta_s) - Re(eta_N)) + Re(rem) + Re(d*dz) *)
      apply (RealSetoid.real_lt_compat
               (real_plus (real_plus (real_plus (cRe eta_s) (real_opp (cRe (eta_part nat_real_pos N s))))
                                     (cRe rem))
                          (cRe (c_mult d dz)))
               (real_plus (cRe eta_s) (real_opp (cRe (c_mult d zeta_s))))
               (real_const eps) (real_const eps)); [| apply real_eq_refl |].
      + apply (real_eq_trans _
                 (real_plus (real_plus (real_plus (cRe eta_s) (real_opp (cRe (eta_part nat_real_pos N s))))
                                       (cRe (c_plus (eta_part nat_real_pos N s)
                                                    (c_opp (c_mult d (c_zeta_part nat_real_pos N s))))))
                            (cRe (c_mult d dz)))).
        * apply RealSetoid.real_eq_plus_compat; [| apply real_eq_refl].
          apply RealSetoid.real_eq_plus_compat; [apply real_eq_refl | exact (real_eq_sym _ _ Hfac_re)].
        * unfold dz. apply real_eq_of_zero_diff; intro k;
            destruct eta_s as [[e1 He1] [e2 He2]];
            destruct (eta_part nat_real_pos N s) as [[en1 Hen1] [en2 Hen2]];
            destruct d as [[d1 Hd1] [d2 Hd2]];
            destruct zeta_s as [[z1 Hz1] [z2 Hz2]];
            destruct (c_zeta_part nat_real_pos N s) as [[zn1 Hzn1] [zn2 Hzn2]];
            cbn [projT1 cRe cIm c_plus c_opp c_mult real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
      + exact (Hsum_lt _ _ _ (el_lt_diff_of_minus _ _ _ He_re2) Hrem_re1 Hddz_re1).
    - (* Re(d*zeta_s) - Re(eta_s) = (Re(eta_N) - Re(eta_s)) + (-Re(rem)) + (-Re(d*dz)) *)
      apply (RealSetoid.real_lt_compat
               (real_plus (real_plus (real_plus (cRe (eta_part nat_real_pos N s)) (real_opp (cRe eta_s)))
                                     (real_opp (cRe rem)))
                          (real_opp (cRe (c_mult d dz))))
               (real_plus (cRe (c_mult d zeta_s)) (real_opp (cRe eta_s)))
               (real_const eps) (real_const eps)); [| apply real_eq_refl |].
      + apply (real_eq_trans _
                 (real_plus (real_plus (real_plus (cRe (eta_part nat_real_pos N s)) (real_opp (cRe eta_s)))
                                       (real_opp (cRe (c_plus (eta_part nat_real_pos N s)
                                                              (c_opp (c_mult d (c_zeta_part nat_real_pos N s)))))))
                            (real_opp (cRe (c_mult d dz))))).
        * apply RealSetoid.real_eq_plus_compat; [| apply real_eq_refl].
          apply RealSetoid.real_eq_plus_compat; [apply real_eq_refl |].
          apply RealSetoid.real_eq_opp_compat. exact (real_eq_sym _ _ Hfac_re).
        * unfold dz. apply real_eq_of_zero_diff; intro k;
            destruct eta_s as [[e1 He1] [e2 He2]];
            destruct (eta_part nat_real_pos N s) as [[en1 Hen1] [en2 Hen2]];
            destruct d as [[d1 Hd1] [d2 Hd2]];
            destruct zeta_s as [[z1 Hz1] [z2 Hz2]];
            destruct (c_zeta_part nat_real_pos N s) as [[zn1 Hzn1] [zn2 Hzn2]];
            cbn [projT1 cRe cIm c_plus c_opp c_mult real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
      + exact (Hsum_lt _ _ _ (el_lt_diff_of_plus _ _ _ He_re1) Hrem_re2 Hddz_re2).
    - (* Im(eta_s) - Im(d*zeta_s) = (Im(eta_s) - Im(eta_N)) + Im(rem) + Im(d*dz) *)
      apply (RealSetoid.real_lt_compat
               (real_plus (real_plus (real_plus (cIm eta_s) (real_opp (cIm (eta_part nat_real_pos N s))))
                                     (cIm rem))
                          (cIm (c_mult d dz)))
               (real_plus (cIm eta_s) (real_opp (cIm (c_mult d zeta_s))))
               (real_const eps) (real_const eps)); [| apply real_eq_refl |].
      + apply (real_eq_trans _
                 (real_plus (real_plus (real_plus (cIm eta_s) (real_opp (cIm (eta_part nat_real_pos N s))))
                                       (cIm (c_plus (eta_part nat_real_pos N s)
                                                    (c_opp (c_mult d (c_zeta_part nat_real_pos N s))))))
                            (cIm (c_mult d dz)))).
        * apply RealSetoid.real_eq_plus_compat; [| apply real_eq_refl].
          apply RealSetoid.real_eq_plus_compat; [apply real_eq_refl | exact (real_eq_sym _ _ Hfac_im)].
        * unfold dz. apply real_eq_of_zero_diff; intro k;
            destruct eta_s as [[e1 He1] [e2 He2]];
            destruct (eta_part nat_real_pos N s) as [[en1 Hen1] [en2 Hen2]];
            destruct d as [[d1 Hd1] [d2 Hd2]];
            destruct zeta_s as [[z1 Hz1] [z2 Hz2]];
            destruct (c_zeta_part nat_real_pos N s) as [[zn1 Hzn1] [zn2 Hzn2]];
            cbn [projT1 cRe cIm c_plus c_opp c_mult real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
      + exact (Hsum_lt _ _ _ (el_lt_diff_of_minus _ _ _ He_im2) Hrem_im1 Hddz_im1).
    - (* Im(d*zeta_s) - Im(eta_s) = (Im(eta_N) - Im(eta_s)) + (-Im(rem)) + (-Im(d*dz)) *)
      apply (RealSetoid.real_lt_compat
               (real_plus (real_plus (real_plus (cIm (eta_part nat_real_pos N s)) (real_opp (cIm eta_s)))
                                     (real_opp (cIm rem)))
                          (real_opp (cIm (c_mult d dz))))
               (real_plus (cIm (c_mult d zeta_s)) (real_opp (cIm eta_s)))
               (real_const eps) (real_const eps)); [| apply real_eq_refl |].
      + apply (real_eq_trans _
                 (real_plus (real_plus (real_plus (cIm (eta_part nat_real_pos N s)) (real_opp (cIm eta_s)))
                                       (real_opp (cIm (c_plus (eta_part nat_real_pos N s)
                                                              (c_opp (c_mult d (c_zeta_part nat_real_pos N s)))))))
                            (real_opp (cIm (c_mult d dz))))).
        * apply RealSetoid.real_eq_plus_compat; [| apply real_eq_refl].
          apply RealSetoid.real_eq_plus_compat; [apply real_eq_refl |].
          apply RealSetoid.real_eq_opp_compat. exact (real_eq_sym _ _ Hfac_im).
        * unfold dz. apply real_eq_of_zero_diff; intro k;
            destruct eta_s as [[e1 He1] [e2 He2]];
            destruct (eta_part nat_real_pos N s) as [[en1 Hen1] [en2 Hen2]];
            destruct d as [[d1 Hd1] [d2 Hd2]];
            destruct zeta_s as [[z1 Hz1] [z2 Hz2]];
            destruct (c_zeta_part nat_real_pos N s) as [[zn1 Hzn1] [zn2 Hzn2]];
            cbn [projT1 cRe cIm c_plus c_opp c_mult real_plus real_opp real_mult fst snd]; apply qeq_imp_qeqT; ring.
      + exact (Hsum_lt _ _ _ (el_lt_diff_of_plus _ _ _ He_im1) Hrem_im2 Hddz_im2). }
  split.
  - apply el_real_eq_of_eps_band. intros eps Heps.
    exact (fst (Hboth eps Heps)).
  - apply el_real_eq_of_eps_band. intros eps Heps.
    exact (snd (Hboth eps Heps)).
Defined.
