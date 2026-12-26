(* ConstructiveWorld-Main - alternating eta partial-sum convergence face. *)
(** * GaC2_08_EtaConv: node C2-08 face one, alternating eta convergence.

    Mission.  Node C2-08 (segment C2, eta-zeta relation precondition).  Casts
    the finite eta-zeta even-term separation [ec_powq_double],
    [ec_eta_zeta_even_id], [ec_eta_zeta_odd_id], [ec_eta_zeta_factor_diff]
    carrying the (1 - 2^(1-s)) factor over [c_zeta_part]/[c_tail]/[c_powq],
    the real-axis Leibniz window bracketing [r_eta_win_band], the fixed-floor
    sigT modulus [r_eta_win_tendsto] and [r_eta_part_cauchy_fixed] consuming
    [r_npow0_tendsto]/[r_npow_anti], the arbitrary-epsilon sigT moduli
    [r_npow0_eps_modulus]/[r_eta_cauchy_modulus], and the constructive limit
    [r_eta_real_converges].

    Dependencies.  [S01_BaseRing] (selective [NatLe]/[And]), [S02_CauchyComplete],
    [S03_QExp], [S07_RealSetoidExpLog], [CxRealPairCore], [CxRealPairExpLog],
    [GaC1_Iface_Real], [GaC2_01_DirichletPartialSum], [GaC2_02_AbsConvTailBound_a],
    [GaC2_06_AltMonoFace], [GaC2_07_DirichletTestAbel]; Stdlib [QArith], [Arith],
    [Lia] (nat bookkeeping only).

    References.  cards_C2.md C2.08 (eta-zeta relation and its convergence
    precondition); drafts_C2.md C2.08 sketch; GaC2_Iface_Eta.v open C2.08 row;
    Titchmarsh Ch.1 (alternating Dirichlet series, statement shape only).

    Constructivity.  Every named construction lives in [Set]; predicates are
    Set-sorted ([real_le], [real_lt], [real_eq], [c_eq], [NatLe], [QltT]);
    zero global assumptions, zero classical choice, every term transparent
    (Defined), every proof closed under the global context.

    Build.  [coqc -native-compiler no -q -Q . "" GaC2_08_EtaConv.v] (sandbox
    flat root, pinned Rocq 9.3.0 toolchain, thermal guard wrapper). *)

Require S01_BaseRing.
(* Selective import avoids shadowing the nat constructor S (C2.01 precedent). *)
Import S01_BaseRing (NatLe, NatLe_lift, NatLe_drop, And).
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import CxRealPairCore.
Require Import CxRealPairExpLog.
Require Import GaC1_Iface_Real.
Require Import GaC2_01_DirichletPartialSum.
Require Import GaC2_02_AbsConvTailBound_a.
Require Import GaC2_06_AltMonoFace.
Require Import GaC2_07_DirichletTestAbel.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Arith.Arith Lia.

Local Open Scope Q_scope.

(* ===================================================================== *)
(* Section 1. Sign parity and elementary algebra helpers.                *)
(* ===================================================================== *)

(* Pointwise ring closers for abstract Real/Cx identities (C2.02-a pattern). *)
Ltac ec_rring :=
  repeat match goal with [ x : Real |- _ ] => destruct x end;
  apply real_eq_of_zero_diff; intro n; simpl; apply qeq_imp_qeqT; ring.

Ltac ec_cring :=
  repeat match goal with [ z : Cx |- _ ] => destruct z end;
  repeat match goal with [ x : Real |- _ ] => destruct x end;
  unfold c_eq; split; apply real_eq_of_zero_diff; intro n;
  unfold c_plus, c_opp, c_mult, c_scale, c_of_real, c_one, c_zero, cRe, cIm;
  simpl; apply qeq_imp_qeqT; ring.

(* Alternating sign parity: -1 on even indices, +1 on odd indices. *)
Lemma ec_alt_sign_even : forall t : nat,
  real_eq (alt_sign (2 * t)%nat) (real_opp real_one).
Proof.
  induction t as [|t IH].
  - cbn [alt_sign]. apply real_eq_refl.
  - replace (2 * S t)%nat with (S (S (2 * t)))%nat by lia.
    cbn [alt_sign].
    apply (real_eq_trans _ (alt_sign (2 * t)%nat)).
    + exact (r_opp_invol (alt_sign (2 * t)%nat)).
    + exact IH.
Defined.

Lemma ec_alt_sign_odd : forall t : nat,
  real_eq (alt_sign (S (2 * t))%nat) real_one.
Proof.
  intro t. cbn [alt_sign].
  apply (real_eq_trans _ (real_opp (real_opp real_one))).
  - apply RealSetoid.real_eq_opp_compat. exact (ec_alt_sign_even t).
  - exact (r_opp_invol real_one).
Defined.

(* Real ring rearrangements outside sections so ec_rring applies cleanly. *)
Lemma ec_r_plus_assoc_l : forall a b c : Real,
  real_eq (real_plus (real_plus a b) c) (real_plus a (real_plus b c)).
Proof. intros a b c. ec_rring. Defined.

Lemma ec_r_plus_swap_r : forall a b c : Real,
  real_eq (real_plus (real_plus a b) c) (real_plus (real_plus a c) b).
Proof. intros a b c. ec_rring. Defined.

Lemma ec_r_opp_zero : real_eq (real_opp real_zero) real_zero.
Proof. ec_rring. Defined.

Lemma ec_r_opp_plus_l : forall a b : Real,
  real_eq (real_plus (real_opp a) (real_plus a b)) b.
Proof. intros a b. ec_rring. Defined.

Lemma ec_r_plus_opp_cancel : forall a b : Real,
  real_eq (real_plus (real_plus a (real_opp b)) b) a.
Proof. intros a b. ec_rring. Defined.

Lemma ec_r_opp_diff : forall a b : Real,
  real_eq (real_opp (real_plus a (real_opp b))) (real_plus b (real_opp a)).
Proof. intros a b. ec_rring. Defined.

Lemma ec_r_diff_zero : forall a : Real,
  real_eq (real_plus a (real_opp a)) real_zero.
Proof. intro a. ec_rring. Defined.

Lemma ec_r_mult_one_l : forall a : Real,
  real_eq (real_mult real_one a) a.
Proof. intro a. ec_rring. Defined.

Lemma ec_r_mult_zero_l : forall a : Real,
  real_eq (real_mult real_zero a) real_zero.
Proof. intro a. ec_rring. Defined.

Lemma ec_r_mult_cancel_mid : forall a b c : Real,
  real_eq (real_mult a b) real_one ->
  real_eq (real_mult a (real_mult b c)) c.
Proof.
  intros a b c Hab.
  apply (real_eq_trans _ (real_mult (real_mult a b) c)).
  - apply real_mult_assoc.
  - apply (real_eq_trans _ (real_mult real_one c)).
    + exact (RealSetoid.real_eq_mult_compat (real_mult a b) c real_one c
               Hab (real_eq_refl c)).
    + exact (ec_r_mult_one_l c).
Defined.

(* Complex ring rearrangements outside sections for the eta-zeta split. *)
Lemma ec_c_of_real_plus : forall x y : Real,
  c_eq (c_plus (c_of_real x) (c_of_real y)) (c_of_real (real_plus x y)).
Proof. intros x y. ec_cring. Defined.

Lemma ec_c_scale_one : forall z : Cx, c_eq (c_scale real_one z) z.
Proof. intro z. ec_cring. Defined.

Lemma ec_c_scale_opp_one : forall z : Cx,
  c_eq (c_scale (real_opp real_one) z) (c_opp z).
Proof. intro z. ec_cring. Defined.

Lemma ec_c_opp_wd : forall z w : Cx, c_eq z w -> c_eq (c_opp z) (c_opp w).
Proof.
  intros z w [Hr Hi]. unfold c_eq, c_opp, cRe, cIm. split;
    apply RealSetoid.real_eq_opp_compat; assumption.
Defined.

Lemma ec_c_opp_zero : c_eq (c_opp c_zero) c_zero.
Proof. ec_cring. Defined.

Lemma ec_c_mult_zero_r : forall z : Cx, c_eq (c_mult z c_zero) c_zero.
Proof. intro z. ec_cring. Defined.

Lemma ec_c_scale_mult_assoc : forall (a : Real) (u v : Cx),
  c_eq (c_mult (c_scale a u) v) (c_scale a (c_mult u v)).
Proof. intros a u v. ec_cring. Defined.

Lemma ec_c_two_step_split : forall (e z p q : Cx),
  c_eq (c_plus (c_plus (c_plus e p) (c_opp q))
               (c_opp (c_plus (c_plus z p) (c_plus q (c_opp (c_scale (real_const (2#1)) q))))))
       (c_plus e (c_opp z)).
Proof. intros e z p q. ec_cring. Defined.

Lemma ec_c_even_recombine : forall (e z p q tws zm : Cx),
  c_eq e (c_plus z (c_opp (c_mult tws zm))) ->
  c_eq (c_plus (c_plus e p) (c_opp q))
       (c_plus (c_plus (c_plus z p) q)
               (c_opp (c_plus (c_mult tws zm) (c_scale (real_const (2#1)) q)))).
Proof.
  intros e z p q tws zm Heq.
  apply (c_eq_trans _
           (c_plus (c_plus (c_plus z (c_opp (c_mult tws zm))) p) (c_opp q))).
  - apply c_plus_congr; [| apply c_eq_refl].
    apply c_plus_congr; [exact Heq | apply c_eq_refl].
  - ec_cring.
Defined.

Lemma ec_c_odd_recombine : forall (e z p tws zm : Cx),
  c_eq e (c_plus z (c_opp (c_mult tws zm))) ->
  c_eq (c_plus e p)
       (c_plus (c_plus z p) (c_opp (c_mult tws zm))).
Proof.
  intros e z p tws zm Heq.
  apply (c_eq_trans _ (c_plus (c_plus z (c_opp (c_mult tws zm))) p)).
  - apply c_plus_congr; [exact Heq | apply c_eq_refl].
  - ec_cring.
Defined.

Lemma ec_c_factor_rearrange : forall (zN zM tws : Cx),
  c_eq (c_plus (c_plus zN (c_opp (c_mult tws zM)))
               (c_opp (c_mult (c_plus c_one (c_opp tws)) zN)))
       (c_mult tws (c_plus zN (c_opp zM))).
Proof. intros zN zM tws. ec_cring. Defined.

Lemma ec_c_powq_arg_split : forall (s : Cx) (l1 l2 : Real),
  c_eq (c_scale (real_opp real_one) (c_mult s (c_of_real (real_plus l1 l2))))
       (c_plus (c_scale (real_opp real_one) (c_mult s (c_of_real l1)))
               (c_scale (real_opp real_one) (c_mult s (c_of_real l2)))).
Proof. intros s l1 l2. ec_cring. Defined.

(* ===================================================================== *)
(* Section 2. Complex eta-zeta finite partial-sum algebraic relation.    *)
(* ===================================================================== *)

Section EtaZetaAlg.

Variable Hnpos : forall n : nat, NatLe 1 n -> real_lt real_zero (nat_real n).

(* The 2^(1-s) algebraic factor: 2 * 2^(-s) built directly on c_powq. *)
Definition ec_two_pow_1ms (s : Cx) : Cx :=
  c_scale (real_const (2#1)) (c_powq Hnpos 2 (NatLe_one_S 1) s).

(* Multiplicativity of c_powq at factor 2: (2m)^(-s) == 2^(-s) * m^(-s). *)
Lemma ec_powq_double :
  forall (m : nat) (Hm : NatLe 1 m) (H2m : NatLe 1 (2 * m)%nat) (s : Cx),
  c_eq (c_powq Hnpos (2 * m)%nat H2m s)
       (c_mult (c_powq Hnpos 2 (NatLe_one_S 1) s) (c_powq Hnpos m Hm s)).
Proof.
  intros m Hm H2m s. unfold c_powq.
  assert (Hlog : real_eq
           (real_log (nat_real (2 * m)%nat) (Hnpos (2 * m)%nat H2m))
           (real_plus (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))
                      (real_log (nat_real m) (Hnpos m Hm)))).
  { apply (real_eq_trans _
             (real_log (real_mult (nat_real 2) (nat_real m))
                (real_mult_positive (nat_real 2) (nat_real m)
                   (Hnpos 2 (NatLe_one_S 1)) (Hnpos m Hm)))).
    - exact (real_log_wd (nat_real (2 * m)%nat)
               (real_mult (nat_real 2) (nat_real m))
               (Hnpos (2 * m)%nat H2m)
               (real_mult_positive (nat_real 2) (nat_real m)
                  (Hnpos 2 (NatLe_one_S 1)) (Hnpos m Hm))
               (nat_real_mul 2 m)).
    - exact (real_log_mult (nat_real 2) (nat_real m)
               (Hnpos 2 (NatLe_one_S 1)) (Hnpos m Hm)). }
  apply (c_eq_trans _
           (c_exp (c_plus
              (c_scale (real_opp real_one)
                 (c_mult s (c_of_real (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1))))))
              (c_scale (real_opp real_one)
                 (c_mult s (c_of_real (real_log (nat_real m) (Hnpos m Hm)))))))).
  - apply c_exp_wd.
    apply (c_eq_trans _
             (c_scale (real_opp real_one)
                (c_mult s (c_of_real
                   (real_plus (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))
                              (real_log (nat_real m) (Hnpos m Hm))))))).
    + apply c_scale_wd. apply c_mult_congr; [apply c_eq_refl |].
      exact (c_of_real_wd _ _ Hlog).
    + exact (ec_c_powq_arg_split s
               (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))
               (real_log (nat_real m) (Hnpos m Hm))).
  - exact (c_exp_plus _ _).
Defined.

(* Witness-insensitivity of c_powq on the same positive nat index. *)
Lemma ec_powq_irrel : forall (n : nat) (Hn Hn' : NatLe 1 n) (s : Cx),
  c_eq (c_powq Hnpos n Hn s) (c_powq Hnpos n Hn' s).
Proof.
  intros n Hn Hn' s. unfold c_powq.
  apply c_exp_wd. apply c_scale_wd. apply c_mult_congr; [apply c_eq_refl |].
  apply c_of_real_wd.
  exact (real_log_wd (nat_real n) (nat_real n)
           (Hnpos n Hn) (Hnpos n Hn') (real_eq_refl _)).
Defined.

(* Even-step eta-zeta finite partial-sum identity:
   eta_{2M}(s) == zeta_{2M}(s) - 2^(1-s) * zeta_M(s). *)
Theorem ec_eta_zeta_even_id : forall (M : nat) (s : Cx),
  c_eq (eta_part Hnpos (2 * M)%nat s)
       (c_plus (c_zeta_part Hnpos (2 * M)%nat s)
               (c_opp (c_mult (ec_two_pow_1ms s) (c_zeta_part Hnpos M s)))).
Proof.
  intros M s. induction M as [|m IH].
  - cbn [Nat.mul eta_part c_zeta_part].
    apply (c_eq_sym _ _).
    apply (c_eq_trans _ (c_plus c_zero (c_opp c_zero))).
    + apply c_plus_congr; [apply c_eq_refl |].
      apply ec_c_opp_wd. exact (ec_c_mult_zero_r (ec_two_pow_1ms s)).
    + apply c_plus_opp.
  - assert (Hmul : (2 * S m)%nat = S (S (2 * m)%nat)) by lia.
    rewrite Hmul.
    cbn [eta_part c_zeta_part].
    assert (Hodd : c_eq (eta_term Hnpos (S (2 * m)) (NatLe_one_S (2 * m)) s)
                        (c_powq Hnpos (S (2 * m)) (NatLe_one_S (2 * m)) s)).
    { unfold eta_term.
      apply (c_eq_trans _
               (c_scale real_one (c_powq Hnpos (S (2 * m)) (NatLe_one_S (2 * m)) s))).
      - unfold c_eq, c_scale, cRe, cIm. split;
          apply RealSetoid.real_eq_mult_compat;
          [exact (ec_alt_sign_odd m) | apply real_eq_refl |
           exact (ec_alt_sign_odd m) | apply real_eq_refl].
      - exact (ec_c_scale_one _). }
    assert (Heven : c_eq
             (eta_term Hnpos (S (S (2 * m))) (NatLe_one_S (S (2 * m))) s)
             (c_opp (c_powq Hnpos (S (S (2 * m))) (NatLe_one_S (S (2 * m))) s))).
    { unfold eta_term.
      assert (Hsgn : real_eq (alt_sign (S (S (2 * m)))) (real_opp real_one)).
      { rewrite <- Hmul. exact (ec_alt_sign_even (S m)). }
      apply (c_eq_trans _
               (c_scale (real_opp real_one)
                  (c_powq Hnpos (S (S (2 * m))) (NatLe_one_S (S (2 * m))) s))).
      - unfold c_eq, c_scale, cRe, cIm. split;
          apply RealSetoid.real_eq_mult_compat;
          [exact Hsgn | apply real_eq_refl | exact Hsgn | apply real_eq_refl].
      - exact (ec_c_scale_opp_one _). }
    assert (Hdbl : c_eq
             (c_mult (ec_two_pow_1ms s) (c_powq Hnpos (S m) (NatLe_one_S m) s))
             (c_scale (real_const (2#1))
                (c_powq Hnpos (S (S (2 * m))) (NatLe_one_S (S (2 * m))) s))).
    { unfold ec_two_pow_1ms.
      apply (c_eq_trans _
               (c_scale (real_const (2#1))
                  (c_mult (c_powq Hnpos 2 (NatLe_one_S 1) s)
                          (c_powq Hnpos (S m) (NatLe_one_S m) s)))).
      - exact (ec_c_scale_mult_assoc _ _ _).
      - apply c_scale_wd. apply c_eq_sym.
        assert (H2sm : NatLe 1 (2 * S m)%nat) by (rewrite Hmul; exact (NatLe_one_S (S (2 * m)))).
        apply (c_eq_trans _ (c_powq Hnpos (2 * S m)%nat H2sm s)).
        + revert H2sm. rewrite Hmul. intro H2sm'.
          exact (ec_powq_irrel (S (S (2 * m))) (NatLe_one_S (S (2 * m))) H2sm' s).
        + exact (ec_powq_double (S m) (NatLe_one_S m) H2sm s). }
    apply (c_eq_trans _
             (c_plus (c_plus (eta_part Hnpos (2 * m)%nat s)
                             (c_powq Hnpos (S (2 * m)) (NatLe_one_S (2 * m)) s))
                     (c_opp (c_powq Hnpos (S (S (2 * m))) (NatLe_one_S (S (2 * m))) s)))).
    + apply c_plus_congr; [| exact Heven].
      apply c_plus_congr; [apply c_eq_refl | exact Hodd].
    + apply (c_eq_trans _
               (c_plus (c_plus (c_plus (c_zeta_part Hnpos (2 * m)%nat s)
                                       (c_powq Hnpos (S (2 * m)) (NatLe_one_S (2 * m)) s))
                               (c_powq Hnpos (S (S (2 * m))) (NatLe_one_S (S (2 * m))) s))
                       (c_opp (c_plus (c_mult (ec_two_pow_1ms s) (c_zeta_part Hnpos m s))
                                      (c_scale (real_const (2#1))
                                         (c_powq Hnpos (S (S (2 * m)))
                                                 (NatLe_one_S (S (2 * m))) s)))))).
      * exact (ec_c_even_recombine
                 (eta_part Hnpos (2 * m)%nat s)
                 (c_zeta_part Hnpos (2 * m)%nat s)
                 (c_powq Hnpos (S (2 * m)) (NatLe_one_S (2 * m)) s)
                 (c_powq Hnpos (S (S (2 * m))) (NatLe_one_S (S (2 * m))) s)
                 (ec_two_pow_1ms s)
                 (c_zeta_part Hnpos m s) IH).
      * apply c_plus_congr; [apply c_eq_refl |].
        assert (Hdist : c_eq
                  (c_mult (ec_two_pow_1ms s)
                     (c_plus (c_zeta_part Hnpos m s)
                             (c_powq Hnpos (S m) (NatLe_one_S m) s)))
                  (c_plus (c_mult (ec_two_pow_1ms s) (c_zeta_part Hnpos m s))
                          (c_scale (real_const (2#1))
                             (c_powq Hnpos (S (S (2 * m)))
                                     (NatLe_one_S (S (2 * m))) s)))).
        { apply (c_eq_trans _
                   (c_plus (c_mult (ec_two_pow_1ms s) (c_zeta_part Hnpos m s))
                           (c_mult (ec_two_pow_1ms s)
                                   (c_powq Hnpos (S m) (NatLe_one_S m) s)))).
          - exact (c_distrib (ec_two_pow_1ms s) (c_zeta_part Hnpos m s)
                     (c_powq Hnpos (S m) (NatLe_one_S m) s)).
          - apply c_plus_congr; [apply c_eq_refl | exact Hdbl]. }
        apply c_eq_sym in Hdist.
        destruct Hdist as [Hr Hi]. split;
          apply RealSetoid.real_eq_opp_compat; assumption.
Defined.

(* Odd-step companion identity:
   eta_{2M+1}(s) == zeta_{2M+1}(s) - 2^(1-s) * zeta_M(s). *)
Theorem ec_eta_zeta_odd_id : forall (M : nat) (s : Cx),
  c_eq (eta_part Hnpos (S (2 * M)%nat) s)
       (c_plus (c_zeta_part Hnpos (S (2 * M)%nat) s)
               (c_opp (c_mult (ec_two_pow_1ms s) (c_zeta_part Hnpos M s)))).
Proof.
  intros M s. cbn [eta_part c_zeta_part].
  assert (Hodd : c_eq (eta_term Hnpos (S (2 * M)) (NatLe_one_S (2 * M)) s)
                      (c_powq Hnpos (S (2 * M)) (NatLe_one_S (2 * M)) s)).
  { unfold eta_term.
    apply (c_eq_trans _
             (c_scale real_one (c_powq Hnpos (S (2 * M)) (NatLe_one_S (2 * M)) s))).
    - unfold c_eq, c_scale, cRe, cIm. split;
        apply RealSetoid.real_eq_mult_compat;
        [exact (ec_alt_sign_odd M) | apply real_eq_refl |
         exact (ec_alt_sign_odd M) | apply real_eq_refl].
    - exact (ec_c_scale_one _). }
  apply (c_eq_trans _
           (c_plus (eta_part Hnpos (2 * M)%nat s)
                   (c_powq Hnpos (S (2 * M)) (NatLe_one_S (2 * M)) s))).
  - apply c_plus_congr; [apply c_eq_refl | exact Hodd].
  - exact (ec_c_odd_recombine
             (eta_part Hnpos (2 * M)%nat s)
             (c_zeta_part Hnpos (2 * M)%nat s)
             (c_powq Hnpos (S (2 * M)) (NatLe_one_S (2 * M)) s)
             (ec_two_pow_1ms s)
             (c_zeta_part Hnpos M s)
             (ec_eta_zeta_even_id M s)).
Defined.

(* Exact (1 - 2^(1-s)) factor difference identity on even partial sums:
   eta_{2M}(s) - (1 - 2^(1-s)) * zeta_{2M}(s) == 2^(1-s) * c_tail M (2M) s. *)
Theorem ec_eta_zeta_factor_diff : forall (M : nat) (s : Cx),
  c_eq (c_plus (eta_part Hnpos (2 * M)%nat s)
               (c_opp (c_mult (c_plus c_one (c_opp (ec_two_pow_1ms s)))
                              (c_zeta_part Hnpos (2 * M)%nat s))))
       (c_mult (ec_two_pow_1ms s) (c_tail Hnpos M (2 * M)%nat s)).
Proof.
  intros M s.
  apply (c_eq_trans _
           (c_plus (c_plus (c_zeta_part Hnpos (2 * M)%nat s)
                           (c_opp (c_mult (ec_two_pow_1ms s)
                                          (c_zeta_part Hnpos M s))))
                   (c_opp (c_mult (c_plus c_one (c_opp (ec_two_pow_1ms s)))
                                  (c_zeta_part Hnpos (2 * M)%nat s))))).
  - apply c_plus_congr; [exact (ec_eta_zeta_even_id M s) | apply c_eq_refl].
  - apply (c_eq_trans _
             (c_mult (ec_two_pow_1ms s)
                (c_plus (c_zeta_part Hnpos (2 * M)%nat s)
                        (c_opp (c_zeta_part Hnpos M s))))).
    + exact (ec_c_factor_rearrange
               (c_zeta_part Hnpos (2 * M)%nat s)
               (c_zeta_part Hnpos M s)
               (ec_two_pow_1ms s)).
    + apply c_mult_congr; [apply c_eq_refl |].
      assert (HM2M : (M <= 2 * M)%nat) by lia.
      exact (c_zeta_part_tail_eq Hnpos M (2 * M)%nat s
               (NatLe_lift M (2 * M)%nat HM2M)).
Defined.

End EtaZetaAlg.

(* ===================================================================== *)
(* Section 3. Real-axis alternating eta window and Leibniz bracketing.   *)
(* ===================================================================== *)

Section EtaConvFace.

Variable sig sig0 : Real.
Hypothesis Hs0 : real_lt real_zero sig0.
Hypothesis Hs : real_le sig0 sig.
Variable Hnpos : forall n : nat, NatLe 1 n -> real_lt real_zero (nat_real n).

(* First omitted term of a window opening after M: (M+1)^(-sig). *)
Definition r_eta_ahead (M : nat) : Real :=
  r_npow sig Hnpos (S M) (NatLe_one_S M).

(* Alternating real term (-1)^(n-1) * n^(-sig). *)
Definition r_eta_term (n : nat) (Hn : NatLe 1 n) : Real :=
  real_mult (alt_sign n) (r_npow sig Hnpos n Hn).

(* Real-axis eta partial sum sum_{n=1}^N (-1)^(n-1) * n^(-sig). *)
Fixpoint r_eta_part (N : nat) : Real :=
  match N with
  | O => real_zero
  | S m => real_plus (r_eta_part m) (r_eta_term (S m) (NatLe_one_S m))
  end.

(* Real-axis eta window sum_{M < n <= N} (-1)^(n-1) * n^(-sig). *)
Fixpoint r_eta_win (M N : nat) : Real :=
  match N with
  | O => real_zero
  | S m => real_plus (r_eta_win M m)
             (if Nat.ltb M (S m) then r_eta_term (S m) (NatLe_one_S m)
              else real_zero)
  end.

(* Bridge tying the complex eta_part on the real line to c_of_real r_eta_part. *)
Lemma r_eta_part_real_axis : forall N : nat,
  c_eq (eta_part Hnpos N (c_of_real sig)) (c_of_real (r_eta_part N)).
Proof.
  induction N as [|m IH].
  - cbn [eta_part r_eta_part]. apply c_eq_refl.
  - cbn [eta_part r_eta_part].
    assert (Hterm : c_eq (eta_term Hnpos (S m) (NatLe_one_S m) (c_of_real sig))
                         (c_of_real (r_eta_term (S m) (NatLe_one_S m)))).
    { apply (c_eq_trans _
               (c_of_real (real_mult (alt_sign (S m))
                  (cauchy_real_exp
                     (real_mult (real_opp sig)
                        (real_log (nat_real (S m)) (Hnpos (S m) (NatLe_one_S m)))))))).
      - exact (eta_term_real_axis Hnpos (S m) (NatLe_one_S m) sig).
      - apply c_of_real_wd. unfold r_eta_term.
        apply RealSetoid.real_eq_mult_compat; [apply real_eq_refl |].
        apply real_eq_sym.
        exact (mn_slice_exp sig Hnpos (S m) (NatLe_one_S m)). }
    apply (c_eq_trans _
             (c_plus (c_of_real (r_eta_part m))
                     (c_of_real (r_eta_term (S m) (NatLe_one_S m))))).
    + apply c_plus_congr; [exact IH | exact Hterm].
    + exact (ec_c_of_real_plus (r_eta_part m) (r_eta_term (S m) (NatLe_one_S m))).
Defined.

(* Positivity of every term slice n^(-sig) and n^(-sig0). *)
Lemma r_npow_pos_face : forall (n : nat) (Hn : NatLe 1 n),
  real_lt real_zero (r_npow sig Hnpos n Hn).
Proof.
  intros n Hn.
  exact (RealSetoid.real_lt_compat
           real_zero real_zero
           (cauchy_real_exp
              (real_mult (real_opp sig) (real_log (nat_real n) (Hnpos n Hn))))
           (r_npow sig Hnpos n Hn)
           (real_eq_refl real_zero)
           (real_eq_sym _ _ (mn_slice_exp sig Hnpos n Hn))
           (cauchy_real_exp_pos _)).
Defined.

Lemma r_npow0_pos_face : forall (n : nat) (Hn : NatLe 1 n),
  real_lt real_zero (r_npow0 sig0 Hnpos n Hn).
Proof.
  intros n Hn.
  exact (RealSetoid.real_lt_compat
           real_zero real_zero
           (cauchy_real_exp
              (real_mult (real_opp sig0) (real_log (nat_real n) (Hnpos n Hn))))
           (r_npow0 sig0 Hnpos n Hn)
           (real_eq_refl real_zero)
           (real_eq_sym _ _ (mn_slice_exp0 sig0 Hnpos n Hn))
           (cauchy_real_exp_pos _)).
Defined.

Lemma r_eta_ahead_pos : forall M : nat, real_lt real_zero (r_eta_ahead M).
Proof. intro M. exact (r_npow_pos_face (S M) (NatLe_one_S M)). Defined.

(* Antitonicity of the first omitted term, consuming GaC2_06.r_npow_anti. *)
Lemma r_eta_ahead_anti : forall M N : nat, NatLe M N ->
  real_le (r_eta_ahead N) (r_eta_ahead M).
Proof.
  intros M N HMN. unfold r_eta_ahead.
  exact (r_npow_anti sig sig0 Hs0 Hs Hnpos (S M) (S N)
           (NatLe_one_S M) (NatLe_one_S N)
           (NatLe_lift (S M) (S N) (le_n_S M N (NatLe_drop M N HMN)))).
Defined.

(* Sign evaluation of the head term r_eta_term (S M). *)
Lemma r_eta_head_even : forall t : nat,
  real_eq (r_eta_term (S (2 * t)) (NatLe_one_S (2 * t)))
          (r_eta_ahead (2 * t)%nat).
Proof.
  intro t. unfold r_eta_term, r_eta_ahead.
  apply (real_eq_trans _
           (real_mult real_one (r_npow sig Hnpos
                                  (S (2 * t)) (NatLe_one_S (2 * t))))).
  - exact (RealSetoid.real_eq_mult_compat _ _ _ _
             (ec_alt_sign_odd t) (real_eq_refl _)).
  - exact (ec_r_mult_one_l _).
Defined.

Lemma r_eta_head_odd : forall t : nat,
  real_eq (r_eta_term (S (S (2 * t))) (NatLe_one_S (S (2 * t))))
          (real_opp (r_eta_ahead (S (2 * t))%nat)).
Proof.
  intro t. unfold r_eta_term, r_eta_ahead.
  assert (Hsgn : real_eq (alt_sign (S (S (2 * t)))) (real_opp real_one)).
  { assert (H2 : (S (S (2 * t))) = (2 * S t)%nat) by lia.
    rewrite H2. exact (ec_alt_sign_even (S t)). }
  apply (real_eq_trans _
           (real_mult (real_opp real_one)
              (r_npow sig Hnpos
                 (S (S (2 * t))) (NatLe_one_S (S (2 * t)))))).
  - exact (RealSetoid.real_eq_mult_compat _ _ _ _ Hsgn (real_eq_refl _)).
  - exact (r_neg_one_mult_l _).
Defined.

(* Window vanishes whenever N <= M. *)
Lemma r_eta_win_zero_le : forall M N : nat, NatLe N M ->
  real_eq (r_eta_win M N) real_zero.
Proof.
  intros M N. revert M. induction N as [|m IH]; intros M HNM.
  - cbn [r_eta_win]. apply real_eq_refl.
  - cbn [r_eta_win].
    assert (Hltb : Nat.ltb M (S m) = false)
      by (exact (proj2 (Nat.ltb_ge M (S m)) (NatLe_drop _ _ HNM))).
    rewrite Hltb.
    apply (real_eq_trans _ (r_eta_win M m)).
    + exact (r_plus_zero_r_gen (r_eta_win M m)).
    + apply IH. apply NatLe_lift.
      apply Nat.le_trans with (S m);
        [apply Nat.le_succ_diag_r | apply NatLe_drop; exact HNM].
Defined.

(* Difference of real eta partial sums equals the window r_eta_win M N. *)
Lemma r_eta_part_diff_win : forall M N : nat, NatLe M N ->
  real_eq (real_plus (r_eta_part N) (real_opp (r_eta_part M)))
          (r_eta_win M N).
Proof.
  intros M N HMN. revert M HMN.
  induction N as [|m IH]; intros M HMN.
  - assert (HM0 : M = 0%nat) by (apply Nat.le_0_r; apply NatLe_drop; exact HMN).
    subst M. cbn [r_eta_part r_eta_win]. exact (ec_r_diff_zero real_zero).
  - cbn [r_eta_part r_eta_win].
    destruct (Nat.ltb M (S m)) eqn:HLtb.
    + assert (Hlt : (M < S m)%nat) by (exact (proj1 (Nat.ltb_lt M (S m)) HLtb)).
      assert (HMm : NatLe M m)
        by (apply NatLe_lift; exact (proj1 (Nat.lt_succ_r M m) Hlt)).
      apply (real_eq_trans _
               (real_plus (real_plus (r_eta_part m) (real_opp (r_eta_part M)))
                          (r_eta_term (S m) (NatLe_one_S m)))).
      * exact (ec_r_plus_swap_r (r_eta_part m)
                 (r_eta_term (S m) (NatLe_one_S m))
                 (real_opp (r_eta_part M))).
      * exact (RealSetoid.real_eq_plus_compat _ _ _ _
                 (IH M HMm) (real_eq_refl _)).
    + assert (Hge : (S m <= M)%nat) by (exact (proj1 (Nat.ltb_ge M (S m)) HLtb)).
      assert (HMSm : S m = M)
        by (apply Nat.le_antisymm; [exact Hge | apply NatLe_drop; exact HMN]).
      rewrite <- HMSm. cbn [r_eta_part].
      apply (real_eq_trans _ real_zero).
      * exact (ec_r_diff_zero _).
      * apply real_eq_sym.
        apply (real_eq_trans _ (r_eta_win (S m) m)).
        -- exact (r_plus_zero_r_gen _).
        -- exact (r_eta_win_zero_le (S m) m
                    (NatLe_lift m (S m) (Nat.le_succ_diag_r m))).
Defined.

(* Left-peel recursion for windows: for M < q,
   r_eta_win M q == r_eta_term (S M) + r_eta_win (S M) q. *)
Lemma r_eta_win_left_step : forall q M : nat, NatLe (S M) q ->
  real_eq (r_eta_win M q)
          (real_plus (r_eta_term (S M) (NatLe_one_S M))
                     (r_eta_win (S M) q)).
Proof.
  intros q M. revert M. induction q as [|p IH]; intros M Hq.
  - destruct (Nat.nle_succ_0 M (NatLe_drop _ _ Hq)).
  - cbn [r_eta_win].
    destruct (Nat.eq_dec M p) as [Meq | Mne].
    + subst p.
      assert (Hltb1 : Nat.ltb M (S M) = true)
        by (apply (proj2 (Nat.ltb_lt M (S M))); lia).
      assert (Hltb2 : Nat.ltb (S M) (S M) = false) by apply Nat.ltb_irrefl.
      rewrite Hltb1, Hltb2.
      apply (real_eq_trans _ (r_eta_term (S M) (NatLe_one_S M))).
      * apply (real_eq_trans _
                 (real_plus real_zero (r_eta_term (S M) (NatLe_one_S M)))).
        -- exact (RealSetoid.real_eq_plus_compat _ _ _ _
                    (r_eta_win_zero_le M M (NatLe_lift M M (Nat.le_refl M)))
                    (real_eq_refl _)).
        -- exact (r_plus_zero_l_gen _).
      * apply real_eq_sym.
        apply (real_eq_trans _
                 (real_plus (r_eta_term (S M) (NatLe_one_S M)) real_zero)).
        -- apply (RealSetoid.real_eq_plus_compat _ _ _ _ (real_eq_refl _)).
           apply (real_eq_trans _ (r_eta_win (S M) M)).
           ++ exact (r_plus_zero_r_gen _).
           ++ exact (r_eta_win_zero_le (S M) M
                       (NatLe_lift M (S M) (Nat.le_succ_diag_r M))).
        -- exact (r_plus_zero_r_gen _).
    + assert (HMp : (M <= p)%nat) by (apply NatLe_drop; exact Hq).
      assert (Hltb1 : Nat.ltb M (S p) = true)
        by (apply (proj2 (Nat.ltb_lt M (S p))); lia).
      assert (Hltb2 : Nat.ltb (S M) (S p) = true)
        by (apply (proj2 (Nat.ltb_lt (S M) (S p))); lia).
      rewrite Hltb1, Hltb2.
      assert (HMp1 : NatLe (S M) p) by (apply NatLe_lift; lia).
      apply (real_eq_trans _
               (real_plus (real_plus (r_eta_term (S M) (NatLe_one_S M))
                                     (r_eta_win (S M) p))
                          (r_eta_term (S p) (NatLe_one_S p)))).
      * exact (RealSetoid.real_eq_plus_compat _ _ _ _
                 (IH M HMp1) (real_eq_refl _)).
      * exact (ec_r_plus_assoc_l
                 (r_eta_term (S M) (NatLe_one_S M))
                 (r_eta_win (S M) p)
                 (r_eta_term (S p) (NatLe_one_S p))).
Defined.

(* Two-parity Leibniz bracketing invariant:
   - even start 2t:  0 <= W(2t, 2t + k) <= a_{2t+1},
   - odd start 2t+1: -a_{2t+2} <= W(2t+1, 2t+1 + k) <= 0. *)
Lemma r_eta_band_parity : forall k : nat,
  And (forall t : nat,
        And (real_le real_zero (r_eta_win (2 * t)%nat (2 * t + k)%nat))
            (real_le (r_eta_win (2 * t)%nat (2 * t + k)%nat)
                     (r_eta_ahead (2 * t)%nat)))
      (forall t : nat,
        And (real_le (real_opp (r_eta_ahead (S (2 * t))%nat))
                     (r_eta_win (S (2 * t))%nat (S (2 * t) + k)%nat))
            (real_le (r_eta_win (S (2 * t))%nat (S (2 * t) + k)%nat)
                     real_zero)).
Proof.
  intro k. induction k as [|k IH].
  - split.
    + intro t.
      assert (Hz : real_eq (r_eta_win (2 * t)%nat (2 * t + 0)%nat) real_zero).
      { replace (2 * t + 0)%nat with (2 * t)%nat by lia.
        exact (r_eta_win_zero_le (2 * t)%nat (2 * t)%nat
                 (NatLe_lift _ _ (Nat.le_refl _))). }
      split.
      * exact (RealSetoid.real_le_compat real_zero real_zero
                 real_zero (r_eta_win (2 * t)%nat (2 * t + 0)%nat)
                 (real_eq_refl real_zero) (real_eq_sym _ _ Hz)
                 (real_le_refl real_zero)).
      * exact (RealSetoid.real_le_compat
                 real_zero (r_eta_win (2 * t)%nat (2 * t + 0)%nat)
                 (r_eta_ahead (2 * t)%nat) (r_eta_ahead (2 * t)%nat)
                 (real_eq_sym _ _ Hz) (real_eq_refl _)
                 (real_lt_le_iff _ _ (inl (r_eta_ahead_pos (2 * t)%nat)))).
    + intro t.
      assert (Hz : real_eq (r_eta_win (S (2 * t))%nat (S (2 * t) + 0)%nat) real_zero).
      { replace (S (2 * t) + 0)%nat with (S (2 * t))%nat by lia.
        exact (r_eta_win_zero_le (S (2 * t))%nat (S (2 * t))%nat
                 (NatLe_lift _ _ (Nat.le_refl _))). }
      split.
      * exact (RealSetoid.real_le_compat
                 (real_opp (r_eta_ahead (S (2 * t))%nat))
                 (real_opp (r_eta_ahead (S (2 * t))%nat))
                 real_zero (r_eta_win (S (2 * t))%nat (S (2 * t) + 0)%nat)
                 (real_eq_refl _) (real_eq_sym _ _ Hz)
                 (real_lt_le_iff _ _
                    (inl (real_lt_zero_opp _ (r_eta_ahead_pos (S (2 * t))%nat))))).
      * exact (RealSetoid.real_le_compat
                 real_zero (r_eta_win (S (2 * t))%nat (S (2 * t) + 0)%nat)
                 real_zero real_zero
                 (real_eq_sym _ _ Hz) (real_eq_refl real_zero)
                 (real_le_refl real_zero)).
  - destruct IH as [IHeven IHodd]. split.
    + (* Even start 2t with length S k: W(2t, 2t + S k) == a_{2t+1} + W(2t+1, 2t+1 + k). *)
      intro t.
      assert (Hlen : (2 * t + S k)%nat = (S (2 * t) + k)%nat) by lia.
      assert (Hpre : NatLe (S (2 * t)) (2 * t + S k)%nat) by (apply NatLe_lift; lia).
      assert (Hstep : real_eq (r_eta_win (2 * t)%nat (2 * t + S k)%nat)
                              (real_plus (r_eta_ahead (2 * t)%nat)
                                         (r_eta_win (S (2 * t))%nat (S (2 * t) + k)%nat))).
      { apply (real_eq_trans _
                 (real_plus (r_eta_term (S (2 * t)) (NatLe_one_S (2 * t)))
                            (r_eta_win (S (2 * t))%nat (2 * t + S k)%nat))).
        - exact (r_eta_win_left_step (2 * t + S k)%nat (2 * t)%nat Hpre).
        - rewrite Hlen.
          exact (RealSetoid.real_eq_plus_compat _ _ _ _
                   (r_eta_head_even t) (real_eq_refl _)). }
      destruct (IHodd t) as [Hodd_lo Hodd_hi].
      split.
      * (* 0 <= a_{2t+1} - a_{2t+2} <= a_{2t+1} + W'. *)
        apply (RealSetoid.real_le_compat
                 real_zero real_zero
                 (real_plus (r_eta_ahead (2 * t)%nat)
                            (r_eta_win (S (2 * t))%nat (S (2 * t) + k)%nat))
                 (r_eta_win (2 * t)%nat (2 * t + S k)%nat)
                 (real_eq_refl real_zero) (real_eq_sym _ _ Hstep)).
        apply (real_le_trans _
                 (real_plus (r_eta_ahead (2 * t)%nat)
                            (real_opp (r_eta_ahead (S (2 * t))%nat)))).
        -- exact (r_npow_diff_nonneg sig sig0 Hs0 Hs Hnpos
                    (S (2 * t)) (NatLe_one_S (2 * t))).
        -- exact (real_le_plus_compat _ _ _ _
                    (real_le_refl (r_eta_ahead (2 * t)%nat)) Hodd_lo).
      * (* a_{2t+1} + W' <= a_{2t+1} + 0 == a_{2t+1}. *)
        apply (RealSetoid.real_le_compat
                 (real_plus (r_eta_ahead (2 * t)%nat)
                            (r_eta_win (S (2 * t))%nat (S (2 * t) + k)%nat))
                 (r_eta_win (2 * t)%nat (2 * t + S k)%nat)
                 (r_eta_ahead (2 * t)%nat) (r_eta_ahead (2 * t)%nat)
                 (real_eq_sym _ _ Hstep) (real_eq_refl _)).
        apply (RealSetoid.real_le_compat
                 (real_plus (r_eta_ahead (2 * t)%nat)
                            (r_eta_win (S (2 * t))%nat (S (2 * t) + k)%nat))
                 (real_plus (r_eta_ahead (2 * t)%nat)
                            (r_eta_win (S (2 * t))%nat (S (2 * t) + k)%nat))
                 (real_plus (r_eta_ahead (2 * t)%nat) real_zero)
                 (r_eta_ahead (2 * t)%nat)
                 (real_eq_refl _) (r_plus_zero_r_gen (r_eta_ahead (2 * t)%nat))).
        exact (real_le_plus_compat _ _ _ _
                 (real_le_refl (r_eta_ahead (2 * t)%nat)) Hodd_hi).
    + (* Odd start 2t+1 with length S k: W(2t+1, 2t+1 + S k) == -a_{2t+2} + W(2(t+1), 2(t+1) + k). *)
      intro t.
      assert (H2st : S (S (2 * t)) = (2 * S t)%nat) by lia.
      assert (Hlen : (S (2 * t) + S k)%nat = (2 * S t + k)%nat) by lia.
      assert (Hpre : NatLe (S (S (2 * t))) (S (2 * t) + S k)%nat) by (apply NatLe_lift; lia).
      assert (Hstep : real_eq
               (r_eta_win (S (2 * t))%nat (S (2 * t) + S k)%nat)
               (real_plus (real_opp (r_eta_ahead (S (2 * t))%nat))
                          (r_eta_win (2 * S t)%nat (2 * S t + k)%nat))).
      { apply (real_eq_trans _
                 (real_plus (r_eta_term (S (S (2 * t))) (NatLe_one_S (S (2 * t))))
                            (r_eta_win (S (S (2 * t)))%nat (S (2 * t) + S k)%nat))).
        - exact (r_eta_win_left_step (S (2 * t) + S k)%nat (S (2 * t))%nat Hpre).
        - apply RealSetoid.real_eq_plus_compat.
          + exact (r_eta_head_odd t).
          + rewrite H2st, Hlen. apply real_eq_refl. }
      destruct (IHeven (S t)) as [Hev_lo Hev_hi].
      split.
      * (* -a_{2t+2} == -a_{2t+2} + 0 <= -a_{2t+2} + W'. *)
        apply (RealSetoid.real_le_compat
                 (real_opp (r_eta_ahead (S (2 * t))%nat))
                 (real_opp (r_eta_ahead (S (2 * t))%nat))
                 (real_plus (real_opp (r_eta_ahead (S (2 * t))%nat))
                            (r_eta_win (2 * S t)%nat (2 * S t + k)%nat))
                 (r_eta_win (S (2 * t))%nat (S (2 * t) + S k)%nat)
                 (real_eq_refl _) (real_eq_sym _ _ Hstep)).
        exact (r_le_plus_nonneg (real_opp (r_eta_ahead (S (2 * t))%nat)) _ Hev_lo).
      * (* -a_{2t+2} + W' <= -a_{2t+2} + a_{2t+3} <= -a_{2t+2} + a_{2t+2} == 0. *)
        apply (RealSetoid.real_le_compat
                 (real_plus (real_opp (r_eta_ahead (S (2 * t))%nat))
                            (r_eta_win (2 * S t)%nat (2 * S t + k)%nat))
                 (r_eta_win (S (2 * t))%nat (S (2 * t) + S k)%nat)
                 real_zero real_zero
                 (real_eq_sym _ _ Hstep) (real_eq_refl real_zero)).
        apply (real_le_trans _
                 (real_plus (real_opp (r_eta_ahead (S (2 * t))%nat))
                            (r_eta_ahead (2 * S t)%nat))).
        -- exact (real_le_plus_compat _ _ _ _ (real_le_refl _) Hev_hi).
        -- apply (real_le_trans _
                    (real_plus (real_opp (r_eta_ahead (S (2 * t))%nat))
                               (r_eta_ahead (S (2 * t))%nat))).
           ++ apply (real_le_plus_compat _ _ _ _ (real_le_refl _)).
              assert (Hle2 : (S (2 * t) <= 2 * S t)%nat) by lia.
              exact (r_eta_ahead_anti (S (2 * t))%nat (2 * S t)%nat
                       (NatLe_lift _ _ Hle2)).
           ++ apply r_le_of_eq.
              apply (real_eq_trans _
                       (real_plus (r_eta_ahead (S (2 * t))%nat)
                                  (real_opp (r_eta_ahead (S (2 * t))%nat)))).
              ** apply real_plus_comm.
              ** exact (ec_r_diff_zero _).
Defined.

(* Unified Leibniz bracketing band for every window M <= N:
   -a_{M+1} <= r_eta_win M N <= a_{M+1}. *)
Theorem r_eta_win_band : forall M N : nat, NatLe M N ->
  And (real_le (real_opp (r_eta_ahead M)) (r_eta_win M N))
      (real_le (r_eta_win M N) (r_eta_ahead M)).
Proof.
  intros M N HMN.
  assert (HMNp : (M <= N)%nat) by (exact (NatLe_drop M N HMN)).
  set (k := (N - M)%nat).
  assert (HN : N = (M + k)%nat) by (unfold k; lia).
  rewrite HN.
  destruct (Nat.modulo M 2) as [| [| r]] eqn:Hmod.
  - assert (HM : M = (2 * Nat.div M 2)%nat).
    { pose proof (Nat.div_mod M 2 ltac:(lia)) as Hdm. lia. }
    rewrite HM.
    destruct (fst (r_eta_band_parity k) (Nat.div M 2)) as [Hlo Hhi].
    split.
    + apply (real_le_trans _ real_zero); [| exact Hlo].
      exact (real_lt_le_iff _ _
               (inl (real_lt_zero_opp _ (r_eta_ahead_pos (2 * Nat.div M 2)%nat)))).
    + exact Hhi.
  - assert (HM : M = S (2 * Nat.div M 2)%nat).
    { pose proof (Nat.div_mod M 2 ltac:(lia)) as Hdm. lia. }
    rewrite HM.
    destruct (snd (r_eta_band_parity k) (Nat.div M 2)) as [Hlo Hhi].
    split.
    + exact Hlo.
    + apply (real_le_trans _ real_zero); [exact Hhi |].
      exact (real_lt_le_iff _ _
               (inl (r_eta_ahead_pos (S (2 * Nat.div M 2)%nat)))).
  - exfalso. pose proof (Nat.mod_upper_bound M 2 ltac:(lia)). lia.
Defined.

End EtaConvFace.

(* ===================================================================== *)
(* Section 4. Explicit sigT convergence moduli and constructive limit.   *)
(* ===================================================================== *)

Section EtaConvUniform.

Variable sig0 : Real.
Hypothesis Hs0 : real_lt real_zero sig0.
Variable Hnpos : forall n : nat, NatLe 1 n -> real_lt real_zero (nat_real n).

(* Fixed-floor uniform sigT modulus directly consuming GaC2_06.r_npow0_tendsto:
   there exists M0 (independent of sig >= sig0) such that every window past M0
   lies within [-2^(-sig0), +2^(-sig0)]. *)
Theorem r_eta_win_tendsto :
  sigT (fun M0 : nat =>
    forall (sig : Real) (Hs : real_le sig0 sig) (M N : nat),
      NatLe M0 M -> NatLe M N ->
      And (real_le (real_opp (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1)))
                   (r_eta_win sig Hnpos M N))
          (real_le (r_eta_win sig Hnpos M N)
                   (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1)))).
Proof.
  destruct (r_npow0_tendsto sig0 Hs0 Hnpos) as [M0 HM0].
  exists M0. intros sig Hs M N HM0M HMN.
  assert (HSM : NatLe M0 (S M)).
  { apply NatLe_lift. apply Nat.le_trans with M;
      [exact (NatLe_drop _ _ HM0M) | apply Nat.le_succ_diag_r]. }
  assert (Hdom : real_le (r_eta_ahead sig Hnpos M) (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))).
  { apply (real_le_trans _ (r_npow0 sig0 Hnpos (S M) (NatLe_one_S M))).
    - exact (r_npow_tozero sig sig0 Hs Hnpos (S M) (NatLe_one_S M)).
    - exact (HM0 (S M) (NatLe_one_S M) HSM). }
  destruct (r_eta_win_band sig sig0 Hs0 Hs Hnpos M N HMN) as [Hlo Hhi].
  split.
  - apply (real_le_trans _ (real_opp (r_eta_ahead sig Hnpos M))); [| exact Hlo].
    exact (real_opp_le_compat _ _ Hdom).
  - exact (real_le_trans _ (r_eta_ahead sig Hnpos M) _ Hhi Hdom).
Defined.

(* Symmetric fixed-floor uniform Cauchy band directly on partial sums r_eta_part. *)
Theorem r_eta_part_cauchy_fixed :
  sigT (fun M0 : nat =>
    forall (sig : Real) (Hs : real_le sig0 sig) (m n : nat),
      NatLe M0 m -> NatLe M0 n ->
      And (real_le (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n)))
                   (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1)))
          (real_le (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m)))
                   (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1)))).
Proof.
  destruct r_eta_win_tendsto as [M0 HM0].
  exists M0. intros sig Hs m n Hm Hn.
  destruct (Nat.leb m n) eqn:Hleb.
  - assert (Hmn : NatLe m n) by (apply NatLe_lift; apply Nat.leb_le; exact Hleb).
    destruct (HM0 sig Hs m n Hm Hmn) as [Hlo Hhi].
    assert (Hdiff : real_eq (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m)))
                            (r_eta_win sig Hnpos m n))
      by (exact (r_eta_part_diff_win sig Hnpos m n Hmn)).
    split.
    + apply (RealSetoid.real_le_compat
               (real_opp (r_eta_win sig Hnpos m n))
               (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n)))
               (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))
               (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))).
      * apply (real_eq_trans _
                 (real_opp (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m))))).
        -- apply RealSetoid.real_eq_opp_compat. exact (real_eq_sym _ _ Hdiff).
        -- exact (ec_r_opp_diff (r_eta_part sig Hnpos n) (r_eta_part sig Hnpos m)).
      * apply real_eq_refl.
      * apply (RealSetoid.real_le_compat
                 (real_opp (r_eta_win sig Hnpos m n)) (real_opp (r_eta_win sig Hnpos m n))
                 (real_opp (real_opp (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))))
                 (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))
                 (real_eq_refl _) (r_opp_invol _)).
        exact (real_opp_le_compat _ _ Hlo).
    + exact (RealSetoid.real_le_compat
               (r_eta_win sig Hnpos m n)
               (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m)))
               (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))
               (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))
               (real_eq_sym _ _ Hdiff) (real_eq_refl _) Hhi).
  - assert (Hnm : NatLe n m)
      by (apply NatLe_lift; apply Nat.lt_le_incl; apply Nat.leb_gt; exact Hleb).
    destruct (HM0 sig Hs n m Hn Hnm) as [Hlo Hhi].
    assert (Hdiff : real_eq (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n)))
                            (r_eta_win sig Hnpos n m))
      by (exact (r_eta_part_diff_win sig Hnpos n m Hnm)).
    split.
    + exact (RealSetoid.real_le_compat
               (r_eta_win sig Hnpos n m)
               (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n)))
               (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))
               (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))
               (real_eq_sym _ _ Hdiff) (real_eq_refl _) Hhi).
    + apply (RealSetoid.real_le_compat
               (real_opp (r_eta_win sig Hnpos n m))
               (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m)))
               (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))
               (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))).
      * apply (real_eq_trans _
                 (real_opp (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n))))).
        -- apply RealSetoid.real_eq_opp_compat. exact (real_eq_sym _ _ Hdiff).
        -- exact (ec_r_opp_diff (r_eta_part sig Hnpos m) (r_eta_part sig Hnpos n)).
      * apply real_eq_refl.
      * apply (RealSetoid.real_le_compat
                 (real_opp (r_eta_win sig Hnpos n m)) (real_opp (r_eta_win sig Hnpos n m))
                 (real_opp (real_opp (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))))
                 (r_npow0 sig0 Hnpos 2 (NatLe_one_S 1))
                 (real_eq_refl _) (r_opp_invol _)).
        exact (real_opp_le_compat _ _ Hlo).
Defined.

(* Dyadic logarithm law: ln(2^J) == J * ln(2). *)
Lemma ec_log_pow2 : forall J : nat,
  real_eq (real_log (nat_real (Nat.pow 2 J)) (Hnpos (Nat.pow 2 J) (r_pow2_ge1 J)))
          (real_mult (nat_real J)
             (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))).
Proof.
  induction J as [|j IH].
  - cbn [Nat.pow].
    apply (real_eq_trans _ real_zero).
    + apply (real_eq_trans _ (real_log real_one real_lt_zero_one)).
      * exact (real_log_wd (nat_real 1) real_one
                 (Hnpos 1 (r_pow2_ge1 0)) real_lt_zero_one nat_real_one).
      * exact (real_log_one real_lt_zero_one).
    + apply real_eq_sym.
      apply (real_eq_trans _
               (real_mult real_zero
                  (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1))))).
      * exact (RealSetoid.real_eq_mult_compat _ _ _ _
                 nat_real_zero (real_eq_refl _)).
      * exact (ec_r_mult_zero_l _).
  - cbn [Nat.pow].
    apply (real_eq_trans _
             (real_plus (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))
                        (real_log (nat_real (Nat.pow 2 j))
                           (Hnpos (Nat.pow 2 j) (r_pow2_ge1 j))))).
    + apply (real_eq_trans _
               (real_log (real_mult (nat_real 2) (nat_real (Nat.pow 2 j)))
                  (real_mult_positive (nat_real 2) (nat_real (Nat.pow 2 j))
                     (Hnpos 2 (NatLe_one_S 1))
                     (Hnpos (Nat.pow 2 j) (r_pow2_ge1 j))))).
      * apply real_log_wd.
        exact (nat_real_mul 2 (Nat.pow 2 j)).
      * exact (real_log_mult (nat_real 2) (nat_real (Nat.pow 2 j))
                 (Hnpos 2 (NatLe_one_S 1))
                 (Hnpos (Nat.pow 2 j) (r_pow2_ge1 j))).
    + apply (real_eq_trans _
               (real_plus (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))
                          (real_mult (nat_real j)
                             (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))))).
      * exact (RealSetoid.real_eq_plus_compat _ _ _ _ (real_eq_refl _) IH).
      * apply (real_eq_trans _
                 (real_mult (real_plus (nat_real j) real_one)
                            (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1))))).
        -- exact (r_succ_scale (nat_real j)
                    (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))).
        -- exact (RealSetoid.real_eq_mult_compat _ _ _ _
                    (real_eq_sym _ _ (nat_real_S j)) (real_eq_refl _)).
Defined.

(* Strict positivity of ln 2. *)
Lemma ec_log2_pos :
  real_lt real_zero (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1))).
Proof.
  apply (RealSetoid.real_lt_compat
           (real_log real_one real_lt_zero_one) real_zero
           (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))
           (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))
           (real_log_one real_lt_zero_one) (real_eq_refl _)).
  apply gaC1_01_log_lt_mono.
  apply (RealSetoid.real_lt_compat
           (nat_real 1) real_one (nat_real 2) (nat_real 2)
           nat_real_one (real_eq_refl _)).
  exact (nat_real_lt 1 2 (NatLe_lift 2 2 (Nat.le_refl 2))).
Defined.

(* Arbitrary-epsilon explicit sigT modulus for n^(-sig0) < eps:
   for every rational eps > 0, produces N0 = 2^J such that
   n >= N0 implies r_npow0 n < real_const eps. *)
Theorem r_npow0_eps_modulus :
  forall eps : Q, QltT 0 eps ->
    sigT (fun N0 : nat =>
      forall (n : nat) (Hn : NatLe 1 n), NatLe N0 n ->
        real_lt (r_npow0 sig0 Hnpos n Hn) (real_const eps)).
Proof.
  intros eps Heps.
  set (epsR := real_const eps).
  assert (HepsR : real_lt real_zero epsR) by (exact (real_const_pos eps Heps)).
  set (invE := real_inv_pos epsR HepsR).
  set (L2 := real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1))).
  set (sL2 := real_mult sig0 L2).
  assert (HsL2 : real_lt real_zero sL2)
    by (exact (real_mult_positive sig0 L2 Hs0 ec_log2_pos)).
  destruct (real_arch invE) as [K [HK2 HKlt]].
  set (KR := real_const (Z.of_nat K # 1)).
  destruct (real_arch (real_mult KR (real_inv_pos sL2 HsL2))) as [J [HJ2 HJlt]].
  set (N0 := Nat.pow 2 J).
  set (HN01 := r_pow2_ge1 J : NatLe 1 N0).
  exists N0.
  assert (HK_lt_J : real_lt KR (real_mult (nat_real J) sL2)).
  { assert (Hmul : real_lt (real_mult sL2 (real_mult KR (real_inv_pos sL2 HsL2)))
                           (real_mult sL2 (nat_real J)))
      by (exact (real_lt_mult_compat _ _ _ HsL2 HJlt)).
    apply (RealSetoid.real_lt_compat
             (real_mult sL2 (real_mult KR (real_inv_pos sL2 HsL2))) KR
             (real_mult sL2 (nat_real J)) (real_mult (nat_real J) sL2)).
    - apply (real_eq_trans _
               (real_mult (real_mult sL2 (real_inv_pos sL2 HsL2)) KR)).
      + apply (real_eq_trans _
                 (real_mult sL2 (real_mult (real_inv_pos sL2 HsL2) KR))).
        * exact (RealSetoid.real_eq_mult_compat _ _ _ _
                   (real_eq_refl _) (real_mult_comm _ _)).
        * apply real_mult_assoc.
      + apply (real_eq_trans _ (real_mult real_one KR)).
        * exact (RealSetoid.real_eq_mult_compat _ _ _ _
                   (real_inv_pos_correct sL2 HsL2) (real_eq_refl _)).
        * exact (ec_r_mult_one_l KR).
    - apply real_mult_comm.
    - exact Hmul. }
  assert (Hlog_eq : real_eq (real_mult sig0 (real_log (nat_real N0) (Hnpos N0 HN01)))
                            (real_mult (nat_real J) sL2)).
  { unfold N0, sL2, L2.
    apply (real_eq_trans _
             (real_mult sig0 (real_mult (nat_real J)
                (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))))).
    - exact (RealSetoid.real_eq_mult_compat _ _ _ _
               (real_eq_refl sig0) (ec_log_pow2 J)).
    - apply (real_eq_trans _
               (real_mult (nat_real J)
                  (real_mult sig0 (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1)))))).
      + apply (real_eq_trans _
                 (real_mult (real_mult sig0 (nat_real J))
                            (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1))))).
        * apply real_mult_assoc.
        * apply (real_eq_trans _
                   (real_mult (real_mult (nat_real J) sig0)
                              (real_log (nat_real 2) (Hnpos 2 (NatLe_one_S 1))))).
          -- exact (RealSetoid.real_eq_mult_compat _ _ _ _
                      (real_mult_comm sig0 (nat_real J)) (real_eq_refl _)).
          -- apply real_eq_sym. apply real_mult_assoc.
      + apply real_eq_refl. }
  set (Y := real_mult sig0 (real_log (nat_real N0) (Hnpos N0 HN01))).
  assert (HK_lt_Y : real_lt KR Y).
  { exact (RealSetoid.real_lt_compat KR KR (real_mult (nat_real J) sL2) Y
             (real_eq_refl KR) (real_eq_sym _ _ Hlog_eq) HK_lt_J). }
  assert (HinvE_lt_expY : real_lt invE (cauchy_real_exp Y)).
  { apply (real_lt_trans invE KR (cauchy_real_exp Y) HKlt).
    apply (real_lt_trans KR (cauchy_real_exp KR) (cauchy_real_exp Y)).
    - exact (cauchy_real_exp_gt_const K (Nat.le_trans 1 2 K (Nat.le_succ_diag_r 1) (S01_BaseRing.NatLe_drop_le 2 K HK2))).
    - exact (cauchy_real_exp_mono KR Y HK_lt_Y). }
  assert (HN0_lt_eps : real_lt (r_npow0 sig0 Hnpos N0 HN01) epsR).
  { assert (Hpos_prod : real_lt real_zero (real_mult epsR (r_npow0 sig0 Hnpos N0 HN01)))
      by (exact (real_mult_positive epsR _ HepsR (r_npow0_pos_face sig0 Hnpos N0 HN01))).
    assert (Hscaled : real_lt
              (real_mult (real_mult epsR (r_npow0 sig0 Hnpos N0 HN01)) invE)
              (real_mult (real_mult epsR (r_npow0 sig0 Hnpos N0 HN01)) (cauchy_real_exp Y)))
      by (exact (real_lt_mult_compat _ _ _ Hpos_prod HinvE_lt_expY)).
    assert (Hlhs : real_eq
              (real_mult (real_mult epsR (r_npow0 sig0 Hnpos N0 HN01)) invE)
              (r_npow0 sig0 Hnpos N0 HN01)).
    { apply (real_eq_trans _
               (real_mult (real_mult epsR invE) (r_npow0 sig0 Hnpos N0 HN01))).
      - apply (real_eq_trans _
                 (real_mult epsR (real_mult (r_npow0 sig0 Hnpos N0 HN01) invE))).
        + apply real_eq_sym. apply real_mult_assoc.
        + apply (real_eq_trans _
                   (real_mult epsR (real_mult invE (r_npow0 sig0 Hnpos N0 HN01)))).
          * exact (RealSetoid.real_eq_mult_compat _ _ _ _
                     (real_eq_refl _) (real_mult_comm _ _)).
          * apply real_mult_assoc.
      - apply (real_eq_trans _ (real_mult real_one (r_npow0 sig0 Hnpos N0 HN01))).
        + exact (RealSetoid.real_eq_mult_compat _ _ _ _
                   (real_inv_pos_correct epsR HepsR) (real_eq_refl _)).
        + exact (ec_r_mult_one_l _). }
    assert (Hexp_inv : real_eq
              (real_mult (r_npow0 sig0 Hnpos N0 HN01) (cauchy_real_exp Y))
              real_one).
    { apply (real_eq_trans _
               (real_mult (cauchy_real_exp (real_opp Y)) (cauchy_real_exp Y))).
      - apply RealSetoid.real_eq_mult_compat; [| apply real_eq_refl].
        apply (real_eq_trans _
                 (cauchy_real_exp
                    (real_mult (real_opp sig0)
                       (real_log (nat_real N0) (Hnpos N0 HN01))))).
        + exact (mn_slice_exp0 sig0 Hnpos N0 HN01).
        + apply cauchy_real_exp_wd. unfold Y. exact (r_mult_opp_l sig0 _).
      - apply (real_eq_trans _ (cauchy_real_exp (real_plus (real_opp Y) Y))).
        + apply real_eq_sym. exact (cauchy_real_exp_plus (real_opp Y) Y).
        + apply (real_eq_trans _ (cauchy_real_exp real_zero)).
          * apply cauchy_real_exp_wd.
            apply (real_eq_trans _ (real_plus Y (real_opp Y)));
              [apply real_plus_comm | exact (ec_r_diff_zero Y)].
          * exact cauchy_real_exp_zero. }
    assert (Hrhs : real_eq
              (real_mult (real_mult epsR (r_npow0 sig0 Hnpos N0 HN01)) (cauchy_real_exp Y))
              epsR).
    { apply (real_eq_trans _
               (real_mult epsR (real_mult (r_npow0 sig0 Hnpos N0 HN01) (cauchy_real_exp Y)))).
      - apply real_eq_sym. apply real_mult_assoc.
      - apply (real_eq_trans _ (real_mult epsR real_one)).
        + exact (RealSetoid.real_eq_mult_compat _ _ _ _
                   (real_eq_refl epsR) Hexp_inv).
        + exact (real_mult_one epsR). }
    exact (RealSetoid.real_lt_compat _ _ _ _ Hlhs Hrhs Hscaled). }
  intros n Hn HN0n.
  apply (real_le_lt_trans (r_npow0 sig0 Hnpos n Hn)
           (r_npow0 sig0 Hnpos N0 HN01) epsR).
  - exact (r_npow_anti sig0 sig0 Hs0 (real_le_refl sig0) Hnpos N0 n HN01 Hn HN0n).
  - exact HN0_lt_eps.
Defined.

(* Arbitrary-epsilon explicit uniform sigT Cauchy modulus for the alternating
   eta partial sums r_eta_part on sig >= sig0 > 0. *)
Theorem r_eta_cauchy_modulus :
  forall eps : Q, QltT 0 eps ->
    sigT (fun N0 : nat =>
      forall (sig : Real) (Hs : real_le sig0 sig) (m n : nat),
        NatLe N0 m -> NatLe N0 n ->
        And (real_lt (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n)))
                     (real_const eps))
            (real_lt (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m)))
                     (real_const eps))).
Proof.
  intros eps Heps.
  destruct (r_npow0_eps_modulus eps Heps) as [N0 HN0].
  exists N0. intros sig Hs m n Hm Hn.
  destruct (Nat.leb m n) eqn:Hleb.
  - assert (Hmn : NatLe m n) by (apply NatLe_lift; apply Nat.leb_le; exact Hleb).
    assert (HSm : NatLe N0 (S m)).
    { apply NatLe_lift. apply Nat.le_trans with m;
        [exact (NatLe_drop _ _ Hm) | apply Nat.le_succ_diag_r]. }
    assert (Ha_lt : real_lt (r_eta_ahead sig Hnpos m) (real_const eps)).
    { apply (real_le_lt_trans _ (r_npow0 sig0 Hnpos (S m) (NatLe_one_S m)) _).
      - exact (r_npow_tozero sig sig0 Hs Hnpos (S m) (NatLe_one_S m)).
      - exact (HN0 (S m) (NatLe_one_S m) HSm). }
    destruct (r_eta_win_band sig sig0 Hs0 Hs Hnpos m n Hmn) as [Hlo Hhi].
    assert (Hdiff : real_eq (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m)))
                            (r_eta_win sig Hnpos m n))
      by (exact (r_eta_part_diff_win sig Hnpos m n Hmn)).
    split.
    + apply (real_le_lt_trans _ (r_eta_ahead sig Hnpos m) _); [| exact Ha_lt].
      apply (RealSetoid.real_le_compat
               (real_opp (r_eta_win sig Hnpos m n))
               (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n)))
               (real_opp (real_opp (r_eta_ahead sig Hnpos m)))
               (r_eta_ahead sig Hnpos m)).
      * apply (real_eq_trans _
                 (real_opp (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m))))).
        -- apply RealSetoid.real_eq_opp_compat. exact (real_eq_sym _ _ Hdiff).
        -- exact (ec_r_opp_diff (r_eta_part sig Hnpos n) (r_eta_part sig Hnpos m)).
      * exact (r_opp_invol (r_eta_ahead sig Hnpos m)).
      * exact (real_opp_le_compat _ _ Hlo).
    + apply (real_le_lt_trans _ (r_eta_ahead sig Hnpos m) _); [| exact Ha_lt].
      exact (RealSetoid.real_le_compat
               (r_eta_win sig Hnpos m n)
               (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m)))
               (r_eta_ahead sig Hnpos m) (r_eta_ahead sig Hnpos m)
               (real_eq_sym _ _ Hdiff) (real_eq_refl _) Hhi).
  - assert (Hnm : NatLe n m)
      by (apply NatLe_lift; apply Nat.lt_le_incl; apply Nat.leb_gt; exact Hleb).
    assert (HSn : NatLe N0 (S n)).
    { apply NatLe_lift. apply Nat.le_trans with n;
        [exact (NatLe_drop _ _ Hn) | apply Nat.le_succ_diag_r]. }
    assert (Ha_lt : real_lt (r_eta_ahead sig Hnpos n) (real_const eps)).
    { apply (real_le_lt_trans _ (r_npow0 sig0 Hnpos (S n) (NatLe_one_S n)) _).
      - exact (r_npow_tozero sig sig0 Hs Hnpos (S n) (NatLe_one_S n)).
      - exact (HN0 (S n) (NatLe_one_S n) HSn). }
    destruct (r_eta_win_band sig sig0 Hs0 Hs Hnpos n m Hnm) as [Hlo Hhi].
    assert (Hdiff : real_eq (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n)))
                            (r_eta_win sig Hnpos n m))
      by (exact (r_eta_part_diff_win sig Hnpos n m Hnm)).
    split.
    + apply (real_le_lt_trans _ (r_eta_ahead sig Hnpos n) _); [| exact Ha_lt].
      exact (RealSetoid.real_le_compat
               (r_eta_win sig Hnpos n m)
               (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n)))
               (r_eta_ahead sig Hnpos n) (r_eta_ahead sig Hnpos n)
               (real_eq_sym _ _ Hdiff) (real_eq_refl _) Hhi).
    + apply (real_le_lt_trans _ (r_eta_ahead sig Hnpos n) _); [| exact Ha_lt].
      apply (RealSetoid.real_le_compat
               (real_opp (r_eta_win sig Hnpos n m))
               (real_plus (r_eta_part sig Hnpos n) (real_opp (r_eta_part sig Hnpos m)))
               (real_opp (real_opp (r_eta_ahead sig Hnpos n)))
               (r_eta_ahead sig Hnpos n)).
      * apply (real_eq_trans _
                 (real_opp (real_plus (r_eta_part sig Hnpos m) (real_opp (r_eta_part sig Hnpos n))))).
        -- apply RealSetoid.real_eq_opp_compat. exact (real_eq_sym _ _ Hdiff).
        -- exact (ec_r_opp_diff (r_eta_part sig Hnpos m) (r_eta_part sig Hnpos n)).
      * exact (r_opp_invol (r_eta_ahead sig Hnpos n)).
      * exact (real_opp_le_compat _ _ Hlo).
Defined.

(* Constructive existence of the alternating eta limit on the real axis
   sig >= sig0 > 0, via S02 completeness fed by r_eta_cauchy_modulus. *)
Theorem r_eta_real_converges :
  forall (sig : Real) (Hs : real_le sig0 sig),
    sigT (fun eta_val : Real => real_lim (r_eta_part sig Hnpos) eta_val).
Proof.
  intros sig Hs.
  apply real_cauchy_complete.
  intros eps Heps.
  destruct (r_eta_cauchy_modulus eps Heps) as [N0 HN0].
  exists N0. intros m n Hm Hn.
  exact (HN0 sig Hs m n (NatLe_lift N0 m Hm) (NatLe_lift N0 n Hn)).
Defined.

End EtaConvUniform.
