(* ConstructiveWorld-Main - lattice points vanish the eta denominator. *)
(** * GaC2_09_DenomZeroSet_k: lattice points are denominator zeros.

    Mission.  Reverse direction of the C2.09 denominator zero-set
      characterization.  The stem theorem [denom_zero_real_dir] deduces
      Re s = 1 from a vanishing denominator; this module proves the
      converse on lattice points: every [s_at k] (s = 1 - (i 2 pi k) / ln 2)
      makes [d09_denom] vanish (1 - 2^(1 - s) == 0 at s = s_at k).
      Route: [d09_w (s_at k)] equals [d09_i_two_pi k], so [two_pow_1ms]
      reduces directly to [d09_exp_i_two_pi_Z k] from [_b].

    Dependencies.  Stdlib [ZArith], [QArith.QArith], [QArith.Qring];
      [CxRealPairCore], [CxRealPairExpLog] (complex pair congruence);
      [S02_CauchyComplete], [S03_QExp], [S07_RealSetoidExpLog] (real
      algebra); [GaC2_09_DenomZeroSet_b] ([d09_ln2], [two_pow_1ms],
      [d09_denom], [d09_i_two_pi], [d09_c_exp_congr], [d09_exp_i_two_pi_Z]);
      [GaC2_09_DenomZeroSet_d] ([d09_ln2_pos]); [GaC2_09_DenomZeroSet]
      ([s_at], [d09_w], [d09_inv_ln2]).

    References.  C2.09 denominator zero-set characterization;
      [GaC2_09_DenomZeroSet_b] ([d09_exp_i_two_pi_Z]); Titchmarsh Ch.1.

    Constructivity.  Every named construction is carried by [Set]; all
      statements use [c_eq] or [real_eq]; zero Sections, zero assumed
      constants, zero admitted goals; proofs close under the global context.

    Build.  [coqc -native-compiler no -q -Q . "" GaC2_09_DenomZeroSet_k.v]
      from the sandbox directory, thermal guard wrapper. *)

Require Import CxRealPairCore.
Require Import CxRealPairExpLog.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import GaC2_09_DenomZeroSet_b.
Require Import GaC2_09_DenomZeroSet_d.
Require Import GaC2_09_DenomZeroSet.
From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.QArith QArith.Qring.

(* ===================================================================== *)
(* Section 1. Complex pair algebra helpers.                               *)
(* ===================================================================== *)

Lemma k09_c_opp_opp : forall z : Cx, c_eq (c_opp (c_opp z)) z.
Proof. intro z. destruct z as [a b].
  unfold c_opp, c_eq. cbn [cRe cIm fst snd]. split.
  - apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_opp a) n)). rewrite (qeqT_imp_qeq _ _ (real_opp_proj a n)). ring.
  - apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_opp b) n)). rewrite (qeqT_imp_qeq _ _ (real_opp_proj b n)). ring.
Defined.

Lemma k09_opp_opp : forall x : Real, real_eq (real_opp (real_opp x)) x.
Proof. intro x. apply real_eq_of_zero_diff. intro n.
apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_opp x) n)). rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)). ring. Defined.

Lemma k09_c_opp_plus : forall z w : Cx,
  c_eq (c_opp (c_plus z w)) (c_plus (c_opp z) (c_opp w)).
Proof. intros [a b] [c d].
  unfold c_opp, c_plus, c_eq. cbn [cRe cIm fst snd]. split.
  - apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_plus a c) n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj a c n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_opp a) (real_opp c) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj a n)). rewrite (qeqT_imp_qeq _ _ (real_opp_proj c n)). ring.
  - apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_plus b d) n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj b d n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_opp b) (real_opp d) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj b n)). rewrite (qeqT_imp_qeq _ _ (real_opp_proj d n)). ring.
Defined.

Lemma k09_c_scale_wd : forall (a : Real) (z w : Cx),
  c_eq z w -> c_eq (c_scale a z) (c_scale a w).
Proof. intros a z w Hz. destruct Hz as [Hr Hi].
  unfold c_eq. split.
  - apply RealSetoid.real_eq_mult_compat;
      [apply real_eq_refl | exact Hr].
  - apply RealSetoid.real_eq_mult_compat;
      [apply real_eq_refl | exact Hi].
Defined.

(* ===================================================================== *)
(* Section 2. The ln 2 times its positive inverse cancels.                *)
(* ===================================================================== *)

Lemma k09_mult_ln2_inv : forall x : Real,
  real_eq (real_mult d09_ln2 (real_mult d09_inv_ln2 x)) x.
Proof.
  intro x.
  apply (real_eq_trans _ (real_mult (real_mult d09_ln2 d09_inv_ln2) x)).
  - exact (real_mult_assoc d09_ln2 d09_inv_ln2 x).
  - apply (real_eq_trans _ (real_mult real_one x)).
    + apply RealSetoid.real_eq_mult_compat.
      * exact (real_inv_pos_correct d09_ln2 d09_ln2_pos).
      * apply real_eq_refl.
    + apply (real_eq_trans _ (real_mult x real_one)).
      * exact (real_mult_comm real_one x).
      * exact (real_mult_one x).
Defined.

Lemma k09_scale_inv_scale : forall z : Cx,
  c_eq (c_scale d09_ln2 (c_scale d09_inv_ln2 z)) z.
Proof. intro z. unfold c_eq. split.
  - apply k09_mult_ln2_inv.
  - apply k09_mult_ln2_inv.
Defined.

(* ===================================================================== *)
(* Section 3. The window of a lattice point is the lattice exponential.   *)
(* ===================================================================== *)

Lemma k09_w_lattice : forall k : Z,
  c_eq (d09_w (s_at k)) (d09_i_two_pi k).
Proof.
  intro k.
  apply (c_eq_trans _ (c_scale d09_ln2 (c_scale d09_inv_ln2 (d09_i_two_pi k)))).
  - apply k09_c_scale_wd.
    (* the pair window 1 - (1 - X) collapses to X, associativity routed *)
    apply (c_eq_trans _
             (c_plus (c_plus c_one (c_opp c_one))
                (c_opp (c_opp (c_scale d09_inv_ln2 (d09_i_two_pi k)))))).
    + apply (c_eq_trans _
               (c_plus c_one (c_plus (c_opp c_one)
                  (c_opp (c_opp (c_scale d09_inv_ln2 (d09_i_two_pi k))))))).
      * apply c_plus_congr;
          [apply c_eq_refl | apply k09_c_opp_plus].
      * apply c_plus_assoc.
    + apply (c_eq_trans _
               (c_plus c_zero
                  (c_opp (c_opp (c_scale d09_inv_ln2 (d09_i_two_pi k)))))).
      * apply c_plus_congr;
          [exact (c_plus_opp c_one) | apply c_eq_refl].
      * apply (c_eq_trans _
                 (c_opp (c_opp (c_scale d09_inv_ln2 (d09_i_two_pi k))))).
        -- apply c_plus_zero.
        -- apply k09_c_opp_opp.
  - apply k09_scale_inv_scale.
Defined.

(* ===================================================================== *)
(* Section 4. The power carrier lands on the two-pi lattice exponential.  *)
(* ===================================================================== *)

Lemma k09_pow_lattice : forall k : Z, c_eq (two_pow_1ms (s_at k)) c_one.
Proof.
  intro k.
  apply (c_eq_trans _ (c_exp (d09_w (s_at k)))).
  - (* two_pow_1ms unfolds definitionally to c_exp (d09_w (s_at k)) *)
    exact (c_eq_refl (two_pow_1ms (s_at k))).
  - apply (c_eq_trans _ (c_exp (d09_i_two_pi k))).
    + (* transport c_exp along d09_w (s_at k) == d09_i_two_pi k *)
      apply d09_c_exp_congr.
      exact (k09_w_lattice k).
    + (* direct call to the Z-indexed lattice exponential in _b *)
      exact (d09_exp_i_two_pi_Z k).
Defined.

(* ===================================================================== *)
(* Section 5. The mission: lattice points are denominator zeros.          *)
(* ===================================================================== *)

Lemma k09_lattice_denom_zero : forall k : Z,
  c_eq (d09_denom (s_at k)) c_zero.
Proof.
  intro k. unfold d09_denom.
  apply (c_eq_trans _ (c_plus c_one (c_opp c_one))).
  - apply c_plus_congr.
    + apply c_eq_refl.
    + apply c_opp_congr. exact (k09_pow_lattice k).
  - exact (c_plus_opp c_one).
Defined.
