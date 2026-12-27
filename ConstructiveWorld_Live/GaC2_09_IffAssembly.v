(* ConstructiveWorld-Main - bidirectional denominator zero-set assembly. *)
(** * GaC2_09_IffAssembly: bidirectional characterization of the eta
      denominator zero set.

    Mission.  Assemble the Set-sorted bidirectional equivalence between
      vanishing of [d09_denom s] (in [c_eq] and [c_norm_sq]) and lattice
      membership [sigT (fun k => c_eq s (s_at k))]: squared-modulus zero
      corollary from [c_norm_sq], congruence generalization from [s_at k],
      forward reassembly with [Z.opp], and both bidirectional [And] theorems.

    Dependencies.  Stdlib [ZArith]; [S01_BaseRing] ([And]);
      [S02_CauchyComplete], [S03_QExp], [S07_RealSetoidExpLog];
      [CxRealPairCore], [CxRealPairExpLog] ([c_norm_sq_zero_elim]);
      [GaC2_09_DenomZeroSet_a], [_b], [_d], [GaC2_09_DenomZeroSet]
      ([denom_zero_real_dir], [denom_zero_imag_char_holds],
      [zero_set_membership], [s_at]), and [GaC2_09_DenomZeroSet_k]
      ([k09_lattice_denom_zero]).

    References.  C2.09 bidirectional characterization of 1 - 2^(1 - s) = 0;
      Titchmarsh Ch.1.

    Constructivity.  Every named construction is carried by [Set] using
      [And], [sigT], [c_eq], and [real_eq]; zero Sections, zero assumed
      constants, zero admitted goals; all proofs are transparent [Defined]
      and close under the global context.

    Build.  [coqc -native-compiler no -q -Q . "" GaC2_09_IffAssembly.v]
      from the sandbox directory, thermal guard wrapper. *)

Require S01_BaseRing.
Import S01_BaseRing (And).
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import CxRealPairCore.
Require Import CxRealPairExpLog.
Require Import GaC2_09_DenomZeroSet_a.
Require Import GaC2_09_DenomZeroSet_b.
Require Import GaC2_09_DenomZeroSet_d.
Require Import GaC2_09_DenomZeroSet.
Require Import GaC2_09_DenomZeroSet_k.
From Stdlib Require Import ZArith.

(* ===================================================================== *)
(* Section 1. Squared-modulus zero corollary from the c_norm_sq face.     *)
(* ===================================================================== *)

Lemma iff09_denom_norm_sq_zero : forall s : Cx,
  c_eq (d09_denom s) c_zero ->
  real_eq (c_norm_sq (d09_denom s)) real_zero.
Proof.
  intros s Hz.
  destruct Hz as [Hr Hi].
  unfold c_norm_sq.
  (* transport each squared component to zero and sum the zeros *)
  apply (real_eq_trans
           (real_plus (real_mult (cRe (d09_denom s)) (cRe (d09_denom s)))
                      (real_mult (cIm (d09_denom s)) (cIm (d09_denom s))))
           (real_plus real_zero real_zero)
           real_zero).
  - apply RealSetoid.real_eq_plus_compat.
    + apply (real_eq_trans _ (real_mult real_zero real_zero)).
      * apply RealSetoid.real_eq_mult_compat; [exact Hr | exact Hr].
      * exact (real_mult_zero real_zero).
    + apply (real_eq_trans _ (real_mult real_zero real_zero)).
      * apply RealSetoid.real_eq_mult_compat; [exact Hi | exact Hi].
      * exact (real_mult_zero real_zero).
  - exact (real_plus_zero real_zero).
Defined.

Theorem iff09_denom_c_eq_norm_sq_iff : forall s : Cx,
  And (c_eq (d09_denom s) c_zero ->
       real_eq (c_norm_sq (d09_denom s)) real_zero)
      (real_eq (c_norm_sq (d09_denom s)) real_zero ->
       c_eq (d09_denom s) c_zero).
Proof.
  intro s. split.
  - (* forward: complex zero implies zero squared modulus *)
    intro Hz. exact (iff09_denom_norm_sq_zero s Hz).
  - (* reverse: zero squared modulus implies complex zero *)
    intro Hn. exact (c_norm_sq_zero_elim (d09_denom s) Hn).
Defined.

(* ===================================================================== *)
(* Section 2. Generalization from s_at k to arbitrary equivalent points.  *)
(* ===================================================================== *)

Lemma iff09_two_pow_1ms_congr : forall s1 s2 : Cx,
  c_eq s1 s2 -> c_eq (two_pow_1ms s1) (two_pow_1ms s2).
Proof.
  intros s1 s2 Hs.
  unfold two_pow_1ms.
  (* lift c_eq through negation, addition, real scaling, and c_exp *)
  apply d09_c_exp_congr.
  apply k09_c_scale_wd.
  apply c_plus_congr.
  - exact (c_eq_refl c_one).
  - apply c_opp_congr. exact Hs.
Defined.

Lemma iff09_denom_congr : forall s1 s2 : Cx,
  c_eq s1 s2 -> c_eq (d09_denom s1) (d09_denom s2).
Proof.
  intros s1 s2 Hs.
  unfold d09_denom.
  apply c_plus_congr.
  - exact (c_eq_refl c_one).
  - apply c_opp_congr. exact (iff09_two_pow_1ms_congr s1 s2 Hs).
Defined.

Lemma iff09_denom_zero_of_eq_lattice : forall (s : Cx) (k : Z),
  c_eq s (s_at k) -> c_eq (d09_denom s) c_zero.
Proof.
  intros s k Hs.
  apply (c_eq_trans (d09_denom s) (d09_denom (s_at k)) c_zero).
  - exact (iff09_denom_congr s (s_at k) Hs).
  - exact (k09_lattice_denom_zero k).
Defined.

Lemma iff09_denom_norm_sq_zero_of_eq_lattice : forall (s : Cx) (k : Z),
  c_eq s (s_at k) -> real_eq (c_norm_sq (d09_denom s)) real_zero.
Proof.
  intros s k Hs.
  apply iff09_denom_norm_sq_zero.
  exact (iff09_denom_zero_of_eq_lattice s k Hs).
Defined.

(* ===================================================================== *)
(* Section 3. Forward reassembly with the Z.opp sign flip.                *)
(* ===================================================================== *)

Lemma iff09_cIm_s_at_opp : forall k : Z,
  real_eq (cIm (s_at (Z.opp k))) (real_mult d09_inv_ln2 (d09_two_pi k)).
Proof.
  intro k.
  unfold s_at, c_plus, c_one, c_opp, c_scale, d09_i_two_pi, cIm.
  cbn [fst snd].
  (* strip leading zero, negate d09_two_pi (-k), and cancel double opp *)
  apply (real_eq_trans _
           (real_opp (real_mult d09_inv_ln2 (d09_two_pi (Z.opp k))))).
  - exact (d09_rplus_zero_l_pt
             (real_opp (real_mult d09_inv_ln2 (d09_two_pi (Z.opp k))))).
  - apply (real_eq_trans _
             (real_opp (real_mult d09_inv_ln2 (real_opp (d09_two_pi k))))).
    + apply RealSetoid.real_eq_opp_compat.
      apply RealSetoid.real_eq_mult_compat.
      * exact (real_eq_refl d09_inv_ln2).
      * exact (d09_two_pi_opp k).
    + apply (real_eq_trans _
               (real_opp (real_opp (real_mult d09_inv_ln2 (d09_two_pi k))))).
      * apply RealSetoid.real_eq_opp_compat.
        exact (real_mult_opp_r d09_inv_ln2 (d09_two_pi k)).
      * exact (k09_opp_opp (real_mult d09_inv_ln2 (d09_two_pi k))).
Defined.

Lemma iff09_inv_ln2_cancel : forall x : Real,
  real_eq (real_mult d09_inv_ln2 (real_mult x d09_ln2)) x.
Proof.
  intro x.
  (* commute ln 2 to the left, associate with d09_inv_ln2, and cancel *)
  apply (real_eq_trans _ (real_mult d09_inv_ln2 (real_mult d09_ln2 x))).
  - apply RealSetoid.real_eq_mult_compat.
    + exact (real_eq_refl d09_inv_ln2).
    + exact (real_mult_comm x d09_ln2).
  - apply (real_eq_trans _ (real_mult (real_mult d09_inv_ln2 d09_ln2) x)).
    + exact (real_mult_assoc d09_inv_ln2 d09_ln2 x).
    + apply (real_eq_trans _ (real_mult (real_mult d09_ln2 d09_inv_ln2) x)).
      * apply RealSetoid.real_eq_mult_compat.
        -- exact (real_mult_comm d09_inv_ln2 d09_ln2).
        -- exact (real_eq_refl x).
      * apply (real_eq_trans _ (real_mult real_one x)).
        -- apply RealSetoid.real_eq_mult_compat.
           ++ exact (real_inv_pos_correct d09_ln2 d09_ln2_pos).
           ++ exact (real_eq_refl x).
        -- exact (real_mult_one_l x).
Defined.

Lemma iff09_forward_reassembly : forall s : Cx,
  sigT (fun k : Z =>
    And (real_eq (cRe s) real_one)
        (real_eq (real_mult (cIm s) d09_ln2) (d09_two_pi k))) ->
  sigT (fun k : Z => c_eq s (s_at (Z.opp k))).
Proof.
  intros s H.
  destruct H as [k [Hre Him]].
  exists k.
  unfold c_eq. split.
  - (* real part: Re s == 1 == Re (s_at (-k)) *)
    apply (real_eq_trans (cRe s) real_one (cRe (s_at (Z.opp k)))).
    + exact Hre.
    + exact (real_eq_sym _ _ (zero_set_membership (Z.opp k))).
  - (* imaginary part: Im s == inv_ln2 * (Im s * ln 2) == Im (s_at (-k)) *)
    apply (real_eq_trans (cIm s)
             (real_mult d09_inv_ln2 (real_mult (cIm s) d09_ln2))
             (cIm (s_at (Z.opp k)))).
    + exact (real_eq_sym _ _ (iff09_inv_ln2_cancel (cIm s))).
    + apply (real_eq_trans _
               (real_mult d09_inv_ln2 (d09_two_pi k))
               (cIm (s_at (Z.opp k)))).
      * apply RealSetoid.real_eq_mult_compat.
        -- exact (real_eq_refl d09_inv_ln2).
        -- exact Him.
      * exact (real_eq_sym _ _ (iff09_cIm_s_at_opp k)).
Defined.

(* ===================================================================== *)
(* Section 4. Bidirectional Set-sorted zero-set characterization.         *)
(* ===================================================================== *)

Theorem iff09_denom_zero_norm_sq_iff : forall s : Cx,
  And (real_eq (c_norm_sq (d09_denom s)) real_zero ->
       sigT (fun k : Z => c_eq s (s_at k)))
      (sigT (fun k : Z => c_eq s (s_at k)) ->
       real_eq (c_norm_sq (d09_denom s)) real_zero).
Proof.
  intro s. split.
  - (* forward: stem real/imaginary zero witnesses reassembled via Z.opp *)
    intro Hn.
    pose proof (denom_zero_real_dir s Hn) as Hre.
    pose proof (denom_zero_imag_char_holds s (cIm s)
                  (real_eq_refl (cIm s)) Hre Hn) as Hlat.
    destruct Hlat as [k Him].
    pose proof (iff09_forward_reassembly s
                  (existT (fun k0 : Z =>
                             And (real_eq (cRe s) real_one)
                                 (real_eq (real_mult (cIm s) d09_ln2)
                                          (d09_two_pi k0)))
                          k (Hre, Him))) as Hreasm.
    destruct Hreasm as [k0 Heq].
    exact (existT (fun m : Z => c_eq s (s_at m)) (Z.opp k0) Heq).
  - (* reverse: lattice equivalence implies zero squared modulus *)
    intro Hwit.
    destruct Hwit as [k Hs].
    exact (iff09_denom_norm_sq_zero_of_eq_lattice s k Hs).
Defined.

Theorem iff09_denom_zero_c_eq_iff : forall s : Cx,
  And (c_eq (d09_denom s) c_zero ->
       sigT (fun k : Z => c_eq s (s_at k)))
      (sigT (fun k : Z => c_eq s (s_at k)) ->
       c_eq (d09_denom s) c_zero).
Proof.
  intro s. split.
  - (* forward: convert c_eq zero to norm_sq zero and apply norm_sq iff *)
    intro Hz.
    exact (fst (iff09_denom_zero_norm_sq_iff s)
               (iff09_denom_norm_sq_zero s Hz)).
  - (* reverse: lattice equivalence implies c_eq denominator zero *)
    intro Hwit.
    destruct Hwit as [k Hs].
    exact (iff09_denom_zero_of_eq_lattice s k Hs).
Defined.
