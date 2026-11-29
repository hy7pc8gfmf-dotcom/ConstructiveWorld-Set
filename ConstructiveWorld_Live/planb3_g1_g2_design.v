(* ========================================================================= *)
(* Module   : planb3_g1_g2_design                                           *)
(* Mission. The informative residual carrier of a dual-pairing argument:     *)
(*            the anchored map dv a b := |a + b| (rational-valued, Qabs      *)
(*            construction). At this carrier the nonnegativity face          *)
(*            (0 <= dv a b) and the triangle face                            *)
(*            |a*q + b*p| <= q*|a+b| + |b|*|q-p| are proven by construction  *)
(*            from the exact identity a*q + b*p = q*(a+b) + (-b)*(q-p);      *)
(*            the x = 1 instance of the anchor carrier                       *)
(*            dv_x a b := |a + b*x| is shown to coincide with dv. Three      *)
(*            anchor-parametric obligation faces (value bound over the       *)
(*            calibration tables, triangle consistency at a general anchor,  *)
(*            eventual exit bound over an abstract point sequence) and the   *)
(*            coefficient-growth specification are stated as Set-typed       *)
(*            faces, honestly unproven in this module.                       *)
(* Dependencies. piu_mu_criterion (piu_mu_QleT/NleT/ZleT/and2, piu_mu_epos), *)
(*            planb3_g1_calib (planb3_g1_A, planb3_g1_B), S02_CauchyComplete *)
(*            (QeqT, QleT', qeq_imp_qeqT, qeqT_imp_qeq); Stdlib              *)
(*            QArith.QArith, QArith.Qabs, ZArith, Arith.Arith, Lia.          *)
(* References. Stdlib Qabs (Qabs_pos, Qabs_nonneg, Qabs_triangle,            *)
(*            Qabs_Qmult); the piu_mu_criterion hypothesis shapes            *)
(*            Hp/Hval/Htri/Hesc.                                             *)
(* Constructivity. Every statement face is Set-sorted and every comparison   *)
(*            position is a decidable Set form (piu_mu_QleT, piu_mu_NleT,    *)
(*            piu_mu_ZleT, QeqT, QleT'); Prop reasoning is confined to       *)
(*            proof bodies; proved witnesses are premise-free and all proofs *)
(*            end in Defined (no pure-Prop bridge face exists, hence no      *)
(*            Qed); zero axioms, zero admits, zero variables.                *)
(* Build. coqc -native-compiler no -q -Q <live root> "" planb3_g1_g2_design.v *)
(* ========================================================================= *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import planb3_g1_calib.

(* ================================================================== *)
(* Section 1. The informative carrier: the anchor-residual map        *)
(*            dv a b := |a + b|.                                      *)
(* ================================================================== *)

(* Total and rational-valued (Q : Set); the Qabs construction. *)
Definition planb3_dv (a b : Z) : Q := Qabs (inject_Z a + inject_Z b)%Q.

(* Rational equality is stated in the decidable Set form QeqT; the    *)
(* Prop form Qeq appears only inside proof bodies.                    *)

(* |inject_Z n| = inject_Z n for a natural number n. *)
Lemma planb3_qabs_inj_nat : forall q : nat,
  QeqT (Qabs (inject_Z (Z.of_nat q))) (inject_Z (Z.of_nat q)).
Proof.
  intros q. apply qeq_imp_qeqT. apply Qabs_pos.
  unfold Qle, inject_Z. cbn. lia.
Defined.

(* The Z-cast bridge: inject_Z of a Z.abs IS the Qabs of the inject_Z *)
(* (both reduce to the same Qmake pair).                              *)
Lemma planb3_inj_zabs_qabs : forall x : Z,
  QeqT (inject_Z (Z.abs x)) (Qabs (inject_Z x)).
Proof.
  intros x. apply qeq_imp_qeqT. unfold Qabs, inject_Z, Qeq. reflexivity.
Defined.

(* Nonnegativity of the carrier (the one-line Qabs construction). *)
Lemma planb3_dv_hp : forall a b : Z, piu_mu_QleT 0 (planb3_dv a b).
Proof.
  intros a b. apply piu_mu_QleT_i. unfold planb3_dv. apply Qabs_nonneg.
Defined.

(* Triangle face of the carrier: |a*q + b*p| <= q*|a+b| + |b|*|q-p|,   *)
(* resting on the exact identity a*q + b*p = q*(a+b) + (-b)*(q-p). The *)
(* bound is unconditional: no 1 <= q premise is needed, so the witness *)
(* is strictly stronger than the criterion's triangle hypothesis.      *)
Lemma planb3_dv_htri : forall (a b p : Z) (q : nat),
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * planb3_dv a b
      + inject_Z (Z.abs b) * planb3_dv (- p)%Z (Z.of_nat q))%Q).
Proof.
  intros a b p q. apply piu_mu_QleT_i. unfold planb3_dv.
  rewrite (qeqT_imp_qeq _ _
    (planb3_inj_zabs_qabs (a * Z.of_nat q + b * p))).
  assert (Habsb : (Qabs (inject_Z (- b)) == inject_Z (Z.abs b))%Q).
  { unfold Qabs, inject_Z. rewrite Z.abs_opp. apply Qeq_refl. }
  assert (Hid : inject_Z (a * Z.of_nat q + b * p)
                == (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b)
                    + inject_Z (- b)
                      * (inject_Z (- p) + inject_Z (Z.of_nat q)))%Q).
  { unfold inject_Z, Qplus, Qminus, Qmult, Qeq. cbn. ring. }
  rewrite Hid.
  pose proof (Qabs_triangle
    (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b))
    (inject_Z (- b) * (inject_Z (- p) + inject_Z (Z.of_nat q)))) as Htri0.
  apply (Qle_trans _
    (Qabs (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b))
     + Qabs (inject_Z (- b)
             * (inject_Z (- p) + inject_Z (Z.of_nat q))))%Q).
  - exact Htri0.
  - rewrite (Qabs_Qmult (inject_Z (Z.of_nat q)) (inject_Z a + inject_Z b)).
    rewrite (qeqT_imp_qeq _ _ (planb3_qabs_inj_nat q)).
    rewrite (Qabs_Qmult (inject_Z (- b))
              (inject_Z (- p) + inject_Z (Z.of_nat q))).
    rewrite Habsb.
    apply Qle_refl.
Defined.

(* ================================================================== *)
(* Section 2. The anchor-parametric obligation faces (Set-typed       *)
(*            specifications, honestly unproven in this module).      *)
(* ================================================================== *)

(* The anchor-parametric residual: dv_x a b := |a + b * x| over the    *)
(* rational anchor x (the general x <> 1 carrier).                    *)
Definition planb3_dv_anchor (xpi : Q) (a b : Z) : Q :=
  Qabs (inject_Z a + inject_Z b * xpi)%Q.

(* Obligation (value): dv_x (A n) (B n) * 2^(2n) <= 1 over the         *)
(* calibration tables A and B; the decay estimate at a general anchor  *)
(* is not proven here.                                                 *)
Definition planb3_g2_hval_face (xpi : Q) : Set :=
  forall n : nat,
    piu_mu_QleT (planb3_dv_anchor xpi (planb3_g1_A n) (planb3_g1_B n)
                 * piu_mu_epos (2 * n)) (1 # 1)%Q.

(* Obligation (triangle consistency) at the anchor carrier. The x = 1  *)
(* instance is planb3_dv_htri above; the premise is carried in the     *)
(* decidable Set form piu_mu_NleT. Not proven in this module.          *)
Definition planb3_g2_htri_face (xpi : Q) : Set :=
  forall (a b p : Z) (q : nat), piu_mu_NleT 1 q ->
    piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
      ((inject_Z (Z.of_nat q) * planb3_dv_anchor xpi a b
        + inject_Z (Z.abs b) * planb3_dv_anchor xpi (- p)%Z (Z.of_nat q))%Q).

(* Obligation (exit bound): dv_x (-a) b is eventually bounded by       *)
(* |b * xL k - a|, with xL the abstract point sequence; the transfer   *)
(* from the convergence behavior of xL is not proven here. All         *)
(* premises and the existential carrier are decidable Set forms.       *)
Definition planb3_g2_hexit_face (xpi : Q) (xL : nat -> Q) : Set :=
  forall a b : Z, piu_mu_ZleT 1 b ->
    sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
      S02_CauchyComplete.QleT' (planb3_dv_anchor xpi (- a)%Z b)
        (Qabs (inject_Z b * xL k - inject_Z a))).

(* The x = 1 consistency of the anchor carrier: at anchor x = 1 the    *)
(* parametric residual coincides pointwise with planb3_dv.             *)
Lemma planb3_g2_anchor_one : forall a b : Z,
  QeqT (planb3_dv_anchor (1 # 1)%Q a b) (planb3_dv a b).
Proof.
  intros a b. apply qeq_imp_qeqT. unfold planb3_dv_anchor, planb3_dv.
  rewrite Qmult_1_r. apply Qeq_refl.
Defined.

(* ================================================================== *)
(* Section 3. The coefficient-growth consumption specification over   *)
(*            the calibration pair (Set-typed, honestly unproven).    *)
(* ================================================================== *)

(* |A n| <= 2^(17n) and |B n| <= 2^(17n) over the calibration tables;  *)
(* not proven here: the current tables exceed the bound at n = 5.      *)
Definition planb3_g1_hcoef17_face : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (planb3_g1_A n)) (2 ^ Z.of_nat (17 * n))%Z)
      (piu_mu_ZleT (Z.abs (planb3_g1_B n)) (2 ^ Z.of_nat (17 * n))%Z).

(* ================================================================== *)
(* Assumption audit: every proved witness and every specification     *)
(* face must be closed under the global context.                      *)
(* ================================================================== *)

Print Assumptions planb3_qabs_inj_nat.
Print Assumptions planb3_inj_zabs_qabs.
Print Assumptions planb3_dv_hp.
Print Assumptions planb3_dv_htri.
Print Assumptions planb3_g2_anchor_one.
Print Assumptions planb3_g2_hval_face.
Print Assumptions planb3_g2_htri_face.
Print Assumptions planb3_g2_hexit_face.
Print Assumptions planb3_g1_hcoef17_face.
