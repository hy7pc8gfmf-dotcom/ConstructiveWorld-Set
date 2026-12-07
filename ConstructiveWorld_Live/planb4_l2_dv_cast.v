(* ========================================================================= *)
(* Module   : planb4_l2_dv_cast                                              *)
(* Mission. The concrete informative casting of the carrier slot             *)
(*            [dv : Z -> Z -> Q] under the cast name l2_dv: the map          *)
(*            a b := |a + b| (Qabs construction, total, rational-valued).    *)
(*            Limb 1 (pointwise nonnegativity) and limb 2 (triangle          *)
(*            consistency) are closed re-exports of the carrier proofs in    *)
(*            planb3_g1_g2_design under the cast name; limb 3 is the exit    *)
(*            specification face over an abstract point sequence, stated as *)
(*            a Set-typed definition and honestly not proven in this        *)
(*            module (the G2/L3 assembly debt, mirroring the shape of        *)
(*            planb3_g2_hexit_face).                                        *)
(* Dependencies. piu_mu_criterion (piu_mu_QleT, piu_mu_ZleT, piu_mu_NleT);  *)
(*            planb3_g1_g2_design (planb3_dv, planb3_dv_hp, planb3_dv_htri); *)
(*            S02_CauchyComplete (QleT'); Stdlib QArith.QArith, QArith.Qabs, *)
(*            ZArith.                                                        *)
(* References. The unconditional triangle witness planb3_dv_htri (no        *)
(*            q-bound premise needed) and the exit specification face       *)
(*            planb3_g2_hexit_face (every premise position in a decidable   *)
(*            Set form) of planb3_g1_g2_design.                             *)
(* Constructivity. Every named construction is Set-carried; every premise   *)
(*            position uses a decidable Set form (piu_mu_ZleT, piu_mu_NleT) *)
(*            with zero Prop components in statement faces; both closed     *)
(*            limbs end in Defined; zero axioms, zero admits, zero          *)
(*            hypotheses.                                                   *)
(* Build. coqc -q -native-compiler no -Q <live root> "" planb4_l2_dv_cast.v *)
(*            (Rocq 9.3.0; single lane behind the thermal guard).           *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import planb3_g1_g2_design.

(* ================================================================== *)
(* Section 1. The cast: the concrete carrier under its L2 name.       *)
(* ================================================================== *)

(* l2_dv is the carrier itself: a b := |a + b|, the x = 1 instance    *)
(* of the anchor-residual family, total and informative (Q : Set).    *)
Definition l2_dv : Z -> Z -> Q := planb3_dv.

(* ================================================================== *)
(* Section 2. Limb 1: pointwise nonnegativity, closed.                *)
(* ================================================================== *)

(* |a + b| >= 0 for every limb pair; the carrier proof applies        *)
(* verbatim at the cast name (Qabs_nonneg through piu_mu_QleT_i).     *)
Lemma l2_dv_hp : forall a b : Z, piu_mu_QleT 0 (l2_dv a b).
Proof. intros a b. exact (planb3_dv_hp a b). Defined.

(* ================================================================== *)
(* Section 3. Limb 2: triangle consistency, closed.                   *)
(* ================================================================== *)

(* The consumption shape of the triangle face at the cast name:       *)
(* |a*q + b*p| <= q*|a+b| + |b|*|q-p|, resting on the exact identity  *)
(* a*q + b*p = q*(a+b) + (-b)*((q - p)) via Qabs_triangle.  The       *)
(* carrier witness is unconditional, so the cast carries no q-bound   *)
(* premise and is strictly stronger than the premise-ful criterion    *)
(* shape.                                                             *)
Lemma l2_dv_htri : forall (a b p : Z) (q : nat),
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * l2_dv a b
      + inject_Z (Z.abs b) * l2_dv (- p)%Z (Z.of_nat q))%Q).
Proof. intros a b p q. exact (planb3_dv_htri a b p q). Defined.

(* ================================================================== *)
(* Section 4. Limb 3: the exit specification face (stated, honestly   *)
(*            not proven here - the G2/L3 assembly debt).             *)
(* ================================================================== *)

(* Eventually, dv (-a) b is bounded by |b * xL k - a| along the       *)
(* abstract point sequence xL: for every tail index K there is an     *)
(* eventually-valid bound.  Every premise position is carried in a    *)
(* decidable Set form (piu_mu_ZleT for the denominator bound,         *)
(* piu_mu_NleT for the tail order), mirroring planb3_g2_hexit_face   *)
(* at the concrete anchor.  No binding to a concrete sequence and no  *)
(* convergence transfer is claimed in this module.                    *)
Definition l2_dv_hexit_face : Set :=
  forall (xL : nat -> Q) (a b : Z), piu_mu_ZleT 1 b ->
    sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
      S02_CauchyComplete.QleT' (l2_dv (- a)%Z b)
        (Qabs (inject_Z b * xL k - inject_Z a))).

(* ================================================================== *)
(* Section 5. Assumption audit: every named construction must be      *)
(*            closed under the global context.                        *)
(* ================================================================== *)

Print Assumptions l2_dv.
Print Assumptions l2_dv_hp.
Print Assumptions l2_dv_htri.
Print Assumptions l2_dv_hexit_face.
