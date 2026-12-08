(* ========================================================================= *)
(* Module   : planb4_l2_dv_cast                                              *)
(* Mission. Informative cast of the L2 work-order carrier: concrete map dv   *)
(*            : Z -> Z -> Q, a b |-> |a + b| (Qabs construction), registered *)
(*            as l2_dv. Limbs 1 (pointwise nonnegativity) and 2 (triangle    *)
(*            consistency) re-export planb3_g1_g2_design born carrier proofs *)
(*            at cast name; limb 3 is exit-mirror consumption face           *)
(*            l2_dv_hexit_face over abstract point sequence xL, born as a    *)
(*            Set-typed specification face mirroring planb3_g2_hexit_face at *)
(*            x = 1: honestly unproven, downstream debts registered.         *)
(* Dependencies. S02_CauchyComplete (QleT'); piu_mu_criterion (piu_mu_QleT,  *)
(*            piu_mu_ZleT, piu_mu_NleT); planb3_g1_g2_design (planb3_dv,     *)
(*            planb3_dv_hp, planb3_dv_htri); Stdlib QArith.QArith,           *)
(*            QArith.Qabs, ZArith, Arith.Arith, Lia.                         *)
(* References. The carrier faces planb3_dv, planb3_dv_hp, planb3_dv_htri and *)
(*            the anchor-parametric exit face planb3_g2_hexit_face           *)
(*            (planb3_g1_g2_design); Stdlib Qabs: Qabs_nonneg, Qabs_triangle.*)
(* Constructivity. Every statement face is Set-carried and every comparator  *)
(*            position is a decidable Set form (piu_mu_QleT, piu_mu_ZleT,    *)
(*            piu_mu_NleT, sigT, QleT'); the two discharged limbs inherit the*)
(*            born carrier proofs and close Defined; l2_dv_hexit_face is a   *)
(*            specification face, not a claim, per the planb3_g2_hexit_face  *)
(*            precedent; zero axioms, zero admits, zero variables.           *)
(* Build. coqc -native-compiler no -q -Q <live root> "" planb4_l2_dv_cast.v  *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import planb3_g1_g2_design.

(* ================================================================== *)
(* Section 1. The cast: the concrete carrier under its L2 name.       *)
(* ================================================================== *)

(* l2_dv := planb3_dv - the x = 1 anchored residual |a + b| (Qabs     *)
(* construction, total, informative).                                 *)
Definition l2_dv : Z -> Z -> Q := planb3_dv.

(* ================================================================== *)
(* Section 2. Limb 1 (Hp): pointwise nonnegativity.                   *)
(* ================================================================== *)

(* The limb-1 acceptance face: piu_mu_QleT 0 (l2_dv a b) for all a b, *)
(* discharged by the born carrier proof (planb3_dv_hp, the Qabs       *)
(* nonnegativity construction).                                       *)
Lemma l2_dv_hp : forall a b : Z, piu_mu_QleT 0 (l2_dv a b).
Proof. intros a b. exact (planb3_dv_hp a b). Defined.

(* ================================================================== *)
(* Section 3. Limb 2 (Htri): triangle consistency.                    *)
(* ================================================================== *)

(* The consumption shape at the cast name: |a*q + b*p| <= q*|a+b| +   *)
(* |b|*|q-p|, resting on the exact identity                           *)
(* a*q + b*p = q*(a+b) + (-b)*(q + (-p)); discharged by the born      *)
(* carrier proof planb3_dv_htri, which holds without the q >= 1       *)
(* premise, so the cast face is discharged at full strength.          *)
Lemma l2_dv_htri : forall (a b p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * l2_dv a b
      + inject_Z (Z.abs b) * l2_dv (- p)%Z (Z.of_nat q))%Q).
Proof. intros a b p q Hq. exact (planb3_dv_htri a b p q). Defined.

(* ================================================================== *)
(* Section 4. Limb 3 (Hexit): the exit-mirror specification face      *)
(*            (born statement over the abstract xL slot; the concrete *)
(*            binding is the downstream assembly debt).               *)
(* ================================================================== *)

(* The exit-mirror consumption face over the abstract point sequence  *)
(* xL, mirroring planb3_g2_hexit_face at the x = 1 anchor with the    *)
(* cast carrier l2_dv. All premise positions and the existential      *)
(* carrier are decidable Set forms (piu_mu_ZleT, piu_mu_NleT, sigT,   *)
(* QleT'), per the family carrier discipline.                         *)
Definition l2_dv_hexit_face : Set :=
  forall (xL : nat -> Q) (a b : Z), piu_mu_ZleT 1 b ->
    sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
      S02_CauchyComplete.QleT' (l2_dv (- a)%Z b)
        (Qabs (inject_Z b * xL k - inject_Z a))).

(* ================================================================== *)
(* Section 5. Assumption audit: every face of this piece.             *)
(* ================================================================== *)

Print Assumptions l2_dv.
Print Assumptions l2_dv_hp.
Print Assumptions l2_dv_htri.
Print Assumptions l2_dv_hexit_face.
