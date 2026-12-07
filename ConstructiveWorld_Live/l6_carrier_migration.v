(* ========================================================================= *)
(* Mission. L6 exit face over lower-envelope carrier l6_env_L: |a + b*xLm| - *)
(*   |b|*em, pointwise mirror of tree upper envelope sl12_env_U (only        *)
(*   textual diff: +/- sign). Faces: l6_hexit_at_env_lower - uniform witness *)
(*   K, carrier at (- a, b) below |b*xL(k) - a| for all k >= K;              *)
(*   l6_tail_bound_face - tail-bound premise; l6_exit_from_tail_bound -      *)
(*   discharge bridge, K := m0 uniform in (a,b), consumes tree tail instance *)
(*   lw0m_tail_bounded_pi; l6_l2dv_orientation - twin orientation agreement  *)
(*   l2_dv (-a) b = l2_dv b (-a) at l2_dv carrier (fails at l6_env_L: error  *)
(*   |b|*em breaks a/b symmetry; registered, not discharged). Out of scope:  *)
(*   abstract-anchor faces and triangle-consistency face.                    *)
(* Dependencies. S02_CauchyComplete (QleT', QeqT, Qle_to_QleT',              *)
(*   QleT'_to_Qle, qeq_imp_qeqT); LW0MLicBridge (lw0m_xL, lw0m_e);           *)
(*   planb4_l2_dv_cast (l2_dv); planb3_g1_g2_design (planb3_dv);             *)
(*   piu_mu_criterion (piu_mu_ZleT, piu_mu_NleT); Stdlib QArith.QArith,      *)
(*   QArith.Qabs, ZArith, Arith.Arith, Lia, Morphisms, Setoid.               *)
(* References. Carrier mirrors sl12_env_U (sl2_rint_recast.v); orientation   *)
(*   anchors: planb4_l4_fourslots, planb4_l3_limbs_discharge (twin symmetric *)
(*   form l2_dv b (-a)), planb3_g1_g2_design.                                *)
(* Constructivity. All statement faces Set-carried; premises and comparators *)
(*   in decidable Set forms (piu_mu_ZleT, piu_mu_NleT, sigT, QleT', QeqT),   *)
(*   per family discipline of l2_dv_hexit_face; bridges close Defined; Prop  *)
(*   reasoning stays in proof bodies; zero axioms, zero admits.              *)
(* Build. coqc -q -native-compiler no -Q <live root> ""                      *)
(*   l6_carrier_migration.v (Rocq 9.3.0; live root carries the closure)      *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Morphisms Setoid.
Require Import S02_CauchyComplete.
Require Import LW0MLicBridge.
Require Import planb4_l2_dv_cast.
Require Import planb3_g1_g2_design.
Require Import piu_mu_criterion.

(* ================================================================== *)
(* Orientation note. The working orientation is l6_env_L (- a) b      *)
(* throughout this piece. The limbs twin stores the carrier-symmetric *)
(* form l2_dv b (- a); at the l2_dv carrier the two faces agree       *)
(* pointwise (the carrier is the absolute value of a sum) and the     *)
(* bridge lemma l6_l2dv_orientation below discharges the agreement.   *)
(* ================================================================== *)

(* ================================================================== *)
(* Section 1. The lower-envelope carrier and the exit face at it.     *)
(* ================================================================== *)

Section L6_EXIT.

(* xLm := the xL midpoint of the window (bound form lw0m_xL m0);      *)
(* em := the envelope error (bound form lw0m_e m0).                   *)
Context (xLm em : Q).

(* the lower-envelope carrier. *)
Definition l6_env_L (a b : Z) : Q :=
  Qabs (inject_Z a + inject_Z b * xLm)%Q - Qabs (inject_Z b) * em.

(* the exit face at the lower-envelope carrier, over the tree hexit   *)
(* shape with the carrier swapped to l6_env_L.  Discharge topology:   *)
(* the reverse-triangle inequality plus the tail bound give the       *)
(* witness K := m0 uniformly in (a,b); the discharge is built in      *)
(* Section 2.                                                         *)
Definition l6_hexit_at_env_lower : Set :=
  forall (a b : Z), piu_mu_ZleT 1 b ->
    sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
      S02_CauchyComplete.QleT' (l6_env_L (- a)%Z b)
        (Qabs (inject_Z b * lw0m_xL k - inject_Z a))).

End L6_EXIT.

(* ================================================================== *)
(* Section 2. The tail-bound transfer topology and its discharge      *)
(*            bridge.  The tree already carries the tail instance     *)
(*            lw0m_tail_bounded_pi (proven); this piece consumes it   *)
(*            and does not re-prove it.  The premise face below is    *)
(*            kept explicit.  The discharge bridge is the ten-line    *)
(*            Q-arithmetic chain: reverse triangle plus the tail      *)
(*            bound, K := m0 uniformly in (a,b).                      *)
(* ================================================================== *)

Definition l6_tail_bound_face (m0 : nat) : Set :=
  forall k : nat, piu_mu_NleT m0 k ->
    S02_CauchyComplete.QleT' (Qabs (lw0m_xL k - lw0m_xL m0)) (lw0m_e m0).

(* the discharge bridge: the exit face at the carrier slots           *)
(* xLm := lw0m_xL m0, em := lw0m_e m0 follows from the tail-bound     *)
(* face.  The explicit full-parameterization form is chosen (the      *)
(* section-eliminated exit face applied to the two slots); the two    *)
(* forms are semantically isomorphic.                                 *)
Theorem l6_exit_from_tail_bound :
  forall (m0 : nat),
  l6_tail_bound_face m0 ->
  l6_hexit_at_env_lower (lw0m_xL m0) (lw0m_e m0).
Proof.
  intros m0 Htb a b Hb.
  exists m0. intros k Hk.
  unfold l6_env_L.
  apply Qle_to_QleT'.
  pose proof (Htb k Hk) as Htk.
  apply QleT'_to_Qle in Htk.
  (* the increment carries the tail bound through the multiplicative   *)
  (* monotonicity step.                                                *)
  assert (HabsD : Qabs (inject_Z b * (lw0m_xL k - lw0m_xL m0))
                  == Qabs (inject_Z b)
                     * Qabs (lw0m_xL k - lw0m_xL m0))
    by apply Qabs_Qmult.
  assert (Hu : Qle (Qabs (inject_Z b * (lw0m_xL k - lw0m_xL m0)))
                   (Qabs (inject_Z b) * lw0m_e m0)).
  { rewrite HabsD.
    rewrite (Qmult_comm (Qabs (inject_Z b))
                        (Qabs (lw0m_xL k - lw0m_xL m0))).
    rewrite (Qmult_comm (Qabs (inject_Z b)) (lw0m_e m0)).
    apply (Qmult_le_compat_r _ _ _).
    - exact Htk.
    - apply Qabs_nonneg. }
  (* the split identity: the exit right side is the carrier slot plus  *)
  (* the increment.  The ring tactic over Qeq is shadowed in this      *)
  (* import environment, so the auxiliary algebra fact is rearranged   *)
  (* on field lemmas instead (inline scaffolding, no statement face).  *)
  assert (Hsplit : forall (x y z t : Q),
           (x * z - t == (Qopp t + x * y) + x * (z - y))%Q).
  { intros x y z t. unfold Qminus.
    rewrite (Qmult_plus_distr_r x z (Qopp y)).
    rewrite <- (Qplus_assoc (Qopp t) (x * y)
                            (x * z + x * (Qopp y))).
    rewrite (Qplus_comm (x * z) (x * (Qopp y))).
    rewrite (Qplus_assoc (x * y) (x * (Qopp y)) (x * z)).
    rewrite <- (Qmult_plus_distr_r x y (Qopp y)).
    rewrite (Qplus_opp_r y).
    rewrite (Qmult_0_r x).
    rewrite (Qplus_0_l (x * z)).
    rewrite (Qplus_comm (Qopp t) (x * z)).
    reflexivity. }
  assert (Hid : (inject_Z b * lw0m_xL k - inject_Z a
                 == (inject_Z (- a)%Z + inject_Z b * lw0m_xL m0)
                    + inject_Z b * (lw0m_xL k - lw0m_xL m0))%Q).
  { pose proof (Hsplit (inject_Z b) (lw0m_xL m0) (lw0m_xL k)
                       (inject_Z a)) as Hq.
    assert (HAmA : inject_Z (- a)%Z == Qopp (inject_Z a)%Q)
      by (unfold inject_Z, Qopp; cbn; reflexivity).
    rewrite <- HAmA in Hq.
    exact Hq. }
  assert (Hid2 : Qabs (inject_Z b * lw0m_xL k - inject_Z a)
                 == Qabs ((inject_Z (- a)%Z + inject_Z b * lw0m_xL m0)
                          + inject_Z b * (lw0m_xL k - lw0m_xL m0))).
  { rewrite Hid. reflexivity. }
  apply (Qle_trans _ (Qabs (inject_Z (- a)%Z + inject_Z b * lw0m_xL m0)
                      - Qabs (inject_Z b * (lw0m_xL k - lw0m_xL m0)))).
  - (* subtracting the smaller increment weakens the claim. *)
    apply Qplus_le_compat.
    + apply Qle_refl.
    + apply Qopp_le_compat. exact Hu.
  - (* the reverse triangle: the carrier slot minus the increment is at  *)
    (* most the exit right side.                                         *)
    apply (Qle_trans _ (Qabs ((inject_Z (- a)%Z + inject_Z b * lw0m_xL m0)
                              + inject_Z b * (lw0m_xL k - lw0m_xL m0)))).
    + pose proof (Qabs_triangle_reverse
                    (inject_Z (- a)%Z + inject_Z b * lw0m_xL m0)
                    (- (inject_Z b * (lw0m_xL k - lw0m_xL m0)))) as Hr.
      rewrite (Qabs_opp (inject_Z b * (lw0m_xL k - lw0m_xL m0))) in Hr.
      assert (Hplus : ((inject_Z (- a)%Z + inject_Z b * lw0m_xL m0)
                       - (- (inject_Z b * (lw0m_xL k - lw0m_xL m0)))
                       == (inject_Z (- a)%Z + inject_Z b * lw0m_xL m0)
                          + inject_Z b * (lw0m_xL k - lw0m_xL m0))%Q).
      { unfold Qminus. rewrite Qopp_involutive. reflexivity. }
      rewrite Hplus in Hr.
      exact Hr.
    + rewrite <- Hid2. apply Qle_refl.
Defined.

(* ================================================================== *)
(* Section 3. The orientation bridge at the l2_dv carrier: the        *)
(*            carrier is the absolute value of a sum, so the          *)
(*            orientation l2_dv (-a) b and the twin symmetric form    *)
(*            l2_dv b (-a) agree pointwise; the agreement is          *)
(*            discharged here.                                        *)
(* ================================================================== *)

Lemma l6_l2dv_orientation : forall (a b : Z),
  S02_CauchyComplete.QeqT (l2_dv (- a)%Z b) (l2_dv b (- a)%Z).
Proof.
  intros a b. unfold l2_dv, planb3_dv.
  apply qeq_imp_qeqT. apply (Qabs_wd _ _). apply Qplus_comm.
Defined.

(* ================================================================== *)
(* Section 4. Assumption audit (per-statement, tail).                 *)
(* ================================================================== *)

Print Assumptions l6_env_L.
Print Assumptions l6_hexit_at_env_lower.
Print Assumptions l6_tail_bound_face.
Print Assumptions l6_exit_from_tail_bound.
Print Assumptions l6_l2dv_orientation.
