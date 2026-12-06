(* ========================================================================= *)
(* Module   : planb2_hesc_limb_impl                                          *)
(* Mission. The Hesc limb chain through the 2*theta' window. The window      *)
(*   premise 2*theta'(q) <= 1, at theta'(q) = q*(3/20)^nescD(q), is proven   *)
(*   equivalent to the escwin limb 1 bound t <= 1/2 in both directions; the  *)
(*   Hesc face piu_zz_ec_HescD_face A B p q is assembled at an arbitrary     *)
(*   witness n from the window limb 1, the explicit limb 2                   *)
(*   (1 <= |A n*q + B n*p|) and the nescD limb 3, so the window premise is   *)
(*   used essentially; the chain-through theorem returns the assembled face  *)
(*   together with the extracted nonvanishing limb; the unconditional        *)
(*   nescD-supplied window closes the same face; the upstream slope and      *)
(*   q = 1 anchor certificates are consumed verbatim as Set faces.           *)
(* Dependencies. S02_CauchyComplete; piu_mu_criterion;                      *)
(*   piu_zz_ec_escwin_nescD; piu_zz_ec_escwin_bracket; Stdlib               *)
(*   QArith.QArith, QArith.Qabs, ZArith, Arith.Arith, Lia, Qpower.          *)
(* References. The escwin chain window face 2q(3/20)^nescD(q) <= 1 at the   *)
(*   nescD witness.                                                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*   planb2_hesc_limb_impl.v                                                *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Qpower.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import piu_zz_ec_escwin_nescD.
Require Import piu_zz_ec_escwin_bracket.

(* ================================================================== *)
(* Section 1. The positional bound pair premise and the theta' window *)
(*            face.                                                   *)
(* ================================================================== *)

(* The bound pair S7 > 3/4 and S6 < 5/6 is not proven by any upstream *)
(* module, so it enters as an explicit positional premise of the      *)
(* adaptation theorems below; it is never discharged and never        *)
(* assumed globally.  The carrier is a Set pair of two QltT faces.    *)
Definition planb2_routeA_bounds (s7 s6 : Q) : Set :=
  piu_mu_and2 (piu_mu_QltT (3 # 4)%Q s7) (piu_mu_QltT s6 (5 # 6)%Q).

(* theta' at the nescD witness: theta'(q) = q * (3/20)^nescD(q), the  *)
(* window residual whose doubled form is the window premise.          *)
Definition planb2_theta_at (q : nat) : Q :=
  inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat (piu_zz_ec_nescD q)).

(* The window premise face 2*theta' <= 1, that is the escwin limb 1   *)
(* reading 2q(3/20)^nescD(q) <= 1, carried by QleT' in Set.           *)
Definition planb2_theta_window_face (t : Q) : Set :=
  S02_CauchyComplete.QleT' ((2 # 1) * t)%Q (1 # 1)%Q.

(* ================================================================== *)
(* Section 2. The adaptation: window premise iff escwin limb 1, both  *)
(*            directions, so either supply feeds the chain.           *)
(* ================================================================== *)

Lemma planb2_window_from_limb1 : forall t : Q,
  piu_mu_QleT t (1 # 2)%Q -> planb2_theta_window_face t.
Proof.
  intros t H. destruct H as [H].
  apply S02_CauchyComplete.Qle_to_QleT'.
  assert (Hh : ((2 # 1) * t <= (2 # 1) * (1 # 2))%Q).
  { rewrite (Qmult_comm (2 # 1) t), (Qmult_comm (2 # 1) (1 # 2)).
    apply Qmult_le_compat_r; [exact H | unfold Qle; cbn; lia]. }
  assert (Hc2 : ((2 # 1) * (1 # 2))%Q == (1 # 1)%Q) by ring.
  rewrite Hc2 in Hh.
  exact Hh.
Defined.

Lemma planb2_limb1_from_window : forall t : Q,
  planb2_theta_window_face t -> piu_mu_QleT t (1 # 2)%Q.
Proof.
  intros t H.
  pose proof (S02_CauchyComplete.QleT'_to_Qle _ _ H) as H2.
  apply piu_mu_QleT_i.
  assert (Hh : ((1 # 2) * ((2 # 1) * t) <= (1 # 2) * (1 # 1))%Q).
  { rewrite (Qmult_comm (1 # 2) ((2 # 1) * t)),
      (Qmult_comm (1 # 2) (1 # 1)).
    apply Qmult_le_compat_r; [exact H2 | unfold Qle; cbn; lia]. }
  assert (Hc3 : ((1 # 2) * ((2 # 1) * t))%Q == t%Q) by ring.
  assert (Hc4 : ((1 # 2) * (1 # 1))%Q == (1 # 2)%Q) by ring.
  rewrite Hc3, Hc4 in Hh.
  exact Hh.
Defined.

(* The window face holds unconditionally at the nescD witness: the    *)
(* premise-free twin derived from the upstream limb 1.                *)
Lemma planb2_window_nescD : forall q : nat, (1 <= q)%nat ->
  planb2_theta_window_face (planb2_theta_at q).
Proof.
  intros q Hq. apply planb2_window_from_limb1.
  exact (piu_zz_ec_escwin_limb1_Q q Hq).
Defined.

(* ================================================================== *)
(* Section 3. The Hesc face assembled at an arbitrary witness: the    *)
(*            window premise is used essentially.                     *)
(* ================================================================== *)

Theorem planb2_hesc_face_of_window_general :
  forall (A B : nat -> Z) (p : Z) (q n : nat), (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat n))
              (1 # 2)%Q ->
  piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)) ->
  piu_mu_QleT (piu_mu_epos (17 * n))
    (piu_zz_ec_kappaD * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat 7))%Q ->
  piu_zz_ec_HescD_face A B p q.
Proof.
  intros A B p q n Hq H1 H2 H3.
  exists n. apply piu_mu_and3_i; assumption.
Defined.

(* ================================================================== *)
(* Section 4. The chain-through: the window premise plus the explicit *)
(*            limb 2 premise yield the Hesc face and the extracted    *)
(*            nonvanishing limb (1 <= |A n*q + B n*p|).               *)
(* ================================================================== *)

Theorem planb2_hesc_conclusion_via_routeA :
  forall (A B : nat -> Z) (s7 s6 : Q) (p : Z) (q : nat), (1 <= q)%nat ->
  planb2_routeA_bounds s7 s6 ->
  planb2_theta_window_face (planb2_theta_at q) ->
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                          + B (piu_zz_ec_nescD q) * p)) ->
  piu_mu_and2 (piu_zz_ec_HescD_face A B p q)
    (piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                              + B (piu_zz_ec_nescD q) * p))).
Proof.
  intros A B s7 s6 p q Hq Hbounds Hw H2. split.
  - apply (planb2_hesc_face_of_window_general A B p q (piu_zz_ec_nescD q) Hq).
    + (* limb 1 derived from the window premise *)
      exact (planb2_limb1_from_window (planb2_theta_at q) Hw).
    + exact H2.
    + (* limb 3 from the escwin window unit *)
      exact (piu_zz_ec_escwin_limb3_Q q Hq).
  - (* the extracted nonvanishing limb *)
    exact H2.
Defined.

(* The premise-free twin: the window supplied by the escwin unit      *)
(* itself.                                                            *)
Theorem planb2_hesc_conclusion_nescD :
  forall (A B : nat -> Z) (p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                          + B (piu_zz_ec_nescD q) * p)) ->
  piu_mu_and2 (piu_zz_ec_HescD_face A B p q)
    (piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                              + B (piu_zz_ec_nescD q) * p))).
Proof.
  intros A B p q Hq H2. split.
  - exact (piu_zz_ec_HescD_of_window A B p q Hq H2).
  - exact H2.
Defined.

(* The of-window contract face re-exported at the implementation      *)
(* level: limb 2 stays the explicit premise, and this module adds the *)
(* window adaptation around it.                                       *)
Theorem planb2_hesc_contract_pinned :
  forall (A B : nat -> Z) (p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                          + B (piu_zz_ec_nescD q) * p)) ->
  piu_zz_ec_HescD_face A B p q.
Proof. exact piu_zz_ec_HescD_of_window. Defined.

(* ================================================================== *)
(* Section 5. Numeric spot faces and the upstream certificate reuse.  *)
(* ================================================================== *)

(* Reuse face: the upstream slope certificate consumed verbatim; the  *)
(* Set face is the boolean comparison Id, unlike the S7/S6 pair which *)
(* stays an explicit premise.                                         *)
Example planb2_slope_reuse :
  S01_BaseRing.Id (2 ^ 17 * 3 ^ 7 <? 20 ^ 7)%Z true.
Proof. exact piu_zz_ec_slope_cert. Defined.

(* Reuse face: the q = 1 witness-forcing anchor consumed verbatim.    *)
Example planb2_q1_anchor_reuse :
  S01_BaseRing.Id (2 ^ 17 <=? 35831808)%Z true *
  S01_BaseRing.Id (35831808 <? 2 ^ 34)%Z true.
Proof. exact piu_zz_ec_q1_anchor. Defined.

(* ================================================================== *)
(* Section 6. Assumption audit.                                       *)
(* ================================================================== *)

Print Assumptions planb2_window_from_limb1.
Print Assumptions planb2_limb1_from_window.
Print Assumptions planb2_window_nescD.
Print Assumptions planb2_hesc_face_of_window_general.
Print Assumptions planb2_hesc_conclusion_via_routeA.
Print Assumptions planb2_hesc_conclusion_nescD.
Print Assumptions planb2_hesc_contract_pinned.
Print Assumptions planb2_slope_reuse.
Print Assumptions planb2_q1_anchor_reuse.
