(* ========================================================================= *)
(* Module   : planb2_hesc_limb_impl                                          *)
(* Mission. The escape-limb chain through the 2*theta' window: the residual  *)
(*   theta'(q) = q*(3/20)^nescD(q), the window face 2*theta' <= 1 over the   *)
(*   S02 QleT' comparator, and the three-limb Hesc contract at the           *)
(*   escape-window witness. The probe bound pair S7 > 3/4, S6 < 5/6 enters   *)
(*   as an explicit positional premise pair over piu_mu_QltT (no in-tree     *)
(*   supply proves it, registered fail-loud); the window premise is proven   *)
(*   equivalent to window limb 1 in both directions; the Hesc face is        *)
(*   assembled at an arbitrary witness with the window premise load-bearing; *)
(*   the chain-through extracts the nonvanishing limb alongside the face;    *)
(*   the in-tree twin closes the same face from window limb 1 and limb 3;    *)
(*   the slope and q=1 anchor certificates of the bracket unit are consumed  *)
(*   verbatim over Set comparators.                                          *)
(* Dependencies. S01_BaseRing (Id), S02_CauchyComplete (QleT',               *)
(*   Qle_to_QleT', QleT'_to_Qle), piu_mu_criterion (piu_mu_QleT/QltT/ZleT,   *)
(*   piu_mu_and2/and3, piu_mu_epos), piu_zz_ec_escwin_nescD (piu_zz_ec_nescD,*)
(*   escwin limbs 1/3, HescD_face, HescD_of_window, kappaD),                 *)
(*   piu_zz_ec_escwin_bracket (slope_cert, q1_anchor); Stdlib QArith, ZArith, Arith, Lia, Qpower. *)
(* References. The escape-window unit window reading and its three-limb      *)
(*   contract (limb 1 q*(3/20)^n <= 1/2, limb 2 |A n q + B n p| >= 1,        *)
(*   limb 3 2^(17n) <= kappa q^7).                                           *)
(* Constructivity. Every statement face is Set-carried: comparators are the  *)
(*   decidable piu_mu_QleT/QltT/ZleT family, the QleT' bool-Id face, and Set *)
(*   Id faces over Z.leb/Z.ltb; the two reuse faces mirror the landed        *)
(*   bracket unit comparator shapes. Zero axioms, zero admits; all proofs    *)
(*   close Defined.                                                          *)
(* Build. coqc -native-compiler no -q -Q <tree root> ""                      *)
(*   planb2_hesc_limb_impl.v (Rocq 9.3.0, single lane).                      *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Qpower.
Require S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import piu_zz_ec_escwin_nescD.
Require Import piu_zz_ec_escwin_bracket.

(* ================================================================== *)
(* Section 1. The probe premise shape (explicit positional premises;  *)
(*            supply absence registered fail-loud).                   *)
(* ================================================================== *)

(* The probe bound pair: S7 > 3/4 and S6 < 5/6. NO in-tree supply     *)
(* proves these bounds (census in the header); they are carried as    *)
(* explicit positional premises of the adaptation theorems below -    *)
(* never discharged, never assumed globally.                          *)
Definition planb2_routeA_bounds (s7 s6 : Q) : Set :=
  piu_mu_and2 (piu_mu_QltT (3 # 4)%Q s7) (piu_mu_QltT s6 (5 # 6)%Q).

(* theta' at the escape-window witness: theta'(q) = q * (3/20)^nescD(q) *)
(* - the (D)-window residual whose doubled form is the window premise.  *)
Definition planb2_theta_at (q : nat) : Q :=
  inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat (piu_zz_ec_nescD q)).

(* the 2*theta' window premise face (QleT'-carried, bool decidable):   *)
(* 2 * theta' <= 1 - the window limb-1 reading 2q(3/20)^n <= 1.        *)
Definition planb2_theta_window_face (t : Q) : Set :=
  S02_CauchyComplete.QleT' ((2 # 1) * t)%Q (1 # 1)%Q.

(* ================================================================== *)
(* Section 2. The adaptation: window premise <-> window limb 1        *)
(*            (both directions, so either supply feeds the chain).    *)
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

(* the window face holds unconditionally at the witness (the          *)
(* supply-free twin of the premise, from the window unit's limb 1).   *)
Lemma planb2_window_nescD : forall q : nat, (1 <= q)%nat ->
  planb2_theta_window_face (planb2_theta_at q).
Proof.
  intros q Hq. apply planb2_window_from_limb1.
  exact (piu_zz_ec_escwin_limb1_Q q Hq).
Defined.

(* ================================================================== *)
(* Section 3. The Hesc face assembled at an ARBITRARY witness (the    *)
(*            adaptation target: the window premise is load-bearing). *)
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
(* Section 4. The chain-through: window premise + limb-2 premise ->   *)
(*            the Hesc face AND the extracted conclusion limb         *)
(*            (1 <= |A n q + B n p|).                                 *)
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
    + (* limb 1 FROM the window premise (load-bearing) *)
      exact (planb2_limb1_from_window (planb2_theta_at q) Hw).
    + exact H2.
    + (* limb 3 from the window unit *)
      exact (piu_zz_ec_escwin_limb3_Q q Hq).
  - (* the extracted nonvanishing limb *)
    exact H2.
Defined.

(* the supply-free twin: the window supplied by the window unit itself. *)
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

(* the of_window contract face re-exported at the implementation level *)
(* (limb 2 stays the explicit premise; this piece adds the window      *)
(* adaptation around it).                                              *)
Theorem planb2_hesc_contract_pinned :
  forall (A B : nat -> Z) (p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                          + B (piu_zz_ec_nescD q) * p)) ->
  piu_zz_ec_HescD_face A B p q.
Proof. exact piu_zz_ec_HescD_of_window. Defined.

(* ================================================================== *)
(* Section 5. Numeric spot faces and the bracket-unit reuse faces.    *)
(* ================================================================== *)

(* reuse face: the slope certificate consumed verbatim over its landed *)
(* Set comparator face (this IS an in-tree supply, unlike the S7/S6    *)
(* pair).                                                              *)
Example planb2_slope_reuse :
  S01_BaseRing.Id (Z.ltb (2 ^ 17 * 3 ^ 7)%Z (20 ^ 7)%Z) true.
Proof. exact piu_zz_ec_slope_cert. Defined.

(* reuse face: the q = 1 witness-forcing anchor consumed verbatim over *)
(* its landed Set comparator product face.                             *)
Example planb2_q1_anchor_reuse :
  (S01_BaseRing.Id (Z.leb (2 ^ 17)%Z 35831808%Z) true *
   S01_BaseRing.Id (Z.ltb 35831808%Z (2 ^ 34)%Z) true)%type.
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
