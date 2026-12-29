(* Mission. pi_norm_limb2_twopoint_bridge module (Zeng-side pi-normality
   return batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: S01_BaseRing
     piu_mu_criterion planb4_g1_ab_def planb4_sl4_delta_anchor.
   References. pi-norm return packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: the pi-s1revive return-pack directory on the Zeng side.
   Constructivity. assumption scan clean: no axioms, no admits, no sorry; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ===================================================================== *)
(* Module   : pi_norm_limb2_twopoint_bridge                              *)
(* Mission. The limb-2 two-point contradiction bridge on the pure Z      *)
(*            ring: if BOTH points n and n+1 carry the limb-2 value      *)
(*            A m * q + B m * p at zero, then the dodge determinant      *)
(*            delta(n) * q = 0; hence delta(n) * q nonzero forces the    *)
(*            limb-2 nonzero face to hold at AT LEAST ONE of {n, n+1}.   *)
(*            Pure commutative-ring arithmetic; no analysis, no         *)
(*            p-adics.  Anti-mix made explicit: this bridge supplies an  *)
(*            UNPINNED disjunction face only; it does NOT pin a single   *)
(*            witness point, and the machine exhibit below shows the     *)
(*            pinned single-point face failing at the second point while *)
(*            the two-point face still holds.  The pinned face is        *)
(*            registered as a born definition, honestly unproven, not    *)
(*            claimed.                                                   *)
(* Dependencies. S01_BaseRing (Id/NatLe, Set carrier); planb4_g1_ab_def  *)
(*            (planb4_g1_A/planb4_g1_B); planb4_sl4_delta_anchor         *)
(*            (planb4_sl4_delta face and the eq_id lift); piu_mu_criterion *)
(*            (piu_mu_ZleT/ZleT_i).  All four .vo present at compile time. *)
(* References. piu_zz_e_carrier.v:653-654 (the p-adic clearing gap       *)
(*            note; the pinned body stays an open registration slot);    *)
(*            planb4_sl4_delta_anchor.v:49-51 (determinant face);        *)
(*            planb4_sl4_delta_anchor.v:812-818 (born-definition,        *)
(*            honestly-unproven, not-claimed precedent form).            *)
(* Constructivity. Every statement face is Set-carried on                *)
(*            S01_BaseRing.Id over the decidable Z.eqb comparator; zero  *)
(*            axioms, zero admits, zero premises beyond the displayed    *)
(*            Id faces; the Prop lift inside proof bodies goes through    *)
(*            S01_BaseRing.id_eq_SI (Set premise, consumed in-body).     *)
(*            All proofs close Defined; no Qed.                          *)
(* Build. rocq c -native-compiler no -q -Q . "" -Q <Live tree> ""        *)
(*            pi_norm_limb2_twopoint_bridge.v (Rocq 9.3.0).              *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.ZArith Lia.
Require Import S01_BaseRing.
Require Import piu_mu_criterion.
Require Import planb4_g1_ab_def.
Require Import planb4_sl4_delta_anchor.

Local Open Scope Z_scope.

(* ============================================================ *)
(* Section 1. The generic two-point bridge on any Z carrier.     *)
(* ============================================================ *)

Section Limb2TwoPoint.

(* Conditional-carrier note (honest annotation): A, B, n, p, q are
   section-local binders declared with Variable/Variables, not global
   assumptions; the closing End discharges them into the statement
   quantifiers of the two section theorems, so no premise survives
   outside this section. *)Variables A B : nat -> Z.
Variable n : nat.
Variables p q : Z.

(* the dodge determinant, verbatim transcription of                    *)
(* planb4_sl4_delta (planb4_sl4_delta_anchor.v:49-51) at the generic  *)
(* carrier.                                                            *)
Definition limb2_det (m : nat) : Z := (A m * B (S m) - A (S m) * B m).

(* the limb-2 carrier value at m: the nonzero item of the Hesc middle  *)
(* limb (piu_zz_e_carrier.v:659 consumption face).                     *)
Definition limb2_val (m : nat) : Z := (A m * q + B m * p).

(* Forward: both points at zero forces det * q = 0.                    *)
Theorem limb2_twopoint_forward :
  S01_BaseRing.Id (Z.eqb (limb2_val n) 0) true ->
  S01_BaseRing.Id (Z.eqb (limb2_val (S n)) 0) true ->
  S01_BaseRing.Id (Z.eqb (limb2_det n * q) 0) true.
Proof.
  intros H1 H2.
  apply planb4_sl4_eq_id.
  assert (E1 : limb2_val n = 0).
  { apply (proj1 (Z.eqb_eq _ _)).
    exact (S01_BaseRing.id_eq_SI _ _ _ H1). }
  assert (E2 : limb2_val (S n) = 0).
  { apply (proj1 (Z.eqb_eq _ _)).
    exact (S01_BaseRing.id_eq_SI _ _ _ H2). }
  assert (K1 : A n * q = (- (B n * p))).
  { lia. }
  assert (K2 : A (S n) * q = (- (B (S n) * p))).
  { lia. }
  unfold limb2_det.
  transitivity ((A n * q) * B (S n) - (A (S n) * q) * B n).
  { ring. }
  rewrite K1, K2.
  ring.
Defined.

(* Contrapositive (main form): det * q nonzero forces                  *)
(* the limb-2 nonzero face at at least one of {n, n+1}.  Unpinned.     *)
Theorem limb2_twopoint_contrapositive :
  S01_BaseRing.Id (Z.eqb (limb2_det n * q) 0) false ->
  S01_BaseRing.Id (orb (negb (Z.eqb (limb2_val n) 0))
                       (negb (Z.eqb (limb2_val (S n)) 0))) true.
Proof.
  intro Hdet.
  assert (Hne : limb2_det n * q <> 0).
  { apply (proj1 (Z.eqb_neq _ _)).
    exact (S01_BaseRing.id_eq_SI _ _ _ Hdet). }
  destruct (Z.eqb (limb2_val n) 0) eqn:E1;
    destruct (Z.eqb (limb2_val (S n)) 0) eqn:E2.
  - (* both points at zero: the forward leg gives det * q = 0, contradicting Hne. *)
    exfalso.
    assert (F1 : limb2_val n = 0) by (apply (proj1 (Z.eqb_eq _ _)); exact E1).
    assert (F2 : limb2_val (S n) = 0) by (apply (proj1 (Z.eqb_eq _ _)); exact E2).
    assert (K1 : A n * q = (- (B n * p))) by lia.
    assert (K2 : A (S n) * q = (- (B (S n) * p))) by lia.
    unfold limb2_det in Hne |- *.
    apply Hne.
    transitivity ((A n * q) * B (S n) - (A (S n) * q) * B n).
    { ring. }
    rewrite K1, K2.
    ring.
  - (* point n carries the nonzero face. *)
    apply planb4_sl4_eq_id.
    rewrite E1.
    reflexivity.
  - (* point n+1 carries the nonzero face. *)
    apply planb4_sl4_eq_id.
    rewrite E2.
    reflexivity.
  - (* point n carries the nonzero face. *)
    apply planb4_sl4_eq_id.
    rewrite E1.
    reflexivity.
Defined.

End Limb2TwoPoint.

(* ============================================================ *)
(* Section 2. Instantiation at the sl4 dodge determinant (the    *)
(* delta_anchor face, verbatim determinant).                     *)
(* ============================================================ *)

Theorem limb2_twopoint_contrapositive_sl4 : forall n p q,
  S01_BaseRing.Id (Z.eqb (planb4_sl4_delta n * q) 0) false ->
  S01_BaseRing.Id (orb
    (negb (Z.eqb (planb4_g1_A n * q + planb4_g1_B n * p) 0))
    (negb (Z.eqb (planb4_g1_A (S n) * q + planb4_g1_B (S n) * p) 0))) true.
Proof.
  intros n p q Hdet.
  apply (limb2_twopoint_contrapositive planb4_g1_A planb4_g1_B n p q).
  exact Hdet.
Defined.

Theorem limb2_twopoint_forward_sl4 : forall n p q,
  S01_BaseRing.Id (Z.eqb (planb4_g1_A n * q + planb4_g1_B n * p) 0) true ->
  S01_BaseRing.Id (Z.eqb (planb4_g1_A (S n) * q + planb4_g1_B (S n) * p) 0) true ->
  S01_BaseRing.Id (Z.eqb (planb4_sl4_delta n * q) 0) true.
Proof.
  intros n p q H1 H2.
  apply (limb2_twopoint_forward planb4_g1_A planb4_g1_B n p q).
  - exact H1.
  - exact H2.
Defined.

(* ============================================================ *)
(* Section 2b. Consumption-face upgrade: the Hesc middle limb is *)
(* stated as 1 <= |A n * q + B n * p| (piu_mu_ZleT face,         *)
(* piu_zz_e_carrier.v:659); integer nonzero lifts to that face.  *)
(* ============================================================ *)

Lemma limb2_nz_to_ZleT : forall x : Z,
  S01_BaseRing.Id (Z.eqb x 0) false -> piu_mu_ZleT 1 (Z.abs x).
Proof.
  intros x Hx.
  assert (Hne : x <> 0).
  { apply (proj1 (Z.eqb_neq _ _)).
    exact (S01_BaseRing.id_eq_SI _ _ _ Hx). }
  apply piu_mu_ZleT_i.
  destruct x as [|[|x']]; cbn [Z.abs]; lia.
Defined.

(* Consumption form of the bridge: the two-point nonzero face in the
   verbatim limb-2 bound (1 <= |value|), as a Set-level disjunction
   over the two points {n, n+1}.  Still UNPINNED (anti-mix: the sum
   disjunction is not a single witness). *)
Theorem limb2_twopoint_consumption :
  S01_BaseRing.Id (Z.eqb (limb2_det n * q) 0) false ->
  S01_BaseRing.Or (piu_mu_ZleT 1 (Z.abs (limb2_val n)))
                  (piu_mu_ZleT 1 (Z.abs (limb2_val (S n)))).
Proof.
  intro Hdet.
  assert (Hne : limb2_det n * q <> 0).
  { apply (proj1 (Z.eqb_neq _ _)).
    exact (S01_BaseRing.id_eq_SI _ _ _ Hdet). }
  assert (Hkill : limb2_val n = 0 -> limb2_val (S n) = 0 -> False).
  { intros F1 F2.
    assert (K1 : A n * q = (- (B n * p))) by lia.
    assert (K2 : A (S n) * q = (- (B (S n) * p))) by lia.
    unfold limb2_det in Hne |- *.
    apply Hne.
    transitivity ((A n * q) * B (S n) - (A (S n) * q) * B n).
    { ring. }
    rewrite K1, K2.
    ring. }
  destruct (Z.eqb (limb2_val n) 0) eqn:E1.
  - destruct (Z.eqb (limb2_val (S n)) 0) eqn:E2.
    + exact (False_rect _
               (Hkill (proj1 (Z.eqb_eq _ _) (S01_BaseRing.id_eq_SI _ _ _ E1))
                      (proj1 (Z.eqb_eq _ _) (S01_BaseRing.id_eq_SI _ _ _ E2)))).
    + apply inr.
      apply limb2_nz_to_ZleT.
      rewrite E2.
      exact S01_BaseRing.id_refl.
  - apply inl.
    apply limb2_nz_to_ZleT.
    rewrite E1.
    exact S01_BaseRing.id_refl.
Defined.

(* Instantiated consumption face at the sl4 determinant (verbatim). *)
Theorem limb2_twopoint_consumption_sl4 : forall n p q,
  S01_BaseRing.Id (Z.eqb (planb4_sl4_delta n * q) 0) false ->
  S01_BaseRing.Or (piu_mu_ZleT 1
                    (Z.abs (planb4_g1_A n * q + planb4_g1_B n * p)))
                  (piu_mu_ZleT 1
                    (Z.abs (planb4_g1_A (S n) * q + planb4_g1_B (S n) * p))).
Proof.
  intros n p q Hdet.
  apply (limb2_twopoint_consumption planb4_g1_A planb4_g1_B n p q).
  exact Hdet.
Defined.

(* ============================================================ *)
(* Section 3. Anti-mix machine exhibit: the two-point face holds *)
(* while the pinned single-point face FAILS at the second point. *)
(* Carrier: A = const 1, B = of_nat, n = 0, p = -1, q = 1.       *)
(* det 0 = 1*1 - 1*0 = 1 (nonzero); val 0 = 1 (nonzero);         *)
(* val 1 = 1*1 + 1*(-1) = 0 (the second point FAILS limb 2).     *)
(* ============================================================ *)

Definition exhibit_A (m : nat) : Z := 1.
Definition exhibit_B (m : nat) : Z := Z.of_nat m.
Definition exhibit_p : Z := (-1).
Definition exhibit_q : Z := 1.

Definition exhibit_det : Z :=
  (exhibit_A 0 * exhibit_B 1 - exhibit_A 1 * exhibit_B 0).
Definition exhibit_val0 : Z := (exhibit_A 0 * exhibit_q + exhibit_B 0 * exhibit_p).
Definition exhibit_val1 : Z := (exhibit_A 1 * exhibit_q + exhibit_B 1 * exhibit_p).

(* the determinant is nonzero at the exhibit carrier. *)
Theorem exhibit_det_nonzero :
  S01_BaseRing.Id (Z.eqb (exhibit_det * exhibit_q) 0) false.
Proof. vm_compute. reflexivity. Defined.

(* the two-point face HOLDS at the exhibit carrier. *)
Theorem exhibit_twopoint_holds :
  S01_BaseRing.Id (orb (negb (Z.eqb exhibit_val0 0))
                       (negb (Z.eqb exhibit_val1 0))) true.
Proof. vm_compute. reflexivity. Defined.

(* the pinned single-point face FAILS at the second point: the      *)
(* point-1 limb-2 value is ZERO, so its nonzero boolean evaluates   *)
(* to false.  This is the machine anti-mix record: the bridge       *)
(* gives the disjunction, never the pin.                             *)
Theorem exhibit_second_point_fails :
  S01_BaseRing.Id (negb (Z.eqb exhibit_val1 0)) false.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 4. Anti-mix registration: the pinned face is a born   *)
(* definition, honestly unproven, not claimed (precedent form    *)
(* planb4_sl4_frozen_delta_vacuity, planb4_sl4_delta_anchor.v    *)
(* :812-818).  Closing it is the p-adic clearing body            *)
(* (piu_zz_e_carrier.v:653-654 note; open registration slot).    *)
(* ============================================================ *)

Definition limb2_pinned_single_point_face : Set :=
  forall (n : nat) (p q : Z),
    S01_BaseRing.Id (Z.eqb (planb4_sl4_delta n * q) 0) false ->
    S01_BaseRing.Id (Z.eqb (planb4_g1_A n * q + planb4_g1_B n * p) 0) false.

(* ============================================================ *)
(* Section 5. Assumption audit (tail, one line per face).        *)
(* ============================================================ *)

Print Assumptions limb2_twopoint_forward.
Print Assumptions limb2_twopoint_contrapositive.
Print Assumptions limb2_twopoint_contrapositive_sl4.
Print Assumptions limb2_twopoint_forward_sl4.
Print Assumptions limb2_nz_to_ZleT.
Print Assumptions limb2_twopoint_consumption.
Print Assumptions limb2_twopoint_consumption_sl4.
Print Assumptions exhibit_det_nonzero.
Print Assumptions exhibit_twopoint_holds.
Print Assumptions exhibit_second_point_fails.
Print Assumptions limb2_pinned_single_point_face.
