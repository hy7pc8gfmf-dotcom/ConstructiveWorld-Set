(* ========================================================================= *)
(* Module : sl4_d5_proportional                                              *)
(*                                                                           *)
(* Mission. Constructive rank-one proportionality for 2x2 integer            *)
(*   determinants over Q: [planb4_sl4_d5_sub_eq] turns a vanishing integer   *)
(*   difference into equality; [planb4_sl4_d5_rank1_pair] constructs an      *)
(*   explicit rational multiplier whenever a*d - c*b = 0 and (a, b) is       *)
(*   nonzero; [planb4_sl4_d5_rank1_complete] gives the premise-free          *)
(*   disjunction including the zero-row branch;                              *)
(*   [planb4_sl4_d5_proportional_on_zero_base_row_nz] and                    *)
(*   [planb4_sl4_d5_skeleton_face_via_base_row_nz] specialize this to the    *)
(*   consecutive integer pairs (planb4_g1_A n, planb4_g1_B n) and discharge  *)
(*   [planb4_sl4_proportional_on_zero] from a nonzero base-row premise.   *)
(* Dependencies. Stdlib QArith.QArith, ZArith.ZArith; [planb4_sl4_skeleton]  *)
(*   (sl4_Id, sl4_ZeqT, sl4_ZneT, sl4_QeqT, planb4_sl4_delta,                *)
(*   planb4_sl4_proportional_on_zero); [planb4_g1_ab_def] (planb4_g1_A,      *)
(*   planb4_g1_B).                                                           *)
(* References. D. Zeilberger and W. Zudilin, The irrationality measure of    *)
(*   pi is at most 7.103205334137..., Moscow J. Comb. Number Theory 9        *)
(*   (2020), 407-419 (proportionality of consecutive linear-form pairs when  *)
(*   the 2x2 determinant vanishes).                                          *)
(* Constructivity. All five statements are Set-carried via decidable         *)
(*   boolean-identity predicates (sl4_ZeqT, sl4_ZneT, sl4_QeqT), Set sums,   *)
(*   Set products, and sigT witnesses over Q; zero Prop statements, zero     *)
(*   Prop components inside Set carriers, zero axioms, purely constructive;  *)
(*   every proof is transparent (Defined).                                   *)
(* Build. rocq c -native-compiler no -q -Q <library-root> ""                 *)
(*   sl4_d5_proportional.v (Rocq 9.3.0).                                     *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import planb4_sl4_skeleton.
Require Import planb4_g1_ab_def.

(* ================================================================== *)
(* Section 1. Integer subtraction helper and generic rank-one pair    *)
(*            proportionality over Q.                                 *)
(* ================================================================== *)

(* From a vanishing integer difference x - y = 0, recover the         *)
(* decidable Set-level equality x = y.                                *)
Lemma planb4_sl4_d5_sub_eq :
  forall x y : Z, sl4_ZeqT (x - y)%Z 0%Z -> sl4_ZeqT x y.
Proof.
  intros x y Hsub.
  assert (Heq : x = y).
  { assert (Hb : Z.eqb (x - y)%Z 0%Z = true)
      by (destruct Hsub; reflexivity).
    apply Z.eqb_eq in Hb.
    replace y with (y + (x - y))%Z by (rewrite Hb; ring).
    ring. }
  unfold sl4_ZeqT.
  rewrite (proj2 (Z.eqb_eq x y) Heq).
  exact sl4_id_refl.
Defined.

(* Rank-one proportionality lemma: if a*d - c*b = 0 and the base row  *)
(* (a, b) is nonzero, then (c, d) is an explicit rational multiple of *)
(* (a, b). Case analysis on the sign of a yields the multiplier c/a   *)
(* when a <> 0; when a = 0, the nonzero-row premise excludes b = 0,   *)
(* the product identity forces c = 0, and the multiplier is d/b.      *)
Theorem planb4_sl4_d5_rank1_pair :
  forall a b c d : Z,
    sl4_ZeqT (a * d - c * b)%Z 0%Z ->
    sum (sl4_ZneT a 0%Z) (sl4_ZneT b 0%Z) ->
    sigT (fun l : Q =>
      prod (sl4_QeqT (inject_Z c) (Qmult l (inject_Z a)))
           (sl4_QeqT (inject_Z d) (Qmult l (inject_Z b)))).
Proof.
  intros a b c d Hdet Hnz.
  pose proof (planb4_sl4_d5_sub_eq (a * d)%Z (c * b)%Z Hdet) as HprodT.
  assert (Hprod : (a * d)%Z = (c * b)%Z).
  { assert (Hb : Z.eqb (a * d)%Z (c * b)%Z = true)
      by (destruct HprodT; reflexivity).
    exact (proj1 (Z.eqb_eq _ _) Hb). }
  destruct a as [|p|p].
  - (* a = 0: b = 0 contradicts Hnz; otherwise c = 0 and l = d / b. *)
    destruct b as [|q|q].
    + destruct Hnz as [Hc|Hc]; exfalso; inversion Hc.
    + assert (Hc0 : c = 0%Z).
      { simpl in Hprod. symmetry in Hprod.
        destruct (proj1 (Z.mul_eq_0 c (Zpos q)) Hprod) as [Hc|Hq].
        - exact Hc.
        - discriminate Hq. }
      exists (Qmake d q). split.
      * assert (Hqeq : Qeq (inject_Z c) (Qmult (Qmake d q) (inject_Z 0%Z))).
        { rewrite Hc0. cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. ring. }
        unfold sl4_QeqT. rewrite (proj2 (Qeq_bool_iff _ _) Hqeq). exact sl4_id_refl.
      * assert (Hqeq : Qeq (inject_Z d) (Qmult (Qmake d q) (inject_Z (Zpos q)))).
        { cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. rewrite Pos.mul_1_r. ring. }
        unfold sl4_QeqT. rewrite (proj2 (Qeq_bool_iff _ _) Hqeq). exact sl4_id_refl.
    + assert (Hc0 : c = 0%Z).
      { simpl in Hprod. symmetry in Hprod.
        destruct (proj1 (Z.mul_eq_0 c (Zneg q)) Hprod) as [Hc|Hq].
        - exact Hc.
        - discriminate Hq. }
      exists (Qmake (- d)%Z q). split.
      * assert (Hqeq : Qeq (inject_Z c) (Qmult (Qmake (- d)%Z q) (inject_Z 0%Z))).
        { rewrite Hc0. cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. ring. }
        unfold sl4_QeqT. rewrite (proj2 (Qeq_bool_iff _ _) Hqeq). exact sl4_id_refl.
      * assert (Hqeq : Qeq (inject_Z d) (Qmult (Qmake (- d)%Z q) (inject_Z (Zneg q)))).
        { replace (Zneg q) with (- Zpos q)%Z by reflexivity.
          cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. rewrite Pos.mul_1_r. ring. }
        unfold sl4_QeqT. rewrite (proj2 (Qeq_bool_iff _ _) Hqeq). exact sl4_id_refl.
  - (* a = Zpos p: multiplier l = c / p. *)
    exists (Qmake c p). split.
    + assert (Hqeq : Qeq (inject_Z c) (Qmult (Qmake c p) (inject_Z (Zpos p)))).
      { cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. rewrite Pos.mul_1_r. ring. }
      unfold sl4_QeqT. rewrite (proj2 (Qeq_bool_iff _ _) Hqeq). exact sl4_id_refl.
    + assert (Hqeq : Qeq (inject_Z d) (Qmult (Qmake c p) (inject_Z b))).
      { cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. rewrite Pos.mul_1_r.
        rewrite (Z.mul_comm d (Zpos p)). rewrite Hprod. ring. }
      unfold sl4_QeqT. rewrite (proj2 (Qeq_bool_iff _ _) Hqeq). exact sl4_id_refl.
  - (* a = Zneg p: multiplier l = (-c) / p. *)
    exists (Qmake (- c)%Z p). split.
    + assert (Hqeq : Qeq (inject_Z c) (Qmult (Qmake (- c)%Z p) (inject_Z (Zneg p)))).
      { replace (Zneg p) with (- Zpos p)%Z by reflexivity.
        cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. rewrite Pos.mul_1_r. ring. }
      unfold sl4_QeqT. rewrite (proj2 (Qeq_bool_iff _ _) Hqeq). exact sl4_id_refl.
    + assert (Hqeq : Qeq (inject_Z d) (Qmult (Qmake (- c)%Z p) (inject_Z b))).
      { replace (Zneg p) with (- Zpos p)%Z in Hprod by reflexivity.
        rewrite Z.mul_opp_l in Hprod.
        cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. rewrite Pos.mul_1_r.
        rewrite (Z.mul_comm d (Zpos p)). rewrite Z.mul_opp_l.
        rewrite <- Hprod. ring. }
      unfold sl4_QeqT. rewrite (proj2 (Qeq_bool_iff _ _) Hqeq). exact sl4_id_refl.
Defined.

(* ================================================================== *)
(* Section 2. Premise-free disjunctive rank-one proportionality.      *)
(* ================================================================== *)

(* Complete dichotomy for a vanishing 2x2 integer determinant over Q: *)
(* either the base row (a, b) is identically zero, or the second row  *)
(* (c, d) is an explicit rational multiple of (a, b).                 *)
Theorem planb4_sl4_d5_rank1_complete :
  forall a b c d : Z,
    sl4_ZeqT (a * d - c * b)%Z 0%Z ->
    sum (prod (sl4_ZeqT a 0%Z) (sl4_ZeqT b 0%Z))
        (sigT (fun l : Q =>
          prod (sl4_QeqT (inject_Z c) (Qmult l (inject_Z a)))
               (sl4_QeqT (inject_Z d) (Qmult l (inject_Z b))))).
Proof.
  intros a b c d Hdet.
  destruct a as [|p|p].
  - destruct b as [|q|q].
    + left. split; exact sl4_id_refl.
    + right. apply (planb4_sl4_d5_rank1_pair Z0 (Zpos q) c d Hdet).
      right. exact sl4_id_refl.
    + right. apply (planb4_sl4_d5_rank1_pair Z0 (Zneg q) c d Hdet).
      right. exact sl4_id_refl.
  - right. apply (planb4_sl4_d5_rank1_pair (Zpos p) b c d Hdet).
    left. exact sl4_id_refl.
  - right. apply (planb4_sl4_d5_rank1_pair (Zneg p) b c d Hdet).
    left. exact sl4_id_refl.
Defined.

(* ================================================================== *)
(* Section 3. Specialization to consecutive integer pairs and         *)
(*            discharge of planb4_sl4_proportional_on_zero.           *)
(* ================================================================== *)

(* Pointwise specialization at index n: if the base row               *)
(* (planb4_g1_A n, planb4_g1_B n) is nonzero and the consecutive      *)
(* determinant planb4_sl4_delta n vanishes, the next pair is an       *)
(* explicit rational multiple of the base row.                        *)
Theorem planb4_sl4_d5_proportional_on_zero_base_row_nz :
  forall n : nat,
    sum (sl4_ZneT (planb4_g1_A n) 0%Z) (sl4_ZneT (planb4_g1_B n) 0%Z) ->
    sl4_ZeqT (planb4_sl4_delta n) 0%Z ->
    sigT (fun l : Q =>
      prod (sl4_QeqT (inject_Z (planb4_g1_A (S n)))
                     (Qmult l (inject_Z (planb4_g1_A n))))
           (sl4_QeqT (inject_Z (planb4_g1_B (S n)))
                     (Qmult l (inject_Z (planb4_g1_B n))))).
Proof.
  intros n Hnz H0. unfold planb4_sl4_delta in H0.
  exact (planb4_sl4_d5_rank1_pair (planb4_g1_A n) (planb4_g1_B n)
           (planb4_g1_A (S n)) (planb4_g1_B (S n)) H0 Hnz).
Defined.

(* Discharge of the proportionality interface                         *)
(* [planb4_sl4_proportional_on_zero] from a universal base-row        *)
(* nonvanishing premise.                                           *)
Theorem planb4_sl4_d5_skeleton_face_via_base_row_nz :
  (forall n : nat,
     sum (sl4_ZneT (planb4_g1_A n) 0%Z) (sl4_ZneT (planb4_g1_B n) 0%Z)) ->
  planb4_sl4_proportional_on_zero.
Proof.
  intro Hrow.
  exact (fun n H0 =>
           planb4_sl4_d5_proportional_on_zero_base_row_nz n (Hrow n) H0).
Defined.

(* ================================================================== *)
(* Section 4. Assumption audit.                                       *)
(* ================================================================== *)

Print Assumptions planb4_sl4_d5_sub_eq.
Print Assumptions planb4_sl4_d5_rank1_pair.
Print Assumptions planb4_sl4_d5_rank1_complete.
Print Assumptions planb4_sl4_d5_proportional_on_zero_base_row_nz.
Print Assumptions planb4_sl4_d5_skeleton_face_via_base_row_nz.
