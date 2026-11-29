(* ========================================================================= *)
(* Mission.  planb4_sl4_d5_sub_eq (a zero difference forces equality of its *)
(*            endpoints); planb4_sl4_d5_rank1_pair (a zero determinant      *)
(*            forces (c,d) to be a rational multiple of (a,b) once the base *)
(*            row is not identically zero); planb4_sl4_d5_rank1_complete    *)
(*            (the zero base row is an explicit branch, no premise), the    *)
(*            carrier instance planb4_sl4_d5_proportional_on_zero_base_    *)
(*            row_nz, and the one-premise composition                       *)
(*            planb4_sl4_d5_skeleton_face_via_base_row_nz into the skeleton *)
(*            face planb4_sl4_proportional_on_zero (the unconditional face  *)
(*            needs the base-row-nonzero account too; disclosed, NOT        *)
(*            claimed here).                                                *)
(* Dependencies. planb4_sl4_skeleton (sl4_ZeqT/sl4_ZneT/sl4_QeqT decidable  *)
(*            predicate faces, planb4_sl4_delta, planb4_sl4_proportional_  *)
(*            on_zero); planb4_g1_ab_def (planb4_g1_A/B); S01_BaseRing     *)
(*            (Set-layer Or); Stdlib QArith/ZArith.                         *)
(* References.  ZZ2020 MJCT 9 (2020) 407-419; the rank-one fact that a zero *)
(*            2x2 determinant over the fraction field forces proportional   *)
(*            rows, carried constructively.                                 *)
(* Constructivity. Every statement face is Set-carried: the decidable       *)
(*            boolean-identity predicates sl4_ZeqT/sl4_ZneT/sl4_QeqT, sigT  *)
(*            existence over Q mirroring the registered skeleton face       *)
(*            planb4_sl4_proportional_on_zero (stdlib sigT/prod, no Prop    *)
(*            embedded), Set-layer Or.  Zero axioms/admits/Qed: all items   *)
(*            Defined (no pure-Prop bridge face is needed), and Prop        *)
(*            derivations stay inside proof bodies; the lone Prop premise   *)
(*            Qeq sits only in the informative bridge sl4_d5_qeqT_intro.   *)
(* Build.  coqc -native-compiler no -q -Q <live tree root> ""              *)
(*            sl4_d5_proportional.v (Rocq 9.3.0, scripted form).            *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import S01_BaseRing.
Require Import planb4_sl4_skeleton.
Require Import planb4_g1_ab_def.

(* ================================================================== *)
(* Section 1. The subtraction helper, the Q-equality lift, and the    *)
(*            generic rank-one pair theorem.                          *)
(* ================================================================== *)

(* The product form of a zero subtraction: a zero difference forces   *)
(* equality of its endpoints, read through the decidable Z face.      *)
Theorem planb4_sl4_d5_sub_eq :
  forall x y : Z, sl4_ZeqT (x - y)%Z 0%Z -> sl4_ZeqT x y.
Proof.
  intros x y H.
  assert (Hb : Z.eqb (x - y)%Z 0%Z = true).
  { unfold sl4_ZeqT in H.
    destruct (Z.eqb (x - y)%Z 0%Z) eqn:E.
    - reflexivity.
    - inversion H. }
  assert (Hsub : (x - y)%Z = 0%Z) by exact (proj1 (Z.eqb_eq (x - y) 0) Hb).
  assert (Hxy : x = y).
  { replace y with (y + (x - y))%Z by (rewrite Hsub; ring).
    ring. }
  unfold sl4_ZeqT.
  rewrite (proj2 (Z.eqb_eq x y) Hxy).
  apply sl4_id_refl.
Defined.

(* Lift of the fraction-field equality into its decidable boolean     *)
(* identity face sl4_QeqT; consumed at every conjunct of the pair     *)
(* theorem below.  Informative conclusion, so Defined.                *)
Lemma sl4_d5_qeqT_intro : forall x y : Q, Qeq x y -> sl4_QeqT x y.
Proof.
  intros x y H.
  unfold sl4_QeqT.
  rewrite (Qeq_eq_bool x y H).
  apply sl4_id_refl.
Defined.

(* The rank-one pair theorem: a zero determinant forces (c, d) to be  *)
(* a rational multiple of (a, b) as soon as (a, b) is not identically *)
(* zero.  Case spine: the sign three-way split of a yields the scale  *)
(* as the plain fraction c over a (denominator carried in Qmake); the *)
(* a = 0 branch uses the nonzero-row premise to exclude b = 0, reads  *)
(* c = 0 off the product equality, and scales by d over b instead.    *)
Theorem planb4_sl4_d5_rank1_pair :
  forall a b c d : Z,
    sl4_ZeqT (a * d - c * b)%Z 0%Z ->
    Or (sl4_ZneT a 0%Z) (sl4_ZneT b 0%Z) ->
    sigT (fun l : Q =>
      prod (sl4_QeqT (inject_Z c) (Qmult l (inject_Z a)))
           (sl4_QeqT (inject_Z d) (Qmult l (inject_Z b)))).
Proof.
  intros a b c d Hdet Hnz.
  (* The subtraction helper turns the decidable determinant face into  *)
  (* the product equality (Prop read-out, proof-internal).             *)
  assert (HprodT : sl4_ZeqT (a * d)%Z (c * b)%Z)
    by (apply planb4_sl4_d5_sub_eq; exact Hdet).
  assert (Hprod : (a * d)%Z = (c * b)%Z).
  { unfold sl4_ZeqT in HprodT.
    destruct (Z.eqb (a * d)%Z (c * b)%Z) eqn:E.
    - exact (proj1 (Z.eqb_eq (a * d)%Z (c * b)%Z) E).
    - inversion HprodT. }
  destruct a as [|p|p].
  - (* a = 0: the zero base row contradicts the nonzero-row premise;  *)
    (* otherwise the product equality reads c = 0 and the scale is    *)
    (* d over b.                                                      *)
    destruct b as [|q|q].
    + destruct Hnz as [Hza | Hzb].
      * unfold sl4_ZneT in Hza. inversion Hza.
      * unfold sl4_ZneT in Hzb. inversion Hzb.
    + simpl in Hprod. symmetry in Hprod.
      (* Decidable split on c = 0 (Set face); the nonzero alternative  *)
      (* of the product equality is absurd (Prop read-out only).       *)
      destruct (Z.eqb c 0) eqn:Ec.
      * exists (Qmake d q). split.
        -- rewrite (proj1 (Z.eqb_eq c 0) Ec).
           apply sl4_d5_qeqT_intro.
           cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. ring.
        -- apply sl4_d5_qeqT_intro.
           cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden].
           rewrite Pos.mul_1_r. ring.
      * exfalso.
        assert (Hc : c <> 0%Z) by exact (proj1 (Z.eqb_neq c 0) Ec).
        destruct (proj1 (Z.mul_eq_0 c (Zpos q)) Hprod) as [Hc0 | Hq0].
        -- exact (Hc Hc0).
        -- discriminate Hq0.
    + simpl in Hprod. symmetry in Hprod.
      destruct (Z.eqb c 0) eqn:Ec.
      * replace (Zneg q) with (- Zpos q)%Z by reflexivity.
        exists (Qmake (- d) q). split.
        -- rewrite (proj1 (Z.eqb_eq c 0) Ec).
           apply sl4_d5_qeqT_intro.
           cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden]. ring.
        -- apply sl4_d5_qeqT_intro.
           cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden].
           rewrite Pos.mul_1_r. ring.
      * exfalso.
        assert (Hc : c <> 0%Z) by exact (proj1 (Z.eqb_neq c 0) Ec).
        destruct (proj1 (Z.mul_eq_0 c (Zneg q)) Hprod) as [Hc0 | Hq0].
        -- exact (Hc Hc0).
        -- discriminate Hq0.
  - (* a = Zpos p: the scale is the fraction c over p. *)
    exists (Qmake c p). split.
    + apply sl4_d5_qeqT_intro.
      cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden].
      rewrite Pos.mul_1_r. ring.
    + apply sl4_d5_qeqT_intro.
      cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden].
      rewrite Pos.mul_1_r.
      rewrite (Z.mul_comm d (Zpos p)). rewrite Hprod. ring.
  - (* a = Zneg p: the scale is -c over p; the sign fold is explicit. *)
    replace (Zneg p) with (- Zpos p)%Z in Hprod by reflexivity.
    replace (Zneg p) with (- Zpos p)%Z by reflexivity.
    rewrite Z.mul_opp_l in Hprod.
    exists (Qmake (- c) p). split.
    + apply sl4_d5_qeqT_intro.
      cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden].
      rewrite Pos.mul_1_r. ring.
    + apply sl4_d5_qeqT_intro.
      cbv beta iota delta [inject_Z Qmult Qeq Qnum Qden].
      rewrite Pos.mul_1_r.
      rewrite (Z.mul_comm d (Zpos p)). rewrite Z.mul_opp_l.
      rewrite <- Hprod. ring.
Defined.

(* ================================================================== *)
(* Section 2. The complete disjunctive rank-one fact: the zero base   *)
(*            row branch is explicit, so no premise remains.          *)
(* ================================================================== *)

(* The exact algebraic content of a zero 2x2 determinant over the     *)
(* fraction field: either the base row (a, b) is identically zero, or *)
(* the second row is a rational multiple of it.                       *)
Theorem planb4_sl4_d5_rank1_complete :
  forall a b c d : Z,
    sl4_ZeqT (a * d - c * b)%Z 0%Z ->
    Or (prod (sl4_ZeqT a 0%Z) (sl4_ZeqT b 0%Z))
       (sigT (fun l : Q =>
         prod (sl4_QeqT (inject_Z c) (Qmult l (inject_Z a)))
              (sl4_QeqT (inject_Z d) (Qmult l (inject_Z b))))).
Proof.
  intros a b c d Hdet.
  destruct a as [|p|p].
  - (* a = 0: only the b-side nonzero branch survives the helper. *)
    destruct b as [|q|q].
    + left. split; apply sl4_id_refl.
    + right. apply (planb4_sl4_d5_rank1_pair Z0 (Zpos q) c d Hdet).
      right. apply sl4_id_refl.
    + right. apply (planb4_sl4_d5_rank1_pair Z0 (Zneg q) c d Hdet).
      right. apply sl4_id_refl.
  - (* a = Zpos p: the a-side nonzero branch applies directly. *)
    right. apply (planb4_sl4_d5_rank1_pair (Zpos p) b c d Hdet).
    left. apply sl4_id_refl.
  - (* a = Zneg p: the a-side nonzero branch applies directly. *)
    right. apply (planb4_sl4_d5_rank1_pair (Zneg p) b c d Hdet).
    left. apply sl4_id_refl.
Defined.

(* ================================================================== *)
(* Section 3. The skeleton Section 5 face at the A/B carrier: the     *)
(*            interface disclosure of the base-row-nonzero premise.   *)
(* ================================================================== *)

(* The skeleton face conclusion holds at every n whose base row       *)
(* (planb4_g1_A n, planb4_g1_B n) is not identically zero.  The       *)
(* determinant equation is the Section 1 definition face verbatim.    *)
Theorem planb4_sl4_d5_proportional_on_zero_base_row_nz :
  forall n : nat,
    Or (sl4_ZneT (planb4_g1_A n) 0%Z) (sl4_ZneT (planb4_g1_B n) 0%Z) ->
    sl4_ZeqT (planb4_sl4_delta n) 0%Z ->
    sigT (fun l : Q =>
      prod (sl4_QeqT (inject_Z (planb4_g1_A (Datatypes.S n)))
                     (Qmult l (inject_Z (planb4_g1_A n))))
           (sl4_QeqT (inject_Z (planb4_g1_B (Datatypes.S n)))
                     (Qmult l (inject_Z (planb4_g1_B n))))).
Proof.
  intros n Hnz H0. unfold planb4_sl4_delta in H0.
  exact (planb4_sl4_d5_rank1_pair (planb4_g1_A n) (planb4_g1_B n)
         (planb4_g1_A (Datatypes.S n)) (planb4_g1_B (Datatypes.S n)) H0 Hnz).
Defined.

(* The skeleton face statement itself, discharged modulo one explicit *)
(* interface premise: the base-row nonzero account.  When a supply    *)
(* side lands for that account, this theorem composes it with no      *)
(* further algebra.                                                   *)
Theorem planb4_sl4_d5_skeleton_face_via_base_row_nz :
  (forall n : nat,
     Or (sl4_ZneT (planb4_g1_A n) 0%Z) (sl4_ZneT (planb4_g1_B n) 0%Z)) ->
  planb4_sl4_proportional_on_zero.
Proof.
  intro Hrow.
  exact (fun n H0 =>
           planb4_sl4_d5_proportional_on_zero_base_row_nz n (Hrow n) H0).
Defined.

(* ================================================================== *)
(* Section 4. Assumption audit (kernel verdicts, printed at build).   *)
(* ================================================================== *)

Print Assumptions planb4_sl4_d5_sub_eq.
Print Assumptions sl4_d5_qeqT_intro.
Print Assumptions planb4_sl4_d5_rank1_pair.
Print Assumptions planb4_sl4_d5_rank1_complete.
Print Assumptions planb4_sl4_d5_proportional_on_zero_base_row_nz.
Print Assumptions planb4_sl4_d5_skeleton_face_via_base_row_nz.

(* ================= end of the proportional piece ================== *)
