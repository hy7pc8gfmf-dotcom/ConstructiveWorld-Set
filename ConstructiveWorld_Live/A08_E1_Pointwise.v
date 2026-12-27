(* ========================================================================= *)
(* Mission.        A08 tree piece 1/6 (EG4 v3, seat a08-intree):             *)
(*                 the E1 pointwise exact identity of the zero-axiom         *)
(*                 certification tree: prod_{k in S} f_k - prod_{k in S}     *)
(*                 mean_k = sum over NONEMPTY U of (prod mean on S\U) *      *)
(*                 (prod delta on U), delta_k = f_k - mean_k.  Cast over an  *)
(*                 arbitrary list of (f, mean) rational pairs; the identity  *)
(*                 is purely algebraic, so the carrier proof is unconditional.*)
(* Dependencies.   Rocq Stdlib (Bool, List, ZArith, QArith, Qfield, Lia,     *)
(*                 Lqa) + in-tree C0_SetOrderQ (BoolEq / QeqS Set carrier).  *)
(* References.     SHARED-EG4.md §2 a08 row + §5 redlines;                   *)
(*                 sc5-sc-proof-core.md §1 line (E1, L1-6);                  *)
(*                 t6-mobius.md §2 E1 (65520-row zero-residual machine face).*)
(* Constructivity. Zero axioms; 零承认式/零中止/零sorry/零Reals/零vm_cast;            *)
(*                 statement face Set-carried via QeqS; all definitions and  *)
(*                 the main theorem Defined; internal Prop bridges Qed.      *)
(* Build.          coqc -q -Q ConstructiveWorld_Live ""                      *)
(*                 ConstructiveWorld_Live\A08_E1_Pointwise.v                 *)
(* Registry slots: [A08-E1] status=certified (born-clean, PA Closed).        *)
(* ========================================================================= *)
From Stdlib Require Import Bool List ZArith QArith Qabs Qfield Lia Lqa.
Import ListNotations.
Require Import C0_SetOrderQ.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. Q list algebra helpers and Qeq combinators                      *)
(* ------------------------------------------------------------------------- *)

Definition prodQ (l : list Q) : Q := fold_right Qmult 1 l.
Definition sumQ (l : list Q) : Q := fold_right Qplus 0 l.

Lemma qplus_compat_r : forall (x u v : Q), u == v -> x + u == x + v.
Proof. intros x u v H. rewrite H. reflexivity. Qed.

Lemma qplus_compat_l : forall (x y u : Q), x == y -> x + u == y + u.
Proof. intros x y u H. rewrite H. reflexivity. Qed.

(* Set-face intro for the QeqS carrier (mirror of the C0 house pattern). *)
Lemma QeqS_intro : forall x y : Q, x == y -> QeqS x y.
Proof.
  intros x y H. unfold QeqS.
  destruct (Qeq_bool x y) eqn:E; [exact (booleq_refl true) |].
  exfalso. apply Qeq_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma sumQ_app : forall l1 l2 : list Q, sumQ (l1 ++ l2) == sumQ l1 + sumQ l2.
Proof.
  induction l1 as [| x r IH]; intro l2.
  - change ((@nil Q) ++ l2) with l2.
    change (sumQ (@nil Q)) with 0.
    now rewrite Qplus_0_l.
  - change ((x :: r) ++ l2) with (x :: (r ++ l2)).
    change (sumQ (x :: (r ++ l2))) with (x + sumQ (r ++ l2)).
    change (sumQ (x :: r)) with (x + sumQ r).
    eapply Qeq_trans.
    + apply qplus_compat_r. apply IH.
    + ring.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 2. Subset generation for the E1 sum                                *)
(* ------------------------------------------------------------------------- *)

(* [A08-E1-gen] Each element of l is either moved into the selected delta   *)
(* list (fst, standing for U) or the excluded mean list (snd, standing for  *)
(* S\U); dsel lists ALL splits, dselM only those whose remaining tail       *)
(* still has a nonempty selected part, dsne forces the head in so the       *)
(* top-level generation is exactly the nonempty-subset sum.                 *)
Fixpoint dsel (l : list (Q * Q)) (acc com : list Q) : list (list Q * list Q) :=
  match l with
  | nil => [(acc, com)]
  | (f, m) :: r => dsel r (f - m :: acc) com ++ dsel r acc (m :: com)
  end.

Fixpoint dselM (l : list (Q * Q)) (acc com : list Q) : list (list Q * list Q) :=
  match l with
  | nil => []
  | (f, m) :: r => dsel r (f - m :: acc) com ++ dselM r acc (m :: com)
  end.

Definition dsne (l : list (Q * Q)) : list (list Q * list Q) :=
  match l with
  | nil => []
  | (f, m) :: r => dsel r (f - m :: nil) nil ++ dselM r nil (m :: nil)
  end.

Definition e1term (p : list Q * list Q) : Q := prodQ (fst p) * prodQ (snd p).

(* ------------------------------------------------------------------------- *)
(* Section 3. The two summation identities behind E1                          *)
(* ------------------------------------------------------------------------- *)

(* Full-split identity: sum over ALL U (including empty) of                 *)
(* (prod delta on U)(prod mean on S\U) equals prod_{k in S} f_k.            *)
Lemma dsel_full_sum : forall (l : list (Q * Q)) (acc com : list Q),
  sumQ (map e1term (dsel l acc com))
  == prodQ (map fst l) * prodQ acc * prodQ com.
Proof.
  induction l as [| [f m] r IH]; intro acc; intro com.
  - change (dsel nil acc com) with ((acc, com) :: nil).
    cbn [map].
    change (e1term (acc, com)) with (prodQ acc * prodQ com).
    change (sumQ [prodQ acc * prodQ com]) with (prodQ acc * prodQ com + 0).
    cbn [map fst snd].
    change (prodQ (@nil Q)) with 1.
    ring.
  - change (dsel ((f, m) :: r) acc com)
      with (dsel r (f - m :: acc) com ++ dsel r acc (m :: com)).
    rewrite map_app.
    eapply Qeq_trans. { apply sumQ_app. }
    eapply Qeq_trans.
    + apply qplus_compat_l. apply (IH (f - m :: acc) com).
    + eapply Qeq_trans.
      * apply qplus_compat_r. apply (IH acc (m :: com)).
      * change (prodQ (f - m :: acc)) with ((f - m) * prodQ acc).
        change (prodQ (m :: com)) with (m * prodQ com).
        change (map fst ((f, m) :: r)) with (f :: map fst r).
        change (prodQ (f :: map fst r)) with (f * prodQ (map fst r)).
        ring.
Qed.

(* Nonempty-only identity inside a context. *)
Lemma dselM_nonempty_sum : forall (l : list (Q * Q)) (acc com : list Q),
  sumQ (map e1term (dselM l acc com))
  == prodQ acc * prodQ com * (prodQ (map fst l) - prodQ (map snd l)).
Proof.
  induction l as [| [f m] r IH]; intro acc; intro com.
  - change (dselM nil acc com) with (@nil (list Q * list Q)).
    cbn [map].
    change (sumQ (@nil Q)) with 0.
    cbn [map fst snd].
    change (prodQ (@nil Q)) with 1.
    ring.
  - change (dselM ((f, m) :: r) acc com)
      with (dsel r (f - m :: acc) com ++ dselM r acc (m :: com)).
    rewrite map_app.
    eapply Qeq_trans. { apply sumQ_app. }
    eapply Qeq_trans.
    + apply qplus_compat_l. apply dsel_full_sum.
    + eapply Qeq_trans.
      * apply qplus_compat_r. apply (IH acc (m :: com)).
      * change (prodQ (f - m :: acc)) with ((f - m) * prodQ acc).
        change (prodQ (m :: com)) with (m * prodQ com).
        change (map fst ((f, m) :: r)) with (f :: map fst r).
        change (prodQ (f :: map fst r)) with (f * prodQ (map fst r)).
        change (map snd ((f, m) :: r)) with (m :: map snd r).
        change (prodQ (m :: map snd r)) with (m * prodQ (map snd r)).
        ring.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 4. The E1 carrier theorem                                          *)
(* ------------------------------------------------------------------------- *)

(* [A08-E1] status=certified. Canon form (sc5 §1 E1): with delta_k := f_k - *)
(* mean_k, prod f = prod mean + sum over nonempty U of the split products.  *)
Theorem A08_E1_pointwise : forall l : list (Q * Q),
  QeqS (prodQ (map fst l))
       (prodQ (map snd l) + sumQ (map e1term (dsne l))).
Proof.
  intros [| [f m] r].
  - change (dsne nil) with (@nil (list Q * list Q)).
    cbn [map].
    change (sumQ (@nil Q)) with 0.
    cbn [map fst snd].
    change (prodQ (@nil Q)) with 1.
    apply QeqS_intro. lra.
  - change (dsne ((f, m) :: r))
      with (dsel r (f - m :: nil) nil ++ dselM r nil (m :: nil)).
    apply QeqS_intro.
    rewrite map_app.
    assert (Happ : sumQ (map e1term (dsel r (f - m :: nil) nil)
                         ++ map e1term (dselM r nil (m :: nil)))
                   == sumQ (map e1term (dsel r (f - m :: nil) nil))
                   + sumQ (map e1term (dselM r nil (m :: nil))))
      by (apply sumQ_app).
    assert (H12 : sumQ (map e1term (dsel r (f - m :: nil) nil))
                  + sumQ (map e1term (dselM r nil (m :: nil)))
                  == prodQ (map fst r) * prodQ (f - m :: nil) * prodQ nil
                  + (prodQ nil * prodQ (m :: nil)
                     * (prodQ (map fst r) - prodQ (map snd r)))).
    { eapply Qeq_trans.
      - apply qplus_compat_l. apply dsel_full_sum.
      - apply qplus_compat_r. apply dselM_nonempty_sum. }
    eapply Qeq_trans; [ | apply qplus_compat_r; symmetry; exact Happ ].
    eapply Qeq_trans; [ | apply qplus_compat_r; symmetry; exact H12 ].
    change (map fst ((f, m) :: r)) with (f :: map fst r).
    change (prodQ (f :: map fst r)) with (f * prodQ (map fst r)).
    change (map snd ((f, m) :: r)) with (m :: map snd r).
    change (prodQ (m :: map snd r)) with (m * prodQ (map snd r)).
    change (prodQ (f - m :: nil)) with ((f - m) * prodQ (@nil Q)).
    change (prodQ (m :: nil)) with (m * prodQ (@nil Q)).
    change (prodQ (@nil Q)) with 1.
    ring.
Defined.

Print Assumptions A08_E1_pointwise.
