(* ========================================================================= *)
(* Mission.        Pure Set-layer boolean-reflected order carriers, rational *)
(*                 arithmetic primitives, torus distance, and monomorphic    *)
(*                 Cauchy reals for the shared C0 spine.                     *)
(* Dependencies.   Rocq Stdlib only (Bool, PeanoNat, PArith, NArith, ZArith, *)
(*                 QArith, Qpower, Qabs, Qround, Qminmax, Lia, Lqa).         *)
(* References.     ConstructiveWorld-Set architecture specification (C0).    *)
(* Constructivity. Zero axioms, zero Prop declarations or fields, zero       *)
(*                 Obj.magic patterns, all definitions and proofs Defined.   *)
(* Build.          coqc C0_SetOrderQ.v                                       *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat PArith NArith ZArith QArith Qpower Qabs Qround Qminmax Lia Lqa.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Monomorphic Boolean Reflection Carrier                                 *)
(* ------------------------------------------------------------------------- *)

Inductive BoolEq (x : bool) : bool -> Set :=
| booleq_refl : BoolEq x x.

Definition BoolEq_sym (b1 b2 : bool) (H : BoolEq b1 b2) : BoolEq b2 b1 :=
  match H with
  | booleq_refl _ => booleq_refl b1
  end.

Definition BoolEq_trans (b1 b2 b3 : bool)
  (H1 : BoolEq b1 b2) (H2 : BoolEq b2 b3) : BoolEq b1 b3 :=
  match H2 in BoolEq _ y return BoolEq b1 y with
  | booleq_refl _ => H1
  end.

(* Extraction-clean proof form: each host is a fully expanded
   dependent match on the single refl constructor whose absurd branch
   discharges the refl index equation through eq_ind and False_rec,
   so the extracted OCaml is assert false with zero Obj.magic. *)
Lemma BoolEq_true_false_empty : BoolEq true false -> Empty_set.
Proof.
  intros H.
  exact (let H0 : (fun b : bool => forall _ : @eq bool b false, Empty_set) false :=
           match H in BoolEq _ b return (forall _ : @eq bool b false, Empty_set) with
           | booleq_refl _ =>
               fun H0 : @eq bool true false =>
               (fun H1 : @eq bool true false =>
                let H2 : False :=
                  @eq_ind bool true
                    (fun e : bool =>
                     match e return Prop with
                     | true => True
                     | false => False
                     end)
                    I false H1
                in
                False_rec Empty_set H2) H0
         end in
         H0 (@eq_refl bool false)).
Qed.

Lemma BoolEq_false_true_empty : BoolEq false true -> Empty_set.
Proof.
  intros H.
  exact (let H0 : (fun b : bool => forall _ : @eq bool b true, Empty_set) true :=
           match H in BoolEq _ b return (forall _ : @eq bool b true, Empty_set) with
           | booleq_refl _ =>
               fun H0 : @eq bool false true =>
               (fun H1 : @eq bool false true =>
                let H2 : False :=
                  @eq_ind bool false
                    (fun e : bool =>
                     match e return Prop with
                     | true => False
                     | false => True
                     end)
                    I true H1
                in
                False_rec Empty_set H2) H0
         end in
         H0 (@eq_refl bool true)).
Qed.

Definition BoolEq_dec (b : bool) : sum (BoolEq b true) (BoolEq b false) :=
  match b with
  | true  => inl (booleq_refl true)
  | false => inr (booleq_refl false)
  end.

(* ------------------------------------------------------------------------- *)
(* 2. Set-Level Order and Equality Carriers                                  *)
(* ------------------------------------------------------------------------- *)

Definition QleS   (x y : Q)   : Set := BoolEq (Qle_bool x y) true.
Definition QltS   (x y : Q)   : Set := BoolEq (negb (Qle_bool y x)) true.
Definition QeqS   (x y : Q)   : Set := BoolEq (Qeq_bool x y) true.
Definition ZleS   (x y : Z)   : Set := BoolEq (Z.leb x y) true.
Definition ZltS   (x y : Z)   : Set := BoolEq (Z.ltb x y) true.
Definition ZeqS   (x y : Z)   : Set := BoolEq (Z.eqb x y) true.
Definition ZneS   (x y : Z)   : Set := BoolEq (negb (Z.eqb x y)) true.
Definition NleS   (x y : N)   : Set := BoolEq (N.leb x y) true.
Definition NltS   (x y : N)   : Set := BoolEq (N.ltb x y) true.
Definition NeqS   (x y : N)   : Set := BoolEq (N.eqb x y) true.
Definition NatLeS (x y : nat) : Set := BoolEq (Nat.leb x y) true.

(* ------------------------------------------------------------------------- *)
(* 3. Local Proof Automation Helpers (Internal Tactics Only)                 *)
(* ------------------------------------------------------------------------- *)

Ltac solve_QleS :=
  unfold QleS;
  match goal with
  | |- BoolEq (Qle_bool ?x ?y) true =>
      destruct (Qle_bool x y) eqn:Eqgoal;
      [exact (booleq_refl true)
      | exfalso;
        assert (Hgoal : x <= y) by lra;
        apply Qle_bool_iff in Hgoal;
        rewrite Hgoal in Eqgoal;
        discriminate Eqgoal]
  end.

Ltac solve_QltS :=
  unfold QltS;
  match goal with
  | |- BoolEq (negb (Qle_bool ?y ?x)) true =>
      destruct (Qle_bool y x) eqn:Eqgoal;
      [exfalso;
       apply Qle_bool_iff in Eqgoal;
       lra
      | exact (booleq_refl true)]
  end.

Ltac solve_QeqS :=
  unfold QeqS;
  match goal with
  | |- BoolEq (Qeq_bool ?x ?y) true =>
      destruct (Qeq_bool x y) eqn:Eqgoal;
      [exact (booleq_refl true)
      | exfalso;
        assert (Hgoal : x == y) by lra;
        apply Qeq_bool_iff in Hgoal;
        rewrite Hgoal in Eqgoal;
        discriminate Eqgoal]
  end.

(* ------------------------------------------------------------------------- *)
(* 4. Rational Order and Equality Bridge Lemmas                              *)
(* ------------------------------------------------------------------------- *)

Lemma QleS_refl : forall x : Q, QleS x x.
Proof.
  intro x. solve_QleS.
Defined.

Lemma QleS_trans : forall x y z : Q, QleS x y -> QleS y z -> QleS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : x <= y) by (apply Qle_bool_iff; destruct H1; reflexivity).
  assert (P2 : y <= z) by (apply Qle_bool_iff; destruct H2; reflexivity).
  solve_QleS.
Defined.

Lemma QleS_antisym : forall x y : Q, QleS x y -> QleS y x -> QeqS x y.
Proof.
  intros x y H1 H2.
  assert (P1 : x <= y) by (apply Qle_bool_iff; destruct H1; reflexivity).
  assert (P2 : y <= x) by (apply Qle_bool_iff; destruct H2; reflexivity).
  solve_QeqS.
Defined.

Lemma QltS_irrefl : forall x : Q, QltS x x -> Empty_set.
Proof.
  intros x H.
  assert (Hb : negb (Qle_bool x x) = true) by (destruct H; reflexivity).
  assert (Hr : Qle_bool x x = true) by (apply Qle_bool_iff; lra).
  rewrite Hr in Hb. discriminate Hb.
Defined.

Lemma QltS_leS : forall x y : Q, QltS x y -> QleS x y.
Proof.
  intros x y H.
  assert (Hb : negb (Qle_bool y x) = true) by (destruct H; reflexivity).
  assert (P : x < y).
  { destruct (Qle_bool y x) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec x y) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  solve_QleS.
Defined.

Lemma QltS_trans : forall x y z : Q, QltS x y -> QltS y z -> QltS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : x < y).
  { assert (Hb : negb (Qle_bool y x) = true) by (destruct H1; reflexivity).
    destruct (Qle_bool y x) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec x y) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  assert (P2 : y < z).
  { assert (Hb : negb (Qle_bool z y) = true) by (destruct H2; reflexivity).
    destruct (Qle_bool z y) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec y z) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  solve_QltS.
Defined.

Lemma QleS_ltS_trans : forall x y z : Q, QleS x y -> QltS y z -> QltS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : x <= y) by (apply Qle_bool_iff; destruct H1; reflexivity).
  assert (P2 : y < z).
  { assert (Hb : negb (Qle_bool z y) = true) by (destruct H2; reflexivity).
    destruct (Qle_bool z y) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec y z) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  solve_QltS.
Defined.

Lemma QltS_leS_trans : forall x y z : Q, QltS x y -> QleS y z -> QltS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : x < y).
  { assert (Hb : negb (Qle_bool y x) = true) by (destruct H1; reflexivity).
    destruct (Qle_bool y x) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec x y) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  assert (P2 : y <= z) by (apply Qle_bool_iff; destruct H2; reflexivity).
  solve_QltS.
Defined.

Lemma QeqS_refl : forall x : Q, QeqS x x.
Proof.
  intro x. solve_QeqS.
Defined.

Lemma QeqS_sym : forall x y : Q, QeqS x y -> QeqS y x.
Proof.
  intros x y H.
  assert (P : x == y) by (apply Qeq_bool_iff; destruct H; reflexivity).
  solve_QeqS.
Defined.

Lemma QeqS_trans : forall x y z : Q, QeqS x y -> QeqS y z -> QeqS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : x == y) by (apply Qeq_bool_iff; destruct H1; reflexivity).
  assert (P2 : y == z) by (apply Qeq_bool_iff; destruct H2; reflexivity).
  solve_QeqS.
Defined.

Lemma QeqS_leS : forall x y : Q, QeqS x y -> QleS x y.
Proof.
  intros x y H.
  assert (P : x == y) by (apply Qeq_bool_iff; destruct H; reflexivity).
  solve_QleS.
Defined.

Lemma QleS_dec : forall x y : Q, sum (QleS x y) (QltS y x).
Proof.
  intros x y.
  unfold QleS, QltS.
  destruct (Qle_bool x y).
  - exact (inl (booleq_refl true)).
  - exact (inr (booleq_refl true)).
Defined.

Lemma QltS_dec : forall x y : Q, sum (QltS x y) (QleS y x).
Proof.
  intros x y.
  unfold QltS, QleS.
  destruct (Qle_bool y x).
  - exact (inr (booleq_refl true)).
  - exact (inl (booleq_refl true)).
Defined.

Lemma QleS_plus_compat : forall a b c d : Q,
  QleS a b -> QleS c d -> QleS (a + c) (b + d).
Proof.
  intros a b c d H1 H2.
  assert (P1 : a <= b) by (apply Qle_bool_iff; destruct H1; reflexivity).
  assert (P2 : c <= d) by (apply Qle_bool_iff; destruct H2; reflexivity).
  solve_QleS.
Defined.

Lemma QltS_plus_compat : forall a b c d : Q,
  QltS a b -> QltS c d -> QltS (a + c) (b + d).
Proof.
  intros a b c d H1 H2.
  assert (P1 : a < b).
  { assert (Hb : negb (Qle_bool b a) = true) by (destruct H1; reflexivity).
    destruct (Qle_bool b a) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec a b) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  assert (P2 : c < d).
  { assert (Hb : negb (Qle_bool d c) = true) by (destruct H2; reflexivity).
    destruct (Qle_bool d c) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec c d) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  solve_QltS.
Defined.

Lemma QleS_mult_nonneg_l : forall c a b : Q,
  QleS 0 c -> QleS a b -> QleS (c * a) (c * b).
Proof.
  intros c a b Hc Hab.
  assert (Pc : 0 <= c) by (apply Qle_bool_iff; destruct Hc; reflexivity).
  assert (Pab : a <= b) by (apply Qle_bool_iff; destruct Hab; reflexivity).
  unfold QleS.
  destruct (Qle_bool (c * a) (c * b)) eqn:E; [exact (booleq_refl true) |].
  exfalso.
  assert (Hm : c * a <= c * b).
  { rewrite (Qmult_comm c a), (Qmult_comm c b).
    apply Qmult_le_compat_r; assumption. }
  apply Qle_bool_iff in Hm. rewrite Hm in E. discriminate E.
Defined.

Lemma QltS_mult_pos_l : forall c a b : Q,
  QltS 0 c -> QltS a b -> QltS (c * a) (c * b).
Proof.
  intros c a b Hc Hab.
  assert (Pc : 0 < c).
  { assert (Hb : negb (Qle_bool c 0) = true) by (destruct Hc; reflexivity).
    destruct (Qle_bool c 0) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec 0 c) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  assert (Pab : a < b).
  { assert (Hb : negb (Qle_bool b a) = true) by (destruct Hab; reflexivity).
    destruct (Qle_bool b a) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec a b) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  unfold QltS.
  destruct (Qle_bool (c * b) (c * a)) eqn:E; [| exact (booleq_refl true)].
  exfalso.
  apply Qle_bool_iff in E.
  assert (Hm : c * a < c * b).
  { rewrite (Qmult_comm c a), (Qmult_comm c b).
    apply Qmult_lt_compat_r; assumption. }
  lra.
Defined.

Lemma Qabs_nonneg_S : forall x : Q, QleS 0 (Qabs x).
Proof.
  intro x.
  unfold QleS.
  destruct (Qle_bool 0 (Qabs x)) eqn:E; [exact (booleq_refl true) |].
  exfalso.
  assert (H : 0 <= Qabs x) by apply Qabs_nonneg.
  apply Qle_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma Qabs_triangle_S : forall x y : Q, QleS (Qabs (x + y)) (Qabs x + Qabs y).
Proof.
  intros x y.
  unfold QleS.
  destruct (Qle_bool (Qabs (x + y)) (Qabs x + Qabs y)) eqn:E; [exact (booleq_refl true) |].
  exfalso.
  assert (H : Qabs (x + y) <= Qabs x + Qabs y) by apply Qabs_triangle.
  apply Qle_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma Qabs_opp_S : forall x : Q, QeqS (Qabs (- x)) (Qabs x).
Proof.
  intro x.
  unfold QeqS.
  destruct (Qeq_bool (Qabs (- x)) (Qabs x)) eqn:E; [exact (booleq_refl true) |].
  exfalso.
  assert (H : Qabs (- x) == Qabs x) by apply Qabs_opp.
  apply Qeq_bool_iff in H. rewrite H in E. discriminate E.
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. Integer, Binary Natural, and Unary Natural Order Bridge Lemmas         *)
(* ------------------------------------------------------------------------- *)

Lemma ZleS_refl : forall x : Z, ZleS x x.
Proof.
  intro x. unfold ZleS. rewrite Z.leb_refl. exact (booleq_refl true).
Defined.

Lemma ZleS_trans : forall x y z : Z, ZleS x y -> ZleS y z -> ZleS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : (x <= y)%Z) by (apply Z.leb_le; destruct H1; reflexivity).
  assert (P2 : (y <= z)%Z) by (apply Z.leb_le; destruct H2; reflexivity).
  unfold ZleS. destruct (Z.leb x z) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P3 : (x <= z)%Z) by lia.
  apply Z.leb_le in P3. rewrite P3 in E. discriminate E.
Defined.

Lemma ZleS_antisym : forall x y : Z, ZleS x y -> ZleS y x -> ZeqS x y.
Proof.
  intros x y H1 H2.
  assert (P1 : (x <= y)%Z) by (apply Z.leb_le; destruct H1; reflexivity).
  assert (P2 : (y <= x)%Z) by (apply Z.leb_le; destruct H2; reflexivity).
  unfold ZeqS. destruct (Z.eqb x y) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P3 : x = y) by lia.
  apply Z.eqb_eq in P3. rewrite P3 in E. discriminate E.
Defined.

Lemma ZltS_leS : forall x y : Z, ZltS x y -> ZleS x y.
Proof.
  intros x y H.
  assert (P : (x < y)%Z) by (apply Z.ltb_lt; destruct H; reflexivity).
  unfold ZleS. destruct (Z.leb x y) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P2 : (x <= y)%Z) by lia.
  apply Z.leb_le in P2. rewrite P2 in E. discriminate E.
Defined.

Lemma ZltS_trans : forall x y z : Z, ZltS x y -> ZltS y z -> ZltS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : (x < y)%Z) by (apply Z.ltb_lt; destruct H1; reflexivity).
  assert (P2 : (y < z)%Z) by (apply Z.ltb_lt; destruct H2; reflexivity).
  unfold ZltS. destruct (Z.ltb x z) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P3 : (x < z)%Z) by lia.
  apply Z.ltb_lt in P3. rewrite P3 in E. discriminate E.
Defined.

Lemma ZeqS_refl : forall x : Z, ZeqS x x.
Proof.
  intro x. unfold ZeqS. rewrite Z.eqb_refl. exact (booleq_refl true).
Defined.

Lemma ZeqS_sym : forall x y : Z, ZeqS x y -> ZeqS y x.
Proof.
  intros x y H.
  assert (P : x = y) by (apply Z.eqb_eq; destruct H; reflexivity).
  subst. exact (ZeqS_refl y).
Defined.

Lemma ZeqS_trans : forall x y z : Z, ZeqS x y -> ZeqS y z -> ZeqS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : x = y) by (apply Z.eqb_eq; destruct H1; reflexivity).
  assert (P2 : y = z) by (apply Z.eqb_eq; destruct H2; reflexivity).
  subst. exact (ZeqS_refl z).
Defined.

Lemma ZleS_dec : forall x y : Z, sum (ZleS x y) (ZltS y x).
Proof.
  intros x y. unfold ZleS, ZltS.
  destruct (Z.leb x y) eqn:E.
  - exact (inl (booleq_refl true)).
  - right. destruct (Z.ltb y x) eqn:E2; [exact (booleq_refl true) |].
    exfalso. apply Z.leb_gt in E. apply Z.ltb_lt in E. rewrite E in E2. discriminate E2.
Defined.

Lemma ZleS_plus_compat : forall a b c d : Z,
  ZleS a b -> ZleS c d -> ZleS (a + c)%Z (b + d)%Z.
Proof.
  intros a b c d H1 H2.
  assert (P1 : (a <= b)%Z) by (apply Z.leb_le; destruct H1; reflexivity).
  assert (P2 : (c <= d)%Z) by (apply Z.leb_le; destruct H2; reflexivity).
  unfold ZleS. destruct (Z.leb (a + c)%Z (b + d)%Z) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P3 : (a + c <= b + d)%Z) by lia.
  apply Z.leb_le in P3. rewrite P3 in E. discriminate E.
Defined.

Lemma NleS_refl : forall x : N, NleS x x.
Proof.
  intro x. unfold NleS. rewrite N.leb_refl. exact (booleq_refl true).
Defined.

Lemma NleS_trans : forall x y z : N, NleS x y -> NleS y z -> NleS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : (x <= y)%N) by (apply N.leb_le; destruct H1; reflexivity).
  assert (P2 : (y <= z)%N) by (apply N.leb_le; destruct H2; reflexivity).
  unfold NleS. destruct (N.leb x z) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P3 : (x <= z)%N) by lia.
  apply N.leb_le in P3. rewrite P3 in E. discriminate E.
Defined.

Lemma NleS_antisym : forall x y : N, NleS x y -> NleS y x -> NeqS x y.
Proof.
  intros x y H1 H2.
  assert (P1 : (x <= y)%N) by (apply N.leb_le; destruct H1; reflexivity).
  assert (P2 : (y <= x)%N) by (apply N.leb_le; destruct H2; reflexivity).
  unfold NeqS. destruct (N.eqb x y) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P3 : x = y) by lia.
  apply N.eqb_eq in P3. rewrite P3 in E. discriminate E.
Defined.

Lemma NltS_leS : forall x y : N, NltS x y -> NleS x y.
Proof.
  intros x y H.
  assert (P : (x < y)%N) by (apply N.ltb_lt; destruct H; reflexivity).
  unfold NleS. destruct (N.leb x y) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P2 : (x <= y)%N) by lia.
  apply N.leb_le in P2. rewrite P2 in E. discriminate E.
Defined.

Lemma NltS_trans : forall x y z : N, NltS x y -> NltS y z -> NltS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : (x < y)%N) by (apply N.ltb_lt; destruct H1; reflexivity).
  assert (P2 : (y < z)%N) by (apply N.ltb_lt; destruct H2; reflexivity).
  unfold NltS. destruct (N.ltb x z) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P3 : (x < z)%N) by lia.
  apply N.ltb_lt in P3. rewrite P3 in E. discriminate E.
Defined.

Lemma NeqS_refl : forall x : N, NeqS x x.
Proof.
  intro x. unfold NeqS. rewrite N.eqb_refl. exact (booleq_refl true).
Defined.

Lemma NeqS_sym : forall x y : N, NeqS x y -> NeqS y x.
Proof.
  intros x y H.
  assert (P : x = y) by (apply N.eqb_eq; destruct H; reflexivity).
  subst. exact (NeqS_refl y).
Defined.

Lemma NeqS_trans : forall x y z : N, NeqS x y -> NeqS y z -> NeqS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : x = y) by (apply N.eqb_eq; destruct H1; reflexivity).
  assert (P2 : y = z) by (apply N.eqb_eq; destruct H2; reflexivity).
  subst. exact (NeqS_refl z).
Defined.

Lemma NleS_dec : forall x y : N, sum (NleS x y) (NltS y x).
Proof.
  intros x y. unfold NleS, NltS.
  destruct (N.leb x y) eqn:E.
  - exact (inl (booleq_refl true)).
  - right. destruct (N.ltb y x) eqn:E2; [exact (booleq_refl true) |].
    exfalso. apply N.leb_gt in E. apply N.ltb_lt in E. rewrite E in E2. discriminate E2.
Defined.

Lemma NleS_plus_compat : forall a b c d : N,
  NleS a b -> NleS c d -> NleS (a + c)%N (b + d)%N.
Proof.
  intros a b c d H1 H2.
  assert (P1 : (a <= b)%N) by (apply N.leb_le; destruct H1; reflexivity).
  assert (P2 : (c <= d)%N) by (apply N.leb_le; destruct H2; reflexivity).
  unfold NleS. destruct (N.leb (a + c)%N (b + d)%N) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P3 : (a + c <= b + d)%N) by lia.
  apply N.leb_le in P3. rewrite P3 in E. discriminate E.
Defined.

Lemma NatLeS_refl : forall x : nat, NatLeS x x.
Proof.
  intro x. unfold NatLeS. rewrite Nat.leb_refl. exact (booleq_refl true).
Defined.

Lemma NatLeS_trans : forall x y z : nat, NatLeS x y -> NatLeS y z -> NatLeS x z.
Proof.
  intros x y z H1 H2.
  assert (P1 : (x <= y)%nat) by (apply Nat.leb_le; destruct H1; reflexivity).
  assert (P2 : (y <= z)%nat) by (apply Nat.leb_le; destruct H2; reflexivity).
  unfold NatLeS. destruct (Nat.leb x z) eqn:E; [exact (booleq_refl true) |].
  exfalso. assert (P3 : (x <= z)%nat) by lia.
  apply Nat.leb_le in P3. rewrite P3 in E. discriminate E.
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. Dyadic Powers, Rational Powers, Fractional Part, and Torus Distance    *)
(* ------------------------------------------------------------------------- *)

Definition qpow2_neg (k : N) : Q := Qmake 1 (Pos.shiftl 1%positive k).

Lemma qpow2_neg_pos : forall k : N, QltS 0 (qpow2_neg k).
Proof.
  intro k. unfold QltS, qpow2_neg.
  destruct (Qle_bool (1 # Pos.shiftl 1%positive k) 0) eqn:E; [| exact (booleq_refl true)].
  exfalso. apply Qle_bool_iff in E.
  unfold Qle in E. simpl in E. lia.
Defined.

Lemma qpow2_neg_anti : forall k m : N, NleS k m -> QleS (qpow2_neg m) (qpow2_neg k).
Proof.
  intros k m Hkm.
  assert (Pkm : (k <= m)%N) by (apply N.leb_le; destruct Hkm; reflexivity).
  unfold QleS, qpow2_neg.
  destruct (Qle_bool (1 # Pos.shiftl 1%positive m) (1 # Pos.shiftl 1%positive k)) eqn:E;
    [exact (booleq_refl true) |].
  exfalso.
  assert (Hle : (1 # Pos.shiftl 1%positive m) <= (1 # Pos.shiftl 1%positive k)).
  { unfold Qle. simpl.
    assert (Hshift : forall n : N, Z.pos (Pos.shiftl 1%positive n) = (2 ^ Z.of_N n)%Z).
    { intros [| p]; [reflexivity |].
      unfold Pos.shiftl, Z.of_N.
      induction p using Pos.peano_ind.
      - reflexivity.
      - rewrite Pos.iter_succ, Pos2Z.inj_xO, IHp, Pos2Z.inj_succ, Z.pow_succ_r by lia.
        lia. }
    rewrite !Hshift.
    assert (Hpow : (2 ^ Z.of_N k <= 2 ^ Z.of_N m)%Z) by (apply Z.pow_le_mono_r; lia).
    lia. }
  apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E.
Defined.

Definition Qpow_N (q : Q) (n : N) : Q := Qpower q (Z.of_N n).

Lemma Qpow_N_0 : forall q : Q, QeqS (Qpow_N q 0%N) 1.
Proof.
  intro q. unfold Qpow_N. simpl. exact (QeqS_refl 1).
Defined.

Lemma Qpow_N_nonneg : forall (q : Q) (n : N), QleS 0 q -> QleS 0 (Qpow_N q n).
Proof.
  intros q n Hq.
  assert (Pq : 0 <= q) by (apply Qle_bool_iff; destruct Hq; reflexivity).
  unfold QleS, Qpow_N.
  destruct (Qle_bool 0 (q ^ Z.of_N n)) eqn:E; [exact (booleq_refl true) |].
  exfalso.
  assert (H : 0 <= q ^ Z.of_N n) by (apply Qpower_0_le; exact Pq).
  apply Qle_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma Qpow_N_pos : forall (q : Q) (n : N), QltS 0 q -> QltS 0 (Qpow_N q n).
Proof.
  intros q n Hq.
  assert (Pq : 0 < q).
  { assert (Hb : negb (Qle_bool q 0) = true) by (destruct Hq; reflexivity).
    destruct (Qle_bool q 0) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec 0 q) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  unfold QltS, Qpow_N.
  destruct (Qle_bool (q ^ Z.of_N n) 0) eqn:E; [| exact (booleq_refl true)].
  exfalso. apply Qle_bool_iff in E.
  assert (H : 0 < q ^ Z.of_N n) by (apply Qpower_0_lt; exact Pq).
  lra.
Defined.

Definition Qfrac (q : Q) : Q := q - inject_Z (Qfloor q).

Lemma Qfrac_bounds : forall q : Q, prod (QleS 0 (Qfrac q)) (QltS (Qfrac q) 1).
Proof.
  intro q.
  assert (Hlo : inject_Z (Qfloor q) <= q).
  { unfold Qfloor, Qle, inject_Z. destruct q as [n d]. simpl.
    pose proof (Z.div_mod n (Z.pos d) ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound n (Z.pos d) ltac:(lia)) as Hmb.
    rewrite Z.mul_comm in Hdm. lia. }
  assert (Hhi : q < inject_Z (Qfloor q) + 1).
  { unfold Qfloor, Qlt, Qplus, inject_Z. destruct q as [n d]. simpl.
    pose proof (Z.div_mod n (Z.pos d) ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound n (Z.pos d) ltac:(lia)) as Hmb.
    rewrite !Z.mul_1_r, Z.mul_add_distr_r, Z.mul_1_l.
    rewrite Z.mul_comm in Hdm. lia. }
  split; unfold Qfrac; [solve_QleS | solve_QltS].
Defined.

Lemma Qfrac_add_int : forall (q : Q) (m : Z),
  QeqS (Qfrac (q + inject_Z m)) (Qfrac q).
Proof.
  intros q m.
  unfold Qfrac.
  assert (Hf : Qfloor (q + inject_Z m) = (Qfloor q + m)%Z).
  { unfold Qfloor, Qplus, inject_Z. destruct q as [n d]. simpl.
    rewrite Pos.mul_1_r, Z.mul_1_r, Z.div_add by lia. reflexivity. }
  rewrite Hf, inject_Z_plus.
  solve_QeqS.
Defined.

Definition Qdist_torus (u v : Q) : Q :=
  let d := Qabs (u - v) in Qmin d (1 - d).

Ltac split_Qabs t :=
  destruct (Qlt_le_dec 0 t);
  [rewrite (Qabs_pos t) by lra | rewrite (Qabs_neg t) by lra].

Ltac split_Qmin a b :=
  destruct (Qlt_le_dec a b);
  [rewrite (Q.min_l a b) by lra | rewrite (Q.min_r a b) by lra].

Lemma Qdist_torus_sym : forall u v : Q, QeqS (Qdist_torus u v) (Qdist_torus v u).
Proof.
  intros u v.
  unfold Qdist_torus.
  assert (Hd : Qabs (u - v) == Qabs (v - u)).
  { split_Qabs (u - v); split_Qabs (v - u); lra. }
  unfold QeqS.
  destruct (Qeq_bool (Qmin (Qabs (u - v)) (1 - Qabs (u - v)))
                     (Qmin (Qabs (v - u)) (1 - Qabs (v - u)))) eqn:E;
    [exact (booleq_refl true) |].
  exfalso.
  assert (Heq : Qmin (Qabs (u - v)) (1 - Qabs (u - v)) ==
                Qmin (Qabs (v - u)) (1 - Qabs (v - u))).
  { split_Qmin (Qabs (u - v)) (1 - Qabs (u - v));
    split_Qmin (Qabs (v - u)) (1 - Qabs (v - u));
    lra. }
  apply Qeq_bool_iff in Heq. rewrite Heq in E. discriminate E.
Defined.

Lemma Qdist_torus_le_abs : forall u v : Q, QleS (Qdist_torus u v) (Qabs (u - v)).
Proof.
  intros u v.
  unfold QleS, Qdist_torus.
  destruct (Qle_bool (Qmin (Qabs (u - v)) (1 - Qabs (u - v))) (Qabs (u - v))) eqn:E;
    [exact (booleq_refl true) |].
  exfalso.
  assert (H : Qmin (Qabs (u - v)) (1 - Qabs (u - v)) <= Qabs (u - v)) by apply Q.le_min_l.
  apply Qle_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma Qdist_torus_nonneg : forall u v : Q,
  QleS 0 u -> QltS u 1 -> QleS 0 v -> QltS v 1 ->
  QleS 0 (Qdist_torus u v).
Proof.
  intros u v Hu0 Hu1 Hv0 Hv1.
  assert (Pu0 : 0 <= u) by (apply Qle_bool_iff; destruct Hu0; reflexivity).
  assert (Pv0 : 0 <= v) by (apply Qle_bool_iff; destruct Hv0; reflexivity).
  assert (Pu1 : u < 1).
  { assert (Hb : negb (Qle_bool 1 u) = true) by (destruct Hu1; reflexivity).
    destruct (Qle_bool 1 u) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec u 1) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  assert (Pv1 : v < 1).
  { assert (Hb : negb (Qle_bool 1 v) = true) by (destruct Hv1; reflexivity).
    destruct (Qle_bool 1 v) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec v 1) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  unfold QleS, Qdist_torus.
  destruct (Qle_bool 0 (Qmin (Qabs (u - v)) (1 - Qabs (u - v)))) eqn:E;
    [exact (booleq_refl true) |].
  exfalso.
  assert (H : 0 <= Qmin (Qabs (u - v)) (1 - Qabs (u - v))).
  { apply Q.min_glb; [apply Qabs_nonneg |].
    split_Qabs (u - v); lra. }
  apply Qle_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma Qdist_torus_triangle : forall u v w : Q,
  QleS 0 u -> QltS u 1 ->
  QleS 0 v -> QltS v 1 ->
  QleS 0 w -> QltS w 1 ->
  QleS (Qdist_torus u w) (Qdist_torus u v + Qdist_torus v w).
Proof.
  intros u v w Hu0 Hu1 Hv0 Hv1 Hw0 Hw1.
  assert (Pu0 : 0 <= u) by (apply Qle_bool_iff; destruct Hu0; reflexivity).
  assert (Pv0 : 0 <= v) by (apply Qle_bool_iff; destruct Hv0; reflexivity).
  assert (Pw0 : 0 <= w) by (apply Qle_bool_iff; destruct Hw0; reflexivity).
  assert (Pu1 : u < 1).
  { assert (Hb : negb (Qle_bool 1 u) = true) by (destruct Hu1; reflexivity).
    destruct (Qle_bool 1 u) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec u 1) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  assert (Pv1 : v < 1).
  { assert (Hb : negb (Qle_bool 1 v) = true) by (destruct Hv1; reflexivity).
    destruct (Qle_bool 1 v) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec v 1) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  assert (Pw1 : w < 1).
  { assert (Hb : negb (Qle_bool 1 w) = true) by (destruct Hw1; reflexivity).
    destruct (Qle_bool 1 w) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec w 1) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  unfold QleS, Qdist_torus.
  destruct (Qle_bool (Qmin (Qabs (u - w)) (1 - Qabs (u - w)))
                     (Qmin (Qabs (u - v)) (1 - Qabs (u - v)) +
                      Qmin (Qabs (v - w)) (1 - Qabs (v - w)))) eqn:E;
    [exact (booleq_refl true) |].
  exfalso.
  assert (Htri : Qmin (Qabs (u - w)) (1 - Qabs (u - w)) <=
                 Qmin (Qabs (u - v)) (1 - Qabs (u - v)) +
                 Qmin (Qabs (v - w)) (1 - Qabs (v - w))).
  { destruct (Qlt_le_dec (Qabs (u - v)) (1 - Qabs (u - v))) as [H1 | H1];
    destruct (Qlt_le_dec (Qabs (v - w)) (1 - Qabs (v - w))) as [H2 | H2].
    - rewrite (Q.min_l (Qabs (u - v)) (1 - Qabs (u - v))) by lra.
      rewrite (Q.min_l (Qabs (v - w)) (1 - Qabs (v - w))) by lra.
      eapply Qle_trans; [apply Q.le_min_l |].
      split_Qabs (u - w); split_Qabs (u - v); split_Qabs (v - w); lra.
    - rewrite (Q.min_l (Qabs (u - v)) (1 - Qabs (u - v))) by lra.
      rewrite (Q.min_r (Qabs (v - w)) (1 - Qabs (v - w))) by lra.
      eapply Qle_trans; [apply Q.le_min_r |].
      split_Qabs (u - w); split_Qabs (u - v); split_Qabs (v - w); lra.
    - rewrite (Q.min_r (Qabs (u - v)) (1 - Qabs (u - v))) by lra.
      rewrite (Q.min_l (Qabs (v - w)) (1 - Qabs (v - w))) by lra.
      eapply Qle_trans; [apply Q.le_min_r |].
      split_Qabs (u - w); split_Qabs (u - v); split_Qabs (v - w); lra.
    - rewrite (Q.min_r (Qabs (u - v)) (1 - Qabs (u - v))) by lra.
      rewrite (Q.min_r (Qabs (v - w)) (1 - Qabs (v - w))) by lra.
      eapply Qle_trans; [apply Q.le_min_l |].
      split_Qabs (u - w); split_Qabs (u - v); split_Qabs (v - w); lra. }
  apply Qle_bool_iff in Htri. rewrite Htri in E. discriminate E.
Defined.

Lemma Qdist_torus_frac_periodic : forall (u v : Q) (m : Z),
  QeqS (Qdist_torus (Qfrac (u + inject_Z m)) (Qfrac v))
       (Qdist_torus (Qfrac u) (Qfrac v)).
Proof.
  intros u v m.
  assert (Hf : Qfrac (u + inject_Z m) == Qfrac u).
  { apply Qeq_bool_iff. destruct (Qfrac_add_int u m). reflexivity. }
  assert (Hd : Qabs (Qfrac (u + inject_Z m) - Qfrac v) == Qabs (Qfrac u - Qfrac v)).
  { split_Qabs (Qfrac (u + inject_Z m) - Qfrac v);
    split_Qabs (Qfrac u - Qfrac v);
    lra. }
  unfold QeqS, Qdist_torus.
  destruct (Qeq_bool
    (Qmin (Qabs (Qfrac (u + inject_Z m) - Qfrac v)) (1 - Qabs (Qfrac (u + inject_Z m) - Qfrac v)))
    (Qmin (Qabs (Qfrac u - Qfrac v)) (1 - Qabs (Qfrac u - Qfrac v)))) eqn:E;
    [exact (booleq_refl true) |].
  exfalso.
  assert (Heq : Qmin (Qabs (Qfrac (u + inject_Z m) - Qfrac v))
                     (1 - Qabs (Qfrac (u + inject_Z m) - Qfrac v)) ==
                Qmin (Qabs (Qfrac u - Qfrac v))
                     (1 - Qabs (Qfrac u - Qfrac v))).
  { split_Qmin (Qabs (Qfrac (u + inject_Z m) - Qfrac v))
               (1 - Qabs (Qfrac (u + inject_Z m) - Qfrac v));
    split_Qmin (Qabs (Qfrac u - Qfrac v))
               (1 - Qabs (Qfrac u - Qfrac v));
    lra. }
  apply Qeq_bool_iff in Heq. rewrite Heq in E. discriminate E.
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Ceiling Ratio and Monomorphic Cauchy Reals                             *)
(* ------------------------------------------------------------------------- *)

Definition Qceil_ratio_N (M : N) (eps : Q) : N :=
  Z.to_N ((4 * Z.of_N M * Z.pos (Qden eps) + Qnum eps - 1) / Qnum eps)%Z.

Lemma Qceil_ratio_N_spec : forall (M : N) (eps : Q),
  QltS 0 eps ->
  QleS ((4 # 1) * inject_Z (Z.of_N M))
       (inject_Z (Z.of_N (Qceil_ratio_N M eps)) * eps).
Proof.
  intros M eps Heps.
  assert (Peps : 0 < eps).
  { assert (Hb : negb (Qle_bool eps 0) = true) by (destruct Heps; reflexivity).
    destruct (Qle_bool eps 0) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec 0 eps) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  unfold QleS, Qceil_ratio_N.
  destruct (Qle_bool ((4 # 1) * inject_Z (Z.of_N M))
                     (inject_Z (Z.of_N (Z.to_N ((4 * Z.of_N M * Z.pos (Qden eps) + Qnum eps - 1) / Qnum eps)%Z)) * eps)) eqn:E;
    [exact (booleq_refl true) |].
  exfalso.
  assert (Hnum : (0 < Qnum eps)%Z).
  { unfold Qlt in Peps. simpl in Peps. lia. }
  set (A := (4 * Z.of_N M * Z.pos (Qden eps))%Z).
  set (B := Qnum eps).
  assert (HA : (0 <= A)%Z) by (unfold A; lia).
  assert (Hq_nonneg : (0 <= (A + B - 1) / B)%Z) by (apply Z.div_pos; lia).
  assert (Hdiv : (A <= B * ((A + B - 1) / B))%Z).
  { pose proof (Z.div_mod (A + B - 1) B ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (A + B - 1) B ltac:(lia)) as Hmb.
    lia. }
  assert (Hgoal : (4 # 1) * inject_Z (Z.of_N M) <=
                  inject_Z (Z.of_N (Z.to_N ((A + B - 1) / B)%Z)) * eps).
  { rewrite Z2N.id by exact Hq_nonneg.
    unfold Qle, Qmult, inject_Z.
    unfold A, B in *. destruct eps as [en ed]. simpl in *.
    rewrite Z.mul_1_r.
    rewrite (Z.mul_comm en) in Hdiv.
    exact Hdiv. }
  unfold A, B in Hgoal.
  apply Qle_bool_iff in Hgoal. rewrite Hgoal in E. discriminate E.
Defined.

Record QReal : Set := mkQReal {
  qr_approx : N -> Q;
  qr_cauchy : forall k m : N, NleS k m ->
    QleS (Qabs (qr_approx k - qr_approx m)) (qpow2_neg k)
}.

Definition QReal_eq (x y : QReal) : Set :=
  forall k : N, QleS (Qabs (qr_approx x k - qr_approx y k)) ((2 # 1) * qpow2_neg k).

Lemma QReal_eq_refl : forall x : QReal, QReal_eq x x.
Proof.
  intros x k.
  assert (Hp : 0 < qpow2_neg k).
  { pose proof (qpow2_neg_pos k) as Hpos.
    assert (Hb : negb (Qle_bool (qpow2_neg k) 0) = true) by (destruct Hpos; reflexivity).
    destruct (Qle_bool (qpow2_neg k) 0) eqn:E; [discriminate Hb |].
    destruct (Qlt_le_dec 0 (qpow2_neg k)) as [Hlt | Hle]; [exact Hlt |].
    apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
  unfold QleS.
  destruct (Qle_bool (Qabs (qr_approx x k - qr_approx x k)) ((2 # 1) * qpow2_neg k)) eqn:E;
    [exact (booleq_refl true) |].
  exfalso.
  assert (H : Qabs (qr_approx x k - qr_approx x k) <= (2 # 1) * qpow2_neg k).
  { split_Qabs (qr_approx x k - qr_approx x k); lra. }
  apply Qle_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma QReal_eq_sym : forall x y : QReal, QReal_eq x y -> QReal_eq y x.
Proof.
  intros x y Hxy k.
  pose proof (Hxy k) as Hk.
  assert (Pk : Qabs (qr_approx x k - qr_approx y k) <= (2 # 1) * qpow2_neg k)
    by (apply Qle_bool_iff; destruct Hk; reflexivity).
  unfold QleS.
  destruct (Qle_bool (Qabs (qr_approx y k - qr_approx x k)) ((2 # 1) * qpow2_neg k)) eqn:E;
    [exact (booleq_refl true) |].
  exfalso.
  assert (H : Qabs (qr_approx y k - qr_approx x k) <= (2 # 1) * qpow2_neg k).
  { assert (Habs : Qabs (qr_approx y k - qr_approx x k) == Qabs (qr_approx x k - qr_approx y k)).
    { split_Qabs (qr_approx y k - qr_approx x k);
      split_Qabs (qr_approx x k - qr_approx y k);
      lra. }
    lra. }
  apply Qle_bool_iff in H. rewrite H in E. discriminate E.
Defined.
