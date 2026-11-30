(* ========================================================================= *)
(* Module   : cf_bridge                                                     *)
(* Mission. Continued-fraction bridge for periodic quadratic surds.  For a  *)
(*    period list l = a_1..a_T, the step (x,y) -> (a*x+y, x) of             *)
(*    T(a) = (a,1;1,0) composes into a block matrix M(l) with entries       *)
(*    cfA/cfB/cfC/cfD; the denominator stream cfq (seed (1,0)) gives        *)
(*    cfC l = q_{T-1}; determinant cfA*cfD - cfB*cfC = (-1)^T (powneg1      *)
(*    (length l)).  cf_bridge_even/odd: with member seeds (x0,1),(1,0)      *)
(*    (core G0 = -1), the row-2 adjacent determinant equals cfC (det = 1)   *)
(*    resp. cfC*(-1)^n (det = -1), via sc_row2_general(_alt).  Spectrum     *)
(*    layer: 27 discriminants D in [7,60], two instances each -- the        *)
(*    row-2 bridge instance (determinant by the parity form) and the        *)
(*    denominator pin cfC l = B (Z.eqb identity).                           *)
(* Dependencies. S01_BaseRing (Id, id_refl); pell_family (Id_eq, eq_Id);    *)
(*    fib_machine (powneg1, powneg1_S); sharp_const (ZeqT, gy,              *)
(*    sc_row2_general, sc_row2_general_alt); Stdlib ZArith, List.           *)
(* References. ConstructiveWorld-Main cf_bridge.v (names kept; Prop equality *)
(*    faces recast on the Set identity Id); sharp_const.v sc_row2_general   *)
(*    and _alt (consumed bridge, ZeqT det premises); NsepBudgetVerify.v     *)
(*    (header and audit layout).                                            *)
(* Constructivity. Statement faces are Set-carried only: equalities via Id, *)
(*    predicates via ZeqT := Id (Z.eqb a b) true (the QeqT-family form on   *)
(*    Z); no Prop statement on any named face, no sigT nesting (no          *)
(*    Qlt-carried witness faces arise).  Definitions transparent            *)
(*    (Fixpoint/Definition); Qed closes only pure-Prop proof bodies of      *)
(*    Set-carried statements (pell_family/sharp_const precedent);           *)
(*    vm_compute confined to the closed numeric pins; zero axioms.          *)
(* Build. rocq c -native-compiler no -q -Q <live root> "" cf_bridge.v       *)
(* ========================================================================= *)

Require Import S01_BaseRing (Id, id_refl).
Require Import pell_family.
Require Import fib_machine.
Require Import sharp_const.
From Stdlib Require Import ZArith.ZArith List.
Import ListNotations.
Open Scope Z_scope.

(* ============================================================ *)
(* Section C. CF construction layer: one full period action, the      *)
(* denominator stream, and the four block-matrix entries.             *)
(* ============================================================ *)

(* cf1: one full period of the partial-quotient list l = a_1..a_T,
   read as the stepwise action of T(a) = (a,1;1,0), the step being
   (x,y) -> (a*x+y, x). *)
Fixpoint cf1 (l : list Z) (x y : Z) : Z * Z :=
  match l with
  | [] => (x, y)
  | a :: l' => cf1 l' (a * x + y) x
  end.

(* cfqa/cfq: the same fold, read off as a denominator stream with the
   seed (q_0, q_{-1}) = (1, 0); the step is (q, q') -> (a*q + q', q). *)
Fixpoint cfqa (l : list Z) (acc : Z * Z) : Z * Z :=
  match l with
  | [] => acc
  | a :: l' => cfqa l' ((a * fst acc + snd acc)%Z, fst acc)
  end.

Definition cfq (l : list Z) : Z * Z := cfqa l (1%Z, 0%Z).

(* The four block entries: the base images of (1,0) and (0,1) under
   cf1, i.e. the columns of M(l).  cfC is the (2,1) entry, the slot
   that carries the sharpness denominator q_{T-1}. *)
Definition cfA (l : list Z) : Z := fst (cf1 l 1 0).
Definition cfB (l : list Z) : Z := fst (cf1 l 0 1).
Definition cfC (l : list Z) : Z := snd (cf1 l 1 0).
Definition cfD (l : list Z) : Z := snd (cf1 l 0 1).

Lemma cf1_cons1 : forall (a : Z) (l : list Z) (x y : Z),
  Id (cf1 (a :: l) x y) (cf1 l (a * x + y) x).
Proof. intros a l x y. apply id_refl. Qed.

(* Linearity: cf1 l (x,y) = M(l) applied to (x,y) -- the general
   matrix-power induction on the period list. *)
Theorem cf1_lin : forall (l : list Z) (x y : Z),
  Id (cf1 l x y)
     ((cfA l * x + cfB l * y)%Z, (cfC l * x + cfD l * y)%Z).
Proof.
  induction l as [|a l IH]; intros x y.
  - apply eq_Id. unfold cfA, cfB, cfC, cfD. cbn [cf1 fst snd]. f_equal; ring.
  - assert (HA : Id (cfA (a :: l)) (a * cfA l + cfB l)%Z).
    { apply eq_Id. unfold cfA at 1.
      rewrite (Id_eq _ _ (cf1_cons1 a l 1%Z 0%Z)),
              (Id_eq _ _ (IH (a * 1 + 0)%Z 1%Z)).
      cbn [fst]. ring. }
    assert (HB : Id (cfB (a :: l)) (cfA l)%Z).
    { apply eq_Id. unfold cfB at 1.
      rewrite (Id_eq _ _ (cf1_cons1 a l 0%Z 1%Z)),
              (Id_eq _ _ (IH (a * 0 + 1)%Z 0%Z)).
      cbn [fst]. ring. }
    assert (HC : Id (cfC (a :: l)) (a * cfC l + cfD l)%Z).
    { apply eq_Id. unfold cfC at 1.
      rewrite (Id_eq _ _ (cf1_cons1 a l 1%Z 0%Z)),
              (Id_eq _ _ (IH (a * 1 + 0)%Z 1%Z)).
      cbn [snd]. ring. }
    assert (HD : Id (cfD (a :: l)) (cfC l)%Z).
    { apply eq_Id. unfold cfD at 1.
      rewrite (Id_eq _ _ (cf1_cons1 a l 0%Z 1%Z)),
              (Id_eq _ _ (IH (a * 0 + 1)%Z 0%Z)).
      cbn [snd]. ring. }
    apply eq_Id.
    rewrite (Id_eq _ _ (cf1_cons1 a l x y)), (Id_eq _ _ (IH (a * x + y)%Z x)),
            (Id_eq _ _ HA), (Id_eq _ _ HB), (Id_eq _ _ HC), (Id_eq _ _ HD).
    f_equal; ring.
Qed.

(* The four one-step block recursions: prepending a partial quotient a
   evolves the entries by M(a::l) = M(l) * T(a). *)
Lemma cfA_cons : forall (a : Z) (l : list Z),
  Id (cfA (a :: l)) (a * cfA l + cfB l)%Z.
Proof. intros a l. apply eq_Id. unfold cfA at 1.
  rewrite (Id_eq _ _ (cf1_cons1 a l 1%Z 0%Z)),
          (Id_eq _ _ (cf1_lin l (a * 1 + 0)%Z 1%Z)).
  cbn [fst]. ring. Qed.

Lemma cfB_cons : forall (a : Z) (l : list Z),
  Id (cfB (a :: l)) (cfA l)%Z.
Proof. intros a l. apply eq_Id. unfold cfB at 1.
  rewrite (Id_eq _ _ (cf1_cons1 a l 0%Z 1%Z)),
          (Id_eq _ _ (cf1_lin l (a * 0 + 1)%Z 0%Z)).
  cbn [fst]. ring. Qed.

Lemma cfC_cons : forall (a : Z) (l : list Z),
  Id (cfC (a :: l)) (a * cfC l + cfD l)%Z.
Proof. intros a l. apply eq_Id. unfold cfC at 1.
  rewrite (Id_eq _ _ (cf1_cons1 a l 1%Z 0%Z)),
          (Id_eq _ _ (cf1_lin l (a * 1 + 0)%Z 1%Z)).
  cbn [snd]. ring. Qed.

Lemma cfD_cons : forall (a : Z) (l : list Z),
  Id (cfD (a :: l)) (cfC l)%Z.
Proof. intros a l. apply eq_Id. unfold cfD at 1.
  rewrite (Id_eq _ _ (cf1_cons1 a l 0%Z 1%Z)),
          (Id_eq _ _ (cf1_lin l (a * 0 + 1)%Z 0%Z)).
  cbn [snd]. ring. Qed.

(* Determinant = (-1)^T: det T(a) = -1 multiplied along the period. *)
Theorem cf_det : forall l : list Z,
  Id (cfA l * cfD l - cfB l * cfC l) (powneg1 (length l)).
Proof.
  induction l as [|a l IH].
  - apply eq_Id. unfold cfA, cfB, cfC, cfD.
    cbn [cf1 fst snd length powneg1]. ring.
  - cbn [length]. apply eq_Id.
    rewrite (Id_eq _ _ (cfA_cons a l)), (Id_eq _ _ (cfB_cons a l)),
            (Id_eq _ _ (cfC_cons a l)), (Id_eq _ _ (cfD_cons a l)),
            (Id_eq _ _ (powneg1_S (length l))), <- (Id_eq _ _ IH).
    ring.
Qed.

(* cf1 and the denominator fold agree (one semantics, two readings). *)
Lemma cf1_cfqa : forall (l : list Z) (x y : Z), Id (cf1 l x y) (cfqa l (x, y)).
Proof.
  induction l as [|a l IH]; intros x y.
  - apply id_refl.
  - apply eq_Id. cbn [cf1 cfqa fst snd].
    rewrite (Id_eq _ _ (IH (a * x + y)%Z x)). reflexivity.
Qed.

(* Main bridge: cfC = q_{T-1}, the second component of the denominator
   stream (the denominator of the first member of the period). *)
Theorem cfC_q : forall l : list Z, Id (cfC l) (snd (cfq l)).
Proof.
  intro l. unfold cfC, cfq.
  apply eq_Id. rewrite (Id_eq _ _ (cf1_cfqa l 1%Z 0%Z)). reflexivity.
Qed.

(* Class-level checks: T = 1 gives cfC = 1; T = 2 gives cfC = a_1. *)
Lemma cf_agree_T1 : forall a : Z, Id (cfC [a]) 1%Z.
Proof. intro a. apply id_refl. Qed.

Lemma cf_agree_T2 : forall a1 a2 : Z, Id (cfC [a1; a2]) a1.
Proof. intros a1 a2. apply eq_Id. unfold cfC. cbn [cf1 snd]. ring. Qed.

(* ============================================================ *)
(* Section S. Bridge theorems: the row-2 adjacent determinant of the  *)
(* member streams equals the block entry cfC -- constant in the       *)
(* det = +1 case, alternating cfC * (-1)^n in the det = -1 case.      *)
(* Member seeds (x0, 1) and (1, 0); the determinant premise enters    *)
(* through the decidable ZeqT face, mirroring sc_row2_general(_alt).  *)
(* ============================================================ *)

Theorem cf_bridge_even : forall (l : list Z) (x0 : Z) (n : nat),
  ZeqT (cfA l * cfD l - cfB l * cfC l) 1%Z ->
  Id (gy (cfA l) (cfB l) (cfC l) (cfD l) x0 1 n
      * gy (cfA l) (cfB l) (cfC l) (cfD l) 1 0 (S n)
      - gy (cfA l) (cfB l) (cfC l) (cfD l) x0 1 (S n)
      * gy (cfA l) (cfB l) (cfC l) (cfD l) 1 0 n)
     (cfC l)%Z.
Proof.
  intros l x0 n Hdet.
  pose proof (sc_row2_general (cfA l) (cfB l) (cfC l) (cfD l) x0 1 1 0 n Hdet) as H.
  apply eq_Id. rewrite (Id_eq _ _ H). ring.
Qed.

Theorem cf_bridge_odd : forall (l : list Z) (x0 : Z) (n : nat),
  ZeqT (cfA l * cfD l - cfB l * cfC l) (-1)%Z ->
  Id (gy (cfA l) (cfB l) (cfC l) (cfD l) x0 1 n
      * gy (cfA l) (cfB l) (cfC l) (cfD l) 1 0 (S n)
      - gy (cfA l) (cfB l) (cfC l) (cfD l) x0 1 (S n)
      * gy (cfA l) (cfB l) (cfC l) (cfD l) 1 0 n)
     (cfC l * powneg1 n)%Z.
Proof.
  intros l x0 n Hdet.
  pose proof (sc_row2_general_alt (cfA l) (cfB l) (cfC l) (cfD l) x0 1 1 0 n Hdet) as H.
  apply eq_Id. rewrite (Id_eq _ _ H). ring.
Qed.

(* ============================================================ *)
(* Section R. Spectrum recovery instances: 27 discriminants D in      *)
(* [7,60] in ascending order of the sharpness value, each with two    *)
(* instances -- rec_dD_row2 (a cf_bridge_even/odd instance, the       *)
(* determinant discharged by cf_det through the T-parity form        *)
(* powneg1 (length l)) and rec_dD_den (the denominator pin cfC = B,   *)
(* a closed-term Z.eqb identity).  Every determinant enters through   *)
(* the cf_det parity form; no congruence face is used anywhere.       *)
(* ============================================================ *)

(* -- D = 60: floor 7, period [1;2;1;14], T = 4 (even case) -- *)
Definition l_d60 : list Z := [1;2;1;14].

Lemma rec_d60_row2 : forall n : nat,
  Id (gy (cfA l_d60) (cfB l_d60) (cfC l_d60) (cfD l_d60) 7 1 n
      * gy (cfA l_d60) (cfB l_d60) (cfC l_d60) (cfD l_d60) 1 0 (S n)
      - gy (cfA l_d60) (cfB l_d60) (cfC l_d60) (cfD l_d60) 7 1 (S n)
      * gy (cfA l_d60) (cfB l_d60) (cfC l_d60) (cfD l_d60) 1 0 n)
     (cfC l_d60)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d60 7 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d60)). reflexivity.
Qed.

Lemma rec_d60_den : Id (Z.eqb (cfC l_d60) 4) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 59: floor 7, period [1;2;7;2;1;14], T = 6 (even case) -- *)
Definition l_d59 : list Z := [1;2;7;2;1;14].

Lemma rec_d59_row2 : forall n : nat,
  Id (gy (cfA l_d59) (cfB l_d59) (cfC l_d59) (cfD l_d59) 7 1 n
      * gy (cfA l_d59) (cfB l_d59) (cfC l_d59) (cfD l_d59) 1 0 (S n)
      - gy (cfA l_d59) (cfB l_d59) (cfC l_d59) (cfD l_d59) 7 1 (S n)
      * gy (cfA l_d59) (cfB l_d59) (cfC l_d59) (cfD l_d59) 1 0 n)
     (cfC l_d59)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d59 7 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d59)). reflexivity.
Qed.

Lemma rec_d59_den : Id (Z.eqb (cfC l_d59) 69) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 58: floor 7, period [1;1;1;1;1;1;14], T = 7 (odd case) -- *)
Definition l_d58 : list Z := [1;1;1;1;1;1;14].

Lemma rec_d58_row2 : forall n : nat,
  Id (gy (cfA l_d58) (cfB l_d58) (cfC l_d58) (cfD l_d58) 7 1 n
      * gy (cfA l_d58) (cfB l_d58) (cfC l_d58) (cfD l_d58) 1 0 (S n)
      - gy (cfA l_d58) (cfB l_d58) (cfC l_d58) (cfD l_d58) 7 1 (S n)
      * gy (cfA l_d58) (cfB l_d58) (cfC l_d58) (cfD l_d58) 1 0 n)
     (cfC l_d58 * powneg1 n)%Z.
Proof.
  intro n. apply (cf_bridge_odd l_d58 7 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d58)). reflexivity.
Qed.

Lemma rec_d58_den : Id (Z.eqb (cfC l_d58) 13) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 57: floor 7, period [1;1;4;1;1;14], T = 6 (even case) -- *)
Definition l_d57 : list Z := [1;1;4;1;1;14].

Lemma rec_d57_row2 : forall n : nat,
  Id (gy (cfA l_d57) (cfB l_d57) (cfC l_d57) (cfD l_d57) 7 1 n
      * gy (cfA l_d57) (cfB l_d57) (cfC l_d57) (cfD l_d57) 1 0 (S n)
      - gy (cfA l_d57) (cfB l_d57) (cfC l_d57) (cfD l_d57) 7 1 (S n)
      * gy (cfA l_d57) (cfB l_d57) (cfC l_d57) (cfD l_d57) 1 0 n)
     (cfC l_d57)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d57 7 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d57)). reflexivity.
Qed.

Lemma rec_d57_den : Id (Z.eqb (cfC l_d57) 20) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 55: floor 7, period [2;2;2;14], T = 4 (even case) -- *)
Definition l_d55 : list Z := [2;2;2;14].

Lemma rec_d55_row2 : forall n : nat,
  Id (gy (cfA l_d55) (cfB l_d55) (cfC l_d55) (cfD l_d55) 7 1 n
      * gy (cfA l_d55) (cfB l_d55) (cfC l_d55) (cfD l_d55) 1 0 (S n)
      - gy (cfA l_d55) (cfB l_d55) (cfC l_d55) (cfD l_d55) 7 1 (S n)
      * gy (cfA l_d55) (cfB l_d55) (cfC l_d55) (cfD l_d55) 1 0 n)
     (cfC l_d55)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d55 7 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d55)). reflexivity.
Qed.

Lemma rec_d55_den : Id (Z.eqb (cfC l_d55) 12) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 54: floor 7, period [2;1;6;1;2;14], T = 6 (even case) -- *)
Definition l_d54 : list Z := [2;1;6;1;2;14].

Lemma rec_d54_row2 : forall n : nat,
  Id (gy (cfA l_d54) (cfB l_d54) (cfC l_d54) (cfD l_d54) 7 1 n
      * gy (cfA l_d54) (cfB l_d54) (cfC l_d54) (cfD l_d54) 1 0 (S n)
      - gy (cfA l_d54) (cfB l_d54) (cfC l_d54) (cfD l_d54) 7 1 (S n)
      * gy (cfA l_d54) (cfB l_d54) (cfC l_d54) (cfD l_d54) 1 0 n)
     (cfC l_d54)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d54 7 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d54)). reflexivity.
Qed.

Lemma rec_d54_den : Id (Z.eqb (cfC l_d54) 66) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 53: floor 7, period [3;1;1;3;14], T = 5 (odd case) -- *)
Definition l_d53 : list Z := [3;1;1;3;14].

Lemma rec_d53_row2 : forall n : nat,
  Id (gy (cfA l_d53) (cfB l_d53) (cfC l_d53) (cfD l_d53) 7 1 n
      * gy (cfA l_d53) (cfB l_d53) (cfC l_d53) (cfD l_d53) 1 0 (S n)
      - gy (cfA l_d53) (cfB l_d53) (cfC l_d53) (cfD l_d53) 7 1 (S n)
      * gy (cfA l_d53) (cfB l_d53) (cfC l_d53) (cfD l_d53) 1 0 n)
     (cfC l_d53 * powneg1 n)%Z.
Proof.
  intro n. apply (cf_bridge_odd l_d53 7 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d53)). reflexivity.
Qed.

Lemma rec_d53_den : Id (Z.eqb (cfC l_d53) 25) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 52: floor 7, period [4;1;2;1;4;14], T = 6 (even case) -- *)
Definition l_d52 : list Z := [4;1;2;1;4;14].

Lemma rec_d52_row2 : forall n : nat,
  Id (gy (cfA l_d52) (cfB l_d52) (cfC l_d52) (cfD l_d52) 7 1 n
      * gy (cfA l_d52) (cfB l_d52) (cfC l_d52) (cfD l_d52) 1 0 (S n)
      - gy (cfA l_d52) (cfB l_d52) (cfC l_d52) (cfD l_d52) 7 1 (S n)
      * gy (cfA l_d52) (cfB l_d52) (cfC l_d52) (cfD l_d52) 1 0 n)
     (cfC l_d52)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d52 7 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d52)). reflexivity.
Qed.

Lemma rec_d52_den : Id (Z.eqb (cfC l_d52) 90) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 47: floor 6, period [1;5;1;12], T = 4 (even case) -- *)
Definition l_d47 : list Z := [1;5;1;12].

Lemma rec_d47_row2 : forall n : nat,
  Id (gy (cfA l_d47) (cfB l_d47) (cfC l_d47) (cfD l_d47) 6 1 n
      * gy (cfA l_d47) (cfB l_d47) (cfC l_d47) (cfD l_d47) 1 0 (S n)
      - gy (cfA l_d47) (cfB l_d47) (cfC l_d47) (cfD l_d47) 6 1 (S n)
      * gy (cfA l_d47) (cfB l_d47) (cfC l_d47) (cfD l_d47) 1 0 n)
     (cfC l_d47)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d47 6 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d47)). reflexivity.
Qed.

Lemma rec_d47_den : Id (Z.eqb (cfC l_d47) 7) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 46: floor 6, period [1;3;1;1;2;6;2;1;1;3;1;12], T = 12 (even case) -- *)
Definition l_d46 : list Z := [1;3;1;1;2;6;2;1;1;3;1;12].

Lemma rec_d46_row2 : forall n : nat,
  Id (gy (cfA l_d46) (cfB l_d46) (cfC l_d46) (cfD l_d46) 6 1 n
      * gy (cfA l_d46) (cfB l_d46) (cfC l_d46) (cfD l_d46) 1 0 (S n)
      - gy (cfA l_d46) (cfB l_d46) (cfC l_d46) (cfD l_d46) 6 1 (S n)
      * gy (cfA l_d46) (cfB l_d46) (cfC l_d46) (cfD l_d46) 1 0 n)
     (cfC l_d46)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d46 6 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d46)). reflexivity.
Qed.

Lemma rec_d46_den : Id (Z.eqb (cfC l_d46) 3588) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 45: floor 6, period [1;2;2;2;1;12], T = 6 (even case) -- *)
Definition l_d45 : list Z := [1;2;2;2;1;12].

Lemma rec_d45_row2 : forall n : nat,
  Id (gy (cfA l_d45) (cfB l_d45) (cfC l_d45) (cfD l_d45) 6 1 n
      * gy (cfA l_d45) (cfB l_d45) (cfC l_d45) (cfD l_d45) 1 0 (S n)
      - gy (cfA l_d45) (cfB l_d45) (cfC l_d45) (cfD l_d45) 6 1 (S n)
      * gy (cfA l_d45) (cfB l_d45) (cfC l_d45) (cfD l_d45) 1 0 n)
     (cfC l_d45)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d45 6 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d45)). reflexivity.
Qed.

Lemma rec_d45_den : Id (Z.eqb (cfC l_d45) 24) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 44: floor 6, period [1;1;1;2;1;1;1;12], T = 8 (even case) -- *)
Definition l_d44 : list Z := [1;1;1;2;1;1;1;12].

Lemma rec_d44_row2 : forall n : nat,
  Id (gy (cfA l_d44) (cfB l_d44) (cfC l_d44) (cfD l_d44) 6 1 n
      * gy (cfA l_d44) (cfB l_d44) (cfC l_d44) (cfD l_d44) 1 0 (S n)
      - gy (cfA l_d44) (cfB l_d44) (cfC l_d44) (cfD l_d44) 6 1 (S n)
      * gy (cfA l_d44) (cfB l_d44) (cfC l_d44) (cfD l_d44) 1 0 n)
     (cfC l_d44)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d44 6 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d44)). reflexivity.
Qed.

Lemma rec_d44_den : Id (Z.eqb (cfC l_d44) 30) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 43: floor 6, period [1;1;3;1;5;1;3;1;1;12], T = 10 (even case) -- *)
Definition l_d43 : list Z := [1;1;3;1;5;1;3;1;1;12].

Lemma rec_d43_row2 : forall n : nat,
  Id (gy (cfA l_d43) (cfB l_d43) (cfC l_d43) (cfD l_d43) 6 1 n
      * gy (cfA l_d43) (cfB l_d43) (cfC l_d43) (cfD l_d43) 1 0 (S n)
      - gy (cfA l_d43) (cfB l_d43) (cfC l_d43) (cfD l_d43) 6 1 (S n)
      * gy (cfA l_d43) (cfB l_d43) (cfC l_d43) (cfD l_d43) 1 0 n)
     (cfC l_d43)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d43 6 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d43)). reflexivity.
Qed.

Lemma rec_d43_den : Id (Z.eqb (cfC l_d43) 531) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 41: floor 6, period [2;2;12], T = 3 (odd case) -- *)
Definition l_d41 : list Z := [2;2;12].

Lemma rec_d41_row2 : forall n : nat,
  Id (gy (cfA l_d41) (cfB l_d41) (cfC l_d41) (cfD l_d41) 6 1 n
      * gy (cfA l_d41) (cfB l_d41) (cfC l_d41) (cfD l_d41) 1 0 (S n)
      - gy (cfA l_d41) (cfB l_d41) (cfC l_d41) (cfD l_d41) 6 1 (S n)
      * gy (cfA l_d41) (cfB l_d41) (cfC l_d41) (cfD l_d41) 1 0 n)
     (cfC l_d41 * powneg1 n)%Z.
Proof.
  intro n. apply (cf_bridge_odd l_d41 6 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d41)). reflexivity.
Qed.

Lemma rec_d41_den : Id (Z.eqb (cfC l_d41) 5) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 34: floor 5, period [1;4;1;10], T = 4 (even case) -- *)
Definition l_d34 : list Z := [1;4;1;10].

Lemma rec_d34_row2 : forall n : nat,
  Id (gy (cfA l_d34) (cfB l_d34) (cfC l_d34) (cfD l_d34) 5 1 n
      * gy (cfA l_d34) (cfB l_d34) (cfC l_d34) (cfD l_d34) 1 0 (S n)
      - gy (cfA l_d34) (cfB l_d34) (cfC l_d34) (cfD l_d34) 5 1 (S n)
      * gy (cfA l_d34) (cfB l_d34) (cfC l_d34) (cfD l_d34) 1 0 n)
     (cfC l_d34)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d34 5 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d34)). reflexivity.
Qed.

Lemma rec_d34_den : Id (Z.eqb (cfC l_d34) 6) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 33: floor 5, period [1;2;1;10], T = 4 (even case) -- *)
Definition l_d33 : list Z := [1;2;1;10].

Lemma rec_d33_row2 : forall n : nat,
  Id (gy (cfA l_d33) (cfB l_d33) (cfC l_d33) (cfD l_d33) 5 1 n
      * gy (cfA l_d33) (cfB l_d33) (cfC l_d33) (cfD l_d33) 1 0 (S n)
      - gy (cfA l_d33) (cfB l_d33) (cfC l_d33) (cfD l_d33) 5 1 (S n)
      * gy (cfA l_d33) (cfB l_d33) (cfC l_d33) (cfD l_d33) 1 0 n)
     (cfC l_d33)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d33 5 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d33)). reflexivity.
Qed.

Lemma rec_d33_den : Id (Z.eqb (cfC l_d33) 4) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 32: floor 5, period [1;1;1;10], T = 4 (even case) -- *)
Definition l_d32 : list Z := [1;1;1;10].

Lemma rec_d32_row2 : forall n : nat,
  Id (gy (cfA l_d32) (cfB l_d32) (cfC l_d32) (cfD l_d32) 5 1 n
      * gy (cfA l_d32) (cfB l_d32) (cfC l_d32) (cfD l_d32) 1 0 (S n)
      - gy (cfA l_d32) (cfB l_d32) (cfC l_d32) (cfD l_d32) 5 1 (S n)
      * gy (cfA l_d32) (cfB l_d32) (cfC l_d32) (cfD l_d32) 1 0 n)
     (cfC l_d32)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d32 5 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d32)). reflexivity.
Qed.

Lemma rec_d32_den : Id (Z.eqb (cfC l_d32) 3) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 31: floor 5, period [1;1;3;5;3;1;1;10], T = 8 (even case) -- *)
Definition l_d31 : list Z := [1;1;3;5;3;1;1;10].

Lemma rec_d31_row2 : forall n : nat,
  Id (gy (cfA l_d31) (cfB l_d31) (cfC l_d31) (cfD l_d31) 5 1 n
      * gy (cfA l_d31) (cfB l_d31) (cfC l_d31) (cfD l_d31) 1 0 (S n)
      - gy (cfA l_d31) (cfB l_d31) (cfC l_d31) (cfD l_d31) 5 1 (S n)
      * gy (cfA l_d31) (cfB l_d31) (cfC l_d31) (cfD l_d31) 1 0 n)
     (cfC l_d31)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d31 5 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d31)). reflexivity.
Qed.

Lemma rec_d31_den : Id (Z.eqb (cfC l_d31) 273) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 29: floor 5, period [2;1;1;2;10], T = 5 (odd case) -- *)
Definition l_d29 : list Z := [2;1;1;2;10].

Lemma rec_d29_row2 : forall n : nat,
  Id (gy (cfA l_d29) (cfB l_d29) (cfC l_d29) (cfD l_d29) 5 1 n
      * gy (cfA l_d29) (cfB l_d29) (cfC l_d29) (cfD l_d29) 1 0 (S n)
      - gy (cfA l_d29) (cfB l_d29) (cfC l_d29) (cfD l_d29) 5 1 (S n)
      * gy (cfA l_d29) (cfB l_d29) (cfC l_d29) (cfD l_d29) 1 0 n)
     (cfC l_d29 * powneg1 n)%Z.
Proof.
  intro n. apply (cf_bridge_odd l_d29 5 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d29)). reflexivity.
Qed.

Lemma rec_d29_den : Id (Z.eqb (cfC l_d29) 13) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 28: floor 5, period [3;2;3;10], T = 4 (even case) -- *)
Definition l_d28 : list Z := [3;2;3;10].

Lemma rec_d28_row2 : forall n : nat,
  Id (gy (cfA l_d28) (cfB l_d28) (cfC l_d28) (cfD l_d28) 5 1 n
      * gy (cfA l_d28) (cfB l_d28) (cfC l_d28) (cfD l_d28) 1 0 (S n)
      - gy (cfA l_d28) (cfB l_d28) (cfC l_d28) (cfD l_d28) 5 1 (S n)
      * gy (cfA l_d28) (cfB l_d28) (cfC l_d28) (cfD l_d28) 1 0 n)
     (cfC l_d28)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d28 5 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d28)). reflexivity.
Qed.

Lemma rec_d28_den : Id (Z.eqb (cfC l_d28) 24) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 23: floor 4, period [1;3;1;8], T = 4 (even case) -- *)
Definition l_d23 : list Z := [1;3;1;8].

Lemma rec_d23_row2 : forall n : nat,
  Id (gy (cfA l_d23) (cfB l_d23) (cfC l_d23) (cfD l_d23) 4 1 n
      * gy (cfA l_d23) (cfB l_d23) (cfC l_d23) (cfD l_d23) 1 0 (S n)
      - gy (cfA l_d23) (cfB l_d23) (cfC l_d23) (cfD l_d23) 4 1 (S n)
      * gy (cfA l_d23) (cfB l_d23) (cfC l_d23) (cfD l_d23) 1 0 n)
     (cfC l_d23)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d23 4 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d23)). reflexivity.
Qed.

Lemma rec_d23_den : Id (Z.eqb (cfC l_d23) 5) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 22: floor 4, period [1;2;4;2;1;8], T = 6 (even case) -- *)
Definition l_d22 : list Z := [1;2;4;2;1;8].

Lemma rec_d22_row2 : forall n : nat,
  Id (gy (cfA l_d22) (cfB l_d22) (cfC l_d22) (cfD l_d22) 4 1 n
      * gy (cfA l_d22) (cfB l_d22) (cfC l_d22) (cfD l_d22) 1 0 (S n)
      - gy (cfA l_d22) (cfB l_d22) (cfC l_d22) (cfD l_d22) 4 1 (S n)
      * gy (cfA l_d22) (cfB l_d22) (cfC l_d22) (cfD l_d22) 1 0 n)
     (cfC l_d22)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d22 4 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d22)). reflexivity.
Qed.

Lemma rec_d22_den : Id (Z.eqb (cfC l_d22) 42) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 21: floor 4, period [1;1;2;1;1;8], T = 6 (even case) -- *)
Definition l_d21 : list Z := [1;1;2;1;1;8].

Lemma rec_d21_row2 : forall n : nat,
  Id (gy (cfA l_d21) (cfB l_d21) (cfC l_d21) (cfD l_d21) 4 1 n
      * gy (cfA l_d21) (cfB l_d21) (cfC l_d21) (cfD l_d21) 1 0 (S n)
      - gy (cfA l_d21) (cfB l_d21) (cfC l_d21) (cfD l_d21) 4 1 (S n)
      * gy (cfA l_d21) (cfB l_d21) (cfC l_d21) (cfD l_d21) 1 0 n)
     (cfC l_d21)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d21 4 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d21)). reflexivity.
Qed.

Lemma rec_d21_den : Id (Z.eqb (cfC l_d21) 12) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 19: floor 4, period [2;1;3;1;2;8], T = 6 (even case) -- *)
Definition l_d19 : list Z := [2;1;3;1;2;8].

Lemma rec_d19_row2 : forall n : nat,
  Id (gy (cfA l_d19) (cfB l_d19) (cfC l_d19) (cfD l_d19) 4 1 n
      * gy (cfA l_d19) (cfB l_d19) (cfC l_d19) (cfD l_d19) 1 0 (S n)
      - gy (cfA l_d19) (cfB l_d19) (cfC l_d19) (cfD l_d19) 4 1 (S n)
      * gy (cfA l_d19) (cfB l_d19) (cfC l_d19) (cfD l_d19) 1 0 n)
     (cfC l_d19)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d19 4 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d19)). reflexivity.
Qed.

Lemma rec_d19_den : Id (Z.eqb (cfC l_d19) 39) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 14: floor 3, period [1;2;1;6], T = 4 (even case) -- *)
Definition l_d14 : list Z := [1;2;1;6].

Lemma rec_d14_row2 : forall n : nat,
  Id (gy (cfA l_d14) (cfB l_d14) (cfC l_d14) (cfD l_d14) 3 1 n
      * gy (cfA l_d14) (cfB l_d14) (cfC l_d14) (cfD l_d14) 1 0 (S n)
      - gy (cfA l_d14) (cfB l_d14) (cfC l_d14) (cfD l_d14) 3 1 (S n)
      * gy (cfA l_d14) (cfB l_d14) (cfC l_d14) (cfD l_d14) 1 0 n)
     (cfC l_d14)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d14 3 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d14)). reflexivity.
Qed.

Lemma rec_d14_den : Id (Z.eqb (cfC l_d14) 4) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 13: floor 3, period [1;1;1;1;6], T = 5 (odd case) -- *)
Definition l_d13 : list Z := [1;1;1;1;6].

Lemma rec_d13_row2 : forall n : nat,
  Id (gy (cfA l_d13) (cfB l_d13) (cfC l_d13) (cfD l_d13) 3 1 n
      * gy (cfA l_d13) (cfB l_d13) (cfC l_d13) (cfD l_d13) 1 0 (S n)
      - gy (cfA l_d13) (cfB l_d13) (cfC l_d13) (cfD l_d13) 3 1 (S n)
      * gy (cfA l_d13) (cfB l_d13) (cfC l_d13) (cfD l_d13) 1 0 n)
     (cfC l_d13 * powneg1 n)%Z.
Proof.
  intro n. apply (cf_bridge_odd l_d13 3 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d13)). reflexivity.
Qed.

Lemma rec_d13_den : Id (Z.eqb (cfC l_d13) 5) true.
Proof. vm_compute. apply id_refl. Qed.

(* -- D = 7: floor 2, period [1;1;1;4], T = 4 (even case) -- *)
Definition l_d7 : list Z := [1;1;1;4].

Lemma rec_d7_row2 : forall n : nat,
  Id (gy (cfA l_d7) (cfB l_d7) (cfC l_d7) (cfD l_d7) 2 1 n
      * gy (cfA l_d7) (cfB l_d7) (cfC l_d7) (cfD l_d7) 1 0 (S n)
      - gy (cfA l_d7) (cfB l_d7) (cfC l_d7) (cfD l_d7) 2 1 (S n)
      * gy (cfA l_d7) (cfB l_d7) (cfC l_d7) (cfD l_d7) 1 0 n)
     (cfC l_d7)%Z.
Proof.
  intro n. apply (cf_bridge_even l_d7 2 n).
  apply ZeqT_lift. rewrite (Id_eq _ _ (cf_det l_d7)). reflexivity.
Qed.

Lemma rec_d7_den : Id (Z.eqb (cfC l_d7) 3) true.
Proof. vm_compute. apply id_refl. Qed.

(* ============================================================ *)
(* Section A. Numeric anchors and the assumption audit.               *)
(* ============================================================ *)

(* Anchor 1: the D = 13 block entries, checked against the frozen
   values (33, 20, 5, 3). *)
Definition l13s : list Z := [1;1;1;1;6].
Lemma smoke_cf_entries_d13 :
  Id (cfA l13s, cfB l13s, cfC l13s, cfD l13s) (33, 20, 5, 3).
Proof. vm_compute. apply id_refl. Qed.

(* Anchor 2: D = 58, T = 7 (odd case): q_6 = 13, the denominator of
   the first member 99/13 read off the stream. *)
Definition l58s : list Z := [1;1;1;1;1;1;14].
Lemma smoke_cf_q_d58 : Id (Z.eqb (snd (cfq l58s)) 13) true.
Proof. vm_compute. apply id_refl. Qed.

(* Assumption audit: one line per named statement of this file. *)
Print Assumptions cf1_cons1.
Print Assumptions cf1_lin.
Print Assumptions cfA_cons.
Print Assumptions cfB_cons.
Print Assumptions cfC_cons.
Print Assumptions cfD_cons.
Print Assumptions cf_det.
Print Assumptions cf1_cfqa.
Print Assumptions cfC_q.
Print Assumptions cf_agree_T1.
Print Assumptions cf_agree_T2.
Print Assumptions cf_bridge_even.
Print Assumptions cf_bridge_odd.
Print Assumptions smoke_cf_entries_d13.
Print Assumptions smoke_cf_q_d58.
Print Assumptions rec_d60_row2.
Print Assumptions rec_d60_den.
Print Assumptions rec_d59_row2.
Print Assumptions rec_d59_den.
Print Assumptions rec_d58_row2.
Print Assumptions rec_d58_den.
Print Assumptions rec_d57_row2.
Print Assumptions rec_d57_den.
Print Assumptions rec_d55_row2.
Print Assumptions rec_d55_den.
Print Assumptions rec_d54_row2.
Print Assumptions rec_d54_den.
Print Assumptions rec_d53_row2.
Print Assumptions rec_d53_den.
Print Assumptions rec_d52_row2.
Print Assumptions rec_d52_den.
Print Assumptions rec_d47_row2.
Print Assumptions rec_d47_den.
Print Assumptions rec_d46_row2.
Print Assumptions rec_d46_den.
Print Assumptions rec_d45_row2.
Print Assumptions rec_d45_den.
Print Assumptions rec_d44_row2.
Print Assumptions rec_d44_den.
Print Assumptions rec_d43_row2.
Print Assumptions rec_d43_den.
Print Assumptions rec_d41_row2.
Print Assumptions rec_d41_den.
Print Assumptions rec_d34_row2.
Print Assumptions rec_d34_den.
Print Assumptions rec_d33_row2.
Print Assumptions rec_d33_den.
Print Assumptions rec_d32_row2.
Print Assumptions rec_d32_den.
Print Assumptions rec_d31_row2.
Print Assumptions rec_d31_den.
Print Assumptions rec_d29_row2.
Print Assumptions rec_d29_den.
Print Assumptions rec_d28_row2.
Print Assumptions rec_d28_den.
Print Assumptions rec_d23_row2.
Print Assumptions rec_d23_den.
Print Assumptions rec_d22_row2.
Print Assumptions rec_d22_den.
Print Assumptions rec_d21_row2.
Print Assumptions rec_d21_den.
Print Assumptions rec_d19_row2.
Print Assumptions rec_d19_den.
Print Assumptions rec_d14_row2.
Print Assumptions rec_d14_den.
Print Assumptions rec_d13_row2.
Print Assumptions rec_d13_den.
Print Assumptions rec_d7_row2.
Print Assumptions rec_d7_den.

(* Extraction face: the carrier definitions and the closed denominator
   pins (the generic bridge lemmas stay off the extraction list). *)
From Stdlib Require Import Extraction.
Separate Extraction cf1 cfqa cfq cfA cfB cfC cfD
  smoke_cf_entries_d13 smoke_cf_q_d58
  rec_d60_den rec_d59_den rec_d58_den rec_d57_den rec_d55_den rec_d54_den rec_d53_den
  rec_d52_den rec_d47_den rec_d46_den rec_d45_den rec_d44_den rec_d43_den rec_d41_den
  rec_d34_den rec_d33_den rec_d32_den rec_d31_den rec_d29_den rec_d28_den rec_d23_den
  rec_d22_den rec_d21_den rec_d19_den rec_d14_den rec_d13_den rec_d7_den.
