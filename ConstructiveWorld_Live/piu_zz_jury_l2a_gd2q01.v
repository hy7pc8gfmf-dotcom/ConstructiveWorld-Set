(* ===================================================================== *)
(* Module  : piu_zz_jury_l2a_gd2q01                                      *)
(* Mission. Resultant face of the third-order Jury criterion over Q:     *)
(*   (i) a self-contained determinant toolbox on list-of-rows matrices   *)
(*   over Q (cofactor expansion along the first row, no division);       *)
(*   (ii) the circle polynomial h(X) = X^3*f(r^2/X) of f(X) = X^3 +      *)
(*   a*X^2 + b*X + c and the 6x6 Sylvester matrix of f and h in          *)
(*   transposed orientation, the resultant being its determinant;        *)
(*   (iii) six evaluation identities reading the descending-power        *)
(*   combination (z^5,z^4,z^3,z^2,z,1) of that matrix as                 *)
(*   (z^2*f, z*f, f, z^2*h, z*h, h); (iv) the engine instance at         *)
(*   r = 25000, whose resultant is a nonzero rational decided by pure    *)
(*   computation.  The main bridge (common root implies vanishing        *)
(*   resultant) is kept as a remark only: no unproved claim is attached  *)
(*   to any name below.                                                  *)
(* Dependencies. Stdlib QArith, Qring, Lia, List; landed modules         *)
(*   piu_zz_poincare_engine (QneqT, qneqT_intro, piu_zz_Ainf/Binf/Cinf), *)
(*   piu_zz_jury_cubic (piu_zz_jury_poly, piu_zz_jury_engine_radius),    *)
(*   piu_zz_gauss_pair (qeqT, qeqT_intro).                               *)
(* References. J. J. Sylvester (1840); J. Schur, J. reine angew. Math.   *)
(*   147 (1918); E. I. Jury & B. D. O. Anderson, IEEE T-AC.              *)
(* Constructivity. Every statement is Set-sorted: eleven Q-identity      *)
(*   leaves carry qeqT and the pin carries QneqT, Set-valued inductives  *)
(*   of the landed modules whose single constructor argument mirrors     *)
(*   the stdlib Q equality literal (library precedent, declared here);   *)
(*   no sigT embedding and no other Prop sits in any Set carrier.  No    *)
(*   statement is Prop-sorted, hence no Qed appears: all definitions     *)
(*   and proof terms end Defined; vm_compute only at the numeric pin.    *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" piu_zz_jury_l2a_gd2q01.v *)
(* ===================================================================== *)

From Stdlib Require Import QArith Qring Lia List.
Require Import piu_zz_poincare_engine.
Require Import piu_zz_jury_cubic.
Require Import piu_zz_gauss_pair.

(* ------------------------------------------------------------------ *)
(* Part 1: a self-contained determinant toolbox over Q.                 *)
(* qdet n m computes the determinant of the n x n matrix m (list of     *)
(* rows) by cofactor expansion along the first row; n is the fuel.      *)
(* No division, no Prop elimination: fully extractable.                 *)
(* ------------------------------------------------------------------ *)

Fixpoint piu_zz_l2a_drop_nth (j : nat) (l : list Q) : list Q :=
  match l with
  | nil => nil
  | cons x xs =>
      match j with
      | 0%nat => xs
      | S j' => cons x (piu_zz_l2a_drop_nth j' xs)
      end
  end.

Fixpoint piu_zz_l2a_drop_col (j : nat) (m : list (list Q)) : list (list Q) :=
  match m with
  | nil => nil
  | cons rw rest => cons (piu_zz_l2a_drop_nth j rw) (piu_zz_l2a_drop_col j rest)
  end.

Definition piu_zz_l2a_minor (j : nat) (rows : list (list Q)) : list (list Q) :=
  map (piu_zz_l2a_drop_nth j) rows.

Fixpoint piu_zz_l2a_qdet (n : nat) (m : list (list Q)) : Q :=
  match n with
  | 0%nat => 1%Q
  | S n' =>
      match m with
      | nil => 0%Q
      | cons r rows =>
          fold_right (fun j acc =>
            (if Nat.even j then 1%Q else (-1)%Q) * nth j r 0%Q
            * piu_zz_l2a_qdet n' (piu_zz_l2a_minor j rows) + acc) 0%Q
            (seq 0 (S n'))
      end
  end.

Lemma piu_zz_l2a_qdet_0 : forall m, qeqT (piu_zz_l2a_qdet 0 m) 1%Q.
Proof. intros m. apply qeqT_intro. reflexivity. Defined.

Lemma piu_zz_l2a_qdet_1 : forall x,
  qeqT (piu_zz_l2a_qdet 1 (cons (cons x nil) nil)) x.
Proof. intros x. apply qeqT_intro. cbn. ring. Defined.

Lemma piu_zz_l2a_qdet_2 : forall a b c d,
  qeqT (piu_zz_l2a_qdet 2 (cons (cons a (cons b nil)) (cons (cons c (cons d nil)) nil)))
       ((a * d - b * c)%Q).
Proof. intros a b c d. apply qeqT_intro. cbn. ring. Defined.

Lemma piu_zz_l2a_qdet_3_diag : forall a b c,
  qeqT (piu_zz_l2a_qdet 3 (cons (cons a (cons 0 (cons 0 nil)))
                                (cons (cons 0 (cons b (cons 0 nil)))
                                   (cons (cons 0 (cons 0 (cons c nil))) nil))))
       ((a * b * c)%Q).
Proof. intros a b c. apply qeqT_intro. cbn. ring. Defined.

Lemma piu_zz_l2a_qdet_zero_row2 : forall c d,
  qeqT (piu_zz_l2a_qdet 2 (cons (cons 0 (cons 0 nil)) (cons (cons c (cons d nil)) nil)))
       0%Q.
Proof. intros c d. apply qeqT_intro. cbn. ring. Defined.

(* ------------------------------------------------------------------ *)
(* Part 2: the circle polynomial h(X) = X^3 * f(r^2/X) and the          *)
(* 6x6 Sylvester matrix of f and h, transposed orientation (rows of     *)
(* sylvT are the columns of the classical matrix; the classical         *)
(* determinant is transpose-invariant, so the nonvanishing face is the  *)
(* same — remark only, no unproved claim is attached to a name here).   *)
(* ------------------------------------------------------------------ *)

Definition piu_zz_l2a_rev_poly (a b c r z : Q) : Q :=
  (c * (z * z * z) + b * (r * r) * (z * z)
   + a * (r * r * r * r) * z + r * r * r * r * r * r)%Q.

Definition piu_zz_l2a_row6 (x1 x2 x3 x4 x5 x6 : Q) : list Q :=
  cons x1 (cons x2 (cons x3 (cons x4 (cons x5 (cons x6 nil))))).

Definition piu_zz_l2a_sylvT (a b c r : Q) : list (list Q) :=
  cons (piu_zz_l2a_row6 1 0 0 c 0 0)
    (cons (piu_zz_l2a_row6 a 1 0 (b * (r * r)) c 0)
      (cons (piu_zz_l2a_row6 b a 1 (a * (r * r * r * r)) (b * (r * r)) c)
        (cons (piu_zz_l2a_row6 c b a (r * r * r * r * r * r)
                 (a * (r * r * r * r)) (b * (r * r)))
          (cons (piu_zz_l2a_row6 0 c b 0 (r * r * r * r * r * r)
                   (a * (r * r * r * r)))
            (cons (piu_zz_l2a_row6 0 0 c 0 0 (r * r * r * r * r * r)) nil))))).

Definition piu_zz_l2a_resultant (a b c r : Q) : Q :=
  piu_zz_l2a_qdet 6 (piu_zz_l2a_sylvT a b c r).

(* ------------------------------------------------------------------ *)
(* Part 3: the six evaluation identities — the raw material of the      *)
(* kernel-row-combination argument.  The columns of sylvT are the       *)
(* coefficient-shift rows of the classical Sylvester matrix, so the     *)
(* column sums weighted by the descending powers (z^5,z^4,z^3,z^2,z,1)  *)
(* evaluate z^2*f, z*f, f, z^2*h, z*h, h respectively.                  *)
(* ------------------------------------------------------------------ *)

Lemma piu_zz_l2a_eval_f1 : forall (a b c r z : Q),
  qeqT ((1 * (z * z * z * z * z) + a * (z * z * z * z) + b * (z * z * z)
         + c * (z * z) + 0 * z + 0 * 1)%Q)
       ((z * (z * piu_zz_jury_poly a b c z))%Q).
Proof. intros a b c r z. apply qeqT_intro. unfold piu_zz_jury_poly. ring. Defined.

Lemma piu_zz_l2a_eval_f2 : forall (a b c r z : Q),
  qeqT ((0 * (z * z * z * z * z) + 1 * (z * z * z * z) + a * (z * z * z)
         + b * (z * z) + c * z + 0 * 1)%Q)
       ((z * piu_zz_jury_poly a b c z)%Q).
Proof. intros a b c r z. apply qeqT_intro. unfold piu_zz_jury_poly. ring. Defined.

Lemma piu_zz_l2a_eval_f3 : forall (a b c r z : Q),
  qeqT ((0 * (z * z * z * z * z) + 0 * (z * z * z * z) + 1 * (z * z * z)
         + a * (z * z) + b * z + c * 1)%Q)
       ((piu_zz_jury_poly a b c z)%Q).
Proof. intros a b c r z. apply qeqT_intro. unfold piu_zz_jury_poly. ring. Defined.

Lemma piu_zz_l2a_eval_h1 : forall (a b c r z : Q),
  qeqT ((c * (z * z * z * z * z) + b * (r * r) * (z * z * z * z)
         + a * (r * r * r * r) * (z * z * z)
         + (r * r * r * r * r * r) * (z * z) + 0 * z + 0 * 1)%Q)
       ((z * (z * piu_zz_l2a_rev_poly a b c r z))%Q).
Proof. intros a b c r z. apply qeqT_intro. unfold piu_zz_l2a_rev_poly. ring. Defined.

Lemma piu_zz_l2a_eval_h2 : forall (a b c r z : Q),
  qeqT ((0 * (z * z * z * z * z) + c * (z * z * z * z) + b * (r * r) * (z * z * z)
         + a * (r * r * r * r) * (z * z) + (r * r * r * r * r * r) * z + 0 * 1)%Q)
       ((z * piu_zz_l2a_rev_poly a b c r z)%Q).
Proof. intros a b c r z. apply qeqT_intro. unfold piu_zz_l2a_rev_poly. ring. Defined.

Lemma piu_zz_l2a_eval_h3 : forall (a b c r z : Q),
  qeqT ((0 * (z * z * z * z * z) + 0 * (z * z * z * z) + c * (z * z * z)
         + b * (r * r) * (z * z) + a * (r * r * r * r) * z
         + (r * r * r * r * r * r) * 1)%Q)
       ((piu_zz_l2a_rev_poly a b c r z)%Q).
Proof. intros a b c r z. apply qeqT_intro. unfold piu_zz_l2a_rev_poly. ring. Defined.

(* ------------------------------------------------------------------ *)
(* Part 4: the engine decision instance at r = 25000.  The resultant    *)
(* of the engine polynomial pair is a nonzero rational (QneqT,          *)
(* Set-carried); decided by pure computation, no assumption.            *)
(* ------------------------------------------------------------------ *)

Definition piu_zz_l2a_resultant_engine_value : Q :=
  piu_zz_l2a_resultant piu_zz_Ainf piu_zz_Binf piu_zz_Cinf
    piu_zz_jury_engine_radius.

Lemma piu_zz_l2a_resultant_engine_qneq :
  QneqT piu_zz_l2a_resultant_engine_value 0%Q.
Proof.
  apply qneqT_intro. intro Hc. vm_compute in Hc. discriminate Hc.
Defined.

(* ===================================================================== *)
(* Remark (main bridge, statement reserved).  Let                        *)
(*   w = (z^5, z^4, z^3, z^2, z, 1) and                                  *)
(*   f = piu_zz_jury_poly a b c,  h = piu_zz_l2a_rev_poly a b c r.       *)
(* By the six identities of Part 3, the combination of the columns of    *)
(* piu_zz_l2a_sylvT a b c r weighted by w reads                          *)
(*   (z^2*f(z), z*f(z), f(z), z^2*h(z), z*h(z), h(z)).                   *)
(* A common root z of f and h therefore kills every entry of that        *)
(* combination, and adding suitable multiples of rows 2..6 to row 1      *)
(* turns row 1 into zero; the cofactor expansion of Part 1 then forces   *)
(* piu_zz_l2a_resultant a b c r == 0.  The alternating-sign machinery    *)
(* behind that row reduction (a row swap flips the determinant sign;     *)
(* two equal rows force the determinant to vanish; the determinant is    *)
(* additive in the first row) is not proved in this file, so the bridge  *)
(*   f(z) == 0 -> h(z) == 0 -> piu_zz_l2a_resultant a b c r == 0         *)
(* is deliberately not stated: no unproved claim is attached to a name.  *)
(* Scope note: the converse (vanishing resultant implies a common root)  *)
(* needs the algebraic closure of Q and is outside this rational-carried *)
(* development; the honest decision face available here is the           *)
(* nonvanishing instance of Part 4.                                      *)
(* ===================================================================== *)

(* ------------------------------------------------------------------ *)
(* Audit: assumption accounting and data-level extraction probe.        *)
(* ------------------------------------------------------------------ *)

Print Assumptions piu_zz_l2a_qdet_0.
Print Assumptions piu_zz_l2a_qdet_1.
Print Assumptions piu_zz_l2a_qdet_2.
Print Assumptions piu_zz_l2a_qdet_3_diag.
Print Assumptions piu_zz_l2a_qdet_zero_row2.
Print Assumptions piu_zz_l2a_eval_f1.
Print Assumptions piu_zz_l2a_eval_f2.
Print Assumptions piu_zz_l2a_eval_f3.
Print Assumptions piu_zz_l2a_eval_h1.
Print Assumptions piu_zz_l2a_eval_h2.
Print Assumptions piu_zz_l2a_eval_h3.
Print Assumptions piu_zz_l2a_resultant_engine_qneq.

Extraction "piu_zz_l2a_gd2q01_data.ml" piu_zz_l2a_qdet piu_zz_l2a_sylvT
  piu_zz_l2a_rev_poly piu_zz_l2a_resultant.
