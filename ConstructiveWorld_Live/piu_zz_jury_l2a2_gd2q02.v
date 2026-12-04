(* ===================================================================== *)
(* Module  : piu_zz_jury_l2a2_gd2q02                                     *)
(* Mission. Common-root bridges for the Jury resultant over Q.  Degree 2: *)
(*   f(X) = X^2 + a*X + b with reciprocal h(X) = b*X^2 + a*r^2*X + r^4   *)
(*   has the 4x4 Sylvester matrix (transposed orientation) with kernel   *)
(*   vector (z^3, z^2, z, 1); a row-combination identity plus zero-row   *)
(*   cofactor vanishing yield f(z) = h(z) = 0 implies vanishing result.  *)
(*   Degree 6: an alternating toolkit (adjacent swap flips the sign,     *)
(*   equal rows force zero, adding a multiple of another row preserves), *)
(*   the kernel-row combination (z^2*f, z*f, f, z^2*h, z*h, h), the main *)
(*   bridge piu_zz_l2a_common_root_resultant_zero, and the engine        *)
(*   instance at r = 25000 closed against the landed nonvanishing pin.   *)
(* Dependencies. Stdlib QArith, Qring, Lia, List; landed modules         *)
(*   piu_zz_poincare_engine (QeqT/QneqT carriers, Ainf/Binf/Cinf),       *)
(*   piu_zz_jury_cubic (piu_zz_jury_poly, piu_zz_jury_engine_radius),    *)
(*   piu_zz_jury_l2a_gd2q01 (qdet/row6/sylvT/rev_poly/resultant, engine  *)
(*   value and QneqT pin), piu_zz_gauss_pair (qeqT, qeqT_intro).         *)
(* References. J. J. Sylvester (1840); J. Schur, J. reine angew. Math.   *)
(*   147 (1918); E. I. Jury & B. D. O. Anderson, IEEE T-AC.              *)
(* Constructivity. Every statement is Set-sorted: leaves carry qeqT, the *)
(*   closure face pairs qeqT with QneqT, Set-valued inductives of the    *)
(*   landed modules whose single constructor argument mirrors the        *)
(*   stdlib Q equality / disequality literal (library precedent,         *)
(*   declared here); no sigT embedding and no other Prop inside any Set  *)
(*   carrier; no statement is Prop-sorted, hence every proof ends        *)
(*   Defined; constructive Prop reasoning (Qeq_trans, ring) stays        *)
(*   inside proof bodies; the numeric nonvanishing decision is the       *)
(*   landed pin piu_zz_l2a_resultant_engine_qneq.                        *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <this file>, workdir = its directory. *)
(* ===================================================================== *)

From Stdlib Require Import QArith Qring Lia List.
Require Import piu_zz_poincare_engine.
Require Import piu_zz_jury_cubic.
Require Import piu_zz_jury_l2a_gd2q01.
Require Import piu_zz_gauss_pair.

(* ================================================================== *)
(* Part A. The degree-2 instance bridge.  f(X) = X^2 + a*X + b and    *)
(* its reciprocal h(X) = X^2 * f(r^2/X) = b*X^2 + a*r^2*X + r^4; the  *)
(* 4x4 Sylvester matrix sylv2T in transposed orientation (rows =      *)
(* classical columns), same architecture as the landed 6x6 sylvT.     *)
(* ================================================================== *)

Definition piu_zz_l2a2_row4 (x1 x2 x3 x4 : Q) : list Q :=
  cons x1 (cons x2 (cons x3 (cons x4 nil))).

Definition piu_zz_l2a2_qpoly (a b z : Q) : Q := (z*z + a*z + b)%Q.

Definition piu_zz_l2a2_qrev (a b r z : Q) : Q :=
  (b*(z*z) + a*(r*r)*z + (r*r*r*r))%Q.

Definition piu_zz_l2a2_sylv2T (a b r : Q) : list (list Q) :=
  cons (piu_zz_l2a2_row4 1 0 b 0)
    (cons (piu_zz_l2a2_row4 a 1 (a*(r*r)) b)
      (cons (piu_zz_l2a2_row4 b a (r*r*r*r) (a*(r*r)))
        (cons (piu_zz_l2a2_row4 0 b 0 (r*r*r*r)) nil))).

(* Kernel vector w = (z^3, z^2, z, 1): the four column sums read
   z*f, f, z*h, h. *)

Lemma piu_zz_l2a2_qeval_f1 : forall (a b r z : Q),
  qeqT ((1*(z*z*z) + a*(z*z) + b*z + 0*1)%Q)
       ((z*(piu_zz_l2a2_qpoly a b z))%Q).
Proof. intros a b r z. apply qeqT_intro. unfold piu_zz_l2a2_qpoly. ring. Defined.

Lemma piu_zz_l2a2_qeval_f2 : forall (a b r z : Q),
  qeqT ((0*(z*z*z) + 1*(z*z) + a*z + b*1)%Q)
       ((piu_zz_l2a2_qpoly a b z)%Q).
Proof. intros a b r z. apply qeqT_intro. unfold piu_zz_l2a2_qpoly. ring. Defined.

Lemma piu_zz_l2a2_qeval_h1 : forall (a b r z : Q),
  qeqT ((b*(z*z*z) + a*(r*r)*(z*z) + (r*r*r*r)*z + 0*1)%Q)
       ((z*(piu_zz_l2a2_qrev a b r z))%Q).
Proof. intros a b r z. apply qeqT_intro. unfold piu_zz_l2a2_qrev. ring. Defined.

Lemma piu_zz_l2a2_qeval_h2 : forall (a b r z : Q),
  qeqT ((0*(z*z*z) + b*(z*z) + a*(r*r)*z + (r*r*r*r)*1)%Q)
       ((piu_zz_l2a2_qrev a b r z)%Q).
Proof. intros a b r z. apply qeqT_intro. unfold piu_zz_l2a2_qrev. ring. Defined.

(* M1q: rows 1-3 of sylv2T kept; row 4 := (z*f, f, z*h, h), the weighted
   combination with the coefficient-1 row as target.  M1q_z: the same
   matrix with the row-4 entries in the rewrite-product zero shape. *)
Definition piu_zz_l2a2_M1q (a b r z : Q) : list (list Q) :=
  cons (piu_zz_l2a2_row4 1 0 b 0)
    (cons (piu_zz_l2a2_row4 a 1 (a*(r*r)) b)
      (cons (piu_zz_l2a2_row4 b a (r*r*r*r) (a*(r*r)))
        (cons (piu_zz_l2a2_row4 (z*(z*z + a*z + b))%Q (z*z + a*z + b)%Q
                       (z*(b*(z*z) + a*(r*r)*z + (r*r*r*r)))%Q
                       (b*(z*z) + a*(r*r)*z + (r*r*r*r))%Q) nil))).

Definition piu_zz_l2a2_M1q_z (a b r z : Q) : list (list Q) :=
  cons (piu_zz_l2a2_row4 1 0 b 0)
    (cons (piu_zz_l2a2_row4 a 1 (a*(r*r)) b)
      (cons (piu_zz_l2a2_row4 b a (r*r*r*r) (a*(r*r)))
        (cons (piu_zz_l2a2_row4 (z*0)%Q 0%Q (z*0)%Q 0%Q) nil))).

(* combo at degree 2: replacing row 4 by the weighted combination
   preserves the determinant (fused row-addition instances; a raw ring
   identity, since every extra term is a repeated-row determinant). *)
Lemma piu_zz_l2a2_quad_combo : forall (a b r z : Q),
  qeqT (piu_zz_l2a_qdet 4 (piu_zz_l2a2_sylv2T a b r))
       (piu_zz_l2a_qdet 4 (piu_zz_l2a2_M1q a b r z)).
Proof.
  intros a b r z. apply qeqT_intro.
  unfold piu_zz_l2a2_sylv2T, piu_zz_l2a2_M1q, piu_zz_l2a2_row4. cbn. ring.
Defined.

(* Zero-row cofactor vanishing at the M1q_z shape. *)
Lemma piu_zz_l2a2_quad_M1z_zero : forall (a b r z : Q),
  qeqT (piu_zz_l2a_qdet 4 (piu_zz_l2a2_M1q_z a b r z)) 0%Q.
Proof.
  intros a b r z. apply qeqT_intro.
  unfold piu_zz_l2a2_M1q_z, piu_zz_l2a2_row4. cbn. ring.
Defined.

(* Degree-2 bridge: a common root implies vanishing resultant.
   Mechanics: rewriting with Qeq hypotheses cannot cross an opaque qdet
   application (no Proper instance is registered for qdet), so the
   vanishing step first exposes the raw arithmetic by cbn, then
   rewrites onto the hypotheses, and ring annihilates the rest. *)
Theorem piu_zz_l2a2_quad_common_root_resultant_zero :
  forall (a b r z : Q),
    qeqT (piu_zz_l2a2_qpoly a b z) 0%Q ->
    qeqT (piu_zz_l2a2_qrev a b r z) 0%Q ->
    qeqT (piu_zz_l2a_qdet 4 (piu_zz_l2a2_sylv2T a b r)) 0%Q.
Proof.
  intros a b r z Hf Hh.
  pose proof (match Hf in qeqT x y return (x == y)%Q
              with qeqT_intro _ _ e => e end) as Hfe.
  pose proof (match Hh in qeqT x y return (x == y)%Q
              with qeqT_intro _ _ e => e end) as Hhe.
  pose proof (match piu_zz_l2a2_quad_combo a b r z
              in qeqT x y return (x == y)%Q
              with qeqT_intro _ _ e => e end) as Hce.
  apply qeqT_intro. eapply Qeq_trans.
  - exact Hce.
  - unfold piu_zz_l2a2_M1q. cbn.
    unfold piu_zz_l2a2_qpoly in Hfe. unfold piu_zz_l2a2_qrev in Hhe.
    rewrite Hfe, Hhe. ring.
Defined.

(* ================================================================== *)
(* Part B. ALT-1..3 alternating toolkit, generic-entry 6x6 instances.  *)
(* Each entry expands the cofactor tree of the concrete size-6        *)
(* determinant and cancels term by term (cbn + ring); the entries are  *)
(* left fully generic so the toolkit is reusable beyond the sylvT      *)
(* instance.                                                           *)
(* ================================================================== *)

Definition piu_zz_l2a2_r6 (x1 x2 x3 x4 x5 x6 : Q) : list Q :=
  cons x1 (cons x2 (cons x3 (cons x4 (cons x5 (cons x6 nil))))).

(* ALT-1: swapping the adjacent (last two) rows flips the determinant sign. *)
Lemma piu_zz_l2a_alt1_swap_adjacent56 :
  forall (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
          c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6
          e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6 : Q),
  qeqT (piu_zz_l2a_qdet 6
    (cons (piu_zz_l2a2_r6 a1 a2 a3 a4 a5 a6)
      (cons (piu_zz_l2a2_r6 b1 b2 b3 b4 b5 b6)
        (cons (piu_zz_l2a2_r6 c1 c2 c3 c4 c5 c6)
          (cons (piu_zz_l2a2_r6 d1 d2 d3 d4 d5 d6)
            (cons (piu_zz_l2a2_r6 e1 e2 e3 e4 e5 e6)
              (cons (piu_zz_l2a2_r6 f1 f2 f3 f4 f5 f6) nil)))))))
       ((-1)%Q * piu_zz_l2a_qdet 6
    (cons (piu_zz_l2a2_r6 a1 a2 a3 a4 a5 a6)
      (cons (piu_zz_l2a2_r6 b1 b2 b3 b4 b5 b6)
        (cons (piu_zz_l2a2_r6 c1 c2 c3 c4 c5 c6)
          (cons (piu_zz_l2a2_r6 d1 d2 d3 d4 d5 d6)
            (cons (piu_zz_l2a2_r6 f1 f2 f3 f4 f5 f6)
              (cons (piu_zz_l2a2_r6 e1 e2 e3 e4 e5 e6) nil))))))).
Proof.
  intros a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
         c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6
         e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6.
  apply qeqT_intro. unfold piu_zz_l2a2_r6. cbn. ring.
Defined.

(* ALT-2: two equal rows force the determinant to vanish. *)
Lemma piu_zz_l2a_alt2_equal_rows56_zero :
  forall (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
          c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6
          u1 u2 u3 u4 u5 u6 : Q),
  qeqT (piu_zz_l2a_qdet 6
    (cons (piu_zz_l2a2_r6 a1 a2 a3 a4 a5 a6)
      (cons (piu_zz_l2a2_r6 b1 b2 b3 b4 b5 b6)
        (cons (piu_zz_l2a2_r6 c1 c2 c3 c4 c5 c6)
          (cons (piu_zz_l2a2_r6 d1 d2 d3 d4 d5 d6)
            (cons (piu_zz_l2a2_r6 u1 u2 u3 u4 u5 u6)
              (cons (piu_zz_l2a2_r6 u1 u2 u3 u4 u5 u6) nil)))))))
       0%Q.
Proof.
  intros a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
         c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6
         u1 u2 u3 u4 u5 u6.
  apply qeqT_intro. unfold piu_zz_l2a2_r6. cbn. ring.
Defined.

(* ALT-3: adding a multiple of another row to a row preserves the
   determinant.  Two orientations, both needed bookkeeping-wise:
   (a) target row 1, (b) target row 6 (the coefficient-1 row the
   assembly actually uses). *)
Lemma piu_zz_l2a_alt3_add_mult_row1 :
  forall (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
          c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6
          e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6 t : Q),
  qeqT (piu_zz_l2a_qdet 6
    (cons (piu_zz_l2a2_r6 a1 a2 a3 a4 a5 a6)
      (cons (piu_zz_l2a2_r6 b1 b2 b3 b4 b5 b6)
        (cons (piu_zz_l2a2_r6 c1 c2 c3 c4 c5 c6)
          (cons (piu_zz_l2a2_r6 d1 d2 d3 d4 d5 d6)
            (cons (piu_zz_l2a2_r6 e1 e2 e3 e4 e5 e6)
              (cons (piu_zz_l2a2_r6 f1 f2 f3 f4 f5 f6) nil)))))))
       (piu_zz_l2a_qdet 6
    (cons (piu_zz_l2a2_r6 (a1 + t*b1)%Q (a2 + t*b2)%Q (a3 + t*b3)%Q
                          (a4 + t*b4)%Q (a5 + t*b5)%Q (a6 + t*b6)%Q)
      (cons (piu_zz_l2a2_r6 b1 b2 b3 b4 b5 b6)
        (cons (piu_zz_l2a2_r6 c1 c2 c3 c4 c5 c6)
          (cons (piu_zz_l2a2_r6 d1 d2 d3 d4 d5 d6)
            (cons (piu_zz_l2a2_r6 e1 e2 e3 e4 e5 e6)
              (cons (piu_zz_l2a2_r6 f1 f2 f3 f4 f5 f6) nil))))))).
Proof.
  intros a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
         c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6
         e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6 t.
  apply qeqT_intro. unfold piu_zz_l2a2_r6. cbn. ring.
Defined.

Lemma piu_zz_l2a_alt3_add_mult_row56 :
  forall (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
          c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6
          e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6 t : Q),
  qeqT (piu_zz_l2a_qdet 6
    (cons (piu_zz_l2a2_r6 a1 a2 a3 a4 a5 a6)
      (cons (piu_zz_l2a2_r6 b1 b2 b3 b4 b5 b6)
        (cons (piu_zz_l2a2_r6 c1 c2 c3 c4 c5 c6)
          (cons (piu_zz_l2a2_r6 d1 d2 d3 d4 d5 d6)
            (cons (piu_zz_l2a2_r6 e1 e2 e3 e4 e5 e6)
              (cons (piu_zz_l2a2_r6 f1 f2 f3 f4 f5 f6) nil)))))))
       (piu_zz_l2a_qdet 6
    (cons (piu_zz_l2a2_r6 a1 a2 a3 a4 a5 a6)
      (cons (piu_zz_l2a2_r6 b1 b2 b3 b4 b5 b6)
        (cons (piu_zz_l2a2_r6 c1 c2 c3 c4 c5 c6)
          (cons (piu_zz_l2a2_r6 d1 d2 d3 d4 d5 d6)
            (cons (piu_zz_l2a2_r6 e1 e2 e3 e4 e5 e6)
              (cons (piu_zz_l2a2_r6 (f1 + t*e1)%Q (f2 + t*e2)%Q
                            (f3 + t*e3)%Q (f4 + t*e4)%Q
                            (f5 + t*e5)%Q (f6 + t*e6)%Q) nil))))))).
Proof.
  intros a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
         c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6
         e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6 t.
  apply qeqT_intro. unfold piu_zz_l2a2_r6. cbn. ring.
Defined.

(* ================================================================== *)
(* Part C. Kernel-row combination, zero kill, and the main bridge.    *)
(*                                                                    *)
(* M1_6 = sylvT with row 6 := (z^2 f, z f, f, z^2 h, z h, h) written  *)
(* in the explicit expanded z-polynomial forms, so that the           *)
(* hypotheses, after unfolding, rewrite onto them verbatim.  The      *)
(* combo identity det(sylvT) = det(M1_6) is a raw ring identity:      *)
(* expanding by multilinearity in row 6, every extra term is a        *)
(* repeated-row determinant, which vanishes term by term (ALT-2       *)
(* content).  Mechanics: rewriting with Qeq hypotheses cannot cross   *)
(* an opaque qdet application (no Proper instance is registered for   *)
(* qdet), so the zero kill first exposes the raw arithmetic by cbn    *)
(* and then rewrites; ring annihilates the zero-coefficient           *)
(* monomials.                                                         *)
(* ================================================================== *)

Definition piu_zz_l2a2_M1_6 (a b c r z : Q) : list (list Q) :=
  cons (piu_zz_l2a_row6 1 0 0 c 0 0)
    (cons (piu_zz_l2a_row6 a 1 0 (b * (r * r)) c 0)
      (cons (piu_zz_l2a_row6 b a 1 (a * (r * r * r * r)) (b * (r * r)) c)
        (cons (piu_zz_l2a_row6 c b a (r * r * r * r * r * r)
                 (a * (r * r * r * r)) (b * (r * r)))
          (cons (piu_zz_l2a_row6 0 c b 0 (r * r * r * r * r * r)
                   (a * (r * r * r * r)))
            (cons (piu_zz_l2a_row6
                    ((z*z)*(z*z*z + a*(z*z) + b*z + c))%Q
                    (z*(z*z*z + a*(z*z) + b*z + c))%Q
                    (z*z*z + a*(z*z) + b*z + c)%Q
                    ((z*z)*(c*(z*z*z) + b*(r*r)*(z*z)
                             + a*(r*r*r*r)*z + r*r*r*r*r*r))%Q
                    (z*(c*(z*z*z) + b*(r*r)*(z*z)
                         + a*(r*r*r*r)*z + r*r*r*r*r*r))%Q
                    (c*(z*z*z) + b*(r*r)*(z*z)
                     + a*(r*r*r*r)*z + r*r*r*r*r*r)%Q) nil))))).

Definition piu_zz_l2a2_M1z_6 (a b c r z : Q) : list (list Q) :=
  cons (piu_zz_l2a_row6 1 0 0 c 0 0)
    (cons (piu_zz_l2a_row6 a 1 0 (b * (r * r)) c 0)
      (cons (piu_zz_l2a_row6 b a 1 (a * (r * r * r * r)) (b * (r * r)) c)
        (cons (piu_zz_l2a_row6 c b a (r * r * r * r * r * r)
                 (a * (r * r * r * r)) (b * (r * r)))
          (cons (piu_zz_l2a_row6 0 c b 0 (r * r * r * r * r * r)
                   (a * (r * r * r * r)))
            (cons (piu_zz_l2a_row6 ((z*z)*0)%Q (z*0)%Q 0%Q
                                   ((z*z)*0)%Q (z*0)%Q 0%Q) nil))))).

(* combo6: the kernel-row combination as a single ring identity
   (five fused row-addition instances). *)
Lemma piu_zz_l2a2_combo6 : forall (a b c r z : Q),
  qeqT (piu_zz_l2a_qdet 6 (piu_zz_l2a_sylvT a b c r))
       (piu_zz_l2a_qdet 6 (piu_zz_l2a2_M1_6 a b c r z)).
Proof.
  intros a b c r z. apply qeqT_intro.
  unfold piu_zz_l2a_sylvT, piu_zz_l2a2_M1_6, piu_zz_l2a_row6. cbn. ring.
Defined.

(* Zero-row cofactor vanishing at the M1z shape. *)
Lemma piu_zz_l2a2_M1z_zero6 : forall (a b c r z : Q),
  qeqT (piu_zz_l2a_qdet 6 (piu_zz_l2a2_M1z_6 a b c r z)) 0%Q.
Proof.
  intros a b c r z. apply qeqT_intro.
  unfold piu_zz_l2a2_M1z_6, piu_zz_l2a_row6. cbn. ring.
Defined.

(* The main bridge: a common root of f and h implies vanishing
   resultant, at the landed interface of the degree-6 instance. *)
Theorem piu_zz_l2a_common_root_resultant_zero :
  forall (a b c r z : Q),
    qeqT (piu_zz_jury_poly a b c z) 0%Q ->
    qeqT (piu_zz_l2a_rev_poly a b c r z) 0%Q ->
    qeqT (piu_zz_l2a_resultant a b c r) 0%Q.
Proof.
  intros a b c r z Hf Hh.
  pose proof (match Hf in qeqT x y return (x == y)%Q
              with qeqT_intro _ _ e => e end) as Hfe.
  pose proof (match Hh in qeqT x y return (x == y)%Q
              with qeqT_intro _ _ e => e end) as Hhe.
  pose proof (match piu_zz_l2a2_combo6 a b c r z
              in qeqT x y return (x == y)%Q
              with qeqT_intro _ _ e => e end) as Hce.
  apply qeqT_intro. unfold piu_zz_l2a_resultant. eapply Qeq_trans.
  - exact Hce.
  - unfold piu_zz_l2a2_M1_6. cbn.
    unfold piu_zz_jury_poly in Hfe. unfold piu_zz_l2a_rev_poly in Hhe.
    rewrite Hfe, Hhe. ring.
Defined.

(* ================================================================== *)
(* Part D. Engine instance closure at r = 25000.  The generic bridge  *)
(* instantiates at the engine coefficients with no extra ring cost.   *)
(* The no-common-root face is stated in Set-carried form: the two     *)
(* common-root certificates produce the contradictory pair of the     *)
(* engine resultant, the qeqT vanishing certificate paired with the   *)
(* landed QneqT nonvanishing pin piu_zz_l2a_resultant_engine_qneq     *)
(* (the numeric decision itself lives in the landed module).          *)
(* ================================================================== *)

Theorem piu_zz_l2a2_engine_common_root_resultant_zero :
  forall z : Q,
    qeqT (piu_zz_jury_poly piu_zz_Ainf piu_zz_Binf piu_zz_Cinf z) 0%Q ->
    qeqT (piu_zz_l2a_rev_poly piu_zz_Ainf piu_zz_Binf piu_zz_Cinf
            piu_zz_jury_engine_radius z) 0%Q ->
    qeqT piu_zz_l2a_resultant_engine_value 0%Q.
Proof.
  intros z Hf Hh.
  exact (piu_zz_l2a_common_root_resultant_zero
           piu_zz_Ainf piu_zz_Binf piu_zz_Cinf
           piu_zz_jury_engine_radius z Hf Hh).
Defined.

Theorem piu_zz_l2a2_engine_no_common_root :
  forall z : Q,
    qeqT (piu_zz_jury_poly piu_zz_Ainf piu_zz_Binf piu_zz_Cinf z) 0%Q ->
    qeqT (piu_zz_l2a_rev_poly piu_zz_Ainf piu_zz_Binf piu_zz_Cinf
            piu_zz_jury_engine_radius z) 0%Q ->
    prod (qeqT piu_zz_l2a_resultant_engine_value 0%Q)
         (QneqT piu_zz_l2a_resultant_engine_value 0%Q).
Proof.
  intros z Hf Hh.
  exact (pair (piu_zz_l2a2_engine_common_root_resultant_zero z Hf Hh)
              piu_zz_l2a_resultant_engine_qneq).
Defined.

(* ------------------------------------------------------------------ *)
(* Audit: assumption accounting, one Print Assumptions per theorem,   *)
(* and the data-level extraction probe.                               *)
(* ------------------------------------------------------------------ *)

Print Assumptions piu_zz_l2a2_qeval_f1.
Print Assumptions piu_zz_l2a2_qeval_f2.
Print Assumptions piu_zz_l2a2_qeval_h1.
Print Assumptions piu_zz_l2a2_qeval_h2.
Print Assumptions piu_zz_l2a2_quad_combo.
Print Assumptions piu_zz_l2a2_quad_M1z_zero.
Print Assumptions piu_zz_l2a2_quad_common_root_resultant_zero.
Print Assumptions piu_zz_l2a_alt1_swap_adjacent56.
Print Assumptions piu_zz_l2a_alt2_equal_rows56_zero.
Print Assumptions piu_zz_l2a_alt3_add_mult_row1.
Print Assumptions piu_zz_l2a_alt3_add_mult_row56.
Print Assumptions piu_zz_l2a2_combo6.
Print Assumptions piu_zz_l2a2_M1z_zero6.
Print Assumptions piu_zz_l2a_common_root_resultant_zero.
Print Assumptions piu_zz_l2a2_engine_common_root_resultant_zero.
Print Assumptions piu_zz_l2a2_engine_no_common_root.

Extraction "piu_zz_l2a2_gd2q02_data.ml" piu_zz_l2a2_sylv2T piu_zz_l2a2_qpoly
  piu_zz_l2a2_qrev piu_zz_l2a2_M1q piu_zz_l2a2_M1_6 piu_zz_l2a2_M1z_6.
