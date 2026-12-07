(* ===================================================================== *)
(* Mission.  Cubic-decay tail machine for the partial sums of the Beukers *)
(*            zeta(3) series.  For the closed-form term zb3_term n m =    *)
(*            C(n+m,n) B(n+m,n)^3 and partial sums zb3_Isum: (1) the      *)
(*            exact ratio law term(n,j+1)*(j+1)*D^3 = term(n,j)*(n+j+1)^4 *)
(*            (D = 2n+j+2); (2) the window decay step term(n,j+1)*(j+3)   *)
(*            <= term(n,j)*(j+1); (3) the potential bound Isum(n,M) +     *)
(*            (M+1)*term(n,M) nonincreasing in M inside n^2 <= j+1; (4)   *)
(*            the prefix bound Isum(S m, m^2+2m) <= (1/8)(1/40)^m from a  *)
(*            pointwise cap certificate over the telescoping weight       *)
(*            W j = 1/((j+1)(j+2)); (5) Isum(S m, M) <= (1/4)(1/40)^m.    *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Qfield/Lia/Setoid; this       *)
(*            development: S01_BaseRing, S02_CauchyComplete (Set faces    *)
(*            QeqT/QleT'/QltT), S03_QExp (q_fact, q_pow), BeukersLists    *)
(*            (bkC), abl_z3_itg_carrier (zb3_term, zb3_Isum,              *)
(*            zb3_term_pos), u5c_zeta2_gapA, u5c_zeta2_a2_tail,           *)
(*            u5c_zeta2_gapB.                                             *)
(* References. F. Beukers, A note on the irrationality of zeta(2) and     *)
(*            zeta(3), Bull. London Math. Soc. 11 (1979).                 *)
(* Constructivity. Statement faces are Set-carried: equalities as QeqT,   *)
(*            order as QleT', positivity as QltT (bool reflections from   *)
(*            S02_CauchyComplete; no sigT embedding of a Prop component); *)
(*            the pointwise cap certificate is an explicit QleT'          *)
(*            premise; nat size conditions are decidable.  Zero        *)
(*            axioms, zero admits; proofs may reason in Prop internally;  *)
(*            every statement lemma closes with Defined; vm_compute      *)
(*            only in the three concrete numeric pins.                    *)
(* Build.    rocq c -native-compiler no -q -Q <development root> ""       *)
(*            abl_z3_tail.v (Rocq 9.3), single shot, same .vo chain.      *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import BeukersLists.
Require Import abl_z3_itg_carrier.
Require Import u5c_zeta2_gapA u5c_zeta2_a2_tail u5c_zeta2_gapB.

Open Scope Q_scope.

(* ============================================================ *)
(* Sec 0.  Positivity atoms for the nonzero side goals of [field]: *)
(* factorials, rational images of nats, and their positive sums    *)
(* and products, discharged from QltT witnesses.                  *)
(* ============================================================ *)

(* The once- and twice-incremented rational image of a nat is
   strictly positive (the image itself is nonnegative). *)
Lemma zb3_qsucc_pos : forall k : nat, QltT 0 (1 + (Z.of_nat k # 1)).
Proof.
  intro k. apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden Qplus].
  rewrite ?Pos.mul_1_r. lia.
Defined.

Lemma zb3_qsucc2_pos : forall k : nat, QltT 0 (1 + (1 + (Z.of_nat k # 1))).
Proof.
  intro k. apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden Qplus].
  rewrite ?Pos.mul_1_r. lia.
Defined.

Ltac zb3_nz_pos :=
  first [ apply q_fact_pos
        | apply zb2_ga_natpos_lt; lia
        | apply zb3_qsucc_pos
        | apply zb3_qsucc2_pos
        | apply qmult_ltT_0_compat; zb3_nz_pos ].

Ltac zb3_nz :=
  repeat split;
  let Hz0 := fresh "Hz0" in intro Hz0;
  refine (match q_neq_of_lt _ _ (qeq_imp_qeqT _ _ Hz0) with end);
  zb3_nz_pos.

(* ============================================================ *)
(* Sec 1.  The exact ratio law (division-free QeqT form).         *)
(* ============================================================ *)

(* Ratio law: term(n, j+1)*(j+1)*D^3 = term(n, j)*(n+j+1)^4 with
   D = 2n+j+2, i.e. the division-free form of the termwise ratio
   r_j = (n+j+1)^4 / ((j+1) * D^3). *)
Lemma zb3_term_ratio : forall n j : nat,
  QeqT (zb3_term n (Datatypes.S j)
        * ((Z.of_nat (Datatypes.S j) # 1)
           * ((Z.of_nat (n + Datatypes.S j + n + 1) # 1)
              * ((Z.of_nat (n + Datatypes.S j + n + 1) # 1)
                 * (Z.of_nat (n + Datatypes.S j + n + 1) # 1)))))
       (zb3_term n j
        * ((Z.of_nat (n + Datatypes.S j) # 1)
           * ((Z.of_nat (n + Datatypes.S j) # 1)
              * ((Z.of_nat (n + Datatypes.S j) # 1)
                 * (Z.of_nat (n + Datatypes.S j) # 1))))).
Proof.
  intros n j. apply qeq_imp_qeqT. unfold zb3_term.
  replace (n + Datatypes.S j + n + 1)%nat with (Datatypes.S (n + j + n + 1)) by lia.
  replace (n + Datatypes.S j)%nat with (Datatypes.S (n + j)) by lia.
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (n + j))).
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (n + j + n + 1))).
  pose proof (zb2_ga_bkC_step n j) as Hs.
  replace (n + Datatypes.S j)%nat with (Datatypes.S (n + j)) in Hs by lia.
  assert (Hseq : (bkC (Datatypes.S (n + j)) n * Datatypes.S j)%nat
                 = (bkC (n + j) n * (Datatypes.S (n + j)))%nat)
    by (exact (S07_RealSetoidExpLog.RealSetoid.Id_eq _ _ Hs)).
  assert (HbkQ : (Z.of_nat (bkC (Datatypes.S (n + j)) n) # 1)
                 * (Z.of_nat (Datatypes.S j) # 1)
              == (Z.of_nat (bkC (n + j) n) # 1)
                 * (Z.of_nat (Datatypes.S (n + j)) # 1)).
  { assert (Hz : (Z.of_nat (bkC (Datatypes.S (n + j)) n) * Z.of_nat (Datatypes.S j)
               = Z.of_nat (bkC (n + j) n) * Z.of_nat (Datatypes.S (n + j)))%Z).
    { rewrite <- !Nat2Z.inj_mul. f_equal. exact Hseq. }
    unfold Qeq. cbn [Qnum Qden Qmult]. rewrite Hz. lia. }
  transitivity ((Z.of_nat (bkC (Datatypes.S (n + j)) n) # 1)
                * (Z.of_nat (Datatypes.S j) # 1)
                * ((Z.of_nat (Datatypes.S (n + j)) # 1)
                   * ((Z.of_nat (Datatypes.S (n + j)) # 1)
                      * (Z.of_nat (Datatypes.S (n + j)) # 1)))
                * (q_fact (n + j) * q_fact n / q_fact (n + j + n + 1))
                * (q_fact (n + j) * q_fact n / q_fact (n + j + n + 1))
                * (q_fact (n + j) * q_fact n / q_fact (n + j + n + 1))).
  { field; zb3_nz. }
  rewrite HbkQ.
  field; zb3_nz.
Defined.

(* ============================================================ *)
(* Sec 2.  Cubic composite factor and the decay step.             *)
(* ============================================================ *)

(* Cubic composite factor: inside the window, the numerator part
   (n+j+1)^4 * (j+3) is at most (j+1) * ((j+1) * D^3).  Assembled
   from the A2 factor, the B factor and the trivial factor
   n+j+1 <= D, composed in product order. *)
Lemma zb3_ib_ND_le : forall n j : nat,
  (2 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' ((Z.of_nat (n + j + 1) # 1)
         * ((Z.of_nat (n + j + 1) # 1)
            * ((Z.of_nat (n + j + 1) # 1)
               * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1)))))
        ((Z.of_nat (j + 1) # 1)
         * ((Z.of_nat (Datatypes.S j) # 1)
            * ((Z.of_nat (2 * n + j + 2) # 1)
               * ((Z.of_nat (2 * n + j + 2) # 1)
                  * (Z.of_nat (2 * n + j + 2) # 1))))).
Proof.
  intros n j Hn Hj Hsq.
  assert (Hj3 : (3 <= j)%nat).
  { assert (Hnn : (2 * 2 <= n * n)%nat) by (apply Nat.mul_le_mono; lia). lia. }
  apply Qle_to_QleT'.
  assert (Ha0T : QleT' 0 ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))).
  { apply Qle_to_QleT'. apply Qmult_le_0_compat.
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))).
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (j + 3))). }
  assert (Hc0T : QleT' 0 ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))).
  { apply Qle_to_QleT'. apply Qmult_le_0_compat.
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))).
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))). }
  assert (Ha1T : QleT' 0 (((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                          * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)))).
  { apply Qle_to_QleT'. apply Qmult_le_0_compat.
    - exact (QleT'_to_Qle _ _ Ha0T).
    - exact (QleT'_to_Qle _ _ Hc0T). }
  pose proof (zb2_ib_A2_le n j Hn Hj3) as HA.
  pose proof (zb2_ga_B_le n j Hsq) as HB.
  replace (j + 1)%nat with (Datatypes.S j)%nat in HB by lia.
  assert (H1T : QleT' (((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                       * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)))
                      (((Z.of_nat (j + 1) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
                       * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1))))
    by (apply (zb2_ga_mult_le _ _ _ _ Ha0T Hc0T HA HB)).
  assert (HCle : (n + j + 1 <= 2 * n + j + 2)%nat) by lia.
  assert (H2T : QleT' ((((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                        * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)))
                       * (Z.of_nat (n + j + 1) # 1))
                      ((((Z.of_nat (j + 1) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
                        * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))
                       * (Z.of_nat (2 * n + j + 2) # 1)))
    by (apply (zb2_ga_mult_le _ _ _ _ Ha1T (zb2_ga_natpos_ge (n + j + 1)) H1T
                 (zb2gb_Qnat_le (n + j + 1) (2 * n + j + 2) HCle))).
  assert (E1 : ((Z.of_nat (n + j + 1) # 1)
                * ((Z.of_nat (n + j + 1) # 1)
                   * ((Z.of_nat (n + j + 1) # 1)
                      * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1)))))
             == (((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                 * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)))
                * (Z.of_nat (n + j + 1) # 1)) by ring.
  rewrite E1.
  apply (Qle_trans _ ((((Z.of_nat (j + 1) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
                       * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))
                      * (Z.of_nat (2 * n + j + 2) # 1))).
  - exact (QleT'_to_Qle _ _ H2T).
  - assert (E2 : ((((Z.of_nat (j + 1) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
                   * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))
                  * (Z.of_nat (2 * n + j + 2) # 1))
               == (Z.of_nat (j + 1) # 1)
                  * ((Z.of_nat (Datatypes.S j) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1)
                        * ((Z.of_nat (2 * n + j + 2) # 1)
                           * (Z.of_nat (2 * n + j + 2) # 1))))) by ring.
    rewrite E2. apply Qle_refl.
Defined.

(* Cubic decay step: inside the window, term(n, j+1)*(j+3) is at
   most term(n, j)*(j+1).  The ratio law rescales the left side to
   term(n,j)*(n+j+1)^4*(j+3), the composite factor bounds it by
   term(n,j)*(j+1)*(j+1)*D^3, and the positive factor D^3*(j+1)
   cancels. *)
Theorem zb3_ib_term_step : forall n j : nat,
  (2 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' (zb3_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
        (zb3_term n j * (Z.of_nat (j + 1) # 1)).
Proof.
  intros n j Hn Hj Hsq.
  assert (HDT : QltT 0 ((Z.of_nat (Datatypes.S j) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1)
                        * ((Z.of_nat (2 * n + j + 2) # 1)
                           * (Z.of_nat (2 * n + j + 2) # 1)))))
    by zb3_nz_pos.
  pose proof (qeqT_imp_qeq _ _ (zb3_term_ratio n j)) as Hr.
  replace (n + Datatypes.S j + n + 1)%nat with (2 * n + j + 2)%nat in Hr by lia.
  replace (n + Datatypes.S j)%nat with (n + j + 1)%nat in Hr by lia.
  pose proof (zb3_ib_ND_le n j Hn Hj Hsq) as HN.
  pose proof (QltT_to_Qlt _ _ (zb3_term_pos n j)) as Htp.
  assert (Htp0 : 0 <= zb3_term n j) by (apply (Qlt_le_weak 0); exact Htp).
  assert (Htp0T : QleT' 0 (zb3_term n j)) by (apply Qle_to_QleT'; exact Htp0).
  assert (HN0 : 0 <= (Z.of_nat (n + j + 1) # 1)
                     * ((Z.of_nat (n + j + 1) # 1)
                        * ((Z.of_nat (n + j + 1) # 1)
                           * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))))).
  { apply Qmult_le_0_compat.
    - apply QleT'_to_Qle. apply (zb2_ga_natpos_ge (n + j + 1)).
    - apply Qmult_le_0_compat.
      + apply QleT'_to_Qle. apply (zb2_ga_natpos_ge (n + j + 1)).
      + apply Qmult_le_0_compat.
        * apply QleT'_to_Qle. apply (zb2_ga_natpos_ge (n + j + 1)).
        * apply Qmult_le_0_compat
          ; [ apply (QleT'_to_Qle _ _); apply (zb2_ga_natpos_ge (n + j + 1))
            | apply (QleT'_to_Qle _ _); apply (zb2_ga_natpos_ge (j + 3)) ]. }
  assert (HN0T : QleT' 0 ((Z.of_nat (n + j + 1) # 1)
                          * ((Z.of_nat (n + j + 1) # 1)
                             * ((Z.of_nat (n + j + 1) # 1)
                                * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))))))
    by (apply Qle_to_QleT'; exact HN0).
  apply (zb2_ga_cancel_r (zb3_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
           (zb3_term n j * (Z.of_nat (j + 1) # 1))
           ((Z.of_nat (Datatypes.S j) # 1)
            * ((Z.of_nat (2 * n + j + 2) # 1)
               * ((Z.of_nat (2 * n + j + 2) # 1)
                  * (Z.of_nat (2 * n + j + 2) # 1)))) HDT).
  apply Qle_to_QleT'.
  assert (E1 : (zb3_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
               * ((Z.of_nat (Datatypes.S j) # 1)
                  * ((Z.of_nat (2 * n + j + 2) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1)
                        * (Z.of_nat (2 * n + j + 2) # 1))))
            == (zb3_term n (Datatypes.S j)
                * ((Z.of_nat (Datatypes.S j) # 1)
                   * ((Z.of_nat (2 * n + j + 2) # 1)
                      * ((Z.of_nat (2 * n + j + 2) # 1)
                         * (Z.of_nat (2 * n + j + 2) # 1)))))
               * (Z.of_nat (j + 3) # 1))
    by ring.
  assert (E2 : (zb3_term n j
                * ((Z.of_nat (n + j + 1) # 1)
                   * ((Z.of_nat (n + j + 1) # 1)
                      * ((Z.of_nat (n + j + 1) # 1)
                         * (Z.of_nat (n + j + 1) # 1)))))
               * (Z.of_nat (j + 3) # 1)
            == zb3_term n j
               * ((Z.of_nat (n + j + 1) # 1)
                  * ((Z.of_nat (n + j + 1) # 1)
                     * ((Z.of_nat (n + j + 1) # 1)
                        * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))))))
    by ring.
  apply (Qle_trans _ (zb3_term n j
        * ((Z.of_nat (n + j + 1) # 1)
           * ((Z.of_nat (n + j + 1) # 1)
              * ((Z.of_nat (n + j + 1) # 1)
                 * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))))))).
  - rewrite E1. rewrite Hr. rewrite E2. apply Qle_refl.
  - assert (HE : (zb3_term n j * (Z.of_nat (j + 1) # 1))
                 * ((Z.of_nat (Datatypes.S j) # 1)
                    * ((Z.of_nat (2 * n + j + 2) # 1)
                       * ((Z.of_nat (2 * n + j + 2) # 1)
                          * (Z.of_nat (2 * n + j + 2) # 1))))
              == zb3_term n j
                 * ((Z.of_nat (j + 1) # 1)
                    * ((Z.of_nat (Datatypes.S j) # 1)
                       * ((Z.of_nat (2 * n + j + 2) # 1)
                          * ((Z.of_nat (2 * n + j + 2) # 1)
                             * (Z.of_nat (2 * n + j + 2) # 1))))))
      by ring.
    rewrite HE.
    exact (QleT'_to_Qle _ _
             (zb2_ga_mult_le (zb3_term n j) (zb3_term n j)
                ((Z.of_nat (n + j + 1) # 1)
                 * ((Z.of_nat (n + j + 1) # 1)
                    * ((Z.of_nat (n + j + 1) # 1)
                       * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1)))))
                ((Z.of_nat (j + 1) # 1)
                 * ((Z.of_nat (Datatypes.S j) # 1)
                    * ((Z.of_nat (2 * n + j + 2) # 1)
                       * ((Z.of_nat (2 * n + j + 2) # 1)
                          * (Z.of_nat (2 * n + j + 2) # 1)))))
                Htp0T HN0T (Qle_to_QleT' _ _ (Qle_refl _)) HN)).
Defined.

(* Potential monotonicity: inside the window the potential
   E(j) = term(n,j)*(j+1)*(j+2) is nonincreasing in j. *)
Lemma zb3_ib_term_E_mono : forall n j : nat,
  (2 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' (zb3_term n (Datatypes.S j) * (Z.of_nat (j + 2) # 1)
         * (Z.of_nat (j + 3) # 1))
        (zb3_term n j * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1)).
Proof.
  intros n j Hn Hj Hsq.
  pose proof (zb3_ib_term_step n j Hn Hj Hsq) as Hstep.
  replace (j + 1)%nat with (Datatypes.S j)%nat in Hstep by lia.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ Hstep) as Hs.
  pose proof (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (j + 2))) as Hj2ge.
  assert (E1 : (zb3_term n (Datatypes.S j) * (Z.of_nat (j + 2) # 1)
                * (Z.of_nat (j + 3) # 1))
             == (zb3_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
                * (Z.of_nat (j + 2) # 1))
    by ring.
  rewrite E1. exact (Qmult_le_compat_r _ _ _ Hs Hj2ge).
Defined.

(* ============================================================ *)
(* Sec 3.  Potential bound by induction, and the tail machine.    *)
(* ============================================================ *)

(* Potential bound: inside the window, the potential
   Isum(n,M) + (M+1)*term(n,M) is nonincreasing in M. *)
Lemma zb3_ib_pot_bound : forall n J M : nat,
  (J <= M)%nat -> (2 <= J)%nat -> (2 <= n)%nat -> (n * n <= Datatypes.S J)%nat ->
  QleT' (zb3_Isum n M + (Z.of_nat (Datatypes.S M) # 1) * zb3_term n M)
        (zb3_Isum n J + (Z.of_nat (Datatypes.S J) # 1) * zb3_term n J).
Proof.
  intros n J M HJM HJ2 Hn Hsq.
  apply Qle_to_QleT'.
  revert HJM.
  induction M as [| M IH]; intro HJM.
  - exfalso. lia.
  - destruct (Nat.eq_dec J (Datatypes.S M)) as [Heq | Hne].
    + subst J. apply Qle_refl.
    + assert (HJM' : (J <= M)%nat) by lia.
      assert (HM2 : (2 <= M)%nat) by lia.
      assert (HsqM : (n * n <= Datatypes.S M)%nat) by lia.
      pose proof (IH HJM') as IHq.
      pose proof (zb3_ib_term_step n M Hn HM2 HsqM) as Hstep.
      replace (M + 1)%nat with (Datatypes.S M)%nat in Hstep by lia.
      assert (Hs2 : Qle ((Z.of_nat (M + 3) # 1) * zb3_term n (Datatypes.S M))
                        ((Z.of_nat (Datatypes.S M) # 1) * zb3_term n M)).
      { pose proof (QleT'_to_Qle _ _ Hstep) as Hs0.
        assert (Ea : (Z.of_nat (M + 3) # 1) * zb3_term n (Datatypes.S M)
                   == zb3_term n (Datatypes.S M) * (Z.of_nat (M + 3) # 1)) by ring.
        assert (Eb : (Z.of_nat (Datatypes.S M) # 1) * zb3_term n M
                   == zb3_term n M * (Z.of_nat (Datatypes.S M) # 1)) by ring.
        rewrite Ea, Eb. exact Hs0. }
      cbn [zb3_Isum].
      assert (Hnat3 : (M + 3)%nat
                      = Datatypes.S (Datatypes.S (Datatypes.S M))%nat) by lia.
      assert (Hq3 : (Z.of_nat (M + 3) # 1) == 3 + (Z.of_nat M # 1)).
      { rewrite Hnat3.
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc (Datatypes.S (Datatypes.S M)))).
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc (Datatypes.S M))).
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc M)).
        ring. }
      assert (E : zb3_Isum n M + zb3_term n (Datatypes.S M)
                  + (Z.of_nat (Datatypes.S (Datatypes.S M)) # 1)
                    * zb3_term n (Datatypes.S M)
               == zb3_Isum n M
                  + (Z.of_nat (M + 3) # 1) * zb3_term n (Datatypes.S M)).
      { rewrite Hq3.
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc (Datatypes.S M))).
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc M)).
        ring. }
      rewrite E.
      apply (Qle_trans _ (zb3_Isum n M
                          + (Z.of_nat (Datatypes.S M) # 1) * zb3_term n M)).
      * apply (Qplus_le_compat _ _ _ _ (Qle_refl _) Hs2).
      * exact IHq.
Defined.

(* Tail machine: once inside the window at J, every partial sum
   beyond J is capped by Isum(n,J) + (J+1)*term(n,J). *)
Theorem zb3_ib_Isum_tail_conv : forall n J M : nat,
  (J <= M)%nat -> (2 <= J)%nat -> (2 <= n)%nat -> (n * n <= Datatypes.S J)%nat ->
  QleT' (zb3_Isum n M)
        (zb3_Isum n J + (Z.of_nat (Datatypes.S J) # 1) * zb3_term n J).
Proof.
  intros n J M HJM HJ2 Hn Hsq.
  pose proof (zb3_ib_pot_bound n J M HJM HJ2 Hn Hsq) as Hpot.
  apply Qle_to_QleT'.
  apply (Qle_trans (zb3_Isum n M)
                   (zb3_Isum n M + (Z.of_nat (Datatypes.S M) # 1) * zb3_term n M)).
  - apply (Qle_trans (zb3_Isum n M) (zb3_Isum n M + 0)).
    + rewrite Qplus_0_r. apply Qle_refl.
    + apply (Qplus_le_compat _ _ _ _ (Qle_refl _)).
      apply Qmult_le_0_compat.
      * apply QleT'_to_Qle. apply zb2_ga_natpos_ge.
      * apply (Qlt_le_weak 0). apply QltT_to_Qlt. apply zb3_term_pos.
  - exact (QleT'_to_Qle _ _ Hpot).
Defined.

(* ============================================================ *)
(* Sec 4.  Weight face and the prefix bound machine (the          *)
(* pointwise cap certificate is an explicit QleT' premise).    *)
(* ============================================================ *)

(* Weight face: W j = 1 / ((j+1) * (j+2)). *)
Definition zb3_ia_W (j : nat) : Q :=
  1 / ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1)).

(* Weight partial sum: Wsum J = sum_{j<J} W j = 1 - 1/(J+1), the
   exact closed form of the telescoping partial fraction. *)
Definition zb3_ia_Wsum (J : nat) : Q := 1 - 1 / (Z.of_nat (Datatypes.S J) # 1).

(* Multiplicative cancellation: for positive w, a * (1/w) * w = a. *)
Lemma zb3_ia_field_canc : forall a w : Q, QltT 0 w -> QeqT (a * / w * w) a.
Proof.
  intros a w Hw. apply qeq_imp_qeqT.
  assert (Hwne : ~ (w == 0)).
  { intro Hz0. destruct (q_neq_of_lt w Hw (qeq_imp_qeqT w 0 Hz0)). }
  rewrite <- Qmult_assoc.
  rewrite <- (Qmult_comm w (/ w)).
  rewrite (Qmult_inv_r w Hwne). apply Qmult_1_r.
Defined.

(* Telescoping step of the weight partial sum:
   Wsum (J+1) = Wsum J + W J. *)
Lemma zb3_ia_Wsum_step : forall J' : nat,
  QeqT (zb3_ia_Wsum (Datatypes.S J')) (zb3_ia_Wsum J' + zb3_ia_W J').
Proof.
  intro J'. apply qeq_imp_qeqT. unfold zb3_ia_Wsum, zb3_ia_W.
  replace (J' + 2)%nat with (Datatypes.S (Datatypes.S J'))%nat by lia.
  rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc (Datatypes.S J'))).
  rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc J')).
  field; zb3_nz.
Defined.

(* The weight partial sum never exceeds 1. *)
Lemma zb3_ia_Wsum_le_1 : forall J : nat, QleT' (zb3_ia_Wsum J) 1.
Proof.
  intro J. apply Qle_to_QleT'. unfold zb3_ia_Wsum. unfold Qle.
  destruct (Z.of_nat (Datatypes.S J)) as [| p | p] eqn:E.
  - unfold Qminus. cbn [Qnum Qden Qinv Qdiv Qmult Qplus Qopp]. lia.
  - unfold Qminus. cbn [Qnum Qden Qinv Qdiv Qmult Qplus Qopp].
    rewrite ?Pos.mul_1_r. lia.
  - exfalso. pose proof (Nat2Z.is_nonneg (Datatypes.S J)) as Hp.
    rewrite E in Hp. lia.
Defined.

(* Scalar extraction of the sum machine: a per-term cap by c * W j
   lifts to a prefix cap Isum(n, J-1) <= c * Wsum J. *)
Lemma zb3_ia_Isum_scalar : forall n J : nat, forall c : Q,
  (1 <= J)%nat ->
  (forall j : nat, (j < J)%nat -> QleT' (zb3_term n j) (c * zb3_ia_W j)) ->
  QleT' (zb3_Isum n (J - 1)) (c * zb3_ia_Wsum J).
Proof.
  intros n J c. induction J as [| J IH]; intro HJ.
  - exfalso. lia.
  - destruct J as [| J'].
    + (* base tier J = 1 *)
      intro Hterm.
      replace (Datatypes.S 0 - 1)%nat with 0%nat by lia.
      cbn [zb3_Isum].
      specialize (Hterm 0%nat (Nat.lt_0_succ 0)).
      assert (HE : zb3_ia_Wsum 1 == zb3_ia_W 0).
      { unfold zb3_ia_Wsum, zb3_ia_W, Qeq, Qplus, Qminus, Qdiv, Qmult, Qinv.
        simpl. lia. }
      apply Qle_to_QleT'. rewrite HE. exact (QleT'_to_Qle _ _ Hterm).
    + (* step tier J = S (S J') >= 2 *)
      intro Hterm.
      replace (Datatypes.S (Datatypes.S J') - 1)%nat with (Datatypes.S J') by lia.
      assert (HJ' : (1 <= Datatypes.S J')%nat) by lia.
      assert (Hterm' : forall j : nat, (j < Datatypes.S J')%nat ->
                QleT' (zb3_term n j) (c * zb3_ia_W j)).
      { intros j Hj. apply Hterm. lia. }
      pose proof (IH HJ' Hterm') as IHq.
      replace (Datatypes.S J' - 1)%nat with J'%nat in IHq by lia.
      cbn [zb3_Isum].
      apply Qle_to_QleT'.
      rewrite (qeqT_imp_qeq _ _ (zb3_ia_Wsum_step (Datatypes.S J'))).
      assert (HE : (c * (zb3_ia_Wsum (Datatypes.S J') + zb3_ia_W (Datatypes.S J')))
                == (c * zb3_ia_Wsum (Datatypes.S J') + c * zb3_ia_W (Datatypes.S J'))).
      { apply Qmult_plus_distr_r. }
      rewrite HE.
      apply (Qplus_le_compat _ _ _ _).
      * exact (QleT'_to_Qle _ _ IHq).
      * exact (QleT'_to_Qle _ _ (Hterm (Datatypes.S J')
                   (Nat.lt_succ_diag_r (Datatypes.S J')))).
Defined.

(* Constant folding: c * Wsum J <= c * 1, the product-order ledger of
   Wsum J <= 1 with c >= 0 for the specific constant
   c = (1/8) * (1/40)^m. *)
Lemma zb3_ia_cWsum_le_c : forall (m J : nat), (1 <= J)%nat ->
  QleT' (((1 # 8) * q_pow (1 # 40) m) * zb3_ia_Wsum J)
        (((1 # 8) * q_pow (1 # 40) m) * 1).
Proof.
  intros m J HJ. apply Qle_to_QleT'.
  rewrite (Qmult_comm ((1 # 8) * q_pow (1 # 40) m) (zb3_ia_Wsum J)).
  rewrite (Qmult_comm ((1 # 8) * q_pow (1 # 40) m) 1).
  apply Qmult_le_compat_r.
  - exact (QleT'_to_Qle _ _ (zb3_ia_Wsum_le_1 J)).
  - assert (Hone40 : QleT' 0 ((1 # 40)%Q))
      by (apply Qle_to_QleT'; unfold Qle; cbn [Qnum Qden]; lia).
    assert (Hone8 : Qle 0 ((1 # 8)%Q)) by (unfold Qle; cbn [Qnum Qden]; lia).
    exact (Qmult_le_0_compat _ _ Hone8
             (QleT'_to_Qle _ _ (q_pow_nonneg (1 # 40) m Hone40))).
Defined.

(* Prefix bound, closed form: from a pointwise cap certificate on
   the window j <= m^2 + 2m, the prefix partial sum obeys
   Isum(S m, m^2+2m) <= (1/8) * (1/40)^m. *)
Theorem zb3_ia_init_bound : forall m : nat,
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb3_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 8) * q_pow (1 # 40) m)) ->
  QleT' (zb3_Isum (Datatypes.S m) (m * m + 2 * m))
        ((1 # 8) * q_pow (1 # 40) m).
Proof.
  intros m Hpw.
  assert (HJ1 : (1 <= m * m + 2 * m + 1)%nat) by lia.
  assert (Hpt : forall j : nat, (j < m * m + 2 * m + 1)%nat ->
           QleT' (zb3_term (Datatypes.S m) j)
                 (((1 # 8) * q_pow (1 # 40) m) * zb3_ia_W j)).
  { intros j Hj.
    assert (Hjw : (j <= m * m + 2 * m)%nat) by lia.
    specialize (Hpw j Hjw).
    pose proof (QleT'_to_Qle _ _ Hpw) as Hle.
    rewrite <- (Qmult_assoc (zb3_term (Datatypes.S m) j)) in Hle.
    assert (HwposT : QltT 0 ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))).
    { apply Qlt_to_QltT. apply Qmult_lt_0_compat
        ; apply (QltT_to_Qlt _ _); apply zb2_ga_natpos_lt; lia. }
    apply (zb2_ga_cancel_r (zb3_term (Datatypes.S m) j)
             (((1 # 8) * q_pow (1 # 40) m) * zb3_ia_W j)
             ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1)) HwposT).
    apply Qle_to_QleT'.
    assert (HE : (((1 # 8) * q_pow (1 # 40) m) * zb3_ia_W j)
                 * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
              == ((1 # 8) * q_pow (1 # 40) m)).
    { unfold zb3_ia_W, Qdiv. rewrite Qmult_1_l.
      exact (qeqT_imp_qeq _ _ (zb3_ia_field_canc ((1 # 8) * q_pow (1 # 40) m)
                 ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1)) HwposT)). }
    rewrite HE. exact Hle. }
  pose proof (zb3_ia_Isum_scalar (Datatypes.S m) (m * m + 2 * m + 1)
                ((1 # 8) * q_pow (1 # 40) m) HJ1 Hpt) as Hpre.
  replace (m * m + 2 * m + 1 - 1)%nat with (m * m + 2 * m)%nat in Hpre by lia.
  pose proof (QleT'_to_Qle _ _ (zb3_ia_cWsum_le_c m (m * m + 2 * m + 1) HJ1)) as Hcw0.
  rewrite (Qmult_1_r ((1 # 8) * q_pow (1 # 40) m)) in Hcw0.
  apply Qle_to_QleT'.
  apply (Qle_trans (zb3_Isum (Datatypes.S m) (m * m + 2 * m))
                   (((1 # 8) * q_pow (1 # 40) m) * zb3_ia_Wsum (m * m + 2 * m + 1))
                   ((1 # 8) * q_pow (1 # 40) m)).
  - exact (QleT'_to_Qle _ _ Hpre).
  - exact Hcw0.
Defined.

(* Partial sums are nondecreasing in the upper limit, by induction
   on the strict positivity of the term. *)
Lemma zb3_ia_Isum_mono_M : forall n M M' : nat,
  (M <= M')%nat -> QleT' (zb3_Isum n M) (zb3_Isum n M').
Proof.
  intros n M M' H. revert H. induction M' as [| M' IH]; intro H.
  - assert (HM0 : (M = 0)%nat) by lia. subst M.
    apply Qle_to_QleT'. apply Qle_refl.
  - destruct (Nat.eq_dec M (Datatypes.S M')) as [Heq | Hne].
    + subst M. apply Qle_to_QleT'. apply Qle_refl.
    + assert (HM : (M <= M')%nat) by lia.
      apply Qle_to_QleT'. cbn [zb3_Isum].
      apply (Qle_trans (zb3_Isum n M) (zb3_Isum n M' + 0)
                       (zb3_Isum n M' + zb3_term n (Datatypes.S M'))).
      * rewrite Qplus_0_r. exact (QleT'_to_Qle _ _ (IH HM)).
      * apply (Qplus_le_compat _ _ _ _).
        -- apply Qle_refl.
        -- apply Qlt_le_weak. apply QltT_to_Qlt. apply zb3_term_pos.
Defined.

(* ============================================================ *)
(* Sec 5.  Closing bound: prefix 1/8 plus tail 1/8 gives 1/4.     *)
(* ============================================================ *)

(* Closing bound: for 5 <= m and every upper limit M, the partial
   sum obeys Isum(S m, M) <= (1/4) * (1/40)^m, given the pointwise
   cap certificate on the window j <= m^2 + 2m. *)
Theorem zb3_ib_sep3_closed : forall m M : nat, (5 <= m)%nat ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb3_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 8) * q_pow (1 # 40) m)) ->
  QleT' (zb3_Isum (Datatypes.S m) M) ((1 # 4) * q_pow (1 # 40) m).
Proof.
  intros m M Hm Hpw.
  pose proof (zb3_ia_init_bound m Hpw) as Hinit.
  assert (HJ0 : (2 <= m * m + 2 * m)%nat) by lia.
  assert (Hn2 : (2 <= Datatypes.S m)%nat) by lia.
  assert (Hsq : (Datatypes.S m * Datatypes.S m <= Datatypes.S (m * m + 2 * m))%nat).
  { rewrite Nat.mul_succ_l. rewrite Nat.mul_succ_r. lia. }
  (* tail scalar: term(S m, J0)*(S J0) <= c, from the cap certificate
     divided by the weight denominator *)
  assert (HpwJ : QleT' (zb3_term (Datatypes.S m) (m * m + 2 * m)
                        * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                        * (Z.of_nat (m * m + 2 * m + 2) # 1))
                       ((1 # 8) * q_pow (1 # 40) m))
    by (apply Hpw; apply Nat.le_refl).
  assert (Htail : Qle ((Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                       * zb3_term (Datatypes.S m) (m * m + 2 * m))
                      ((1 # 8) * q_pow (1 # 40) m)).
  { assert (Hterm_capped : zb3_term (Datatypes.S m) (m * m + 2 * m)
                           * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                        <= ((1 # 8) * q_pow (1 # 40) m)).
    { pose proof (QleT'_to_Qle _ _ HpwJ) as Hle.
      assert (Hw1 : (1 # 1)%Q <= (Z.of_nat (m * m + 2 * m + 2) # 1)%Q).
      { assert (Hc : QleT' ((Z.of_nat 1 # 1)%Q)
                       ((Z.of_nat (m * m + 2 * m + 2) # 1)%Q))
          by (apply zb2gb_Qnat_le; lia).
        exact (QleT'_to_Qle _ _ Hc). }
      assert (Hterm1 : 0 <= zb3_term (Datatypes.S m) (m * m + 2 * m))
        by (apply (Qlt_le_weak 0); apply QltT_to_Qlt; apply zb3_term_pos).
      assert (Hscal : 0 <= zb3_term (Datatypes.S m) (m * m + 2 * m)
                           * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1))
        by (apply Qmult_le_0_compat
           ; [ exact Hterm1 | apply QleT'_to_Qle; apply zb2_ga_natpos_ge ]).
      pose proof (Qmult_le_compat_r (1 # 1)%Q
                    ((Z.of_nat (m * m + 2 * m + 2) # 1)%Q)
                    (zb3_term (Datatypes.S m) (m * m + 2 * m)
                     * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1))
                    Hw1 Hscal) as Hmult.
      rewrite Qmult_1_l in Hmult.
      assert (E : (Z.of_nat (m * m + 2 * m + 2) # 1)
                  * (zb3_term (Datatypes.S m) (m * m + 2 * m)
                     * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1))
               == zb3_term (Datatypes.S m) (m * m + 2 * m)
                  * ((Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                     * (Z.of_nat (m * m + 2 * m + 2) # 1))) by ring.
      rewrite E in Hmult.
      rewrite <- (Qmult_assoc (zb3_term (Datatypes.S m) (m * m + 2 * m))) in Hle.
      apply (Qle_trans _ (zb3_term (Datatypes.S m) (m * m + 2 * m)
                          * ((Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                             * (Z.of_nat (m * m + 2 * m + 2) # 1))))
      ; [ exact Hmult | exact Hle ]. }
    assert (Esw : (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                  * zb3_term (Datatypes.S m) (m * m + 2 * m)
               == zb3_term (Datatypes.S m) (m * m + 2 * m)
                  * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)) by ring.
    rewrite Esw. exact Hterm_capped. }
  assert (Hone40 : QleT' 0 ((1 # 40)%Q))
    by (apply Qle_to_QleT'; unfold Qle; cbn [Qnum Qden]; lia).
  assert (Hq0 : Qle 0 (q_pow (1 # 40) m))
    by (exact (QleT'_to_Qle _ _ (q_pow_nonneg (1 # 40) m Hone40))).
  destruct (le_lt_dec (m * m + 2 * m) M) as [HMJ | Hlt].
  - (* main tier: M >= J0, prefix plus tail *)
    pose proof (zb3_ib_Isum_tail_conv (Datatypes.S m) (m * m + 2 * m) M
                  HMJ HJ0 Hn2 Hsq) as Htailconv.
    apply Qle_to_QleT'.
    apply (Qle_trans (zb3_Isum (Datatypes.S m) M)
                     (zb3_Isum (Datatypes.S m) (m * m + 2 * m)
                      + (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                        * zb3_term (Datatypes.S m) (m * m + 2 * m))).
    + exact (QleT'_to_Qle _ _ Htailconv).
    + apply (Qle_trans _
               (((1 # 8) * q_pow (1 # 40) m)
                + ((1 # 8) * q_pow (1 # 40) m))).
      * apply Qplus_le_compat.
        -- exact (QleT'_to_Qle _ _ Hinit).
        -- exact Htail.
      * assert (E : ((1 # 8) * q_pow (1 # 40) m) + ((1 # 8) * q_pow (1 # 40) m)
                 == (1 # 4) * q_pow (1 # 40) m) by ring.
        rewrite E. apply Qle_refl.
  - (* shift tier: M < J0, partial sums are monotone *)
    pose proof (zb3_ia_Isum_mono_M (Datatypes.S m) M (m * m + 2 * m)
                  (Nat.lt_le_incl _ _ Hlt)) as Hmono.
    apply Qle_to_QleT'.
    apply (Qle_trans (zb3_Isum (Datatypes.S m) M)
                     (zb3_Isum (Datatypes.S m) (m * m + 2 * m))).
    + exact (QleT'_to_Qle _ _ Hmono).
    + apply (Qle_trans _ (((1 # 8) * q_pow (1 # 40) m))).
      * exact (QleT'_to_Qle _ _ Hinit).
      * assert (HXpos : Qle 0 ((1 # 8) * q_pow (1 # 40) m)).
        { apply Qmult_le_0_compat.
          - unfold Qle. cbn [Qnum Qden]. lia.
          - exact Hq0. }
        assert (E : ((1 # 8) * q_pow (1 # 40) m) + ((1 # 8) * q_pow (1 # 40) m)
                 == (1 # 4) * q_pow (1 # 40) m) by ring.
        rewrite <- E.
        assert (Hx0 : ((1 # 8) * q_pow (1 # 40) m) + 0
                  <= (((1 # 8) * q_pow (1 # 40) m)
                      + ((1 # 8) * q_pow (1 # 40) m))).
        { apply (Qplus_le_compat _ _ _ _ (Qle_refl _) HXpos). }
        rewrite Qplus_0_r in Hx0. exact Hx0.
Defined.

(* ============================================================ *)
(* Sec 6.  Numeric anchors (computation-chain pins on concrete    *)
(* indices).                                                      *)
(* ============================================================ *)

(* Weight anchors: W 0 = 1/2 and W 1 = 1/6. *)
Lemma zb3_ia_W_0_anchor : QeqT (zb3_ia_W 0) (1 # 2).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma zb3_ia_W_1_anchor : QeqT (zb3_ia_W 1) (1 # 6).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Ratio anchor at (n, j) = (3, 0): term(3,1)*1*8^3 = term(3,0)*4^4,
   the numeric face of the ratio law. *)
Lemma zb3_ratio_anchor :
  QeqT (zb3_term 3 1 * ((1 # 1) * ((8 # 1) * ((8 # 1) * (8 # 1)))))
       (zb3_term 3 0 * ((4 # 1) * ((4 # 1) * ((4 # 1) * (4 # 1))))).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Sec 7.  Closing audit: assumption self-check on every          *)
(* statement of this file.                                        *)
(* ============================================================ *)

Print Assumptions zb3_term_ratio.
Print Assumptions zb3_ib_ND_le.
Print Assumptions zb3_ib_term_step.
Print Assumptions zb3_ib_term_E_mono.
Print Assumptions zb3_ib_pot_bound.
Print Assumptions zb3_ib_Isum_tail_conv.
Print Assumptions zb3_ia_field_canc.
Print Assumptions zb3_ia_Wsum_step.
Print Assumptions zb3_ia_Wsum_le_1.
Print Assumptions zb3_ia_Isum_scalar.
Print Assumptions zb3_ia_cWsum_le_c.
Print Assumptions zb3_ia_init_bound.
Print Assumptions zb3_ia_Isum_mono_M.
Print Assumptions zb3_ib_sep3_closed.
Print Assumptions zb3_ia_W_0_anchor.
Print Assumptions zb3_ia_W_1_anchor.
Print Assumptions zb3_ratio_anchor.
