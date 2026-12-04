(* ========================================================================= *)
(* Module   : zb3p_hpw                                                       *)
(* Mission. Pointwise cap for the Beukers zeta(3) series: term(n,j) =        *)
(*   C(n+j,n)*(n! j!/(n+j+1)!)^3, h(n,j) = term(n,j)*(j+1)*(j+2); the main   *)
(*   conclusion on the Set-layer face QleT' is: for all m >= 5 and all       *)
(*   j >= 0, term(m+1,j)*(j+1)*(j+2) <= (1/8)*(1/40)^m (window-free cap).    *)
(*   Engines: cross-row ratio law h(n,j)*(n+j+1)^4*(n+1)^2 == h(n+1,j)*      *)
(*   (2n+j+2)^3*(2n+j+3)^3 (QeqT); transfer 40*h(n+1,j) <= h(n,j) for all    *)
(*   n,j; in-row fall h(n,j+1) <= h(n,j) for n >= 6, j >= 2n-2. Induction:   *)
(*   base m=5 on row 6 (36 concrete points j <= 10 computed exactly,         *)
(*   j > 10 collapsed onto column 10), step by the pure transfer law.        *)
(* Dependencies. S01_BaseRing (Id/NatLe, NatLe_lift, id_eq_SI);              *)
(*   S02_CauchyComplete (QltT/QleT'/QeqT, qeq_le, qmult_ltT_0_compat);       *)
(*   S03_QExp (q_pow, q_fact, q_fact_succ, q_fact_pos); BeukersLists (bkC,   *)
(*   bk_q_pow_one); abl_z2_pointwise; abl_z2_itg_carrier;                    *)
(*   abl_z3_itg_carrier (zb3_term, zb3_term_pos); abl_z3_tail                *)
(*   (zb3_term_ratio, zb3_nz); u5c_zeta2_gapA (zb2_ga_natpos_lt/_ge,         *)
(*   zb2_ga_cancel_r, zb2_ga_bkC_HG); u5c_zeta2_a1_sign; u5c_zeta2_a2_tail;  *)
(*   u5c_zeta2_gapB; Stdlib QArith/Qfield/ZArith/Arith/Lia/Setoid.           *)
(* References. F. Beukers, A note on the irrationality of zeta(2) and        *)
(*   zeta(3), Bull. London Math. Soc. 11 (1979).                             *)
(* Constructivity. All statement faces are Set-carried: Q order as QleT'/    *)
(*   QltT, Q equality as QeqT, nat order as NatLe, nonzero as the Boolean    *)
(*   face Id (Qeq_bool x 0) false; no sigT embedding of Prop anywhere;       *)
(*   nat <= hypotheses are decidable premises. Prop-level Qle/Qlt/Qeq and    *)
(*   nia/field live only inside proof bodies. Every lemma closes with        *)
(*   Defined (no opaque terminator, hence no Prop-bridge exception);         *)
(*   concrete pins; zero axioms, zero admits.                                *)
(* Build.    rocq c -native-compiler no -q -Q <tree root> "" zb3p_hpw.v      *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
From Stdlib Require Import QArith.Qfield.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp BeukersLists.
Require Import abl_z2_pointwise.
Require Import abl_z2_itg_carrier.
Require Import abl_z3_itg_carrier.
Require Import abl_z3_tail.
Require Import u5c_zeta2_gapA u5c_zeta2_a1_sign u5c_zeta2_a2_tail u5c_zeta2_gapB.

Open Scope Q_scope.

(* ============================================================ *)
(* Sec 0.  Set-layer order atoms.                                             *)
(* ============================================================ *)

(* The rational image of a nat is nonnegative (QleT' face). *)
Lemma z3r_q_ge0 : forall k : nat, QleT' 0 (Z.of_nat k # 1).
Proof.
  intro k. apply zb2_ga_natpos_ge.
Defined.

(* Positivity decides nonzero: for k >= 1 the Boolean equality test
   against 0 evaluates to false (constructor-level computation). *)
Lemma z3r_qpos_ne : forall k : nat, (1 <= k)%nat ->
  Id (Qeq_bool (Z.of_nat k # 1) 0) false.
Proof.
  intros k Hk. destruct k as [| k'].
  - exfalso. lia.
  - exact id_refl.
Defined.

(* ============================================================ *)
(* Sec 1.  The peak object h(n,j) = term(n,j)*(j+1)*(j+2) and its             *)
(* positivity.                                                                *)
(* ============================================================ *)

Definition z3r_h (n j : nat) : Q :=
  zb3_term n j * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1).

Lemma z3r_h_pos : forall n j : nat, QltT 0 (z3r_h n j).
Proof.
  intros n j. unfold z3r_h.
  apply qmult_ltT_0_compat.
  - apply qmult_ltT_0_compat.
    + apply zb3_term_pos.
    + apply zb2_ga_natpos_lt. lia.
  - apply zb2_ga_natpos_lt. lia.
Defined.

Lemma z3r_h_ge0 : forall n j : nat, QleT' 0 (z3r_h n j).
Proof.
  intros n j. apply Qle_to_QleT'. unfold z3r_h.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply (Qlt_le_weak 0). apply QltT_to_Qlt. apply zb3_term_pos.
    + apply (Qlt_le_weak 0). apply QltT_to_Qlt. apply zb2_ga_natpos_lt. lia.
  - exact (QleT'_to_Qle _ _ (z3r_q_ge0 (j + 2))).
Defined.

(* ============================================================ *)
(* Sec 2.  Two nat-level polynomial kernels, on the NatLe Boolean face.       *)
(* Transfer kernel: (2a+b)^6 - 40(a+b)^4 a^2 = 24a^6 + 32a^5 b + 20a^2 b^4    *)
(* + 12 a b^5 + b^6 >= 0 with a := n+1, b := j.  Fall kernel (n >= 6,         *)
(* j >= 2n-2): after the shift a := n-6, u := j-2n+2 the difference           *)
(* (u+2a+11)^2 (u+4a+24)^3 - (u+3a+17)^4 (u+2a+13) has all-nonnegative        *)
(* coefficients.                                                              *)
(* ============================================================ *)

Theorem z3r_transfer_nat : forall n j : nat,
  NatLe (40 * (n + j + 1) * (n + j + 1) * (n + j + 1) * (n + j + 1)
         * (Datatypes.S n) * (Datatypes.S n))
        ((2 * n + j + 2) * (2 * n + j + 2) * (2 * n + j + 2)
         * (2 * n + j + 3) * (2 * n + j + 3) * (2 * n + j + 3)).
Proof.
  intros n j. apply NatLe_lift.
  assert (HW : ((2 * n + j + 2) * (2 * n + j + 2) * (2 * n + j + 2)
            <= (2 * n + j + 3) * (2 * n + j + 3) * (2 * n + j + 3))%nat) by nia.
  nia.
Defined.

Theorem z3r_fall_nat : forall n j : nat,
  (6 <= n)%nat -> (2 * n <= j + 2)%nat ->
  NatLe ((n + j + 1) * (n + j + 1) * (n + j + 1) * (n + j + 1) * (j + 3))
        ((Datatypes.S j) * (Datatypes.S j) * (2 * n + j + 2)
         * (2 * n + j + 2) * (2 * n + j + 2)).
Proof.
  intros n j Hn Hj. apply NatLe_lift.
  remember (n - 6)%nat as a eqn:Ea.
  assert (Hn' : (n = 6 + a)%nat) by lia.
  remember (j - (2 * n - 2))%nat as u eqn:Eu.
  assert (Hj' : (j = u + 2 * a + 10)%nat) by lia.
  subst n. subst j.
  nia.
Defined.

(* Right-nested companion shapes, fed to the Z-level comparisons. *)
Lemma z3r_HN_r : forall n j : nat,
  NatLe (40 * ((n + j + 1) * ((n + j + 1) * ((n + j + 1) * ((n + j + 1)
         * (Datatypes.S n * (Datatypes.S n)))))))
        (((2 * n + j + 2) * ((2 * n + j + 2) * ((2 * n + j + 2)
           * ((2 * n + j + 3) * ((2 * n + j + 3) * (2 * n + j + 3))))))).
Proof.
  intros n j.
  pose proof (NatLe_lift_le _ _ (z3r_transfer_nat n j)) as H.
  rewrite <- !Nat.mul_assoc in H. exact (NatLe_lift _ _ H).
Defined.

Lemma z3r_GN_r : forall n j : nat, (6 <= n)%nat -> (2 * n <= j + 2)%nat ->
  NatLe ((n + j + 1) * ((n + j + 1) * ((n + j + 1) * ((n + j + 1) * (j + 3)))))
        ((Datatypes.S j * (Datatypes.S j * ((2 * n + j + 2)
           * ((2 * n + j + 2) * (2 * n + j + 2)))))).
Proof.
  intros n j Hn Hj.
  pose proof (NatLe_lift_le _ _ (z3r_fall_nat n j Hn Hj)) as H.
  rewrite <- !Nat.mul_assoc in H. exact (NatLe_lift _ _ H).
Defined.

(* ============================================================ *)
(* Sec 3.  Cross-row ratio law (the exact identity of the piece):             *)
(* h(n,j)*(n+j+1)^4*(n+1)^2 == h(n+1,j)*(2n+j+2)^3*(2n+j+3)^3.                *)
(* ============================================================ *)

Theorem z3r_row_ratio : forall n j : nat,
  QeqT (z3r_h n j
        * ((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
           * ((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
              * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (Datatypes.S n) # 1)))))))
       (z3r_h (Datatypes.S n) j
        * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
           * ((Z.of_nat (2 * n + j + 2) # 1)
              * ((Z.of_nat (2 * n + j + 3) # 1) * ((Z.of_nat (2 * n + j + 3) # 1)
                 * (Z.of_nat (2 * n + j + 3) # 1))))))).
Proof.
  intros n j. unfold z3r_h, zb3_term.
  replace (Datatypes.S n + j + Datatypes.S n + 1)%nat with (Datatypes.S (n + j + n + 2))%nat by lia.
  replace (Datatypes.S n + j)%nat with (Datatypes.S (n + j))%nat by lia.
  apply qeq_imp_qeqT.
  pose proof (zb2_ga_bkC_HG (n + j)) as HG.
  destruct HG as [_ HG2].
  specialize (HG2 n (ltac:(lia))).
  assert (Hseq : (bkC (Datatypes.S (n + j)) (Datatypes.S n) * Datatypes.S n)%nat
                 = (bkC (n + j) n * Datatypes.S (n + j))%nat)
    by (apply id_eq_SI; exact HG2).
  assert (HBQ : (Z.of_nat (bkC (Datatypes.S (n + j)) (Datatypes.S n)) # 1)
                * (Z.of_nat (Datatypes.S n) # 1)
             == (Z.of_nat (bkC (n + j) n) # 1) * (Z.of_nat (Datatypes.S (n + j)) # 1)).
  { unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. rewrite <- !Nat2Z.inj_mul. rewrite Hseq. lia. }
  assert (HA : (0 < (Z.of_nat (Datatypes.S n) # 1))%Q)
    by (unfold Qlt; cbn [Qnum Qden]; lia).
  assert (Hsn : ~ ((Z.of_nat (Datatypes.S n) # 1) == 0)%Q).
  { intro Hz0. exact (Qlt_not_eq 0 (Z.of_nat (Datatypes.S n) # 1) HA
                       (Qeq_sym _ _ Hz0)). }
  assert (HB2 : (Z.of_nat (bkC (Datatypes.S (n + j)) (Datatypes.S n)) # 1)
             == (Z.of_nat (bkC (n + j) n) # 1) * (Z.of_nat (Datatypes.S (n + j)) # 1)
                * / (Z.of_nat (Datatypes.S n) # 1)).
  { transitivity ((Z.of_nat (bkC (Datatypes.S (n + j)) (Datatypes.S n)) # 1)
                  * ((Z.of_nat (Datatypes.S n) # 1) * / (Z.of_nat (Datatypes.S n) # 1))).
    - rewrite (Qmult_inv_r (Z.of_nat (Datatypes.S n) # 1) Hsn).
      rewrite Qmult_1_r. ring.
    - rewrite Qmult_assoc. rewrite HBQ. ring. }
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (n + j))).
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ n)).
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (n + j + n + 2))).
  replace (n + j + n + 2)%nat with (Datatypes.S (n + j + n + 1))%nat by lia.
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (n + j + n + 1))).
  rewrite HB2.
  replace (Datatypes.S (n + j))%nat with (n + j + 1)%nat by lia.
  replace (Datatypes.S (n + j + n + 2))%nat with (2 * n + j + 3)%nat by lia.
  replace (Datatypes.S (n + j + n + 1))%nat with (2 * n + j + 2)%nat by lia.
  replace (Datatypes.S (2 * n + j + 2))%nat with (2 * n + j + 3)%nat by lia.
  field; zb3_nz.
Defined.

(* ============================================================ *)
(* Sec 4.  Cross-row transfer: 40 * h(n+1,j) <= h(n,j) for all n, j.          *)
(* ============================================================ *)

Theorem z3r_transfer : forall n j : nat,
  QleT' (z3r_h (Datatypes.S n) j * (Z.of_nat 40 # 1)) (z3r_h n j).
Proof.
  intros n j.
  pose proof (qeqT_imp_qeq _ _ (z3r_row_ratio n j)) as Hr.
  assert (HP0 : Qle ((Z.of_nat 40 # 1) * ((Z.of_nat (n + j + 1) # 1)
                     * ((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                        * ((Z.of_nat (n + j + 1) # 1)
                           * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (Datatypes.S n) # 1)))))))
                    (((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 3) # 1)
                     * ((Z.of_nat (2 * n + j + 3) # 1) * (Z.of_nat (2 * n + j + 3) # 1)))))))).
  { unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
    rewrite <- !Nat2Z.inj_mul. rewrite !Z.mul_1_r.
    apply (proj1 (Nat2Z.inj_le _ _)). exact (NatLe_lift_le _ _ (z3r_HN_r n j)). }
  assert (HDposT : QltT 0 ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 3) # 1)
                     * ((Z.of_nat (2 * n + j + 3) # 1) * (Z.of_nat (2 * n + j + 3) # 1))))))).
  { repeat apply qmult_ltT_0_compat; apply zb2_ga_natpos_lt; lia. }
  assert (H1 : Qle (((Z.of_nat 40 # 1) * ((Z.of_nat (n + j + 1) # 1)
                     * ((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                        * ((Z.of_nat (n + j + 1) # 1)
                           * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (Datatypes.S n) # 1)))))))
                    * z3r_h n j)
                   (((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 3) # 1)
                     * ((Z.of_nat (2 * n + j + 3) # 1) * (Z.of_nat (2 * n + j + 3) # 1))))))
                    * z3r_h n j)).
  { apply (Qmult_le_compat_r
             ((Z.of_nat 40 # 1) * ((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                * ((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                   * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (Datatypes.S n) # 1)))))))
             ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 3) # 1)
                   * ((Z.of_nat (2 * n + j + 3) # 1) * (Z.of_nat (2 * n + j + 3) # 1))))))
             (z3r_h n j) HP0 (QleT'_to_Qle _ _ (z3r_h_ge0 n j))). }
  assert (H2 : Qle (((Z.of_nat 40 # 1) * ((Z.of_nat (n + j + 1) # 1)
                     * ((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                        * ((Z.of_nat (n + j + 1) # 1)
                           * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (Datatypes.S n) # 1)))))))
                    * z3r_h n j)
                   (z3r_h n j * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 3) # 1)
                     * ((Z.of_nat (2 * n + j + 3) # 1) * (Z.of_nat (2 * n + j + 3) # 1)))))))).
  { apply (Qle_trans _ (((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                          * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 3) # 1)
                          * ((Z.of_nat (2 * n + j + 3) # 1) * (Z.of_nat (2 * n + j + 3) # 1))))))
                         * z3r_h n j)).
    - exact H1.
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
  (* Cancel the positive product D and chain through the ratio law. *)
  apply (zb2_ga_cancel_r _ _
          ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
           * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 3) # 1)
           * ((Z.of_nat (2 * n + j + 3) # 1) * (Z.of_nat (2 * n + j + 3) # 1)))))) HDposT).
  apply (qleT'_trans _ (((Z.of_nat 40 # 1) * ((Z.of_nat (n + j + 1) # 1)
                          * ((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                             * ((Z.of_nat (n + j + 1) # 1)
                                * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (Datatypes.S n) # 1)))))))
                         * z3r_h n j) _).
  - apply qeq_le. apply qeq_imp_qeqT.
    transitivity (((Z.of_nat 40 # 1) * (z3r_h (Datatypes.S n) j
                   * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                      * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 3) # 1)
                      * ((Z.of_nat (2 * n + j + 3) # 1) * (Z.of_nat (2 * n + j + 3) # 1))))))))).
    + ring.
    + rewrite <- Hr. ring.
  - apply Qle_to_QleT'. exact H2.
Defined.

(* ============================================================ *)
(* Sec 5.  In-row fall step and chain (n >= 6, j >= 2n-2).                    *)
(* ============================================================ *)

Theorem z3r_h_fall_step : forall n j : nat,
  (6 <= n)%nat -> (2 * n <= j + 2)%nat ->
  QleT' (z3r_h n (Datatypes.S j)) (z3r_h n j).
Proof.
  intros n j Hn Hj.
  pose proof (qeqT_imp_qeq _ _ (zb3_term_ratio n j)) as Hr.
  replace (n + Datatypes.S j + n + 1)%nat with (2 * n + j + 2)%nat in Hr by lia.
  replace (n + Datatypes.S j)%nat with (n + j + 1)%nat in Hr by lia.
  assert (HDposT : QltT 0 ((Z.of_nat (Datatypes.S j) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))))).
  { repeat apply qmult_ltT_0_compat; apply zb2_ga_natpos_lt; lia. }
  assert (HGQ : Qle (((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                     * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))))
                    * (Z.of_nat (j + 3) # 1))
                    ((Z.of_nat (Datatypes.S j) # 1) * ((Z.of_nat (Datatypes.S j) # 1)
                    * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                       * (Z.of_nat (2 * n + j + 2) # 1)))))).
  { unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
    rewrite <- !Nat2Z.inj_mul. rewrite !Z.mul_1_r.
    apply (proj1 (Nat2Z.inj_le _ _)). rewrite <- !Nat.mul_assoc.
    exact (NatLe_lift_le _ _ (z3r_GN_r n j Hn Hj)). }
  (* Step 1: compat_r -- (E^4*(j+3)) * (t*(j+2)) <= ((S j)^2 * D^3) * (t*(j+2)) *)
  assert (H1 : Qle (((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                     * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))))
                    * (Z.of_nat (j + 3) # 1) * (zb3_term n j * (Z.of_nat (j + 2) # 1)))
                   (((Z.of_nat (Datatypes.S j) # 1) * ((Z.of_nat (Datatypes.S j) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                        * (Z.of_nat (2 * n + j + 2) # 1)))))
                    * (zb3_term n j * (Z.of_nat (j + 2) # 1)))).
  { apply (Qmult_le_compat_r
             (((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
              * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))))
              * (Z.of_nat (j + 3) # 1))
             ((Z.of_nat (Datatypes.S j) # 1) * ((Z.of_nat (Datatypes.S j) # 1)
              * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                 * (Z.of_nat (2 * n + j + 2) # 1)))))
             (zb3_term n j * (Z.of_nat (j + 2) # 1)) HGQ
             (Qmult_le_0_compat (zb3_term n j) (Z.of_nat (j + 2) # 1)
                (Qlt_le_weak 0 (zb3_term n j) (QltT_to_Qlt 0 (zb3_term n j) (zb3_term_pos n j)))
                (QleT'_to_Qle _ _ (z3r_q_ge0 (j + 2))))). }
  (* Step 2: regroup the right side to h(n,j) * ((S j) * D^3). *)
  assert (H2 : Qle (((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                     * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))))
                    * (Z.of_nat (j + 3) # 1) * (zb3_term n j * (Z.of_nat (j + 2) # 1)))
                   (z3r_h n j * ((Z.of_nat (Datatypes.S j) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                     * ((Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))))).
  { apply (Qle_trans _ (((Z.of_nat (Datatypes.S j) # 1) * ((Z.of_nat (Datatypes.S j) # 1)
                          * ((Z.of_nat (2 * n + j + 2) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                             * (Z.of_nat (2 * n + j + 2) # 1)))))
                         * (zb3_term n j * (Z.of_nat (j + 2) # 1)))).
    - exact H1.
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. unfold z3r_h. ring. }
  (* Step 3: cancel (S j)*D^3 and chain through the ratio law. *)
  apply (zb2_ga_cancel_r _ _
          ((Z.of_nat (Datatypes.S j) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
           * ((Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))) HDposT).
  apply (qleT'_trans _ (((Z.of_nat (n + j + 1) # 1) * ((Z.of_nat (n + j + 1) # 1)
                          * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))))
                        * (Z.of_nat (j + 3) # 1) * (zb3_term n j * (Z.of_nat (j + 2) # 1))) _).
  - apply (qleT'_trans _ ((zb3_term n (Datatypes.S j)
              * ((Z.of_nat (Datatypes.S j) # 1) * ((Z.of_nat (2 * n + j + 2) # 1)
                 * ((Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))))
            * ((Z.of_nat (j + 3) # 1) * (Z.of_nat (j + 2) # 1))) _).
    + apply qeq_le. apply qeq_imp_qeqT. unfold z3r_h.
      replace (Datatypes.S (Datatypes.S j))%nat with (j + 2)%nat by lia.
      replace (Datatypes.S j + 2)%nat with (j + 3)%nat by lia.
      ring.
    + apply qeq_le. apply qeq_imp_qeqT. rewrite Hr. ring.
  - apply Qle_to_QleT'. exact H2.
Defined.

Theorem z3r_h_fall_chain : forall n d j : nat,
  (6 <= n)%nat -> (2 * n <= j + 2)%nat ->
  QleT' (z3r_h n (j + d)) (z3r_h n j).
Proof.
  intros n d. induction d as [| d IH]; intros j Hn Hj.
  - rewrite Nat.add_0_r. apply Qle_to_QleT'. apply Qle_refl.
  - rewrite Nat.add_succ_r.
    apply Qle_to_QleT'.
    apply (Qle_trans (z3r_h n (Datatypes.S (j + d))) (z3r_h n (j + d)) (z3r_h n j)).
    + exact (QleT'_to_Qle _ _ (z3r_h_fall_step n (j + d) Hn ltac:(lia))).
    + exact (QleT'_to_Qle _ _ (IH j Hn ltac:(lia))).
Defined.

(* ============================================================ *)
(* Sec 6.  Power identity and the base window (m=5, row 6).                   *)
(* ============================================================ *)

(* 40^m * (1/40)^m = 1 (QeqT face). *)
Lemma z3r_qpow_pair : forall m : nat, QeqT (q_pow (40 # 1) m * q_pow (1 # 40) m) 1.
Proof.
  intro m. apply qeq_imp_qeqT.
  induction m as [| m IH].
  - reflexivity.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ (40 # 1) m)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (1 # 40) m)).
    transitivity (((40 # 1) * (1 # 40)) * (q_pow (40 # 1) m * q_pow (1 # 40) m)).
    + ring.
    + rewrite IH. ring.
Defined.

(* Base window: 8 * h(6,j) * 40^5 <= 1 for j <= 10, the 36 concrete
   window points decided by exact computation. *)
Lemma zb3r_base5 : forall j : nat, (j <= 10)%nat ->
  QleT' (z3r_h 6 j * q_pow (40 # 1) 5) ((1 # 8)).
Proof.
  intro j. intro Hj.
  do 11 (destruct j; [ vm_compute; reflexivity | ]).
  exfalso. lia.
Defined.

(* ============================================================ *)
(* Sec 7.  Cap induction and the main theorem.                                *)
(* ============================================================ *)

Theorem zb3r_cap : forall m : nat, (5 <= m)%nat ->
  forall j : nat, QleT' (z3r_h (Datatypes.S m) j * q_pow (40 # 1) m) ((1 # 8)).
Proof.
  intro m. induction m as [| m IH]; intro Hm.
  - exfalso. lia.
  - destruct (Nat.eq_dec m 4) as [H4 | Hne].
    + (* Base m=5: window points by computation, then the fall chain. *)
      subst m. intro j. destruct (le_lt_dec j 10) as [Hj | Hjgt].
      * apply (zb3r_base5 j Hj).
      * assert (Hchain : QleT' (z3r_h 6 j) (z3r_h 6 10)).
        { replace j with (10 + (j - 10))%nat by lia.
          apply (z3r_h_fall_chain 6 (j - 10) 10 ltac:(lia) ltac:(lia)). }
        pose proof (zb3r_base5 10 (Nat.le_refl 10)) as H10.
        apply Qle_to_QleT'.
        apply (Qle_trans (z3r_h 6 j * q_pow (40 # 1) 5)
                         (z3r_h 6 10 * q_pow (40 # 1) 5) (1 # 8)).
        -- apply (Qmult_le_compat_r (z3r_h 6 j) (z3r_h 6 10) (q_pow (40 # 1) 5)
                   (QleT'_to_Qle _ _ Hchain)
                   (QleT'_to_Qle _ _
                      (q_pow_nonneg (40 # 1) 5
                         (ltac:(apply Qle_to_QleT'; unfold Qle; cbn [Qnum Qden]; lia))))).
        -- apply QleT'_to_Qle. exact H10.
    + (* Step: the pure cross-row transfer, all j, no window. *)
      assert (Hm5 : (5 <= m)%nat) by lia.
      intro j.
      pose proof (z3r_transfer (Datatypes.S m) j) as Htr.
      apply Qle_to_QleT'.
      pose proof (qeqT_imp_qeq _ _ (q_pow_succ (40 # 1) m)) as HS.
      rewrite HS.
      assert (E1 : (z3r_h (Datatypes.S (Datatypes.S m)) j
                    * ((Z.of_nat 40 # 1) * q_pow (40 # 1) m)
                 == (z3r_h (Datatypes.S (Datatypes.S m)) j * (Z.of_nat 40 # 1))
                    * q_pow (40 # 1) m)) by ring.
      rewrite E1.
      apply (Qle_trans ((z3r_h (Datatypes.S (Datatypes.S m)) j * (Z.of_nat 40 # 1))
                        * q_pow (40 # 1) m)
                       (z3r_h (Datatypes.S m) j * q_pow (40 # 1) m) (1 # 8)).
      * apply (Qmult_le_compat_r (z3r_h (Datatypes.S (Datatypes.S m)) j * (Z.of_nat 40 # 1))
                   (z3r_h (Datatypes.S m) j) (q_pow (40 # 1) m)
                   (QleT'_to_Qle _ _ Htr)
                   (QleT'_to_Qle _ _
                      (q_pow_nonneg (40 # 1) m
                         (ltac:(apply Qle_to_QleT'; unfold Qle; cbn [Qnum Qden]; lia))))).
      * exact (QleT'_to_Qle _ _ (IH Hm5 j)).
Defined.

(* Main conclusion: for m >= 5 and all j,
   term(m+1,j)*(j+1)*(j+2) <= (1/8)*(1/40)^m. *)
Theorem zb3r_Hpw_closed : forall m j : nat, (5 <= m)%nat ->
  QleT' (zb3_term (Datatypes.S m) j
         * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
        ((1 # 8) * q_pow (1 # 40) m).
Proof.
  intros m j Hm.
  assert (Hid : (zb3_term (Datatypes.S m) j * (Z.of_nat (Datatypes.S j) # 1)
                 * (Z.of_nat (j + 2) # 1)) == z3r_h (Datatypes.S m) j) by reflexivity.
  pose proof (zb3r_cap m Hm j) as Hcap.
  pose proof (qeqT_imp_qeq _ _ (z3r_qpow_pair m)) as Hpair.
  assert (HE : z3r_h (Datatypes.S m) j
             == z3r_h (Datatypes.S m) j * (q_pow (40 # 1) m * q_pow (1 # 40) m)).
  { rewrite Hpair. ring. }
  apply Qle_to_QleT'.
  rewrite Hid. rewrite HE.
  apply (Qle_trans _ ((z3r_h (Datatypes.S m) j * q_pow (40 # 1) m) * q_pow (1 # 40) m)).
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
  - apply (Qmult_le_compat_r (z3r_h (Datatypes.S m) j * q_pow (40 # 1) m) (1 # 8)
             (q_pow (1 # 40) m) (QleT'_to_Qle _ _ Hcap)
             (QleT'_to_Qle _ _
                (q_pow_nonneg (1 # 40) m
                   (ltac:(apply Qle_to_QleT'; unfold Qle; cbn [Qnum Qden]; lia))))).
Defined.

(* ============================================================ *)
(* Sec 8.  Numeric pins (concrete values only).                               *)
(* ============================================================ *)

Lemma zb3r_h_6_10_anchor :
  QleT' (z3r_h 6 10 * q_pow (40 # 1) 5) ((1 # 8)).
Proof. vm_compute. reflexivity. Defined.

Lemma zb3r_ratio_anchor :
  QeqT (z3r_h 6 6 * ((Z.of_nat 13 # 1) * ((Z.of_nat 13 # 1) * ((Z.of_nat 13 # 1)
        * ((Z.of_nat 13 # 1) * ((Z.of_nat 7 # 1) * (Z.of_nat 7 # 1)))))))
       (z3r_h 7 6 * ((Z.of_nat 20 # 1) * ((Z.of_nat 20 # 1) * ((Z.of_nat 20 # 1)
        * ((Z.of_nat 21 # 1) * ((Z.of_nat 21 # 1) * (Z.of_nat 21 # 1))))))).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Sec 9.  Extraction face and assumption audit.                              *)
(* ============================================================ *)

Separate Extraction zb3r_Hpw_closed.

Print Assumptions z3r_q_ge0.
Print Assumptions z3r_qpos_ne.
Print Assumptions z3r_h_pos.
Print Assumptions z3r_h_ge0.
Print Assumptions z3r_transfer_nat.
Print Assumptions z3r_fall_nat.
Print Assumptions z3r_HN_r.
Print Assumptions z3r_GN_r.
Print Assumptions z3r_row_ratio.
Print Assumptions z3r_transfer.
Print Assumptions z3r_h_fall_step.
Print Assumptions z3r_h_fall_chain.
Print Assumptions z3r_qpow_pair.
Print Assumptions zb3r_base5.
Print Assumptions zb3r_cap.
Print Assumptions zb3r_Hpw_closed.
Print Assumptions zb3r_h_6_10_anchor.
Print Assumptions zb3r_ratio_anchor.
