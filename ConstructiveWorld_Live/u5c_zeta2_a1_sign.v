(* ========================================================================= *)
(* u5c_zeta2_a1_sign: prefix upper-bound machine for the initial segment of  *)
(*   the Beukers zeta(2) series, on the Set layer.                          *)
(* Mission. For the closed-form term [zb2_term n m] = C(n+m,n) B(n+m,n)^2    *)
(*   (Beukers 1979, the iterated-integral family) and its prefix sums       *)
(*   [zb2_Isum n M] = sum_{m<=M} zb2_term n m: (i) prefix monotonicity in   *)
(*   M; (ii) the weight [W j] = 1/((j+1)(j+2)) whose exact telescoping      *)
(*   step enters the summator as an explicit quantified premise; (iii) the  *)
(*   scalar-extraction summator (per-term c*W bounds give the prefix bound  *)
(*   c*(1-1/(J+1))); (iv) the endpoint prefix bound [zb2_Isum (S m)         *)
(*   (m*m+2*m) <= (1/10)*(1/10)^m] with the pointwise cap certificate on    *)
(*   j <= m*m+2*m as an explicit quantified premise; (v) the budget         *)
(*   identity 1/10 + 3/20 <= 1/4.  Every conclusion face is a Set carrier   *)
(*   ([QeqT]/[QltT]/[QleT']), so all statements extract.                    *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia; the compiled modules       *)
(*   S02_CauchyComplete ([QltT]/[QleT']/[QeqT] bridges), S03_QExp           *)
(*   ([q_pow], [q_pow_nonneg], [q_neq_of_lt]), abl_z2_itg_carrier           *)
(*   ([zb2_term], [zb2_Isum], [zb2_term_pos]).                              *)
(* References. F. Beukers, A note on the irrationality of zeta(2) and       *)
(*   zeta(3), Bull. London Math. Soc. 11 (1979), the series estimate.       *)
(* Constructivity. Zero axioms, zero classical logic, zero admits; every    *)
(*   statement face is Set-carried over Q with raw nat-order premises only; *)
(*   in-proof reasoning is constructive (decidable case analysis, Z-linear  *)
(*   [lia], Z-ring identities).  All items close with Defined, hence        *)
(*   extract; the two Qed items [zb2_ia_natpos_ltP] and [zb2_ia_cancel_rP]  *)
(*   are pure Prop proof bridges over strict Q order atoms (supplies of     *)
(*   the QltT mirror and the Qle cap fold; neither extracts; no vm_compute).*)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live root> "" *)
(*   u5c_zeta2_a1_sign.v, with this directory as the working directory.     *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
Require Import S02_CauchyComplete S03_QExp abl_z2_itg_carrier.

Open Scope Q_scope.

(* ============================================================ *)
(* Section 1. the weight face and the budget constants                          *)
(* ============================================================ *)

(* the weight W j = 1/((j+1)(j+2)) *)
Definition zb2_ia_W (j : nat) : Q :=
  1 / ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1)).

(* the weight partial sum sum_{j<J} W j, in closed telescoping form *)
Definition zb2_ia_Wsum (J : nat) : Q := 1 - 1 / (Z.of_nat (Datatypes.S J) # 1).

(* budget constants: the head share C1 and the reserved tail share *)
Definition zb2_ia_C1 : Q := (1 # 10).
Definition zb2_ia_C2_budget : Q := (3 # 20).

(* ============================================================ *)
(* Section 2. base order faces (positive numeric atoms, cancellation)          *)
(* ============================================================ *)

(* pure Prop bridge: (1 <= k)%nat gives 0 < (k)#1; supply of the QltT mirror *)
Lemma zb2_ia_natpos_ltP : forall k : nat, (1 <= k)%nat -> Qlt 0 (Z.of_nat k # 1).
Proof.
  intro k. destruct k as [| k']; intro Hk.
  - exfalso. lia.
  - unfold Qlt. cbn [Qnum Qden]. lia.
Qed.

(* the QltT-carried mirror of the positive numeric face *)
Lemma zb2_ia_natpos_lt : forall k : nat, (1 <= k)%nat -> QltT 0 (Z.of_nat k # 1).
Proof. intros k Hk. apply Qlt_to_QltT. exact (zb2_ia_natpos_ltP k Hk). Defined.

(* the nonnegative numeric face: 0 <= (k)#1 for every nat *)
Lemma zb2_ia_natpos_ge : forall k : nat, QleT' 0 (Z.of_nat k # 1).
Proof.
  intro k. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* the weight denominator (j+1)(j+2) is strictly positive *)
Lemma zb2_ia_wpos :
  forall j : nat, QltT 0 ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1)).
Proof.
  intro j. apply Qlt_to_QltT. apply Qmult_lt_0_compat; apply zb2_ia_natpos_ltP; lia.
Defined.

(* pure Prop bridge: right cancellation under a strictly positive factor;  *)
(* supply of the cancellation step inside the Qle-faced cap fold *)
Lemma zb2_ia_cancel_rP : forall a b c : Q, 0 < c -> a * c <= b * c -> a <= b.
Proof.
  intros a b c Hc H.
  destruct (Qlt_le_dec b a) as [Hlt | Hle].
  - exfalso.
    assert (Hlt2 : b * c < a * c)
      by (apply (Qmult_lt_compat_r b a c); [exact Hc | exact Hlt]).
    exact (Qlt_not_le (b * c) (a * c) Hlt2 H).
  - exact Hle.
Qed.

(* ============================================================ *)
(* Section 3. the weight section: closure <= 1, the telescoping step, and       *)
(* the two multiply-back identities used by the cap certificate                 *)
(* ============================================================ *)

(* the weight partial sum never exceeds 1 (three-branch Z comparison) *)
Lemma zb2_ia_Wsum_le_1 : forall J : nat, QleT' (zb2_ia_Wsum J) 1.
Proof.
  intro J. apply Qle_to_QleT'. unfold zb2_ia_Wsum. unfold Qle.
  destruct (Z.of_nat (Datatypes.S J)) as [| p | p] eqn:E.
  - cbn [Qnum Qden Qminus Qplus Qopp Qinv Qdiv Qmult]. lia.
  - cbn [Qnum Qden Qminus Qplus Qopp Qinv Qdiv Qmult]. rewrite ?Pos.mul_1_r. lia.
  - exfalso. pose proof (Nat2Z.is_nonneg (Datatypes.S J)) as Hp. rewrite E in Hp. lia.
Defined.

(* multiply-back identity at the concrete weight shape: (X * W j) * w == X *)
Lemma zb2_ia_winv : forall (X : Q) (j : nat),
  QeqT (X * zb2_ia_W j * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))) X.
Proof.
  intros X j. apply qeq_imp_qeqT. unfold zb2_ia_W. unfold Qeq.
  replace (Z.of_nat (j + 2))
    with (Z.of_nat (Datatypes.S (Datatypes.S j)))%Z by lia.
  cbn [Qnum Qden Qplus Qminus Qopp Qdiv Qmult Qinv Z.of_nat Z.add Z.mul Pos.mul].
  rewrite ?Pos2Z.inj_mul, ?Pos2Z.inj_add. ring.
Defined.

(* associativity instance of the cap-certificate product (term * j' * j''  *)
(* vs term * (j' * j'')) at the concrete carrier shape *)
Lemma zb2_ia_assoc : forall (m j : nat),
  QeqT (zb2_term (Datatypes.S m) j * (Z.of_nat (Datatypes.S j) # 1)
        * (Z.of_nat (j + 2) # 1))
       (zb2_term (Datatypes.S m) j
        * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))).
Proof.
  intros m j. apply qeq_imp_qeqT. unfold Qeq.
  replace (Z.of_nat (j + 2))
    with (Z.of_nat (Datatypes.S (Datatypes.S j)))%Z by lia.
  cbn [Qnum Qden Qmult Pos.mul]. rewrite ?Pos.mul_1_r. ring.
Defined.

(* the weight partial sum at J = 1 is exactly W 0 (both equal 1/2) *)
Lemma zb2_ia_he0 : QeqT (zb2_ia_Wsum 1) (zb2_ia_W 0).
Proof.
  apply qeq_imp_qeqT.
  assert (HE : (zb2_ia_Wsum 1 == zb2_ia_W 0)%Q).
  { unfold zb2_ia_Wsum, zb2_ia_W, Qeq, Qplus, Qminus, Qdiv, Qmult, Qinv. simpl. lia. }
  exact HE.
Defined.

(* ============================================================ *)
(* Section 4. prefix monotonicity and the scalar-extraction summator           *)
(* ============================================================ *)

(* prefix sums grow with the endpoint M (0-based, inclusive) *)
Lemma zb2_ia_Isum_mono_M : forall n M M' : nat,
  (M <= M')%nat -> QleT' (zb2_Isum n M) (zb2_Isum n M').
Proof.
  intros n M M' H. revert H. induction M' as [| M' IH]; intro H.
  - assert (HM0 : (M = 0)%nat) by lia. subst M.
    apply Qle_to_QleT'. apply Qle_refl.
  - destruct (Nat.eq_dec M (Datatypes.S M')) as [Heq | Hne].
    + subst M. apply Qle_to_QleT'. apply Qle_refl.
    + assert (HM : (M <= M')%nat) by lia.
      apply Qle_to_QleT'. cbn [zb2_Isum].
      apply (Qle_trans (zb2_Isum n M) (zb2_Isum n M' + 0)
                       (zb2_Isum n M' + zb2_term n (Datatypes.S M'))).
      * rewrite Qplus_0_r. exact (QleT'_to_Qle _ _ (IH HM)).
      * apply (Qplus_le_compat _ _ _ _).
        -- apply Qle_refl.
        -- apply Qlt_le_weak. apply QltT_to_Qlt. apply zb2_term_pos.
Defined.

(* scalar-extraction summator: a per-term cap c*W j on j < J gives the     *)
(* prefix bound c * (1 - 1/(J+1)) on sum_{j<J} term n j (induction on J).  *)
(* The exact telescoping step Wsum (S J') == Wsum J' + W J' enters as an   *)
(* explicit quantified premise (discharged form; no axioms involved). *)
Lemma zb2_ia_Isum_scalar : forall n J : nat, forall c : Q,
  (forall J' : nat, QeqT (zb2_ia_Wsum (Datatypes.S J'))
                         (zb2_ia_Wsum J' + zb2_ia_W J')) ->
  (1 <= J)%nat ->
  (forall j : nat, (j < J)%nat -> QleT' (zb2_term n j) (c * zb2_ia_W j)) ->
  QleT' (zb2_Isum n (J - 1)) (c * zb2_ia_Wsum J).
Proof.
  intros n J c Hws. induction J as [| J IH]; intro HJ.
  - exfalso. lia.
  - destruct J as [| J'].
    + intro Hterm.
      replace (Datatypes.S 0 - 1)%nat with 0%nat by lia.
      cbn [zb2_Isum].
      specialize (Hterm 0%nat (Nat.lt_0_succ 0)).
      apply Qle_to_QleT'.
      rewrite (qeqT_imp_qeq _ _ zb2_ia_he0).
      exact (QleT'_to_Qle _ _ Hterm).
    + intro Hterm.
      replace (Datatypes.S (Datatypes.S J') - 1)%nat with (Datatypes.S J') by lia.
      assert (HJ' : (1 <= Datatypes.S J')%nat) by lia.
      assert (Hterm' : forall j : nat, (j < Datatypes.S J')%nat ->
                QleT' (zb2_term n j) (c * zb2_ia_W j)).
      { intros j Hj. apply Hterm. lia. }
      pose proof (IH HJ' Hterm') as IHq.
      replace (Datatypes.S J' - 1)%nat with J'%nat in IHq by lia.
      cbn [zb2_Isum].
      apply Qle_to_QleT'.
      rewrite (qeqT_imp_qeq _ _ (Hws (Datatypes.S J'))).
      assert (HE : (c * (zb2_ia_Wsum (Datatypes.S J') + zb2_ia_W (Datatypes.S J')))
                == (c * zb2_ia_Wsum (Datatypes.S J') + c * zb2_ia_W (Datatypes.S J'))).
      { apply Qmult_plus_distr_r. }
      rewrite HE.
      apply (Qplus_le_compat _ _ _ _).
      * exact (QleT'_to_Qle _ _ IHq).
      * exact (QleT'_to_Qle _ _ (Hterm (Datatypes.S J')
                   (Nat.lt_succ_diag_r (Datatypes.S J')))).
Defined.

(* ============================================================ *)
(* Section 5. the prefix bound: the cap fold and the endpoint theorem           *)
(* ============================================================ *)

(* constant fold c * Wsum J <= c * 1 for the prefix constant c >= 0 *)
Lemma zb2_ia_cWsum_le_c : forall (m J : nat), (1 <= J)%nat ->
  QleT' (((1 # 10) * q_pow (1 # 10) m) * zb2_ia_Wsum J)
        (((1 # 10) * q_pow (1 # 10) m) * 1).
Proof.
  intros m J HJ.
  apply Qle_to_QleT'.
  rewrite (Qmult_comm ((1 # 10) * q_pow (1 # 10) m) (zb2_ia_Wsum J)).
  rewrite (Qmult_comm ((1 # 10) * q_pow (1 # 10) m) 1).
  apply Qmult_le_compat_r.
  - exact (QleT'_to_Qle _ _ (zb2_ia_Wsum_le_1 J)).
  - apply Qmult_le_0_compat.
    + unfold Qle. cbn [Qnum Qden]. lia.
    + apply QleT'_to_Qle. apply q_pow_nonneg.
      apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* endpoint prefix bound: with the pointwise cap certificate and the        *)
(* telescoping step, both carried as explicit quantified premises, the     *)
(* prefix sum stays under (1/10)*(1/10)^m on the window m >= 8. *)
Theorem zb2_ia_init_bound : forall m : nat, (8 <= m)%nat ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb2_term (Datatypes.S m) j * (Z.of_nat (Datatypes.S j) # 1)
            * (Z.of_nat (j + 2) # 1))
           ((1 # 10) * q_pow (1 # 10) m)) ->
  (forall J' : nat, QeqT (zb2_ia_Wsum (Datatypes.S J'))
                         (zb2_ia_Wsum J' + zb2_ia_W J')) ->
  QleT' (zb2_Isum (Datatypes.S m) (m * m + 2 * m))
        ((1 # 10) * q_pow (1 # 10) m).
Proof.
  intros m Hm Hpw Hws.
  assert (HJ1 : (1 <= m * m + 2 * m + 1)%nat) by lia.
  assert (Hpt : forall j : nat, (j < m * m + 2 * m + 1)%nat ->
           QleT' (zb2_term (Datatypes.S m) j)
                 (((1 # 10) * q_pow (1 # 10) m) * zb2_ia_W j)).
  { intros j Hj.
    assert (Hjw : (j <= m * m + 2 * m)%nat) by lia.
    specialize (Hpw j Hjw).
    pose proof (QleT'_to_Qle _ _ Hpw) as Hle.
    rewrite (qeqT_imp_qeq _ _ (zb2_ia_assoc m j)) in Hle.
    apply Qle_to_QleT'.
    apply (zb2_ia_cancel_rP (zb2_term (Datatypes.S m) j)
             (((1 # 10) * q_pow (1 # 10) m) * zb2_ia_W j)
             ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))).
    - apply QltT_to_Qlt. exact (zb2_ia_wpos j).
    - rewrite (qeqT_imp_qeq _ _
                 (zb2_ia_winv ((1 # 10) * q_pow (1 # 10) m) j)).
      exact Hle. }
  pose proof (zb2_ia_Isum_scalar (Datatypes.S m) (m * m + 2 * m + 1)
                ((1 # 10) * q_pow (1 # 10) m) Hws HJ1 Hpt) as Hpre.
  replace (m * m + 2 * m + 1 - 1)%nat with (m * m + 2 * m)%nat in Hpre by lia.
  pose proof (QleT'_to_Qle _ _ (zb2_ia_cWsum_le_c m (m * m + 2 * m + 1) HJ1))
    as Hcw.
  rewrite (Qmult_1_r ((1 # 10) * q_pow (1 # 10) m)) in Hcw.
  apply Qle_to_QleT'.
  apply (Qle_trans (zb2_Isum (Datatypes.S m) (m * m + 2 * m))
                   (((1 # 10) * q_pow (1 # 10) m)
                    * zb2_ia_Wsum (m * m + 2 * m + 1))
                   ((1 # 10) * q_pow (1 # 10) m)).
  - exact (QleT'_to_Qle _ _ Hpre).
  - exact Hcw.
Defined.

(* ============================================================ *)
(* Section 6. the budget identity: C1 + C2 <= 1/4                               *)
(* ============================================================ *)

(* 1/10 + 3/20 = 5/20 = 1/4 *)
Lemma zb2_ia_C1C2_quarter : QleT' (zb2_ia_C1 + zb2_ia_C2_budget) (1 # 4).
Proof.
  apply Qle_to_QleT'. unfold zb2_ia_C1, zb2_ia_C2_budget, Qle. simpl. lia.
Defined.

(* conditional interface: once the tail share c2 respects the reservation, *)
(* the total budget stays under one quarter *)
Lemma zb2_ia_C1C2_cond : forall c2 : Q,
  QleT' c2 (3 # 20) -> QleT' (zb2_ia_C1 + c2) (1 # 4).
Proof.
  intros c2 H2.
  apply Qle_to_QleT'.
  apply (Qle_trans (zb2_ia_C1 + c2) (zb2_ia_C1 + zb2_ia_C2_budget) (1 # 4)).
  - apply (Qplus_le_compat _ _ _ _).
    + apply Qle_refl.
    + exact (QleT'_to_Qle _ _ H2).
  - exact (QleT'_to_Qle _ _ zb2_ia_C1C2_quarter).
Defined.

(* ============================================================ *)
(* Section 7. assumption audit: one line per named statement                    *)
(* ============================================================ *)

Print Assumptions zb2_ia_natpos_ltP.
Print Assumptions zb2_ia_natpos_lt.
Print Assumptions zb2_ia_natpos_ge.
Print Assumptions zb2_ia_wpos.
Print Assumptions zb2_ia_cancel_rP.
Print Assumptions zb2_ia_Wsum_le_1.
Print Assumptions zb2_ia_winv.
Print Assumptions zb2_ia_assoc.
Print Assumptions zb2_ia_he0.
Print Assumptions zb2_ia_Isum_mono_M.
Print Assumptions zb2_ia_Isum_scalar.
Print Assumptions zb2_ia_cWsum_le_c.
Print Assumptions zb2_ia_init_bound.
Print Assumptions zb2_ia_C1C2_quarter.
Print Assumptions zb2_ia_C1C2_cond.
