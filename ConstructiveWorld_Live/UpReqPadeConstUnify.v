(* ========================================================================== *)
(* Module   : UpReqPadeConstUnify                                            *)
(* Mission. Ledger unifying the Pade [2/2] first remainder coefficient       *)
(*            c0(n) = n!*(n+m)!/(2n+m+1)!: pins at n = 1, 2, 3 and QeqT      *)
(*            bridges to every site form (ptp_beta, pbp_beta, psx_coef, the  *)
(*            witness forms x^5*(1/720) and x^5/720, the n = 2 residual      *)
(*            polynomial, the 1/23040 anchor); plus all-x positivity of Q2   *)
(*            via ((x-3)^2+3)/12, P2 > 0 for x > 0, the division-free        *)
(*            transport (e*Q > P > 0 with Q > 0 gives e > 0), the chain      *)
(*            e^x > 0 at n = 2, and the (-1)^n sign family.                  *)
(* Dependencies. S01_BaseRing (NatLe), S02_CauchyComplete (QltT/QeqT/QleT',  *)
(*            real_lt witness form, projection lemmas), S03_QExp (q_pow,    *)
(*            q_fact, exp_partial, cauchy_real_exp), UpReqPadeExp (pade),   *)
(*            UpReqPadeQLeg, UpReqPadeLower, UpReqPadeTailPos (pql/cpl/     *)
(*            pbp/ptp families); Stdlib QArith/Arith/Lia/Setoid/Extraction. *)
(* References. The Main-tree module of the same name (statement names and   *)
(*            ledger content carried over); landed statement style of       *)
(*            NsepBudgetVerify and UpReqPadeLower.                          *)
(* Constructivity. Every statement face is Set-carried: QeqT/QltT/QleT'     *)
(*            leaves, the sigT witness form of real_lt (library carrier of  *)
(*            S02 mirroring the constructive-sig exists form; its internal  *)
(*            And node is Prop-sorted inside the Set sigT - declared here), *)
(*            and sigT ledgers over QeqT/QltT fields. Prop derivation lives *)
(*            only in proof bodies; definitions stay transparent; every     *)
(*            Lemma/Theorem closes by Qed as a pure proof bridge;           *)
(*            vm_compute is confined to concrete literal pins. Zero axioms, *)
(*            zero admits.                                                  *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*            UpReqPadeConstUnify.v (r237 driver, single shot).             *)
(* ========================================================================== *)

From Stdlib Require Import QArith.QArith Arith.Arith Lia Setoid Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import UpReqPadeExp.
Require Import UpReqPadeQLeg.
Require Import UpReqPadeLower.
Require Import UpReqPadeTailPos.

(* ============================ Section 1: Q-layer transport bridges ============================ *)

(* Two-sided congruence for the strict order: transport [a < c] along
   [a == b] and [c == d] into the decidable right-hand face. *)
Lemma cpf_qeq_qlt : forall a b c d : Q,
  QeqT a b -> QeqT c d -> QltT a c -> QltT b d.
Proof.
  intros a b c d Hab Hcd Hlt.
  assert (Hbc : QltT b c)
    by (apply (pql_qlt_eq_l a b c (qeqT_imp_qeq _ _ Hab) (QltT_to_Qlt _ _ Hlt))).
  apply (pql_qlt_eq_r c d b (qeqT_imp_qeq _ _ Hcd)).
  apply QltT_to_Qlt. exact Hbc.
Qed.

(* Subtraction absorbs its right argument: [A - B + B == A]. *)
Lemma cpf_pmix : forall A B : Q, QeqT (A - B + B)%Q A.
Proof. intros A B. apply qeq_imp_qeqT. unfold Qminus. ring. Qed.

Lemma cpf_sub_r0 : forall A : Q, QeqT (A - 0)%Q A.
Proof. intro A. apply qeq_imp_qeqT. unfold Qminus. ring. Qed.

(* Reciprocal cancellation in multiplicative form: [(A*q)*(1/q) == A]. *)
Lemma cpf_canc : forall A q : Q, QltT 0 q -> QeqT ((A * q) * (/ q))%Q A.
Proof.
  intros A q Hq. apply qeq_imp_qeqT.
  assert (Hnz : ~ q == 0%Q).
  { intro Hc. apply (Qlt_not_eq 0%Q q).
    - apply QltT_to_Qlt. exact Hq.
    - apply Qeq_sym. exact Hc. }
  transitivity (A * (q * (/ q)))%Q.
  - apply (Qeq_sym _ _ (Qmult_assoc A q (/ q))).
  - setoid_rewrite (Qmult_inv_r q Hnz). apply Qmult_1_r.
Qed.

(* ============================ Section 2: the denominator Q2 is positive everywhere ============================ *)

(* The complete-square kernel: (x-3)^2 + 3 > 0 for every x. *)
Lemma cpf_sq3_pos : forall x : Q, QltT 0 ((x + -3) * (x + -3) + 3)%Q.
Proof.
  intro x. apply (pql_qle_lt_add ((x + -3) * (x + -3))%Q 3%Q).
  - apply QleT'_to_Qle. apply cpl_sq_nonneg.
  - unfold Qlt. simpl. lia.
Qed.

(* n = 2 coefficient pins (concrete literals, closed by computation). *)
Lemma cpf_c20 : QeqT (pade_coeff 2%nat 0%nat) 1%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

Lemma cpf_c21 : QeqT (pade_coeff 2%nat 1%nat) (1#2)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

Lemma cpf_c22 : QeqT (pade_coeff 2%nat 2%nat) (1#12)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

(* Complete-square closed form: Q2(x) == ((x-3)^2 + 3)/12. *)
Lemma cpf_den2_complete_sq : forall x : Q,
  QeqT (pade_den 2%nat x) (((x + -3) * (x + -3) + 3)%Q * (1#12)%Q).
Proof.
  intro x. apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ (cpl_den2_expl x)) as He.
  rewrite He. ring.
Qed.

(* Main face: Q2(x) > 0 for every x (no sign premise on x). *)
Theorem cpf_den2_pos_all : forall x : Q, QltT 0 (pade_den 2%nat x).
Proof.
  intro x.
  apply (cpl_qlt0_eq_r (((x + -3) * (x + -3) + 3)%Q * (1#12)%Q)%Q (pade_den 2%nat x)).
  - apply Qeq_sym. apply qeqT_imp_qeq. apply cpf_den2_complete_sq.
  - apply Qmult_lt_0_compat.
    + apply QltT_to_Qlt. apply cpf_sq3_pos.
    + unfold Qlt. simpl. lia.
Qed.

(* ============================ Section 3: the numerator P2 is positive for x > 0 ============================ *)

(* Explicit form: P2(x) == 1 + x/2 + x^2/12. *)
Lemma cpf_num2_expl : forall x : Q,
  QeqT (pade_num 2%nat x) (1%Q + (1#2)%Q * x + (1#12)%Q * (x * x)).
Proof.
  intro x. apply qeq_imp_qeqT.
  unfold pade_num, pade_coeff.
  cbn [sum_upto q_pow q_fact Z.of_nat Nat.sub Nat.mul Nat.add]. cbv beta.
  field.
Qed.

Theorem cpf_num2_pos : forall x : Q, QltT 0 x -> QltT 0 (pade_num 2%nat x).
Proof.
  intros x Hx.
  apply (cpl_qlt0_eq_r (1%Q + (1#2)%Q * x + (1#12)%Q * (x * x))%Q (pade_num 2%nat x)).
  - apply Qeq_sym. apply qeqT_imp_qeq. apply cpf_num2_expl.
  - apply QltT_to_Qlt.
    apply (pql_qlt_le_add (1%Q + (1#2)%Q * x)%Q ((1#12)%Q * (x * x))%Q).
    + apply QltT_to_Qlt. apply (pql_qle_lt_add 1%Q ((1#2)%Q * x)%Q).
      * unfold Qle. simpl. lia.
      * apply Qmult_lt_0_compat.
        -- unfold Qlt. simpl. lia.
        -- apply QltT_to_Qlt. exact Hx.
    + apply Qmult_le_0_compat.
      * unfold Qle. simpl. lia.
      * apply QleT'_to_Qle. apply cpl_sq_nonneg.
Qed.

(* ============================ Section 4: the witness and the Real-layer transport ============================ *)

(* Strictly positive leading-gap witness at n = 2: x^5 * (1/720). *)
Definition cpf_witness_n2 (x : Q) : Q := q_pow x 5%nat * (1#720)%Q.

Lemma cpf_witness_pos : forall x : Q, QltT 0 x -> QltT 0 (cpf_witness_n2 x).
Proof.
  intros x Hx. apply Qlt_to_QltT. unfold cpf_witness_n2.
  apply Qmult_lt_0_compat.
  - apply QltT_to_Qlt. apply (cpl_qpow_pos x 5%nat). apply QltT_to_Qlt. exact Hx.
  - unfold Qlt. simpl. lia.
Qed.

(* Real-layer subtraction as plus/opp composition (S02 has no minus primitive). *)
Definition cpf_rminus (a b : Real) : Real := real_plus a (real_opp b).

Lemma cpf_rminus_proj : forall (a b : Real) (n : nat),
  QeqT (projT1 (cpf_rminus a b) n) (projT1 a n - projT1 b n).
Proof.
  intros a b n. apply qeq_imp_qeqT. unfold cpf_rminus.
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj a (real_opp b) n)).
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj b n)).
  reflexivity.
Qed.

Lemma cpf_real_zero_proj : forall n : nat, QeqT (projT1 real_zero n) 0%Q.
Proof. intro n. apply qeq_imp_qeqT. reflexivity. Qed.

(* A positive constant sits strictly above the zero Real:
   witness eps := c * (1/2), index N := 0. *)
Lemma cpf_const_pos_lt : forall c : Q, QltT 0 c -> real_lt real_zero (real_const c).
Proof.
  intros c Hc.
  assert (Hd : forall n : nat, projT1 (real_const c) n - projT1 real_zero n == c).
  { intro n.
    rewrite (qeqT_imp_qeq _ _ (real_const_proj c n)).
    rewrite (qeqT_imp_qeq _ _ (cpf_real_zero_proj n)).
    exact (qeqT_imp_qeq _ _ (cpf_sub_r0 (projT1 (real_const c) n))). }
  unfold real_lt. exists (c * (1#2))%Q. split.
  - apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    + apply QltT_to_Qlt. exact Hc.
    + unfold Qlt. simpl. lia.
  - exists O%nat. intros n _.
    assert (Hhalf : Qlt (1#2)%Q 1%Q) by (unfold Qlt; simpl; lia).
    assert (Hcc : Qlt (c * (1#2))%Q c).
    { apply QltT_to_Qlt.
      apply (cpf_qeq_qlt ((1#2)%Q * c)%Q (c * (1#2))%Q (1%Q * c)%Q c
             (qeq_imp_qeqT _ _ (Qmult_comm (1#2)%Q c))
             (qeq_imp_qeqT _ _ (Qmult_1_l c))).
      apply Qlt_to_QltT. apply Qmult_lt_compat_r.
      - apply QltT_to_Qlt. exact Hc.
      - exact Hhalf. }
    apply (cpf_qeq_qlt (c * (1#2))%Q (c * (1#2))%Q c
             (projT1 (real_const c) n - projT1 real_zero n)%Q
             (qeq_imp_qeqT _ _ (Qeq_refl (c * (1#2))%Q))
             (qeq_imp_qeqT _ _ (Qeq_sym _ _ (Hd n)))).
    apply Qlt_to_QltT. exact Hcc.
Qed.

(* Division-free transport: e*Q > P > 0 with Q > 0 gives e > 0.
   Witness composition: eps := (eps1 + eps2) * (1/Q), N := max N1 N2,
   with the pointwise Q chain closed by pure multiplication. *)
Theorem cpf_transport_no_div : forall (e P : Real) (q : Q),
  QltT 0 q ->
  real_lt P (real_mult e (real_const q)) ->
  real_lt real_zero P ->
  real_lt real_zero e.
Proof.
  intros e P q Hq Hlt1 Hlt2.
  assert (Hq' : Qlt 0 q) by (apply QltT_to_Qlt; exact Hq).
  destruct Hlt1 as [eps1 [Heps1 [N1 HN1]]].
  destruct Hlt2 as [eps2 [Heps2 [N2 HN2]]].
  assert (Hsum : Qlt 0 (eps1 + eps2)%Q).
  { apply QltT_to_Qlt.
    apply (cpf_qeq_qlt (0 + 0)%Q 0%Q (eps1 + eps2)%Q (eps1 + eps2)%Q
           (qeq_imp_qeqT _ _ (Qplus_0_l 0%Q))
           (qeq_imp_qeqT _ _ (Qeq_refl (eps1 + eps2)%Q))).
    apply Qlt_to_QltT. apply Qplus_lt_compat.
    - apply QltT_to_Qlt. exact Heps1.
    - apply QltT_to_Qlt. exact Heps2. }
  unfold real_lt. exists ((eps1 + eps2) * (/ q))%Q. split.
  - apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    + exact Hsum.
    + apply Qinv_lt_0_compat. exact Hq'.
  - exists (Nat.max N1 N2). intros n Hn.
    assert (Hn1 : NatLe N1 n).
    { apply NatLe_lift. apply Nat.le_trans with (Nat.max N1 N2).
      - apply Nat.le_max_l.
      - apply NatLe_drop. exact Hn. }
    assert (Hn2 : NatLe N2 n).
    { apply NatLe_lift. apply Nat.le_trans with (Nat.max N1 N2).
      - apply Nat.le_max_r.
      - apply NatLe_drop. exact Hn. }
    assert (HM1 : projT1 (real_mult e (real_const q)) n - projT1 P n
                  == projT1 e n * q - projT1 P n).
    { rewrite (qeqT_imp_qeq _ _ (real_mult_proj e (real_const q) n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj q n)). reflexivity. }
    assert (HA1 : Qlt eps1 (projT1 e n * q - projT1 P n)%Q).
    { apply QltT_to_Qlt.
      apply (cpf_qeq_qlt eps1 eps1 _ _ (qeq_imp_qeqT _ _ (Qeq_refl eps1))
               (qeq_imp_qeqT _ _ HM1)).
      exact (HN1 n Hn1). }
    assert (HA2 : Qlt eps2 (projT1 P n)%Q).
    { apply QltT_to_Qlt.
      apply (cpf_qeq_qlt eps2 eps2 (projT1 P n - projT1 real_zero n)%Q (projT1 P n)
               (qeq_imp_qeqT _ _ (Qeq_refl eps2))
               (cpf_sub_r0 (projT1 P n))).
      exact (HN2 n Hn2). }
    assert (HA3 : Qlt (eps1 + eps2)%Q (projT1 e n * q)%Q).
    { apply QltT_to_Qlt.
      apply (cpf_qeq_qlt _ _ _ _ (qeq_imp_qeqT _ _ (Qeq_refl ((eps1 + eps2)%Q)))
               (cpf_pmix (projT1 e n * q)%Q (projT1 P n))).
      apply Qlt_to_QltT. apply Qplus_lt_compat; [exact HA1 | exact HA2]. }
    assert (HA4 : Qlt ((eps1 + eps2) * (/ q))%Q (projT1 e n)%Q).
    { apply QltT_to_Qlt.
      apply (cpf_qeq_qlt _ _ _ _ (qeq_imp_qeqT _ _ (Qeq_refl _))
               (cpf_canc (projT1 e n) q Hq)).
      apply Qlt_to_QltT. apply Qmult_lt_compat_r.
      - apply Qinv_lt_0_compat. exact Hq'.
      - exact HA3. }
    assert (Hd0 : projT1 e n - projT1 real_zero n == projT1 e n).
    { rewrite (qeqT_imp_qeq _ _ (cpf_real_zero_proj n)).
      exact (qeqT_imp_qeq _ _ (cpf_sub_r0 (projT1 e n))). }
    apply (cpf_qeq_qlt ((eps1 + eps2) * (/ q))%Q ((eps1 + eps2) * (/ q))%Q
             (projT1 e n) (projT1 e n - projT1 real_zero n)%Q
             (qeq_imp_qeqT _ _ (Qeq_refl ((eps1 + eps2) * (/ q))%Q))
             (qeq_imp_qeqT _ _ (Qeq_sym _ _ Hd0))).
    apply Qlt_to_QltT. exact HA4.
Qed.

(* ============================ Section 5: the main n = 2 chain ============================ *)

(* Interface form: an explicit lower bound for e^x*Q2 - P2 by the witness
   gives P2 < e^x*Q2 (both sides scaled by the positive Q2; the witness
   gap is exactly x^5/720). *)
Theorem cpf_exp_pos_pade2 : forall x : Q,
  QltT 0 x ->
  real_lt (real_const (cpf_witness_n2 x))
          (cpf_rminus (real_mult (cauchy_real_exp (real_const x))
                                 (real_const (pade_den 2%nat x)))
                      (real_const (pade_num 2%nat x))) ->
  real_lt (real_const (pade_num 2%nat x))
          (real_mult (cauchy_real_exp (real_const x))
                     (real_const (pade_den 2%nat x))).
Proof.
  intros x Hx Hlow. destruct Hlow as [eps [Heps [N HN]]].
  assert (Heps' : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  exists (cpf_witness_n2 x). split.
  - apply cpf_witness_pos. exact Hx.
  - exists N. intros n Hn.
    assert (HM : projT1 (cpf_rminus (real_mult (cauchy_real_exp (real_const x))
                                            (real_const (pade_den 2%nat x)))
                                    (real_const (pade_num 2%nat x))) n
                 - projT1 (real_const (cpf_witness_n2 x)) n
                 == projT1 (cauchy_real_exp (real_const x)) n * pade_den 2%nat x
                    - pade_num 2%nat x - cpf_witness_n2 x).
    { rewrite (qeqT_imp_qeq _ _ (cpf_rminus_proj _ _ n)).
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj _ _ n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj (pade_den 2%nat x) n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj (pade_num 2%nat x) n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj (cpf_witness_n2 x) n)).
      reflexivity. }
    assert (HA : Qlt eps
      (projT1 (cauchy_real_exp (real_const x)) n * pade_den 2%nat x
        - pade_num 2%nat x - cpf_witness_n2 x)%Q).
    { apply QltT_to_Qlt.
      apply (cpf_qeq_qlt eps eps _ _ (qeq_imp_qeqT _ _ (Qeq_refl eps))
               (qeq_imp_qeqT _ _ HM)).
      exact (HN n Hn). }
    assert (HB : QltT (eps + cpf_witness_n2 x)
                   (projT1 (cauchy_real_exp (real_const x)) n
                      * pade_den 2%nat x - pade_num 2%nat x)%Q).
    { apply (cpf_qeq_qlt _ _ _ _ (qeq_imp_qeqT _ _ (Qeq_refl _))
               (cpf_pmix (projT1 (cauchy_real_exp (real_const x)) n
                            * pade_den 2%nat x - pade_num 2%nat x)%Q
                         (cpf_witness_n2 x))).
      apply Qlt_to_QltT.
      apply (proj2 (Qplus_lt_l eps
        (projT1 (cauchy_real_exp (real_const x)) n * pade_den 2%nat x
          - pade_num 2%nat x - cpf_witness_n2 x)%Q (cpf_witness_n2 x))).
      exact HA. }
    assert (HC : Qlt (cpf_witness_n2 x)
                   (projT1 (cauchy_real_exp (real_const x)) n
                      * pade_den 2%nat x - pade_num 2%nat x)%Q).
    { apply (Qlt_trans _ (cpf_witness_n2 x + eps)%Q).
      - apply QltT_to_Qlt.
        exact (pql_qlt_add_r (cpf_witness_n2 x) eps Heps').
      - apply QltT_to_Qlt.
        apply (pql_qlt_eq_l (eps + cpf_witness_n2 x)%Q
                 (cpf_witness_n2 x + eps)%Q _
                 (Qplus_comm eps (cpf_witness_n2 x))).
        apply QltT_to_Qlt. exact HB. }
    assert (Hfin : projT1 (real_mult (cauchy_real_exp (real_const x))
                                     (real_const (pade_den 2%nat x))) n
                   - projT1 (real_const (pade_num 2%nat x)) n
                   == projT1 (cauchy_real_exp (real_const x)) n * pade_den 2%nat x
                      - pade_num 2%nat x).
    { rewrite (qeqT_imp_qeq _ _ (real_mult_proj _ _ n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj (pade_den 2%nat x) n)).
      rewrite (qeqT_imp_qeq _ _ (real_const_proj (pade_num 2%nat x) n)).
      reflexivity. }
    apply (cpf_qeq_qlt _ _ _ _ (qeq_imp_qeqT _ _ (Qeq_refl _))
             (qeq_imp_qeqT _ _ (Qeq_sym _ _ Hfin))).
    apply Qlt_to_QltT. exact HC.
Qed.

(* Chain piece: the interface lower bound closes 0 < e^x through the
   division-free transport (den2_pos + interface + num2_pos). *)
Theorem cpf_exp_pos_chain_n2 : forall x : Q,
  QltT 0 x ->
  real_lt (real_const (cpf_witness_n2 x))
          (cpf_rminus (real_mult (cauchy_real_exp (real_const x))
                                 (real_const (pade_den 2%nat x)))
                      (real_const (pade_num 2%nat x))) ->
  real_lt real_zero (cauchy_real_exp (real_const x)).
Proof.
  intros x Hx Hlow.
  apply (cpf_transport_no_div (cauchy_real_exp (real_const x))
                              (real_const (pade_num 2%nat x)) (pade_den 2%nat x)).
  - exact (cpf_den2_pos_all x).
  - exact (cpf_exp_pos_pade2 x Hx Hlow).
  - apply cpf_const_pos_lt. exact (cpf_num2_pos x Hx).
Qed.

(* Final assembly with no intermediate interface: the landed lower bound
   [cpl_lower_even] is applied to the division-free transport directly. *)
Theorem cpf_exp_pos_final_n2 : forall x : Q,
  QltT 0 x ->
  real_lt real_zero (cauchy_real_exp (real_const x)).
Proof.
  intros x Hx.
  apply (cpf_transport_no_div (cauchy_real_exp (real_const x))
                              (real_const (pade_num 2%nat x)) (pade_den 2%nat x)).
  - exact (cpf_den2_pos_all x).
  - exact (cpl_lower_even x Hx).
  - apply cpf_const_pos_lt. exact (cpf_num2_pos x Hx).
Qed.

(* ============================ Section 6: the sign family ============================ *)

(* Sign alternation (-1)^n by a two-step winding Fixpoint: 1, -1, 1, -1, ... *)
Fixpoint psx_sign (n : nat) : Q :=
  match n with
  | 0%nat => 1%Q
  | Datatypes.S 0%nat => (-1)%Q
  | Datatypes.S (Datatypes.S n') => psx_sign n'
  end.

(* Positive factor part: 1/(2n)!. *)
Definition psx_posf (n : nat) : Q := 1%Q / q_fact (2 * n).

(* First coefficient (the landed fixed form): ptp_beta n 0 / (2n)!. *)
Definition psx_coef (n : nat) : Q := ptp_beta n 0%nat / q_fact (2 * n).

(* Signed first coefficient: (-1)^n * coef. *)
Definition psx_signed (n : nat) : Q := psx_sign n * psx_coef n.

Lemma psx_sign_even : forall n : nat, QeqT (psx_sign (2 * n)%nat) 1%Q.
Proof.
  intro n. apply qeq_imp_qeqT.
  induction n as [| n IH].
  - reflexivity.
  - replace (2 * Datatypes.S n)%nat
      with (Datatypes.S (Datatypes.S (2 * n))) by lia.
    exact IH.
Qed.

Lemma psx_sign_odd : forall n : nat, QeqT (psx_sign (2 * n + 1)%nat) (-1)%Q.
Proof.
  intro n. apply qeq_imp_qeqT.
  induction n as [| n IH].
  - reflexivity.
  - replace (2 * Datatypes.S n + 1)%nat
      with (Datatypes.S (Datatypes.S (2 * n + 1))) by lia.
    exact IH.
Qed.

(* Sign square collapses to one. *)
Lemma psx_sign_sq : forall n : nat, QeqT (psx_sign n * psx_sign n) 1%Q.
Proof.
  intro n. apply qeq_imp_qeqT.
  assert (H : forall m : nat,
            psx_sign m * psx_sign m == 1%Q /\
            psx_sign (Datatypes.S m) * psx_sign (Datatypes.S m) == 1%Q).
  { induction m as [| m IH].
    - split; simpl; ring.
    - destruct IH as [IH1 IH2]. split.
      + exact IH2.
      + simpl. exact IH1. }
  apply H.
Qed.

(* The factor part is strictly positive. *)
Lemma psx_posf_pos : forall n : nat, QltT 0 (psx_posf n).
Proof.
  intro n. apply Qlt_to_QltT. unfold psx_posf, Qdiv.
  apply Qmult_lt_0_compat.
  - unfold Qlt. simpl. lia.
  - apply Qinv_lt_0_compat. apply QltT_to_Qlt. apply q_fact_pos.
Qed.

(* The two beta libraries agree termwise (one closed form, two names). *)
Lemma psx_beta_bridge : forall n m : nat, QeqT (ptp_beta n m) (pbp_beta n m).
Proof. intros n m. apply qeq_imp_qeqT. apply Qeq_refl. Qed.

(* Product shape of the first coefficient: coef n == ptp_beta n 0 * posf n. *)
Lemma psx_coef_prod : forall n : nat, QeqT (psx_coef n) (ptp_beta n 0%nat * psx_posf n).
Proof.
  intro n. apply qeq_imp_qeqT. unfold psx_coef, psx_posf, Qdiv.
  rewrite Qmult_1_l. reflexivity.
Qed.

(* Sign transfer landing: if lead is the signed coefficient
   lead == (-1)^n * coef n, then (-1)^n * lead is strictly positive. *)
Theorem psx_sign_instantiated : forall (lead : Q) (n : nat),
  QeqT lead (psx_sign n * psx_coef n) ->
  QltT 0 (psx_sign n * lead).
Proof.
  intros lead n Heq.
  apply (pbp_sign_transfer (psx_sign n * lead) (psx_posf n) n 0%nat).
  - pose proof (qeqT_imp_qeq _ _ Heq) as Heq'.
    pose proof (qeqT_imp_qeq _ _ (psx_sign_sq n)) as Hsq.
    pose proof (qeqT_imp_qeq _ _ (psx_coef_prod n)) as Hcp.
    pose proof (qeqT_imp_qeq _ _ (psx_beta_bridge n 0%nat)) as Hbb.
    rewrite Heq'. rewrite Qmult_assoc. rewrite Hsq. rewrite Qmult_1_l.
    rewrite Hcp. rewrite Hbb. reflexivity.
  - apply psx_posf_pos.
Qed.

(* First coefficient positivity (independent of the sign family). *)
Corollary psx_coef_pos : forall n : nat, QltT 0 (psx_coef n).
Proof.
  intro n. apply Qlt_to_QltT. unfold psx_coef, Qdiv.
  apply Qmult_lt_0_compat.
  - apply QltT_to_Qlt. apply ptp_beta_pos.
  - apply Qinv_lt_0_compat. apply QltT_to_Qlt. apply q_fact_pos.
Qed.

(* Fixed values: coef 1 = 1/12 and coef 2 = 1/720. *)
Lemma psx_coef_val_n1 : QeqT (psx_coef 1%nat) (1#12)%Q.
Proof. unfold psx_coef. exact ptp_beta_n1_first. Qed.

Lemma psx_coef_val_n2 : QeqT (psx_coef 2%nat) (1#720)%Q.
Proof. unfold psx_coef. exact ptp_beta_n2_first. Qed.

(* Even branch: the signed first coefficient is strictly positive. *)
Corollary psx_even_pos : forall k : nat, QltT 0 (psx_signed (2 * k)%nat).
Proof.
  intro k.
  apply (pbp_qlt0_eq_r
           (psx_sign (2 * k)%nat * psx_signed (2 * k)%nat)
           (psx_signed (2 * k)%nat)).
  - pose proof (qeqT_imp_qeq _ _ (psx_sign_even k)) as Hs.
    unfold psx_signed. rewrite Hs. ring.
  - apply QltT_to_Qlt.
    apply (psx_sign_instantiated (psx_signed (2 * k)%nat) (2 * k)%nat).
    apply qeq_imp_qeqT. unfold psx_signed. apply Qeq_refl.
Qed.

(* Odd branch: the negated signed first coefficient is strictly positive. *)
Corollary psx_odd_neg : forall k : nat, QltT 0 (- psx_signed (2 * k + 1)%nat).
Proof.
  intro k.
  apply (pbp_qlt0_eq_r
           (psx_sign (2 * k + 1)%nat * psx_signed (2 * k + 1)%nat)
           (- psx_signed (2 * k + 1)%nat)).
  - pose proof (qeqT_imp_qeq _ _ (psx_sign_odd k)) as Hs.
    unfold psx_signed. rewrite Hs. ring.
  - apply QltT_to_Qlt.
    apply (psx_sign_instantiated (psx_signed (2 * k + 1)%nat) (2 * k + 1)%nat).
    apply qeq_imp_qeqT. unfold psx_signed. apply Qeq_refl.
Qed.

(* ============================ Section 7: the c0(n) ledger ============================ *)

(* Closed form of the first remainder coefficient:
   c0(n) = (n!)^2 / ((2n)! * (2n+1)!). *)
Definition pcu_c0 (n : nat) : Q :=
  q_fact n * q_fact n / (q_fact (2 * n) * q_fact (2 * n + 1)).

(* Fixed values by computation. *)
Lemma pcu_c0_val_n1 : QeqT (pcu_c0 1%nat) (1#12)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

Lemma pcu_c0_val_n2 : QeqT (pcu_c0 2%nat) (1#720)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

Lemma pcu_c0_val_n3 : QeqT (pcu_c0 3%nat) (1#100800)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

(* Multiplicative distribution of the reciprocal. *)
Lemma pcu_Qinv_mult : forall p q : Q, QeqT (Qinv (p * q)) (Qinv p * Qinv q).
Proof. intros p q. apply qeq_imp_qeqT. apply Qinv_mult_distr. Qed.

(* Main ledger bridge: c0(n) == ptp_beta n 0 / (2n)! (the definitions
   coincide after the [Nat.add_0_r] normalization and the reciprocal
   distribution). *)
Lemma pcu_c0_eq_ptp : forall n : nat,
  QeqT (pcu_c0 n) (ptp_beta n 0%nat / q_fact (2 * n)).
Proof.
  intro n. apply qeq_imp_qeqT.
  unfold pcu_c0, ptp_beta.
  repeat rewrite Nat.add_0_r.
  unfold Qdiv.
  assert (Hinv : Qinv (q_fact (2 * n) * q_fact (2 * n + 1)) ==
                 Qinv (q_fact (2 * n)) * Qinv (q_fact (2 * n + 1))).
  { exact (qeqT_imp_qeq _ _ (pcu_Qinv_mult (q_fact (2 * n)) (q_fact (2 * n + 1)))). }
  rewrite Hinv. ring.
Qed.

(* Symmetric site form. *)
Lemma pcu_site_ptp_gen : forall n : nat,
  QeqT (ptp_beta n 0%nat / q_fact (2 * n)) (pcu_c0 n).
Proof.
  intro n. apply qeq_imp_qeqT. symmetry.
  apply qeqT_imp_qeq. apply pcu_c0_eq_ptp.
Qed.

(* The pbp library carries the same closed form. *)
Lemma pcu_c0_eq_pbp : forall n : nat,
  QeqT (pcu_c0 n) (pbp_beta n 0%nat / q_fact (2 * n)).
Proof.
  intro n.
  pose proof (qeqT_imp_qeq _ _ (pcu_c0_eq_ptp n)) as H1.
  pose proof (qeqT_imp_qeq _ _ (psx_beta_bridge n 0%nat)) as H2.
  apply qeq_imp_qeqT. rewrite H1. rewrite H2. reflexivity.
Qed.

Lemma pcu_c0_pos : forall n : nat, QltT 0 (pcu_c0 n).
Proof.
  intro n. apply Qlt_to_QltT. unfold pcu_c0, Qdiv.
  apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat; apply QltT_to_Qlt; apply q_fact_pos.
  - apply Qinv_lt_0_compat. apply Qmult_lt_0_compat; apply QltT_to_Qlt; apply q_fact_pos.
Qed.

(* Paired carrier at each n: the beta positivity witness together with the
   c0 positivity carrier (both fields Set-carried by QltT). *)
Corollary pcu_first_coef_pair : forall n : nat,
  sigT (fun _ : QltT 0 (pbp_beta n 0%nat) => QltT 0 (pcu_c0 n)).
Proof.
  intro n. exact (existT _ (pbp_beta_pos n 0%nat) (pcu_c0_pos n)).
Qed.

(* Fixed sites of the ledger. *)
Lemma pcu_site_ptp_first : QeqT (ptp_beta 2%nat 0%nat / q_fact 4%nat) (pcu_c0 2%nat).
Proof. apply (pcu_site_ptp_gen 2%nat). Qed.

Lemma pcu_site_ptp_first1 : QeqT (ptp_beta 1%nat 0%nat / q_fact 2%nat) (pcu_c0 1%nat).
Proof. apply (pcu_site_ptp_gen 1%nat). Qed.

Lemma pcu_site_psx_coef2 : QeqT (psx_coef 2%nat) (pcu_c0 2%nat).
Proof. unfold psx_coef. apply (pcu_site_ptp_gen 2%nat). Qed.

Lemma pcu_site_psx_coef1 : QeqT (psx_coef 1%nat) (pcu_c0 1%nat).
Proof. unfold psx_coef. apply (pcu_site_ptp_gen 1%nat). Qed.

(* Site: the multiplicative witness form. *)
Lemma pcu_site_cpf : forall x : Q,
  QeqT (cpf_witness_n2 x) (q_pow x 5%nat * pcu_c0 2%nat).
Proof.
  intro x. apply qeq_imp_qeqT. unfold cpf_witness_n2.
  pose proof (qeqT_imp_qeq _ _ (pcu_c0_val_n2)) as Hc.
  rewrite Hc. reflexivity.
Qed.

(* Site: the lower-bound witness (divisive form). *)
Lemma pcu_site_cpl : forall y : Q,
  QeqT (q_pow y 5%nat / 720) (q_pow y 5%nat * pcu_c0 2%nat).
Proof.
  intro y. apply qeq_imp_qeqT. unfold Qdiv.
  pose proof (qeqT_imp_qeq _ _ (pcu_c0_val_n2)) as Hc.
  rewrite Hc. field.
Qed.

(* Site: the n = 2 residual polynomial with the c0 leading term. *)
Lemma pcu_n2_poly_unified : forall y : Q,
  QeqT (exp_partial 6%nat y * pade_den 2%nat y - pade_num 2%nat y)
       (pcu_c0 2%nat * q_pow y 5%nat
        + (1#1440)%Q * q_pow y 6%nat + (1#8640)%Q * q_pow y 8%nat).
Proof.
  intro y.
  pose proof (qeqT_imp_qeq _ _ (ptp_n2_poly y)) as Hp.
  pose proof (qeqT_imp_qeq _ _ (pcu_c0_val_n2)) as Hc.
  apply qeq_imp_qeqT. rewrite Hc. rewrite Hp. reflexivity.
Qed.

(* Anchor agreement: (1/2)^5 * c0(2) == (1/2)^5 / 720. *)
Lemma pcu_sent_cpl_agree :
  QeqT (q_pow (1#2)%Q 5%nat * pcu_c0 2%nat) (q_pow (1#2)%Q 5%nat / 720).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

(* Confluence: (1/2)^5 * c0(2) == 1/23040. *)
Lemma pcu_sent_unified :
  QeqT (q_pow (1#2)%Q 5%nat * pcu_c0 2%nat) (1#23040)%Q.
Proof.
  apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ (pcu_sent_cpl_agree)) as H1.
  pose proof (qeqT_imp_qeq _ _ (cpl_sent_witness_half)) as H2.
  apply (Qeq_trans _ (q_pow (1#2)%Q 5%nat / 720)%Q _); [exact H1 | exact H2].
Qed.

(* Site: the n = 2 residual at y = 1/2 in unified ledger form. *)
Lemma pcu_sentinel_n2_half_unified :
  QeqT (exp_partial 6%nat (1#2)%Q * pade_den 2%nat (1#2)%Q
        - pade_num 2%nat (1#2)%Q)
       (pcu_c0 2%nat * (1#32)%Q
        + (1#1440)%Q * (1#64)%Q + (1#8640)%Q * (1#256)%Q).
Proof.
  pose proof (qeqT_imp_qeq _ _ (ptp_sentinel_n2_half)) as Hp.
  pose proof (qeqT_imp_qeq _ _ (pcu_c0_val_n2)) as Hc.
  apply qeq_imp_qeqT. rewrite Hc. rewrite Hp. reflexivity.
Qed.

(* ============================ Section 8: the unification ledgers ============================ *)

(* The n = 2 ledger: every site form of the first remainder constant at
   n = 2 coincides with the closed form c0(2), and c0(2) = 1/720. *)
Theorem pcu_beta2_unify :
  sigT (fun _ : QeqT (pcu_c0 2%nat) (1#720)%Q =>
  sigT (fun _ : QeqT (ptp_beta 2%nat 0%nat / q_fact 4%nat) (pcu_c0 2%nat) =>
  sigT (fun _ : QeqT (psx_coef 2%nat) (pcu_c0 2%nat) =>
  sigT (fun _ : forall x : Q, QeqT (cpf_witness_n2 x) (q_pow x 5%nat * pcu_c0 2%nat) =>
  sigT (fun _ : forall y : Q, QeqT (q_pow y 5%nat / 720) (q_pow y 5%nat * pcu_c0 2%nat) =>
  sigT (fun _ : forall y : Q,
          QeqT (exp_partial 6%nat y * pade_den 2%nat y - pade_num 2%nat y)
               (pcu_c0 2%nat * q_pow y 5%nat
                + (1#1440)%Q * q_pow y 6%nat + (1#8640)%Q * q_pow y 8%nat) =>
         QeqT (q_pow (1#2)%Q 5%nat * pcu_c0 2%nat) (1#23040)%Q)))))).
Proof.
  exact (existT _ (pcu_c0_val_n2)
           (existT _ (pcu_site_ptp_first)
             (existT _ (pcu_site_psx_coef2)
               (existT _ pcu_site_cpf
                 (existT _ pcu_site_cpl
                   (existT _ pcu_n2_poly_unified
                     pcu_sent_unified)))))).
Qed.

(* The n = 1 twin ledger (the y^3 position; the sign is carried by the
   sign family, the magnitude by the closed form). *)
Theorem pcu_beta1_unify :
  sigT (fun _ : QeqT (pcu_c0 1%nat) (1#12)%Q =>
  sigT (fun _ : QeqT (ptp_beta 1%nat 0%nat / q_fact 2%nat) (pcu_c0 1%nat) =>
        QeqT (psx_coef 1%nat) (pcu_c0 1%nat))).
Proof.
  exact (existT _ (pcu_c0_val_n1)
           (existT _ (pcu_site_ptp_first1) pcu_site_psx_coef1)).
Qed.

(* ============================ Assumption audit ============================ *)

Print Assumptions cpf_qeq_qlt.
Print Assumptions cpf_pmix.
Print Assumptions cpf_sub_r0.
Print Assumptions cpf_canc.
Print Assumptions cpf_sq3_pos.
Print Assumptions cpf_c20.
Print Assumptions cpf_c21.
Print Assumptions cpf_c22.
Print Assumptions cpf_den2_complete_sq.
Print Assumptions cpf_den2_pos_all.
Print Assumptions cpf_num2_expl.
Print Assumptions cpf_num2_pos.
Print Assumptions cpf_witness_pos.
Print Assumptions cpf_rminus_proj.
Print Assumptions cpf_real_zero_proj.
Print Assumptions cpf_const_pos_lt.
Print Assumptions cpf_transport_no_div.
Print Assumptions cpf_exp_pos_pade2.
Print Assumptions cpf_exp_pos_chain_n2.
Print Assumptions cpf_exp_pos_final_n2.
Print Assumptions psx_sign_even.
Print Assumptions psx_sign_odd.
Print Assumptions psx_sign_sq.
Print Assumptions psx_posf_pos.
Print Assumptions psx_beta_bridge.
Print Assumptions psx_coef_prod.
Print Assumptions psx_sign_instantiated.
Print Assumptions psx_coef_pos.
Print Assumptions psx_coef_val_n1.
Print Assumptions psx_coef_val_n2.
Print Assumptions psx_even_pos.
Print Assumptions psx_odd_neg.
Print Assumptions pcu_c0_val_n1.
Print Assumptions pcu_c0_val_n2.
Print Assumptions pcu_c0_val_n3.
Print Assumptions pcu_Qinv_mult.
Print Assumptions pcu_c0_eq_ptp.
Print Assumptions pcu_site_ptp_gen.
Print Assumptions pcu_c0_eq_pbp.
Print Assumptions pcu_c0_pos.
Print Assumptions pcu_first_coef_pair.
Print Assumptions pcu_site_ptp_first.
Print Assumptions pcu_site_ptp_first1.
Print Assumptions pcu_site_psx_coef2.
Print Assumptions pcu_site_psx_coef1.
Print Assumptions pcu_site_cpf.
Print Assumptions pcu_site_cpl.
Print Assumptions pcu_n2_poly_unified.
Print Assumptions pcu_sent_cpl_agree.
Print Assumptions pcu_sent_unified.
Print Assumptions pcu_sentinel_n2_half_unified.
Print Assumptions pcu_beta2_unify.
Print Assumptions pcu_beta1_unify.

(* ============================ Extraction face ============================ *)

Separate Extraction psx_sign psx_posf psx_coef psx_signed
  psx_sign_instantiated psx_coef_pos psx_coef_val_n1 psx_coef_val_n2.
Separate Extraction pcu_c0 cpf_witness_n2 pcu_beta2_unify pcu_beta1_unify
  pcu_sent_unified.
