(* ========================================================================= *)
(* Module   : u5c_ln2_theta_slot                                             *)
(* Mission. Theta-slot content face of the ln2 assembly: with the canonical  *)
(*   budget theta := 4/5, this module casts the line obligation face         *)
(*   |A_n * X - B_n| <= (4/5)^n (u5c_ln2_theta_slot) and the companion       *)
(*   carrier obligation face I_n <= (4/5)^n (u5c_ln2_theta_slot_face),       *)
(*   together with the budget bridges from the rational supply face          *)
(*   4^n * (7/40)^n. The Q layer proves the budget fold identity             *)
(*   4^n * (7/40)^n == (7/10)^n and the band comparison (7/10)^n <= (4/5)^n  *)
(*   by the power product law, power base congruence and rational            *)
(*   multiplication monotonicity, and lifts rational constant order to       *)
(*   real constant order through the decidable Qlt_le_dec split.             *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   u5c_ln2_gap2_bridge, u5c_ln2_assembly;                                  *)
(*   Stdlib: QArith, Qabs, ZArith, Arith, Lia, Setoid.                       *)
(* References. abl_ln2_assembly2.v lnb3_theta_slot (slot spec prototype);    *)
(*   abl_ln2_theta_rehook.v lnr2_rem_upper_of_budget (budget entry shape);   *)
(*   abl_ln2_theta_upper.v lnt2_theta_budget (band budget prototype).        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" u5c_ln2_theta_slot.v *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_assembly.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith Setoid.
From Stdlib Require Import Lia.

Open Scope nat_scope.

(* ============ Section 0: content obligation faces ============ *)

(* Line face: |A_n * X - B_n| <= (4/5)^n, by reuse of the line upper
   obligation face u5c_ln2b_line_upper with theta set to the assembly
   canonical value u5c_lna_theta_mod = 4/5. *)
Definition u5c_ln2_theta_slot (X : Real) (A B : nat -> Z) : Set :=
  u5c_ln2b_line_upper X A B u5c_lna_theta_mod.

(* Carrier face: I_n <= (4/5)^n, statement identical to the sixth member
   of the assembly face list; it is the direct filling position of the
   assembly residual face. *)
Definition u5c_ln2_theta_slot_face (X : Real) (A B : nat -> Z)
  (I : nat -> Real) : Set :=
  forall n : nat, real_le (I n) (real_const (q_pow u5c_lna_theta_mod n)).

(* ============ Section 1: Q layer power laws and budget fold ============ *)

(* Power product law in QeqT form: a^n * b^n == (a*b)^n, by induction with
   q_pow_succ and Qmult compatibility; the Qeq chain inside the proof is
   internal scaffolding only. *)
Lemma u5c_qpow_mul_qeq : forall (a b : Q) (n : nat),
  QeqT (q_pow a n * q_pow b n)%Q (q_pow (a * b) n)%Q.
Proof.
  intros a b n. apply qeq_imp_qeqT.
  induction n as [| m IH].
  - reflexivity.
  - pose proof (qeqT_imp_qeq _ _ (q_pow_succ a m)) as E1.
    pose proof (qeqT_imp_qeq _ _ (q_pow_succ b m)) as E2.
    pose proof (qeqT_imp_qeq _ _ (q_pow_succ (a * b) m)) as E3.
    apply (Qeq_trans _ ((a * q_pow a m) * (b * q_pow b m))%Q).
    + exact (@Qmult_comp _ _ E1 _ _ E2).
    + apply (Qeq_trans _ ((a * b) * (q_pow a m * q_pow b m))%Q).
      * ring.
      * apply (Qeq_trans _ ((a * b) * q_pow (a * b) m)%Q).
        -- exact (@Qmult_comp _ _ (Qeq_refl (a * b)%Q) _ _ IH).
        -- apply Qeq_sym. exact E3.
Defined.

(* Power base congruence in QeqT form: a == b implies a^n == b^n. *)
Lemma u5c_qpow_eq_base : forall (a b : Q) (n : nat),
  QeqT a b -> QeqT (q_pow a n)%Q (q_pow b n)%Q.
Proof.
  intros a b n Hab. apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq a b Hab) as HabP.
  induction n as [| m IH].
  - reflexivity.
  - pose proof (qeqT_imp_qeq _ _ (q_pow_succ a m)) as E1.
    pose proof (qeqT_imp_qeq _ _ (q_pow_succ b m)) as E2.
    apply (Qeq_trans _ (a * q_pow a m)%Q).
    + exact E1.
    + apply (Qeq_trans _ (b * q_pow b m)%Q).
      * exact (@Qmult_comp _ _ HabP _ _ IH).
      * apply Qeq_sym. exact E2.
Defined.

(* The usable QeqT form of the power product law. *)
Lemma u5c_qpow_mul : forall (a b : Q) (n : nat),
  QeqT (q_pow a n * q_pow b n)%Q (q_pow (a * b) n)%Q.
Proof. intros a b n. exact (u5c_qpow_mul_qeq a b n). Defined.

(* Budget fold identity: 4^n * (7/40)^n == (7/10)^n. The base fold
   4 * (7/40) == 7/10 is a definitional rational decision; the power
   layer goes through the power product law and power base congruence. *)
Theorem u5c_theta_budget_fold : forall n : nat,
  QeqT (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q (q_pow (7 # 10)%Q n)%Q.
Proof.
  intro n.
  assert (Hbase : QeqT ((4 # 1)%Q * (7 # 40)%Q) (7 # 10)%Q).
  { apply qeq_imp_qeqT. reflexivity. }
  apply qeq_imp_qeqT.
  apply (Qeq_trans _ (q_pow ((4 # 1)%Q * (7 # 40)%Q) n)%Q).
  - exact (qeqT_imp_qeq _ _ (u5c_qpow_mul_qeq (4 # 1)%Q (7 # 40)%Q n)).
  - exact (qeqT_imp_qeq _ _
             (u5c_qpow_eq_base ((4 # 1)%Q * (7 # 40)%Q) (7 # 10)%Q n Hbase)).
Defined.

(* Numeric anchor: the base fold 4 * (7/40) == 7/10, a definitional
   cross-multiplication decision between 28/40 and 7/10. *)
Theorem u5c_theta_budget_fold_anchor : QeqT ((4 # 1)%Q * (7 # 40)%Q) (7 # 10)%Q.
Proof. reflexivity. Defined.

(* QleT' transfer along QeqT, left side. *)
Lemma u5c_leT'_eq_l : forall a c b : Q, QeqT a c -> QleT' a b -> QleT' c b.
Proof.
  intros a c b Hac H.
  pose proof (qeqT_imp_qeq a c Hac) as HacP.
  apply Qle_to_QleT'. apply (Qle_trans c a b).
  - apply QleT'_to_Qle. apply qeq_le. apply (qeq_imp_qeqT c a).
    apply Qeq_sym. exact HacP.
  - apply QleT'_to_Qle. exact H.
Defined.

(* QleT' transfer along QeqT, right side. *)
Lemma u5c_leT'_eq_r : forall a b c : Q, QeqT b c -> QleT' a b -> QleT' a c.
Proof.
  intros a b c Hbc H.
  pose proof (qeqT_imp_qeq b c Hbc) as HbcP.
  apply Qle_to_QleT'. apply (Qle_trans a b c).
  - apply QleT'_to_Qle. exact H.
  - apply QleT'_to_Qle. apply qeq_le. apply (qeq_imp_qeqT b c). exact HbcP.
Defined.

(* QleT' transfer along QeqT, plain forms. *)
Lemma u5c_qle_eq_l : forall a c b : Q, QeqT a c -> QleT' a b -> QleT' c b.
Proof. exact u5c_leT'_eq_l. Defined.

Lemma u5c_qle_eq_r : forall a b c : Q, QeqT b c -> QleT' a b -> QleT' a c.
Proof. exact u5c_leT'_eq_r. Defined.

(* Band comparison main induction: (7/10)^n <= (4/5)^n. Step: (7/10) * r
   <= (4/5) * r <= (4/5) * s where r and s are the previous powers; each
   step is QleT' rational multiplication monotonicity, with 7/10 <= 4/5
   and power nonnegativity as pure Q decisions. *)
Lemma u5c_qpow_budget_core : forall n : nat,
  QleT' (q_pow (7 # 10)%Q n) (q_pow (4 # 5)%Q n).
Proof.
  intro n. induction n as [| m IH].
  - apply qeq_le. reflexivity.
  - pose proof (q_pow_succ (7 # 10)%Q m) as E1.
    pose proof (q_pow_succ (4 # 5)%Q m) as E2.
    pose proof (qeqT_imp_qeq _ _ E1) as E1p.
    pose proof (qeqT_imp_qeq _ _ E2) as E2p.
    pose proof (qeq_imp_qeqT _ _ (Qeq_sym _ _ E1p)) as E1t.
    pose proof (qeq_imp_qeqT _ _ (Qeq_sym _ _ E2p)) as E2t.
    apply (u5c_qle_eq_r _ _ _ E2t).
    apply (u5c_qle_eq_l _ _ _ E1t).
    apply (qleT'_trans _ ((4 # 5)%Q * q_pow (7 # 10)%Q m)%Q).
    + apply (qleT'_mult_compat_r (7 # 10)%Q (4 # 5)%Q (q_pow (7 # 10)%Q m)).
      * apply q_pow_nonneg. apply Qle_to_QleT'. unfold Qle. cbn. lia.
      * apply Qle_to_QleT'. unfold Qle. cbn. lia.
    + apply (u5c_qle_eq_l _ _ _
             (qeq_imp_qeqT _ _ (Qmult_comm (q_pow (7 # 10)%Q m) (4 # 5)%Q))).
      apply (u5c_qle_eq_r _ _ _
             (qeq_imp_qeqT _ _ (Qmult_comm (q_pow (4 # 5)%Q m) (4 # 5)%Q))).
      apply (qleT'_mult_compat_r (q_pow (7 # 10)%Q m) (q_pow (4 # 5)%Q m)
               (4 # 5)%Q).
      * apply Qle_to_QleT'. unfold Qle. cbn. lia.
      * exact IH.
Defined.

(* Theta budget band carrier, the Q layer main content of this module:
   4^n * (7/40)^n <= (4/5)^n, the composition of the fold identity of
   Section 1 and the band comparison. *)
Theorem u5c_theta_budget : forall n : nat,
  QleT' (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q (q_pow (4 # 5)%Q n)%Q.
Proof.
  intro n.
  apply (u5c_leT'_eq_l (q_pow (7 # 10)%Q n)
           (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q (q_pow (4 # 5)%Q n)
           (qeq_imp_qeqT _ _
              (Qeq_sym _ _
                 (qeqT_imp_qeq _ _ (u5c_theta_budget_fold n))))).
  apply u5c_qpow_budget_core.
Defined.

(* Numeric anchor: the band comparison instance at n = 3, that is
   (7/10)^3 <= (4/5)^3, numerically 0.343 <= 0.512. *)
Theorem u5c_qpow_budget_anchor : QleT' (q_pow (7 # 10)%Q 3) (q_pow (4 # 5)%Q 3).
Proof. apply u5c_qpow_budget_core. Defined.

(* ============ Section 2: real constant order lifts ============ *)

(* Constant real equality: a == b in QeqT form implies
   real_eq (real_const a) (real_const b). The witness index is N := 0;
   the pointwise reading of a constant sequence is definitionally the
   constant itself, and |a - b| == 0 moves to the eps decision through
   the QeqT left transfer of QltT. *)
Lemma u5c_const_eq : forall a b : Q,
  QeqT a b -> real_eq (real_const a) (real_const b).
Proof.
  intros a b Hab eps Heps.
  pose proof (qeqT_imp_qeq a b Hab) as HabP.
  exists 0%nat. intros n Hn.
  change (projT1 (real_const a) n) with a.
  change (projT1 (real_const b) n) with b.
  apply (qltT_eq_compat_l 0%Q (Qabs (a - b))%Q eps).
  - apply qeq_imp_qeqT. apply Qeq_sym.
    apply (Qeq_trans (Qabs (a - b))%Q (Qabs 0%Q) 0%Q).
    + apply Qabs_wd. setoid_rewrite HabP. ring.
    + reflexivity.
  - exact Heps.
Defined.

(* Constant real strict order: QltT a b implies
   real_lt (real_const a) (real_const b). The recipe is eps := (1/2)*(b-a)
   with witness index N := 0; (1/2)*(b-a) < b-a holds by multiplication
   monotonicity under (1/2) < 1, and 0 < b-a comes from QltT a b through
   the compare decomposition of the boolean carrier. *)
Lemma u5c_const_lt : forall a b : Q,
  QltT a b -> real_lt (real_const a) (real_const b).
Proof.
  intros a b Hab.
  assert (H0 : QltT 0 ((b - a)%Q)).
  { destruct a as [an ad]. destruct b as [bn bd].
    unfold QltT in Hab. unfold Qlt_bool, Qcompare in Hab.
    cbn [Qnum Qden] in Hab.
    destruct (Z.compare (an * Z.pos bd) (bn * Z.pos ad)) eqn:Zc.
    - cbn in Hab. inversion Hab.
    - pose proof (proj1 (Z.compare_lt_iff _ _) Zc) as Zlt.
      apply Qlt_to_QltT. unfold Qlt. cbn.
      rewrite Z.lt_0_mul. left. split; lia.
    - cbn in Hab. inversion Hab. }
  assert (Hhalf : QltT 0 (1 # 2)%Q).
  { apply Qlt_to_QltT. unfold Qlt. cbn. lia. }
  assert (Heps : QltT 0 ((1 # 2) * (b - a))%Q)
    by (apply (qmult_ltT_0_compat (1 # 2)%Q (b - a)%Q); assumption).
  assert (Hpt : QltT ((1 # 2) * (b - a))%Q (b - a)%Q).
  { apply (qltT_eq_compat_r (b - a)%Q (1 * (b - a))%Q ((1 # 2) * (b - a))%Q).
    - apply qeq_imp_qeqT. ring.
    - apply (qltT_mult_ltT_compat_r (1 # 2)%Q 1%Q (b - a)%Q).
      + exact H0.
      + apply Qlt_to_QltT. unfold Qlt. cbn. lia. }
  exists ((1 # 2) * (b - a))%Q. split.
  - exact Heps.
  - exists 0%nat. intros n Hn.
    change (projT1 (real_const b) n) with b.
    change (projT1 (real_const a) n) with a.
    exact Hpt.
Defined.

(* Constant real order: QleT' a b implies real_le (real_const a)
   (real_const b). The sum encoding of real_le splits along the decidable
   Qlt_le_dec: the strict side goes to real_lt, the equal side goes to
   real_eq through Qle_antisym. *)
Lemma u5c_const_le : forall a b : Q,
  QleT' a b -> real_le (real_const a) (real_const b).
Proof.
  intros a b Hab.
  destruct (Qlt_le_dec a b) as [Hlt | Hge].
  - exact (inl (u5c_const_lt a b (Qlt_to_QltT a b Hlt))).
  - exact (inr (u5c_const_eq a b
          (qeq_imp_qeqT a b
             (Qle_antisym a b (QleT'_to_Qle a b Hab) Hge)))).
Defined.

(* ============ Section 3: budget bridge obligation theorems ============ *)

(* Line pointwise bridge: a real budget supply implies
   the line object <= (4/5)^n. This is real order transitivity composed
   with the real constant order lift of the budget band carrier. *)
Theorem u5c_ln2_theta_slot_line : forall (X : Real) (A B : nat -> Z),
  (forall n : nat, real_le (u5c_ln2b_line X A B n)
                     (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))) ->
  forall n : nat,
    real_le (u5c_ln2b_line X A B n) (real_const (q_pow u5c_lna_theta_mod n)).
Proof.
  intros X A B Hb n.
  apply (real_le_trans (u5c_ln2b_line X A B n)
          (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))
          (real_const (q_pow u5c_lna_theta_mod n))).
  - apply Hb.
  - apply u5c_const_le. apply u5c_theta_budget.
Defined.

(* Obligation theorem one, line face: a real budget supply implies the
   line obligation face is inhabited. u5c_ln2_theta_slot unfolds
   definitionally to the pointwise bridge. *)
Theorem u5c_ln2_theta_slot_of_budget : forall (X : Real) (A B : nat -> Z),
  (forall n : nat, real_le (u5c_ln2b_line X A B n)
                     (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))) ->
  u5c_ln2_theta_slot X A B.
Proof. intros X A B Hb. exact (u5c_ln2_theta_slot_line X A B Hb). Defined.

(* Obligation theorem two, carrier face, the direct substitution entry of
   the sixth assembly member: a seam (I equals the line object pointwise
   in real_eq) plus a real budget supply implies the carrier obligation
   face. The real_le transfer along real_eq is the direct use of the
   seam transfer gap2_le_eq_l. *)
Theorem u5c_ln2_theta_slot_face_of_budget :
  forall (X : Real) (A B : nat -> Z) (I : nat -> Real),
  (forall n : nat, real_eq (I n) (u5c_ln2b_line X A B n)) ->
  (forall n : nat, real_le (u5c_ln2b_line X A B n)
                     (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))) ->
  u5c_ln2_theta_slot_face X A B I.
Proof.
  intros X A B I Hseam Hb n. unfold u5c_ln2_theta_slot_face.
  apply (gap2_le_eq_l (u5c_ln2b_line X A B n)
          (real_const (q_pow u5c_lna_theta_mod n)) (I n)).
  - exact (u5c_ln2_theta_slot_line X A B Hb n).
  - apply real_eq_sym. apply Hseam.
Defined.

(* ============ Section 4: extraction and assumption audit ============ *)

Separate Extraction u5c_theta_budget u5c_ln2_theta_slot_of_budget
  u5c_ln2_theta_slot_face_of_budget u5c_const_le u5c_const_lt u5c_const_eq.

Print Assumptions u5c_qpow_mul_qeq.
Print Assumptions u5c_qpow_eq_base.
Print Assumptions u5c_qle_eq_l.
Print Assumptions u5c_qle_eq_r.
Print Assumptions u5c_qpow_mul.
Print Assumptions u5c_theta_budget_fold.
Print Assumptions u5c_theta_budget_fold_anchor.
Print Assumptions u5c_leT'_eq_l.
Print Assumptions u5c_leT'_eq_r.
Print Assumptions u5c_qpow_budget_core.
Print Assumptions u5c_qpow_budget_anchor.
Print Assumptions u5c_theta_budget.
Print Assumptions u5c_const_eq.
Print Assumptions u5c_const_lt.
Print Assumptions u5c_const_le.
Print Assumptions u5c_ln2_theta_slot_line.
Print Assumptions u5c_ln2_theta_slot_of_budget.
Print Assumptions u5c_ln2_theta_slot_face_of_budget.
