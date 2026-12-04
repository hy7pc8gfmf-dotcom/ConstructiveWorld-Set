(* ========================================================================= *)
(* Module   : u5c_ln2_theta_slot                                            *)
(* Mission. Sixth content slot of the ln2 supply chain: the theta^n         *)
(*            upper-bound face at the canonical budget theta := 4/5: the    *)
(*            line face |A_n*X - B_n| <= (4/5)^n and the true-family       *)
(*            carrier face I_n <= (4/5)^n, backed by the Q-layer budget    *)
(*            collapse 4^n*(7/40)^n == (7/10)^n, the bandwidth induction   *)
(*            (7/10)^n <= (4/5)^n, and bridges lifting a real-face supply  *)
(*            |line_n| <= 4^n*(7/40)^n up to the (4/5)^n bound.            *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete (Real carrier,           *)
(*            real_const/real_le/real_lt/real_eq, QeqT/QltT/QleT'),        *)
(*            S03_QExp (q_pow), u5c_ln2_gap2_bridge (u5c_ln2b_line,        *)
(*            u5c_ln2b_line_upper, gap2_le_eq_l, gap2_qeqT_trans),         *)
(*            u5c_ln2_assembly (u5c_lna_theta_mod); Stdlib                 *)
(*            QArith/Qabs/ZArith/Arith/Lia.                                *)
(* References. The ConstructiveWorld-Main baseline piece of the same name  *)
(*            (identical statement inventory); spec prototype             *)
(*            lnb3_theta_slot and the budget-bridge prototype of the       *)
(*            Main ln2 assembly tree; family carrier pattern               *)
(*            u5c_ln2_gap2_bridge of this development.                     *)
(* Constructivity. Every statement face is Set-carried; predicate          *)
(*            positions use only decidable Set forms (QeqT/QltT/QleT',     *)
(*            real_le/real_lt/real_eq); zero Prop statements, zero         *)
(*            axioms, admits or classical logic; Prop-face derivations     *)
(*            stay inside proof bodies. No Qed anywhere: every proof ends  *)
(*            Defined, keeping the carrier terms transparent/extractable.  *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                  *)
(*            u5c_ln2_theta_slot.v (dependency .vo files pre-seeded).      *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_assembly.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith.
From Stdlib Require Import Lia.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0. Content obligation faces (theta at the canonical assembly value) *)
(* ============================================================ *)

(* Line face: |A_n * X - B_n| <= (4/5)^n (defined reuse of the canonical *)
(* upper-bound obligation, theta := u5c_lna_theta_mod). *)
Definition u5c_ln2_theta_slot (X : Real) (A B : nat -> Z) : Set :=
  u5c_ln2b_line_upper X A B u5c_lna_theta_mod.

(* True-family carrier face: I_n <= (4/5)^n (the direct filling face of *)
(* the assembly's sixth limb). *)
Definition u5c_ln2_theta_slot_face (X : Real) (A B : nat -> Z)
  (I : nat -> Real) : Set :=
  forall n : nat, real_le (I n) (real_const (q_pow u5c_lna_theta_mod n)).

(* ============================================================ *)
(* Section 1. Q-layer pieces: power laws, budget collapse, bandwidth     *)
(* ============================================================ *)

(* Power-multiplication law: a^n * b^n == (a*b)^n, stated at the QeqT *)
(* face; the induction runs on the Prop equality internally. *)
Lemma u5c_qpow_mul_qeq : forall (a b : Q) (n : nat),
  QeqT (q_pow a n * q_pow b n)%Q (q_pow (a * b) n)%Q.
Proof.
  intros a b n. apply qeq_imp_qeqT. induction n as [| m IH].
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

(* Power-base congruence: a == b (QeqT face) gives a^n == b^n. *)
Lemma u5c_qpow_eq_base : forall (a b : Q) (n : nat),
  QeqT a b -> QeqT (q_pow a n)%Q (q_pow b n)%Q.
Proof.
  intros a b n Hab. apply qeq_imp_qeqT.
  assert (H : a == b) by (apply qeqT_imp_qeq; exact Hab).
  induction n as [| m IH].
  - reflexivity.
  - pose proof (qeqT_imp_qeq _ _ (q_pow_succ a m)) as E1.
    pose proof (qeqT_imp_qeq _ _ (q_pow_succ b m)) as E2.
    apply (Qeq_trans _ (a * q_pow a m)%Q).
    + exact E1.
    + apply (Qeq_trans _ (b * q_pow b m)%Q).
      * exact (@Qmult_comp _ _ H _ _ IH).
      * apply Qeq_sym. exact E2.
Defined.

(* The power-multiplication law under its usable name. *)
Lemma u5c_qpow_mul : forall (a b : Q) (n : nat),
  QeqT (q_pow a n * q_pow b n)%Q (q_pow (a * b) n)%Q.
Proof. exact u5c_qpow_mul_qeq. Defined.

(* Budget collapse identity: 4^n * (7/40)^n == (7/10)^n *)
(* (base folding 4*(7/40) == 7/10 is a definitional rational test). *)
Theorem u5c_theta_budget_fold : forall n : nat,
  QeqT (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q (q_pow (7 # 10)%Q n)%Q.
Proof.
  intro n.
  apply (gap2_qeqT_trans _ (q_pow ((4 # 1)%Q * (7 # 40)%Q) n)%Q).
  - exact (u5c_qpow_mul_qeq (4 # 1)%Q (7 # 40)%Q n).
  - apply u5c_qpow_eq_base. apply qeq_imp_qeqT. reflexivity.
Defined.

(* Numeric anchor: 4 * (7/40) == 7/10 (cross-multiplication test). *)
Theorem u5c_theta_budget_fold_anchor : QeqT ((4 # 1)%Q * (7 # 40)%Q) (7 # 10)%Q.
Proof. reflexivity. Defined.

(* QleT' moved left along QeqT. *)
Lemma u5c_leT'_eq_l : forall a c b : Q, QeqT a c -> QleT' a b -> QleT' c b.
Proof.
  intros a c b Hac H. apply Qle_to_QleT'. apply (Qle_trans c a b).
  - apply QleT'_to_Qle. apply qeq_leT'.
    apply qeq_imp_qeqT. apply Qeq_sym. apply qeqT_imp_qeq. exact Hac.
  - apply QleT'_to_Qle. exact H.
Defined.

(* QleT' moved right along QeqT. *)
Lemma u5c_leT'_eq_r : forall a b c : Q, QeqT b c -> QleT' a b -> QleT' a c.
Proof.
  intros a b c Hbc H. apply Qle_to_QleT'. apply (Qle_trans a b c).
  - apply QleT'_to_Qle. exact H.
  - apply QleT'_to_Qle. apply qeq_leT'. exact Hbc.
Defined.

(* The same two transfer faces under their household names. *)
Lemma u5c_qle_eq_l : forall a c b : Q, QeqT a c -> QleT' a b -> QleT' c b.
Proof. exact u5c_leT'_eq_l. Defined.

Lemma u5c_qle_eq_r : forall a b c : Q, QeqT b c -> QleT' a b -> QleT' a c.
Proof. exact u5c_leT'_eq_r. Defined.

(* Bandwidth induction: (7/10)^n <= (4/5)^n. Step: *)
(* (7/10)*(7/10)^m <= (4/5)*(7/10)^m <= (4/5)*(4/5)^m, each leg an *)
(* order-preserving rational multiplication on the Z-level face. *)
Lemma u5c_qpow_budget_core : forall n : nat,
  QleT' (q_pow (7 # 10)%Q n) (q_pow (4 # 5)%Q n).
Proof.
  intro n. induction n as [| m IH].
  - apply qeq_leT'. reflexivity.
  - apply Qle_to_QleT'.
    apply (Qle_trans _ ((4 # 5)%Q * q_pow (7 # 10)%Q m)%Q).
    + apply Qmult_le_compat_r.
      * apply Qlt_le_weak. unfold Qlt. cbn [Qnum Qden]. lia.
      * apply QleT'_to_Qle. apply q_pow_nonneg. apply Qle_to_QleT'.
        unfold Qle. cbn [Qnum Qden]. lia.
    + apply QleT'_to_Qle.
      apply (u5c_qle_eq_l _ _ _
               (qeq_imp_qeqT _ _
                  (Qmult_comm (q_pow (7 # 10)%Q m) (4 # 5)%Q))).
      apply (u5c_qle_eq_r _ _ _
               (qeq_imp_qeqT _ _
                  (Qmult_comm (q_pow (4 # 5)%Q m) (4 # 5)%Q))).
      apply Qle_to_QleT'.
      apply Qmult_le_compat_r.
      * apply QleT'_to_Qle. exact IH.
      * unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* The theta budget bandwidth carrier: 4^n*(7/40)^n <= (4/5)^n, *)
(* composed from the collapse identity and the bandwidth induction. *)
Theorem u5c_theta_budget : forall n : nat,
  QleT' (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q (q_pow (4 # 5)%Q n)%Q.
Proof.
  intro n.
  apply (u5c_leT'_eq_l (q_pow (7 # 10)%Q n)
           (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q (q_pow (4 # 5)%Q n)
           (qeq_imp_qeqT _ _
              (Qeq_sym _ _ (qeqT_imp_qeq _ _ (u5c_theta_budget_fold n))))).
  apply u5c_qpow_budget_core.
Defined.

(* Numeric anchor: (7/10)^3 <= (4/5)^3. *)
Theorem u5c_qpow_budget_anchor : QleT' (q_pow (7 # 10)%Q 3) (q_pow (4 # 5)%Q 3).
Proof. apply u5c_qpow_budget_core. Defined.

(* ============================================================ *)
(* Section 2. Constant-real order lifting (Q-layer order to real order)  *)
(* ============================================================ *)

(* Constant-real equality: a == b (QeqT face) gives real_eq of constants *)
(* (N := 0; pointwise readings are the constants definitionally). *)
Lemma u5c_const_eq : forall a b : Q, QeqT a b -> real_eq (real_const a) (real_const b).
Proof.
  intros a b H eps Heps. exists 0%nat. intros n Hn.
  change (projT1 (real_const a) n) with a.
  change (projT1 (real_const b) n) with b.
  apply (qltT_eq_compat_l 0%Q (Qabs (a - b))%Q eps).
  - apply qeq_imp_qeqT. apply Qeq_sym.
    apply (Qeq_trans (Qabs (a - b))%Q (Qabs 0%Q) 0%Q).
    + apply Qabs_wd. setoid_rewrite (qeqT_imp_qeq a b H). ring.
    + reflexivity.
  - exact Heps.
Defined.

(* Constant-real strict order: a < b (QltT face) gives real_lt of *)
(* constants (witness eps := (1/2)*(b-a), N := 0). *)
Lemma u5c_const_lt : forall a b : Q, QltT a b -> real_lt (real_const a) (real_const b).
Proof.
  intros a b Hab.
  assert (H0 : QltT 0 ((b - a)%Q)).
  { apply Qlt_to_QltT.
    destruct a as [an ad]. destruct b as [bn bd].
    apply QltT_to_Qlt in Hab. unfold Qlt in Hab. cbn [Qnum Qden] in Hab.
    unfold Qlt. cbn [Qnum Qden Qminus Qplus Qopp]. lia. }
  assert (Hhalf : QltT 0 (1 # 2)%Q).
  { apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia. }
  assert (Heps : QltT 0 ((1 # 2) * (b - a))%Q)
    by (apply (qmult_ltT_0_compat (1 # 2)%Q (b - a)%Q); assumption).
  assert (Hpt : QltT ((1 # 2) * (b - a))%Q (b - a)%Q).
  { apply (qltT_eq_compat_r (b - a)%Q (1 * (b - a))%Q ((1 # 2) * (b - a))%Q).
    - apply qeq_imp_qeqT. ring.
    - apply (qltT_mult_ltT_compat_r (1 # 2)%Q 1%Q (b - a)%Q).
      + exact H0.
      + apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia. }
  exists ((1 # 2) * (b - a))%Q. split.
  - exact Heps.
  - exists 0%nat. intros n Hn.
    change (projT1 (real_const b) n) with b.
    change (projT1 (real_const a) n) with a.
    exact Hpt.
Defined.

(* Constant-real order: a <= b (QleT' face) gives real_le of constants *)
(* (the Or encoding is split by the decidable Qlt_le_dec: strict face *)
(* goes through lt, otherwise through constant equality). *)
Lemma u5c_const_le : forall a b : Q, QleT' a b -> real_le (real_const a) (real_const b).
Proof.
  intros a b Hab.
  destruct (Qlt_le_dec a b) as [Hlt | Hge].
  - exact (inl (u5c_const_lt a b (Qlt_to_QltT a b Hlt))).
  - exact (inr (u5c_const_eq a b
                  (qeq_imp_qeqT a b (Qle_antisym a b (QleT'_to_Qle a b Hab) Hge)))).
Defined.

(* ============================================================ *)
(* Section 3. Budget bridge obligations (the sixth limb's content)       *)
(* ============================================================ *)

(* Pointwise line bridge: the real-face budget supply gives *)
(* |A_n*X - B_n| <= (4/5)^n (real-order transitivity through the *)
(* lifted budget bandwidth). *)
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

(* Obligation theorem, line face: the budget supply inhabits *)
(* u5c_ln2_theta_slot (definitional unfolding of the pointwise bridge). *)
Theorem u5c_ln2_theta_slot_of_budget : forall (X : Real) (A B : nat -> Z),
  (forall n : nat, real_le (u5c_ln2b_line X A B n)
                     (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))) ->
  u5c_ln2_theta_slot X A B.
Proof. intros X A B Hb. exact (u5c_ln2_theta_slot_line X A B Hb). Defined.

(* Obligation theorem, true-family carrier face: the seam (I_n and the *)
(* line object pointwise real_eq) plus the budget supply inhabit *)
(* u5c_ln2_theta_slot_face (real_le moved along the seam by the *)
(* left transfer of the gap-2 bridge). *)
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

(* ============================================================ *)
(* Section 4. Extraction and assumption audit                            *)
(* ============================================================ *)

Separate Extraction u5c_theta_budget u5c_ln2_theta_slot_of_budget
  u5c_ln2_theta_slot_face_of_budget u5c_const_le u5c_const_lt u5c_const_eq.

Print Assumptions u5c_ln2_theta_slot.
Print Assumptions u5c_ln2_theta_slot_face.
Print Assumptions u5c_qpow_mul_qeq.
Print Assumptions u5c_qpow_eq_base.
Print Assumptions u5c_qpow_mul.
Print Assumptions u5c_theta_budget_fold.
Print Assumptions u5c_theta_budget_fold_anchor.
Print Assumptions u5c_leT'_eq_l.
Print Assumptions u5c_leT'_eq_r.
Print Assumptions u5c_qle_eq_l.
Print Assumptions u5c_qle_eq_r.
Print Assumptions u5c_qpow_budget_core.
Print Assumptions u5c_theta_budget.
Print Assumptions u5c_qpow_budget_anchor.
Print Assumptions u5c_const_eq.
Print Assumptions u5c_const_lt.
Print Assumptions u5c_const_le.
Print Assumptions u5c_ln2_theta_slot_line.
Print Assumptions u5c_ln2_theta_slot_of_budget.
Print Assumptions u5c_ln2_theta_slot_face_of_budget.
