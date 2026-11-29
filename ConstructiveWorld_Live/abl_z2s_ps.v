(* ========================================================================= *)
(* Module   : abl_z2s_ps                                                    *)
(* Mission. Rational carrier for zeta(2) series partial sums: the term      *)
(*   1/(k+1)^2 and z2s_ps M = sum_{k<M} 1/(k+1)^2; term positivity (QltT)   *)
(*   and partial-sum positivity/monotonicity; the zero-weight Beta          *)
(*   identities z2s_term k == zb2_term 0 k and z2s_ps (S M) == zb2_Isum     *)
(*   0 M; the truncation identity at t := x*y with rim bound                *)
(*   (1-xy)^(n+1) A <= 1; the tail bound z2s_ps (S M + N) < z2s_ps (S M)    *)
(*   + 1/(S M), boundedness by 2, Cauchy modulus 1/2^n; segment-integral    *)
(*   aggregation into one coefficient table (z2a_agg_I); the integer chain  *)
(*   d_K^2 zb2_Isum n M over an explicit integer witness carrier            *)
(*   (z2i_d2_Isum); pointwise-to-integral transfer (z2t_Isum_le_weight);    *)
(*   rational anchor z2s_ps 3 = 49/36. Future entry: the limit face.        *)
(* Dependencies. Stdlib QArith/ZArith/Arith/List/Setoid/Lia; landed modules *)
(*   S01_BaseRing, S02_CauchyComplete (QeqT/QltT/QleT'), S03_QExp,          *)
(*   BeukersLists, PolyIntegral, PadeErrorIntegral, abl_z2_truncfam,        *)
(*   abl_z2_itg_carrier, HansonLcm, Hanson3Pow, abl_Pr_core_01,             *)
(*   abl_z2_valbridge, abl_z2_decay. No real layer, no classical logic.     *)
(* References. F. Beukers, Bull. London Math. Soc. 11 (1979), the series    *)
(*   step of I_0 in the irrationality proof of zeta(2) and zeta(3).         *)
(* Constructivity. Zero axioms, zero admits, zero declared premises; all    *)
(*   statement faces Set-carried: QltT/QleT' boolean-reflection order,      *)
(*   QeqT equality, hl_id/Id decidable nat/Z faces; the integer witness     *)
(*   carrier z2i_Zq is sigT over QeqT, so no Prop is nested in any Set      *)
(*   carrier; every proof closes Defined and no proof ends opaque.          *)
(*   Constructive Prop derivations stay inside proofs behind QltT_to_Qlt,   *)
(*   QleT'_to_Qle, qeqT_imp_qeq; Lia on Z-domain goals only; division steps *)
(*   close by pei_div_eq; vm_compute only at concrete value pins.           *)
(* Build. rocq c -native-compiler no -q -Q <world root> "" abl_z2s_ps.v     *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
From Stdlib Require Import Lists.List.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp BeukersLists
              PolyIntegral PadeErrorIntegral.
Require Import abl_z2_truncfam abl_z2_itg_carrier.
Require Import HansonLcm Hanson3Pow abl_Pr_core_01 abl_z2_valbridge.
Require Import abl_z2_decay.

Open Scope Q_scope.
Open Scope list_scope.

(* ============================================================ *)
(* Section 0.  Set-level transfer utilities.                    *)
(* ============================================================ *)

Definition z2s_idS_eq : forall (A : Set) (x y : A), Id x y -> x = y :=
  fun A x y H => match H with id_refl => eq_refl end.

Definition z2s_id_of_eq : forall (A : Set) (x y : A), x = y -> Id x y :=
  fun A x y H => match H with eq_refl => id_refl end.

Definition z2s_le_of_lebT : forall a b : nat,
  Id (Nat.leb a b) true -> (a <= b)%nat :=
  fun a b H => proj1 (Nat.leb_le a b) (z2s_idS_eq _ _ _ H).

Definition z2s_lebT_of_le : forall a b : nat,
  (a <= b)%nat -> Id (Nat.leb a b) true :=
  fun a b H => z2s_id_of_eq _ _ _ (proj2 (Nat.leb_le a b) H).

Definition z2s_zle_of_zlebT : forall a b : Z,
  Id (Z.leb a b) true -> (a <= b)%Z :=
  fun a b H => proj1 (Z.leb_le a b) (z2s_idS_eq _ _ _ H).

Definition z2s_zlebT_of_zle : forall a b : Z,
  (a <= b)%Z -> Id (Z.leb a b) true :=
  fun a b H => z2s_id_of_eq _ _ _ (proj2 (Z.leb_le a b) H).

Definition z2s_zlt_of_zltbT : forall a b : Z,
  Id (Z.ltb a b) true -> (a < b)%Z :=
  fun a b H => proj1 (Z.ltb_lt a b) (z2s_idS_eq _ _ _ H).

Definition z2s_zltbT_of_zlt : forall a b : Z,
  (a < b)%Z -> Id (Z.ltb a b) true :=
  fun a b H => z2s_id_of_eq _ _ _ (proj2 (Z.ltb_lt a b) H).

Lemma z2s_qeqT_sym : forall a b : Q, QeqT a b -> QeqT b a.
Proof.
  intros a b Hab. apply qeq_imp_qeqT. apply Qeq_sym. apply qeqT_imp_qeq. exact Hab.
Defined.

Lemma z2s_qeqT_trans : forall a b c : Q, QeqT a b -> QeqT b c -> QeqT a c.
Proof.
  intros a b c Hab Hbc. apply qeq_imp_qeqT. apply Qeq_trans with (y := b).
  - apply qeqT_imp_qeq. exact Hab.
  - apply qeqT_imp_qeq. exact Hbc.
Defined.

Lemma z2s_qeqT_leT' : forall a b w : Q, QeqT a b -> QleT' a w -> QleT' b w.
Proof.
  intros a b w Hab Ha. apply Qle_to_QleT'.
  apply (Qle_trans b a w).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply z2s_qeqT_sym. exact Hab.
  - apply QleT'_to_Qle. exact Ha.
Defined.

Lemma z2s_qeqT_leT'_back : forall a b w : Q, QeqT a b -> QleT' b w -> QleT' a w.
Proof.
  intros a b w Hab Hb. apply (z2s_qeqT_leT' b a w (z2s_qeqT_sym _ _ Hab)).
  exact Hb.
Defined.

Lemma z2s_qeqT_div1 : forall u : Q, QeqT (1 / u) (/ u).
Proof.
  intro u. apply qeq_imp_qeqT. apply Qmult_1_l.
Defined.

(* ============================================================ *)
(* Section 1.  Carrier definitions (interface face, fixed).     *)
(* ============================================================ *)

(* The k-th zeta(2) series term: 1/(k+1)^2. *)
Definition z2s_term (k : nat) : Q :=
  1 / ((Z.of_nat (Datatypes.S k) # 1) * (Z.of_nat (Datatypes.S k) # 1))%Q.

(* Partial sum: sum_{k<M} 1/(k+1)^2 (M-term truncation). *)
Fixpoint z2s_ps (M : nat) : Q :=
  match M with
  | O => 0
  | Datatypes.S M' => z2s_ps M' + z2s_term M'
  end.

(* Strict positivity of the Z-image of a positive integer. *)
Lemma z2s_pos_image : forall k : nat, QltT 0 (Z.of_nat (Datatypes.S k) # 1).
Proof.
  intro k. apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
Defined.

(* ============================================================ *)
(* Section 2.  Series face: term positivity, recursive          *)
(* expansion, positivity and monotonicity of the sums.          *)
(* ============================================================ *)

(* The series term is strictly positive. *)
Lemma z2s_term_pos : forall k : nat, QltT 0 (z2s_term k).
Proof.
  intro k. apply Qlt_to_QltT. unfold z2s_term, Qdiv.
  apply Qmult_lt_0_compat.
  - unfold Qlt. cbn [Qnum Qden]. lia.
  - apply Qinv_lt_0_compat. apply Qmult_lt_0_compat;
      apply QltT_to_Qlt; apply z2s_pos_image.
Defined.

(* The series term is nonnegative (Set-level witness). *)
Lemma z2s_term_nonneg : forall k : nat, QleT' 0 (z2s_term k).
Proof.
  intro k. apply Qle_to_QleT'. apply Qlt_le_weak.
  apply QltT_to_Qlt. apply z2s_term_pos.
Defined.

(* Definitional unfolding of the partial sum. *)
Lemma z2s_ps_unfold : forall M : nat,
  QeqT (z2s_ps (Datatypes.S M)) (z2s_ps M + z2s_term M)%Q.
Proof.
  intro M. apply qeq_imp_qeqT. cbn [z2s_ps]. reflexivity.
Defined.

(* Right transfer of strict positivity along QeqT. *)
Lemma z2s_qeq_lt_r : forall a b : Q, QeqT a b -> QltT 0 a -> QltT 0 b.
Proof.
  intros a b Hab Ha. apply Qlt_to_QltT.
  apply (Qlt_le_trans 0 a b).
  - apply QltT_to_Qlt. exact Ha.
  - apply QleT'_to_Qle. apply qeq_imp_qle. exact Hab.
Defined.

(* Strict positivity of the partial sums: the first term is strictly *)
(* positive and later terms are nonnegative. *)
Lemma z2s_ps_pos : forall M : nat, QltT 0 (z2s_ps (Datatypes.S M)).
Proof.
  induction M as [| M IH].
  - cbn [z2s_ps]. apply (z2s_qeq_lt_r (0 + z2s_term 0) (z2s_term 0)).
    + apply qeq_imp_qeqT. ring.
    + apply z2s_term_pos.
  - cbn [z2s_ps].
    apply (pei_lt_le_plus (z2s_ps (Datatypes.S M))
                          (z2s_term (Datatypes.S M))).
    + exact IH.
    + apply z2s_term_nonneg.
Defined.

(* Monotonicity of the partial sums. *)
Lemma z2s_ps_mono : forall M : nat, QleT' (z2s_ps M) (z2s_ps (Datatypes.S M)).
Proof.
  intro M.
  apply (zb2_qleT'_wd_r (z2s_ps M + z2s_term M)
                        (z2s_ps (Datatypes.S M)) (z2s_ps M)).
  - exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (z2s_ps_unfold M))).
  - apply qleT'_plus_nonneg_rT. apply z2s_term_nonneg.
Defined.

(* ============================================================ *)
(* Section 3.  Zero-weight Beta identities: the series term     *)
(* and the partial sum against the closed forms.                *)
(* ============================================================ *)

(* Zero-weight ratio identity: q_fact k / q_fact (S k) == 1/(S k). *)
Lemma z2s_beta0_ratio : forall k : nat,
  QeqT (q_fact k / q_fact (Datatypes.S k))
       (1 / (Z.of_nat (Datatypes.S k) # 1)%Q).
Proof.
  intros k. apply pei_div_eq.
  - apply q_fact_pos.
  - apply z2s_pos_image.
  - apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ (q_fact_succ k)). ring.
Defined.

(* The series term equals the zero-weight closed-form Beukers term. *)
Lemma z2s_term_bridge : forall k : nat, QeqT (z2s_term k) (zb2_term 0 k).
Proof.
  intro k. apply qeq_imp_qeqT. unfold z2s_term, zb2_term. cbn [Nat.add].
  rewrite zb2_bkC_zero.
  replace (k + 0 + 1)%nat with (Datatypes.S k)%nat by lia.
  cbn [q_fact Z.of_nat]. rewrite Qmult_1_r.
  transitivity ((q_fact k / q_fact (Datatypes.S k)
                 * (q_fact k / q_fact (Datatypes.S k)))%Q).
  - rewrite (qeqT_imp_qeq _ _ (z2s_beta0_ratio k)).
    unfold Qdiv. rewrite Qinv_mult_distr. rewrite !Qmult_1_l. reflexivity.
  - rewrite Qmult_1_l. reflexivity.
Defined.

(* Partial sum = closed-form term sum. *)
Corollary z2s_Isum_bridge : forall M : nat,
  QeqT (z2s_ps (Datatypes.S M)) (zb2_Isum 0 M).
Proof.
  induction M as [| M IH].
  - apply qeq_imp_qeqT. cbn [z2s_ps zb2_Isum].
    rewrite (qeqT_imp_qeq _ _ (z2s_term_bridge 0)). ring.
  - apply qeq_imp_qeqT. cbn [z2s_ps zb2_Isum].
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _ (z2s_term_bridge (Datatypes.S M))). ring.
Defined.

(* Strict positivity of the closed-form term sum. *)
Corollary z2s_ps_pos_via_Isum : forall M : nat, QltT 0 (zb2_Isum 0 M).
Proof.
  intro M. apply (z2s_qeq_lt_r (z2s_ps (Datatypes.S M)) (zb2_Isum 0 M)).
  - exact (z2s_Isum_bridge M).
  - apply z2s_ps_pos.
Defined.

(* ============================================================ *)
(* Section 4.  Two-variable instance of the truncation          *)
(* identity at t := x*y.                                        *)
(* ============================================================ *)

(* The product x*y stays in [0,1] when x and y do (Set-carried face). *)
Lemma z2s_range_mul : forall x y : Q,
  QleT' 0 x -> QleT' x 1 -> QleT' 0 y -> QleT' y 1 ->
  (QleT' 0 (x * y) * QleT' (x * y) 1)%type.
Proof.
  intros x y Hx0 Hx1 Hy0 Hy1. split.
  - apply Qle_to_QleT'. apply Qmult_le_0_compat;
      apply QleT'_to_Qle; assumption.
  - assert (E : (1 * y)%Q == y) by apply Qmult_1_l.
    apply Qle_to_QleT'. apply (Qle_trans (x * y) (1 * y) 1).
    + apply Qmult_le_compat_r; apply QleT'_to_Qle; assumption.
    + apply (Qle_trans (1 * y) y 1).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact E.
      * apply QleT'_to_Qle. exact Hy1.
Defined.

(* Truncation identity instance: on 0 <= xy <= 1, *)
(* (1-xy)^(n+1) A(n,M,xy) + (xy)^(M+1) P(n,M,xy) = 1. *)
Lemma z2s_master_xy : forall (n M : nat) (x y : Q),
  QleT' 0 (x * y) -> QleT' (x * y) 1 ->
  QeqT (q_pow (1 - x * y) (Datatypes.S n) * zb2_ps n M (x * y)
        + q_pow (x * y) (Datatypes.S M) * zb2_pq n M (x * y)) 1.
Proof.
  intros n M x y H0 H1. apply qeq_imp_qeqT.
  exact (zb2_master n M (x * y)
           (conj (QleT'_to_Qle _ _ H0) (QleT'_to_Qle _ _ H1))).
Defined.

(* Rim bound instance: (1-xy)^(n+1) A(n,M,xy) <= 1. *)
Lemma z2s_master_rim : forall (n M : nat) (x y : Q),
  QleT' 0 (x * y) -> QleT' (x * y) 1 ->
  QleT' (q_pow (1 - x * y) (Datatypes.S n) * zb2_ps n M (x * y)) 1.
Proof.
  intros n M x y H0 H1.
  exact (zb2_ps_bound n M (x * y)
           (conj (QleT'_to_Qle _ _ H0) (QleT'_to_Qle _ _ H1))).
Defined.

(* ============================================================ *)
(* Section 5.  Rational value anchors.                          *)
(* ============================================================ *)

Lemma z2s_ps_anchor2 : QeqT (z2s_ps 2) (5 # 4).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma z2s_ps_anchor3 : QeqT (z2s_ps 3) (49 # 36).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma z2s_Isum_bridge_anchor : QeqT (zb2_Isum 0 2) (49 # 36).
Proof.
  apply qeq_imp_qeqT.
  rewrite <- (qeqT_imp_qeq _ _ (z2s_Isum_bridge 2)).
  exact (qeqT_imp_qeq _ _ z2s_ps_anchor3).
Defined.

(* ============================================================ *)
(* Section 6.  Limit face: tail bound, boundedness, Cauchy      *)
(* modulus.                                                     *)
(* ============================================================ *)

(* Structured carrier of 2^n - 1: S (z2s_half_idx n) = 2^n holds *)
(* definitionally, avoiding a power-function conversion. *)
Fixpoint z2s_half_idx (n : nat) : nat :=
  match n with
  | O => O
  | Datatypes.S n' => (z2s_half_idx n' + (z2s_half_idx n' + 1))%nat
  end.

(* The rational reciprocal 1/2^n (rate quantity of the Cauchy modulus). *)
Definition z2s_half_pow (n : nat) : Q :=
  1 / (Z.of_nat (Datatypes.S (z2s_half_idx n)) # 1)%Q.

(* Strict positivity of 1/(S k). *)
Lemma z2s_inv_pos : forall k : nat, QltT 0 (1 / (Z.of_nat (Datatypes.S k) # 1)%Q).
Proof.
  intro k. apply Qlt_to_QltT. unfold Qdiv.
  apply Qmult_lt_0_compat.
  - unfold Qlt. cbn [Qnum Qden]. lia.
  - apply Qinv_lt_0_compat. unfold Qlt. cbn [Qnum Qden]. lia.
Defined.

(* Transitivity of QltT. *)
Lemma z2s_ltT_trans : forall a b c : Q, QltT a b -> QltT b c -> QltT a c.
Proof.
  intros a b c H1 H2. apply Qlt_to_QltT. apply (Qlt_trans a b c).
  - apply QltT_to_Qlt. exact H1.
  - apply QltT_to_Qlt. exact H2.
Defined.

(* Left transfer along QeqT. *)
Lemma z2s_qeq_ltT : forall a b c : Q, QeqT a b -> QltT a c -> QltT b c.
Proof.
  intros a b c Hab H. apply Qlt_to_QltT. apply (Qle_lt_trans b a c).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply z2s_qeqT_sym. exact Hab.
  - apply QltT_to_Qlt. exact H.
Defined.

(* Right transfer along QeqT. *)
Lemma z2s_qeq_ltT_r : forall a b c : Q, QeqT a b -> QltT c a -> QltT c b.
Proof.
  intros a b c Hab H. apply Qlt_to_QltT. apply (Qlt_le_trans c a b).
  - apply QltT_to_Qlt. exact H.
  - apply QleT'_to_Qle. apply qeq_imp_qle. exact Hab.
Defined.

(* Two-sided transfer of QltT along QeqT. *)
Lemma z2s_ltT_wd : forall a b c d : Q,
  QeqT a c -> QeqT b d -> QltT a b -> QltT c d.
Proof.
  intros a b c d Hac Hbd H. apply (z2s_qeq_ltT_r b d c Hbd).
  apply (z2s_qeq_ltT a c b Hac). exact H.
Defined.

(* A positive right summand keeps strict order. *)
Lemma z2s_lt_plus_pos : forall a b : Q, QltT 0 b -> QltT a (a + b).
Proof.
  intros a b Hb. apply (z2s_qeq_ltT_r (b + a) (a + b) a).
  - apply qeq_imp_qeqT. apply Qplus_comm.
  - apply (z2s_qeq_ltT (0 + a) a (b + a)).
    + apply qeq_imp_qeqT. apply Qplus_0_l.
    + apply Qlt_to_QltT. apply (proj2 (Qplus_lt_l 0 b a)).
      apply QltT_to_Qlt. exact Hb.
Defined.

(* Right-addition compatibility of QltT. *)
Lemma z2s_ltT_plus_compat_r : forall a b c : Q,
  QltT a b -> QltT (a + c) (b + c).
Proof.
  intros a b c H. apply Qlt_to_QltT.
  apply (proj2 (Qplus_lt_l a b c)). apply QltT_to_Qlt. exact H.
Defined.

(* Dropping a positive right summand from a strict order. *)
Lemma z2s_lt_drop_pos : forall a b c d : Q,
  QltT (a + b) (c + d) -> QltT 0 b -> QltT a (c + d).
Proof.
  intros a b c d H Hb.
  apply (z2s_ltT_trans a (a + b) (c + d)).
  - apply (z2s_lt_plus_pos a b). exact Hb.
  - exact H.
Defined.

(* Associativity permutation (atomic): t + (p + i) == (p + t) + i. *)
Lemma z2s_qeq_rotate : forall p t i : Q, QeqT (t + (p + i)) ((p + t) + i).
Proof. intros p t i. apply qeq_imp_qeqT. ring. Defined.

(* Commutative aggregate permutation (atomic): p + (i + j) == j + (p + i). *)
Lemma z2s_qeq_swap : forall p i j : Q, QeqT (p + (i + j)) (j + (p + i)).
Proof. intros p i j. apply qeq_imp_qeqT. ring. Defined.

(* Split identity over Z carriers: 0 < a, b = a + 1 imply *)
(* 1/b + 1/(a*b) == 1/a.  Closed by cross-multiplied division *)
(* equalities (pei_div_eq) with the common denominator b*(a*b). *)
Lemma z2s_qeq_split : forall a b : Z,
  Id (Z.ltb 0 a) true -> Id b (a + 1)%Z ->
  QeqT (1 / (b # 1)%Q + 1 / ((a * b) # 1)%Q) (1 / (a # 1)%Q).
Proof.
  intros a b Ha Hab.
  assert (HZa : (0 < a)%Z) by exact (proj1 (Z.ltb_lt 0 a) (z2s_idS_eq _ _ _ Ha)).
  assert (HZb : (b = a + 1)%Z) by exact (z2s_idS_eq _ _ _ Hab).
  assert (Hbpos : (0 < b)%Z) by lia.
  assert (HQa : QltT 0 (a # 1)%Q) by
    (apply Qlt_to_QltT; unfold Qlt; cbn [Qnum Qden]; lia).
  assert (HQb : QltT 0 (b # 1)%Q) by
    (apply Qlt_to_QltT; unfold Qlt; cbn [Qnum Qden]; lia).
  assert (HQab : QltT 0 ((a * b) # 1)%Q).
  { apply (z2s_qeq_ltT_r ((a # 1) * (b # 1)) ((a * b) # 1) 0).
    - apply qeq_imp_qeqT. unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. ring.
    - apply Qlt_to_QltT. apply Qmult_lt_0_compat;
        [exact (QltT_to_Qlt _ _ HQa) | exact (QltT_to_Qlt _ _ HQb)]. }
  assert (Hprod_pos : QltT 0 ((b # 1) * ((a * b) # 1))).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat;
      [exact (QltT_to_Qlt _ _ HQb) | exact (QltT_to_Qlt _ _ HQab)]. }
  assert (S1 : QeqT (((a * b) # 1) / ((b # 1) * ((a * b) # 1))) (1 / (b # 1))).
  { apply (pei_div_eq ((a * b) # 1) ((b # 1) * ((a * b) # 1)) 1 (b # 1)).
    - exact Hprod_pos.
    - exact HQb.
    - apply qeq_imp_qeqT. unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. ring. }
  assert (S2 : QeqT ((b # 1) / ((b # 1) * ((a * b) # 1))) (1 / ((a * b) # 1))).
  { apply (pei_div_eq (b # 1) ((b # 1) * ((a * b) # 1)) 1 ((a * b) # 1)).
    - exact Hprod_pos.
    - exact HQab.
    - apply qeq_imp_qeqT. unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. ring. }
  assert (S3 : QeqT ((((a * b) # 1) + (b # 1)) / ((b # 1) * ((a * b) # 1)))
                     (((a * b) # 1) / ((b # 1) * ((a * b) # 1))
                      + (b # 1) / ((b # 1) * ((a * b) # 1)))).
  { apply pint_div_add_distr. }
  assert (S4 : QeqT ((((a * b) # 1) + (b # 1)) / ((b # 1) * ((a * b) # 1)))
                     (1 / (a # 1))).
  { apply (pei_div_eq (((a * b) # 1) + (b # 1)) ((b # 1) * ((a * b) # 1)) 1 (a # 1)).
    - exact Hprod_pos.
    - exact HQa.
    - apply qeq_imp_qeqT. rewrite HZb. unfold Qeq.
      cbn [Qplus Qnum Qden Qmult Pos.mul]. ring. }
  apply qeq_imp_qeqT.
  transitivity ((((a * b) # 1) + (b # 1)) / ((b # 1) * ((a * b) # 1)))%Q.
  - transitivity (((a * b) # 1) / ((b # 1) * ((a * b) # 1))
                   + (b # 1) / ((b # 1) * ((a * b) # 1)))%Q.
    + apply (@Qplus_comp (1 / (b # 1))
                         (((a * b) # 1) / ((b # 1) * ((a * b) # 1)))
                         (qeqT_imp_qeq _ _ (z2s_qeqT_sym _ _ S1))
                         (1 / ((a * b) # 1))
                         ((b # 1) / ((b # 1) * ((a * b) # 1)))
                         (qeqT_imp_qeq _ _ (z2s_qeqT_sym _ _ S2))).
    + exact (qeqT_imp_qeq _ _ (z2s_qeqT_sym _ _ S3)).
  - exact (qeqT_imp_qeq _ _ S4).
Defined.

(* Reciprocal comparison over Z carriers: 0 < a, 0 < b, a < b imply *)
(* 1/b^2 < 1/(a*b), read from the contravariance of the reciprocal  *)
(* under the strict order on positive rationals. *)
Lemma z2s_qinv_pair_lt : forall a b : Z,
  Id (Z.ltb 0 a) true -> Id (Z.ltb 0 b) true -> Id (Z.ltb a b) true ->
  QltT (1 / ((b # 1) * (b # 1))%Q) (1 / ((a * b) # 1)%Q).
Proof.
  intros a b Ha Hb Hab.
  assert (HZa : (0 < a)%Z) by exact (proj1 (Z.ltb_lt 0 a) (z2s_idS_eq _ _ _ Ha)).
  assert (HZb : (0 < b)%Z) by exact (proj1 (Z.ltb_lt 0 b) (z2s_idS_eq _ _ _ Hb)).
  assert (HZab : (a < b)%Z) by exact (proj1 (Z.ltb_lt a b) (z2s_idS_eq _ _ _ Hab)).
  assert (HQa : QltT 0 (a # 1)%Q) by
    (apply Qlt_to_QltT; unfold Qlt; cbn [Qnum Qden]; lia).
  assert (HQb : QltT 0 (b # 1)%Q) by
    (apply Qlt_to_QltT; unfold Qlt; cbn [Qnum Qden]; lia).
  assert (HltAB : QltT (a # 1) (b # 1)) by
    (apply Qlt_to_QltT; unfold Qlt; cbn [Qnum Qden]; lia).
  assert (HAB0 : QltT 0 ((a # 1) * (b # 1))).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat;
      apply QltT_to_Qlt; assumption. }
  assert (HBB0 : QltT 0 ((b # 1) * (b # 1))).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat;
      apply QltT_to_Qlt; assumption. }
  assert (Hcore : QltT (/ ((b # 1) * (b # 1))) (/ ((a # 1) * (b # 1)))).
  { destruct (Qinv_lt_contravar ((a # 1) * (b # 1)) ((b # 1) * (b # 1))
                (QltT_to_Qlt _ _ HAB0) (QltT_to_Qlt _ _ HBB0)) as [Hfwd _].
    apply Qlt_to_QltT. apply Hfwd.
    apply (Qmult_lt_compat_r (a # 1) (b # 1) (b # 1)).
    - exact (QltT_to_Qlt _ _ HQb).
    - exact (QltT_to_Qlt _ _ HltAB). }
  assert (Hnum : ((a * b) # 1)%Q == ((a # 1) * (b # 1))%Q).
  { unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. ring. }
  apply (z2s_ltT_wd (/ ((b # 1) * (b # 1))) (/ ((a # 1) * (b # 1)))
                    (1 / ((b # 1) * (b # 1))%Q) (1 / ((a * b) # 1)%Q)).
  - apply z2s_qeqT_sym. apply z2s_qeqT_div1.
  - apply (z2s_qeqT_trans (/ ((a # 1) * (b # 1)))
                          (1 / ((a # 1) * (b # 1)))
                          (1 / ((a * b) # 1))).
    + apply z2s_qeqT_sym. apply z2s_qeqT_div1.
    + apply qeq_imp_qeqT. unfold Qdiv.
      apply (@Qmult_comp _ _ (Qeq_refl 1%Q) _ _ (@Qinv_comp _ _ Hnum)).
  - exact Hcore.
Defined.

(* Stretch-split identity: 1/j == 1/(j+1) + 1/(j*(j+1)) at j = S k, *)
(* the direct instance of the Z-carrier split lemma. *)
Lemma z2s_inv_split : forall k : nat,
  QeqT (1 / (Z.of_nat (Datatypes.S k) # 1)%Q)
       (1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q
        + 1 / ((Z.of_nat (Datatypes.S k)
                * Z.of_nat (Datatypes.S (Datatypes.S k))) # 1)%Q).
Proof.
  intro k.
  assert (Ha : Id (Z.ltb 0 (Z.of_nat (Datatypes.S k))) true).
  { apply z2s_zltbT_of_zlt. lia. }
  assert (Hb : Id (Z.of_nat (Datatypes.S (Datatypes.S k)))
                  (Z.of_nat (Datatypes.S k) + 1)%Z).
  { apply z2s_id_of_eq. rewrite !Nat2Z.inj_succ. lia. }
  exact (z2s_qeqT_sym _ _ (z2s_qeq_split _ _ Ha Hb)).
Defined.

(* The series term is strictly below its split part: 1/(j+1)^2 < *)
(* 1/(j*(j+1)), reducing after cross-multiplication to j < j+1. *)
Lemma z2s_term_lt_split : forall k : nat,
  QltT (z2s_term (Datatypes.S k))
       (1 / ((Z.of_nat (Datatypes.S k)
              * Z.of_nat (Datatypes.S (Datatypes.S k))) # 1)%Q).
Proof.
  intro k.
  assert (Hnum : ((Z.of_nat (Datatypes.S k)
                   * Z.of_nat (Datatypes.S (Datatypes.S k))) # 1)%Q
                 == ((Z.of_nat (Datatypes.S k) # 1)
                     * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1))%Q).
  { unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. ring. }
  apply (z2s_qeq_ltT_r
           (1 / ((Z.of_nat (Datatypes.S k)
                  * Z.of_nat (Datatypes.S (Datatypes.S k))) # 1)%Q)
           (1 / ((Z.of_nat (Datatypes.S k) # 1)
                 * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1))%Q)).
  - apply qeq_imp_qeqT. unfold Qdiv.
    apply (@Qmult_comp _ _ (Qeq_refl 1%Q) _ _ (@Qinv_comp _ _ Hnum)).
  - unfold z2s_term.
    assert (HAB0 : QltT 0 ((Z.of_nat (Datatypes.S k) # 1)
                           * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1))).
    { apply Qlt_to_QltT. apply Qmult_lt_0_compat;
        apply QltT_to_Qlt; apply z2s_pos_image. }
    assert (HBB0 : QltT 0 ((Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)
                           * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1))).
    { apply Qlt_to_QltT. apply Qmult_lt_0_compat;
        apply QltT_to_Qlt; apply z2s_pos_image. }
    apply (z2s_ltT_wd
             (/ ((Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)
                 * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)))
             (/ ((Z.of_nat (Datatypes.S k) # 1)
                 * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)))
             (1 / ((Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)
                   * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1))%Q)
             (1 / ((Z.of_nat (Datatypes.S k) # 1)
                   * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1))%Q)).
    + apply z2s_qeqT_sym. apply z2s_qeqT_div1.
    + apply z2s_qeqT_sym. apply z2s_qeqT_div1.
    + destruct (Qinv_lt_contravar
                  ((Z.of_nat (Datatypes.S k) # 1)
                   * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1))
                  ((Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)
                   * (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1))
                  (QltT_to_Qlt _ _ HAB0) (QltT_to_Qlt _ _ HBB0)) as [Hfwd _].
      apply Qlt_to_QltT. apply Hfwd.
      apply (Qmult_lt_compat_r (Z.of_nat (Datatypes.S k) # 1)
                               (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)
                               (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)).
      * apply QltT_to_Qlt. apply z2s_pos_image.
      * unfold Qlt. cbn [Qnum Qden]. lia.
Defined.

(* Decreasing step: ps(j+1) + 1/(j+1) < ps(j) + 1/j at j = S k. *)
Lemma z2s_ps_step_lt : forall k : nat,
  QltT (z2s_ps (Datatypes.S (Datatypes.S k))
        + 1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q)
       (z2s_ps (Datatypes.S k) + 1 / (Z.of_nat (Datatypes.S k) # 1)%Q).
Proof.
  intro k.
  apply (z2s_ltT_wd
    (z2s_term (Datatypes.S k)
     + (z2s_ps (Datatypes.S k)
        + 1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q))
    (1 / ((Z.of_nat (Datatypes.S k)
           * Z.of_nat (Datatypes.S (Datatypes.S k))) # 1)%Q
     + (z2s_ps (Datatypes.S k)
        + 1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q))
    (z2s_ps (Datatypes.S (Datatypes.S k))
     + 1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q)
    (z2s_ps (Datatypes.S k) + 1 / (Z.of_nat (Datatypes.S k) # 1)%Q)).
  - apply (z2s_qeqT_trans
             (z2s_term (Datatypes.S k)
              + (z2s_ps (Datatypes.S k)
                 + 1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q))
             ((z2s_ps (Datatypes.S k) + z2s_term (Datatypes.S k))
              + 1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q)
             (z2s_ps (Datatypes.S (Datatypes.S k))
              + 1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q)).
    + apply z2s_qeq_rotate.
    + apply qeq_imp_qeqT.
      apply (@Qplus_comp (z2s_ps (Datatypes.S k) + z2s_term (Datatypes.S k))
                         (z2s_ps (Datatypes.S (Datatypes.S k)))
                         (qeqT_imp_qeq _ _ (z2s_ps_unfold (Datatypes.S k)))
                         (1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q)
                         (1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q)
                         (Qeq_refl (1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q))).
  - apply (z2s_qeqT_trans
             (1 / ((Z.of_nat (Datatypes.S k)
                    * Z.of_nat (Datatypes.S (Datatypes.S k))) # 1)%Q
              + (z2s_ps (Datatypes.S k)
                 + 1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q))
             (z2s_ps (Datatypes.S k)
              + (1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q
                 + 1 / ((Z.of_nat (Datatypes.S k)
                         * Z.of_nat (Datatypes.S (Datatypes.S k))) # 1)%Q))
             (z2s_ps (Datatypes.S k) + 1 / (Z.of_nat (Datatypes.S k) # 1)%Q)).
    + apply (z2s_qeqT_sym _ _ (z2s_qeq_swap (z2s_ps (Datatypes.S k))
                                 (1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q)
                                 (1 / ((Z.of_nat (Datatypes.S k)
                                        * Z.of_nat (Datatypes.S (Datatypes.S k))) # 1)%Q))).
    + apply qeq_imp_qeqT.
      apply (@Qplus_comp (z2s_ps (Datatypes.S k)) (z2s_ps (Datatypes.S k))
                         (Qeq_refl (z2s_ps (Datatypes.S k)))
                         (1 / (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q
                          + 1 / ((Z.of_nat (Datatypes.S k)
                                  * Z.of_nat (Datatypes.S (Datatypes.S k))) # 1)%Q)
                         (1 / (Z.of_nat (Datatypes.S k) # 1)%Q)
                         (qeqT_imp_qeq _ _
                           (z2s_qeqT_sym _ _ (z2s_inv_split k)))).
  - apply z2s_ltT_plus_compat_r. exact (z2s_term_lt_split k).
Defined.

(* N-step form of the decreasing invariant. *)
Lemma z2s_ps_inv_dec : forall M N : nat,
  QltT (z2s_ps (Datatypes.S (M + Datatypes.S N))
        + 1 / (Z.of_nat (Datatypes.S (M + Datatypes.S N)) # 1)%Q)
       (z2s_ps (Datatypes.S M) + 1 / (Z.of_nat (Datatypes.S M) # 1)%Q).
Proof.
  intros M N. induction N as [| N IH].
  - rewrite Nat.add_1_r. apply z2s_ps_step_lt.
  - rewrite Nat.add_succ_r.
    apply (z2s_ltT_trans _
      (z2s_ps (Datatypes.S (M + Datatypes.S N))
       + 1 / (Z.of_nat (Datatypes.S (M + Datatypes.S N)) # 1)%Q)).
    + apply z2s_ps_step_lt.
    + exact IH.
Defined.

(* Tail bound: z2s_ps (S M + N) < z2s_ps (S M) + 1/(S M), the *)
(* geometric convergence rate of the zeta(2) partial sums. *)
Lemma z2s_ps_tail_lt : forall M N : nat,
  QltT (z2s_ps (Datatypes.S M + N))
       (z2s_ps (Datatypes.S M) + 1 / (Z.of_nat (Datatypes.S M) # 1)%Q).
Proof.
  intros M N. destruct N as [| N'].
  - rewrite Nat.add_0_r. apply z2s_lt_plus_pos. apply z2s_inv_pos.
  - apply (z2s_lt_drop_pos (z2s_ps (Datatypes.S M + Datatypes.S N'))
                           (1 / (Z.of_nat (Datatypes.S M + Datatypes.S N') # 1)%Q)).
    + exact (z2s_ps_inv_dec M N').
    + apply z2s_inv_pos.
Defined.

(* Boundedness: every partial sum is strictly below 2. *)
Lemma z2s_ps_bounded : forall M : nat, QltT (z2s_ps M) (2 # 1)%Q.
Proof.
  intro M. destruct M as [| M'].
  - cbn [z2s_ps]. apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
  - apply (z2s_qeq_ltT_r
      (z2s_ps 1 + 1 / (Z.of_nat (Datatypes.S 0) # 1)%Q) (2 # 1)%Q
      (z2s_ps (Datatypes.S M'))).
    + apply qeq_imp_qeqT. vm_compute. reflexivity.
    + exact (z2s_ps_tail_lt 0 M').
Defined.

(* Cauchy modulus: past the base point 2^n = S (z2s_half_idx n), every *)
(* later partial sum is within 1/2^n of the base partial sum. *)
Lemma z2s_cauchy_mod : forall n N : nat,
  QltT (z2s_ps (Datatypes.S (z2s_half_idx n) + N)%nat)
       (z2s_ps (Datatypes.S (z2s_half_idx n)) + z2s_half_pow n).
Proof.
  intros n N. exact (z2s_ps_tail_lt (z2s_half_idx n) N).
Defined.

(* Modulus anchor: z2s_half_pow 3 = 1/8. *)
Lemma z2s_half_pow_anchor : QeqT (z2s_half_pow 3) (1 # 8)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 7.  Aggregate face: the segment-integral column in   *)
(* one coefficient table.                                       *)
(* ============================================================ *)

(* The common factor of the whole family is (x(1-x))^n (y(1-y))^n; *)
(* every remaining rational coefficient folds into one table, with *)
(* the offset k carrying the Horner-position shift of segment m.  *)

(* Single coefficient table [C(n+m,n)]_{m<S M} (head at m = 0). *)
Definition z2a_coes (n M : nat) : list Q :=
  map (fun m => (Z.of_nat (bkC (n + m) n) # 1)%Q) (seq 0 (Datatypes.S M)).

(* pint_eval and bkQ are the same first-order Horner fold. *)
Lemma z2a_eval_bkQ : forall (l : list Q) (t : Q), QeqT (pint_eval l t) (bkQ l t).
Proof.
  intros l t. induction l as [| a l' IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [pint_eval bkQ].
    rewrite (qeqT_imp_qeq _ _ IH). reflexivity.
Defined.

(* The Horner fold of the table equals the family partial sum. *)
Lemma z2a_coes_eval : forall (n M : nat) (t : Q),
  QeqT (pint_eval (z2a_coes n M) t) (zb2_ps n M t).
Proof.
  intros n M t. apply qeq_imp_qeqT. unfold z2a_coes, zb2_ps.
  rewrite (qeqT_imp_qeq _ _ (z2a_eval_bkQ _ _)).
  exact (qeqT_imp_qeq _ _
           (bkQ_seq_map M (fun m => (Z.of_nat (bkC (n + m) n) # 1)%Q) t)).
Defined.

(* Pointwise aggregate: the segment column equals the common factor *)
(* times the single-table fold. *)
Corollary z2a_beval_agg : forall (n M : nat) (x y : Q),
  QeqT (zb2_beval_l (zb2_segl n M) x y)
       (q_pow (x * (1 - x)) n * q_pow (y * (1 - y)) n
        * pint_eval (z2a_coes n M) (x * y)).
Proof.
  intros n M x y. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (zb2_beval_segl n M x y)).
  rewrite (qeqT_imp_qeq _ _ (z2a_coes_eval n M (x * y))). reflexivity.
Defined.

(* Shifted segment-integral sum: sum_{m<=M} zb2_term n (k+m). *)
Fixpoint z2a_IsumK (n k M : nat) : Q :=
  match M with
  | O => zb2_term n k
  | Datatypes.S M' => z2a_IsumK n k M' + zb2_term n (k + Datatypes.S M')
  end.

(* Offset aggregate integral fold: each coefficient times the squared *)
(* integral of the factor table at position k, shifted per entry. *)
Fixpoint z2a_Ifrom (n : nat) (cs : list Q) (k : nat) : Q :=
  match cs with
  | nil => 0
  | c :: cs' =>
      c * pint_integral (pei_list (n + k) n) * pint_integral (pei_list (n + k) n)
      + z2a_Ifrom n cs' (Datatypes.S k)
  end.

(* Single-entry fold. *)
Lemma z2a_Ifrom_one : forall (n : nat) (c : Q) (k : nat),
  QeqT (z2a_Ifrom n (c :: nil) k)
       (c * pint_integral (pei_list (n + k) n)
        * pint_integral (pei_list (n + k) n)).
Proof.
  intros n c k. apply qeq_imp_qeqT. cbn [z2a_Ifrom]. ring.
Defined.

(* Fold over a concatenation: the offset moves by the folded length. *)
Lemma z2a_Ifrom_app : forall (n : nat) (cs ds : list Q) (k : nat),
  QeqT (z2a_Ifrom n (cs ++ ds) k)
       (z2a_Ifrom n cs k + z2a_Ifrom n ds (k + length cs)).
Proof.
  intros n cs. induction cs as [| c cs' IH]; intros ds k.
  - apply qeq_imp_qeqT. cbn [app length z2a_Ifrom].
    rewrite Nat.add_0_r. ring.
  - apply qeq_imp_qeqT. cbn [app length z2a_Ifrom].
    rewrite (qeqT_imp_qeq _ _ (IH ds (Datatypes.S k))).
    rewrite Nat.add_succ_r.
    change (Datatypes.S k + length cs')%nat with
      (Datatypes.S (k + length cs'))%nat. ring.
Defined.

(* Offset aggregate master identity: the fold at offset k equals the *)
(* shifted segment-integral sum. *)
Lemma z2a_Ifrom_IsumK : forall (n M k : nat),
  QeqT (z2a_Ifrom n
          (map (fun m => (Z.of_nat (bkC (n + m + k) n) # 1)%Q)
               (seq 0 (Datatypes.S M))) k)
       (z2a_IsumK n k M).
Proof.
  intros n M. induction M as [| M IH]; intros k.
  - apply qeq_imp_qeqT. cbn [seq map z2a_Ifrom z2a_IsumK].
    rewrite Nat.add_0_r.
    rewrite (qeqT_imp_qeq _ _ (pei_beta_value (n + k) n)).
    unfold zb2_term. ring.
  - apply qeq_imp_qeqT.
    replace (seq 0 (Datatypes.S (Datatypes.S M)))
      with ((seq 0 (Datatypes.S M) ++ (Datatypes.S M :: nil))%list)
      by (rewrite (seq_S (Datatypes.S M) 0); reflexivity).
    rewrite map_app.
    rewrite (qeqT_imp_qeq _ _ (z2a_Ifrom_app n _ _ k)).
    rewrite map_length. rewrite seq_length.
    rewrite (qeqT_imp_qeq _ _ (IH k)). cbn [map]. cbn [z2a_IsumK].
    rewrite (qeqT_imp_qeq _ _
              (z2a_Ifrom_one n
                 (Z.of_nat (bkC (n + Datatypes.S M + k) n) # 1)%Q
                 (k + Datatypes.S M))).
    replace (n + Datatypes.S M + k)%nat with (n + (k + Datatypes.S M))%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (pei_beta_value (n + (k + Datatypes.S M)) n)).
    unfold zb2_term. ring.
Defined.

(* Zero-offset special case. *)
Lemma z2a_IsumK_zero : forall n M : nat, QeqT (z2a_IsumK n 0 M) (zb2_Isum n M).
Proof.
  intros n M. induction M as [| M IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [z2a_IsumK zb2_Isum]. rewrite Nat.add_0_l.
    rewrite (qeqT_imp_qeq _ _ IH). reflexivity.
Defined.

(* Main aggregate statement: the single table folds, at zero offset, *)
(* to the whole-family integral sum. *)
Theorem z2a_agg_I : forall n M : nat,
  QeqT (z2a_Ifrom n (z2a_coes n M) 0) (zb2_Isum n M).
Proof.
  intros n M. apply qeq_imp_qeqT. unfold z2a_coes.
  rewrite <- (qeqT_imp_qeq _ _ (z2a_IsumK_zero n M)).
  replace (map (fun m => (Z.of_nat (bkC (n + m) n) # 1)%Q)
               (seq 0 (Datatypes.S M)))
    with (map (fun m => (Z.of_nat (bkC (n + m + 0) n) # 1)%Q)
               (seq 0 (Datatypes.S M))).
  - exact (qeqT_imp_qeq _ _ (z2a_Ifrom_IsumK n M 0)).
  - apply map_ext. intro a. rewrite Nat.add_0_r. reflexivity.
Defined.

(* Value anchors. *)
Lemma z2a_agg_anchor : QeqT (z2a_Ifrom 0 (z2a_coes 0 2) 0) (49 # 36)%Q.
Proof.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (z2a_agg_I 0 2)).
  exact (qeqT_imp_qeq _ _ z2s_Isum_bridge_anchor).
Defined.

Lemma z2a_agg_anchor_compute : QeqT (z2a_Ifrom 0 (z2a_coes 0 2) 0) (49 # 36)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma z2a_coes_eval_anchor : QeqT (pint_eval (z2a_coes 1 2) (1 # 3)) 2%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma z2a_beval_agg_anchor :
  QeqT (zb2_beval_l (zb2_segl 1 1) (1 # 2) (1 # 2)) (3 # 32)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 8.  Integrality face: the d^2 * I chain on a Set     *)
(* witness carrier.                                             *)
(* ============================================================ *)

(* d_K := hl_lcm_upto K clears every denominator in sight; the factor *)
(* lists have integer coefficients, so d_{a+b+1} B(a,b) is an integer *)
(* and the squared scaling covers the whole shifted table. *)

(* Integer-valuedness witness in Q: a Z-image z with x == z/1, *)
(* carried by sigT over QeqT (no Prop component). *)
Definition z2i_Zq (x : Q) : Set := sigT (fun z : Z => QeqT x (z # 1)%Q).

(* Aggregate remainder spectrum: fold the Z remainders of the table *)
(* entries; zero exactly when every entry is integer-valued. *)
Definition z2i_densum (l : list Q) : Z :=
  fold_right (fun (c : Q) (acc : Z) =>
               (Z.modulo (Qnum c) (Zpos (Qden c)) + acc)%Z) 0%Z l.

(* Integer-coefficient table predicate via the zero remainder test. *)
Definition z2i_allZq (l : list Q) : Set := hl_id (z2i_densum l) 0%Z.

(* Integer-valued rationals are closed under addition. *)
Lemma z2i_Zq_add : forall x y : Q,
  z2i_Zq x -> z2i_Zq y -> z2i_Zq (x + y)%Q.
Proof.
  intros x y Hx Hy. destruct Hx as [a Ha]. destruct Hy as [b Hb].
  refine (existT _ (a + b)%Z _). apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ Ha), (qeqT_imp_qeq _ _ Hb).
  unfold Qeq; cbn; ring.
Defined.

(* Transport along the equality, forward. *)
Lemma z2i_Zq_transport : forall x y : Q,
  QeqT x y -> z2i_Zq x -> z2i_Zq y.
Proof.
  intros x y Hxy [z Hz]. refine (existT _ z _). apply qeq_imp_qeqT.
  exact (Qeq_trans y x (z # 1)
           (Qeq_sym x y (qeqT_imp_qeq _ _ Hxy)) (qeqT_imp_qeq _ _ Hz)).
Defined.

(* Transport along the equality, backward. *)
Lemma z2i_Zq_transport_back : forall x y : Q,
  QeqT x y -> z2i_Zq y -> z2i_Zq x.
Proof.
  intros x y Hxy [z Hz]. refine (existT _ z _). apply qeq_imp_qeqT.
  exact (Qeq_trans x y (z # 1) (qeqT_imp_qeq _ _ Hxy) (qeqT_imp_qeq _ _ Hz)).
Defined.

(* Set-level witness for a rational integer in Z-image form. *)
Lemma z2i_Zq_whole : forall k : nat, z2i_Zq (Z.of_nat k # 1)%Q.
Proof.
  intro k. unfold z2i_Zq. refine (existT _ (Z.of_nat k) _).
  apply qeq_imp_qeqT. unfold Qeq. cbn [Qnum Qden]. ring.
Defined.

(* An integer-valued rational has zero Z-remainder against its own *)
(* denominator, carried on hl_id. *)
Lemma z2i_Zq_mod : forall x : Q,
  z2i_Zq x -> hl_id (Z.modulo (Qnum x) (Zpos (Qden x))) 0%Z.
Proof.
  intros x [z Hz]. apply z2v_id_of_eq.
  pose proof (qeqT_imp_qeq _ _ Hz) as Hz'. unfold Qeq in Hz'.
  cbn [Qnum Qden] in Hz'. change (Z.pos 1%positive) with 1%Z in Hz'.
  rewrite Z.mul_1_r in Hz'. rewrite Hz'. apply Z_mod_mult.
Defined.

(* A single remainder against a positive divisor is nonnegative. *)
Lemma z2i_mod_nonneg : forall c : Q,
  Id (Z.leb 0 (Z.modulo (Qnum c) (Zpos (Qden c)))) true.
Proof.
  intro c. assert (Hp : (0 < Z.pos (Qden c))%Z) by apply Pos2Z.is_pos.
  rewrite (proj2 (Z.leb_le 0 (Z.modulo (Qnum c) (Zpos (Qden c))))
             (proj1 (Z.mod_pos_bound (Qnum c) (Zpos (Qden c)) Hp))).
  apply id_refl.
Defined.

(* The aggregate remainder spectrum is nonnegative. *)
Lemma z2i_densum_nonneg : forall l : list Q,
  Id (Z.leb 0 (z2i_densum l)) true.
Proof.
  intro l. induction l as [| c l' IH].
  - cbn [z2i_densum fold_right]. apply z2s_zlebT_of_zle. lia.
  - assert (Hc : z2i_densum (c :: l')
                 = (Z.modulo (Qnum c) (Zpos (Qden c)) + z2i_densum l')%Z)
      by reflexivity.
    apply z2s_zlebT_of_zle. rewrite Hc.
    assert (Hna : (0 <= Z.modulo (Qnum c) (Zpos (Qden c)))%Z)
      by exact (z2s_zle_of_zlebT _ _ (z2i_mod_nonneg c)).
    assert (Hnb : (0 <= z2i_densum l')%Z)
      by exact (z2s_zle_of_zlebT _ _ IH).
    lia.
Defined.

(* Reading the first entry off the aggregate zero test. *)
Lemma z2i_allZq_consE : forall (c : Q) (l : list Q),
  z2i_allZq (c :: l) -> z2i_Zq c * z2i_allZq l.
Proof.
  intros c l H. unfold z2i_allZq in H. apply hl_id_eq in H.
  assert (Hcons : z2i_densum (c :: l)
                  = (Z.modulo (Qnum c) (Zpos (Qden c)) + z2i_densum l)%Z)
    by reflexivity.
  rewrite Hcons in H.
  assert (Hna : (0 <= Z.modulo (Qnum c) (Zpos (Qden c)))%Z)
    by exact (z2s_zle_of_zlebT _ _ (z2i_mod_nonneg c)).
  assert (Hnb : (0 <= z2i_densum l)%Z)
    by exact (z2s_zle_of_zlebT _ _ (z2i_densum_nonneg l)).
  assert (Hs1 : Z.modulo (Qnum c) (Zpos (Qden c)) = 0%Z) by lia.
  assert (Hs2 : z2i_densum l = 0%Z) by lia.
  split.
  - unfold z2i_Zq. refine (existT _ ((Qnum c / Zpos (Qden c))%Z) _).
    apply qeq_imp_qeqT.
    assert (Hd0 : (Zpos (Qden c) <> 0)%Z).
    { assert (Hp := Pos2Z.is_pos (Qden c)). lia. }
    assert (Hq := Z_div_mod_eq_full (Qnum c) (Zpos (Qden c))).
    rewrite Hs1 in Hq.
    assert (Hq2 : (Qnum c = Zpos (Qden c) * (Qnum c / Zpos (Qden c)))%Z) by lia.
    unfold Qeq. cbn [Qnum Qden]. change (Z.pos 1%positive) with 1%Z.
    rewrite Hq2 at 1. ring.
  - unfold z2i_allZq. rewrite Hs2. exact (hl_idrefl 0%Z).
Defined.

(* Assembling the aggregate zero test from the first entry and the tail. *)
Lemma z2i_allZq_consI : forall (c : Q) (l : list Q),
  z2i_Zq c -> z2i_allZq l -> z2i_allZq (c :: l).
Proof.
  intros c l Hc Hl. unfold z2i_allZq in *.
  apply hl_id_eq in Hl.
  assert (Hcr : Z.modulo (Qnum c) (Zpos (Qden c)) = 0%Z).
  { apply hl_id_eq. apply z2i_Zq_mod. exact Hc. }
  assert (Hcons : z2i_densum (c :: l)
                  = (Z.modulo (Qnum c) (Zpos (Qden c)) + z2i_densum l)%Z)
    by reflexivity.
  rewrite Hcons, Hcr, Hl. cbn [Z.add]. exact (hl_idrefl 0%Z).
Defined.

(* Base power-poly tables are integer-coefficient throughout. *)
Lemma z2i_allZq_pow_poly : forall k : nat, z2i_allZq (pint_pow_poly k).
Proof.
  intro k. induction k as [| k IH].
  - cbn [pint_pow_poly]. apply z2i_allZq_consI.
    + exact (z2i_Zq_whole 1).
    + exact (hl_idrefl 0%Z).
  - cbn [pint_pow_poly]. apply z2i_allZq_consI.
    + exact (z2i_Zq_whole 0).
    + exact IH.
Defined.

(* Zero-padding on the right preserves integer coefficient tables. *)
Lemma z2i_allZq_ztail : forall p : list Q,
  z2i_allZq p -> z2i_allZq (pei_ztail p).
Proof.
  intro p. unfold pei_ztail. induction p as [| c p' IH]; intro H.
  - cbn [app]. apply z2i_allZq_consI.
    + exact (z2i_Zq_whole 0).
    + exact (hl_idrefl 0%Z).
  - cbn [app]. destruct (z2i_allZq_consE c p' H) as [Hc Hp].
    apply z2i_allZq_consI.
    + exact Hc.
    + exact (IH Hp).
Defined.

(* Scalar witness for the (-1) multiple of an integer-valued entry. *)
Lemma z2i_Zq_scale_m1_entry : forall c : Q, z2i_Zq c -> z2i_Zq ((- 1)%Q * c)%Q.
Proof.
  intros c H. destruct H as [z Hz].
  assert (Ho1 : (- 1)%Q * c == (- 1)%Q * (z # 1)%Q).
  { apply (@Qmult_comp (- 1)%Q (- 1)%Q (Qeq_refl (- 1)%Q) c (z # 1)%Q
             (qeqT_imp_qeq _ _ Hz)). }
  assert (Ho2 : (- 1)%Q * (z # 1)%Q == ((- z) # 1)%Q).
  { unfold Qeq. cbn [Qmult Qnum Qden Pos.mul].
    change (Zneg 1%positive) with (-1)%Z. change (Zpos 1%positive) with 1%Z.
    ring. }
  apply (z2i_Zq_transport_back _ _ (qeq_imp_qeqT _ _ (Qeq_trans _ _ _ Ho1 Ho2))).
  unfold z2i_Zq. refine (existT _ (- z)%Z _).
  apply qeq_imp_qeqT. exact (Qeq_refl ((- z) # 1)%Q).
Defined.

(* Scaling by (-1) preserves integer coefficient tables. *)
Lemma z2i_allZq_scale_m1 : forall p : list Q,
  z2i_allZq p -> z2i_allZq (pint_scale (- 1)%Q p).
Proof.
  intro p. induction p as [| c p' IH]; intro H.
  - exact (hl_idrefl 0%Z).
  - cbn [pint_scale]. destruct (z2i_allZq_consE c p' H) as [Hc Hp].
    apply z2i_allZq_consI.
    + exact (z2i_Zq_scale_m1_entry c Hc).
    + exact (IH Hp).
Defined.

(* Entrywise addition preserves integer coefficient tables. *)
Lemma z2i_allZq_add : forall p q : list Q,
  z2i_allZq p -> z2i_allZq q -> z2i_allZq (pint_add p q).
Proof.
  intros p. induction p as [| a p' IH]; intros q Hpq Hqq.
  - exact Hqq.
  - destruct q as [| b q'].
    + exact Hpq.
    + destruct (z2i_allZq_consE a p' Hpq) as [Ha Hp'].
      destruct (z2i_allZq_consE b q' Hqq) as [Hb Hq'].
      cbn [pint_add]. apply z2i_allZq_consI.
      * exact (z2i_Zq_add a b Ha Hb).
      * exact (IH q' Hp' Hq').
Defined.

(* The factor table pei_list a b is an integer coefficient table *)
(* throughout (built from 0/1 by signed scaling, zero-padding and *)
(* entrywise addition). *)
Lemma z2i_allZq_pei : forall a b : nat, z2i_allZq (pei_list a b).
Proof.
  intros a b. revert a. induction b as [| b' IH]; intro a.
  - apply z2i_allZq_pow_poly.
  - cbn [pei_list]. apply z2i_allZq_add.
    + apply z2i_allZq_ztail. apply IH.
    + apply z2i_allZq_scale_m1. apply IH.
Defined.

(* Scaling chain: an integer-coefficient table integrated from offset *)
(* k, with all denominators bounded by K, becomes integer-valued *)
(* after scaling by d_K = hl_lcm_upto K. *)
Lemma z2i_lcm_scale_from : forall (l : list Q) (k K : nat),
  Id (Nat.leb (k + length l) K) true ->
  z2i_allZq l ->
  z2i_Zq ((Z.of_nat (hl_lcm_upto K) # 1)%Q * pint_integral_from l k).
Proof.
  intros l. induction l as [| c l' IH]; intros k K Hlen Hall.
  - refine (existT _ 0%Z _). apply qeq_imp_qeqT.
    cbn [pint_integral_from]. rewrite Qmult_0_r. reflexivity.
  - destruct (z2i_allZq_consE c l' Hall) as [Hc Hl'].
    destruct Hc as [a Ha].
    cbn [length pint_integral_from pint_monomial_int] in *.
    assert (Hle : (k + Datatypes.S (length l') <= K)%nat)
      by exact (z2s_le_of_lebT _ _ Hlen).
    assert (Hqz2 : ((Z.of_nat (hl_lcm_upto K) # 1)%Q *
             (c / (Z.of_nat (Datatypes.S k) # 1)%Q +
              pint_integral_from l' (Datatypes.S k))) == ((Z.of_nat (hl_lcm_upto K) # 1)%Q *
            (c / (Z.of_nat (Datatypes.S k) # 1)%Q) +
            (Z.of_nat (hl_lcm_upto K) # 1)%Q *
            pint_integral_from l' (Datatypes.S k))%Q) by ring.
    apply (z2i_Zq_transport_back _ _ (qeq_imp_qeqT _ _ Hqz2)).
    apply z2i_Zq_add.
    + assert (H1 : (1 <= Datatypes.S k)%nat) by lia.
      assert (H2 : (Datatypes.S k <= K)%nat) by lia.
      refine (existT _ (Z.of_nat (Nat.div (hl_lcm_upto K) (Datatypes.S k)) * a)%Z _).
      apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ Ha).
      destruct (hl_lcm_divide_all K (Datatypes.S k) H1 H2) as [q Hq].
      rewrite Hq. rewrite Nat2Z.inj_mul.
      rewrite (Nat.div_mul q (Datatypes.S k)) by lia.
      unfold Qdiv, Qeq. cbn. ring.
    + apply IH with (K := K).
      * apply z2s_lebT_of_le. lia.
      * exact Hl'.
Defined.

(* Squared scaling closure: when d*B is integer-valued, so is *)
(* d^2 * C * B * B for every integer image C. *)
Lemma z2i_sq_bit : forall (B : Q) (d : nat) (C : Z),
  z2i_Zq ((Z.of_nat d # 1)%Q * B) ->
  z2i_Zq ((Z.of_nat d # 1)%Q *
          ((Z.of_nat d # 1)%Q * ((C # 1)%Q * B * B))).
Proof.
  intros B d C H. destruct H as [a Ha].
  refine (existT _ (C * (a * a))%Z _). apply qeq_imp_qeqT.
  assert (Hqz : ((Z.of_nat d # 1)%Q *
           ((Z.of_nat d # 1)%Q * ((C # 1)%Q * B * B))) ==
          ((C # 1)%Q *
          (((Z.of_nat d # 1)%Q * B) * ((Z.of_nat d # 1)%Q * B)))%Q) by ring.
  rewrite Hqz. rewrite (qeqT_imp_qeq _ _ Ha).
  unfold Qeq; cbn; ring.
Defined.

(* Denominator-spectrum chain: i <= K implies d_i divides d_K, *)
(* carried by the same hl_id remainder test. *)
Lemma z2i_lcm_chain_t : forall i K : nat,
  hl_le_t 1 i -> hl_le_t i K ->
  z2v_dvd_t (hl_lcm_upto i) (hl_lcm_upto K).
Proof.
  intros i K Hi HK. unfold z2v_dvd_t.
  assert (H1 : (1 <= hl_lcm_upto i)%nat)
    by (apply hl_le_t_to_le; apply h3_lcm_pos).
  assert (Hdv : forall K' : nat, (i <= K')%nat ->
                Nat.divide (hl_lcm_upto i) (hl_lcm_upto K')).
  { induction K' as [| K' IHK]; intro Hle.
    - assert (Hiz : (i = 0)%nat) by lia.
      rewrite Hiz. exists 1%nat. symmetry. apply Nat.mul_1_l.
    - destruct (Nat.eq_dec i (Datatypes.S K')) as [Heq | Hne].
      + subst i. exists 1%nat. symmetry. apply Nat.mul_1_l.
      + cbn [hl_lcm_upto].
        apply (hl_div_trans (hl_lcm_upto i) (hl_lcm_upto K')
                 (Nat.lcm (hl_lcm_upto K') (Datatypes.S K'))).
        * apply IHK. lia.
        * apply Nat.divide_lcm_l. }
  apply z2v_id_of_eq.
  apply (z2v_idS_eq _ _ _
           (pr_dvd_mod0 (hl_lcm_upto i) (hl_lcm_upto K)
              H1 (Hdv K (hl_le_t_to_le _ _ HK)))).
Defined.

(* Per-entry d-scaling of the single table: d_K B(n+m,n) is *)
(* integer-valued whenever S (n + (n + m)) <= K. *)
Lemma z2i_d_bit : forall n m K : nat,
  Id (Nat.leb (Datatypes.S (n + (n + m))) K) true ->
  z2i_Zq ((Z.of_nat (hl_lcm_upto K) # 1)%Q *
          pint_integral (pei_list (n + m) n)).
Proof.
  intros n m K HK. apply (z2i_lcm_scale_from (pei_list (n + m) n) 0 K).
  - assert (Hle := z2s_le_of_lebT _ _ HK).
    assert (HL := z2s_idS_eq _ _ _ (pei_list_length (n + m) n)).
    apply z2s_lebT_of_le. rewrite HL. lia.
  - apply z2i_allZq_pei.
Defined.

(* Common-scale divisibility chain of the offset fold: with *)
(* S (n + (n + M)) <= K, d_K^2 * (the table fold) is integer-valued. *)
Lemma z2i_d2_fold_K : forall (n M K : nat),
  Id (Nat.leb (Datatypes.S (n + (n + M))) K) true ->
  z2i_Zq ((Z.of_nat (hl_lcm_upto K) # 1)%Q *
          ((Z.of_nat (hl_lcm_upto K) # 1)%Q *
           z2a_Ifrom n (z2a_coes n M) 0)).
Proof.
  intros n M. induction M as [| M' IH]; intros K HK.
  - unfold z2a_coes. cbn [seq map].
    apply (z2i_Zq_transport_back _ _
             (qeq_imp_qeqT _ _
               (@Qmult_comp _ _
                           (Qeq_refl ((Z.of_nat (hl_lcm_upto K) # 1)%Q)) _ _
                           (@Qmult_comp _ _
                                       (Qeq_refl ((Z.of_nat (hl_lcm_upto K) # 1)%Q)) _ _
                                       (qeqT_imp_qeq _ _
                                         (z2a_Ifrom_one n
                                            (Z.of_nat (bkC (n + 0) n) # 1)%Q
                                            0)))))).
    apply (z2i_sq_bit _ (hl_lcm_upto K) (Z.of_nat (bkC (n + 0) n))).
    apply (z2i_d_bit n 0 K). exact HK.
  - unfold z2a_coes.
    replace (seq 0 (Datatypes.S (Datatypes.S M')))
      with ((seq 0 (Datatypes.S M') ++ (Datatypes.S M' :: nil))%list)
      by (rewrite (seq_S (Datatypes.S M') 0); reflexivity).
    rewrite map_app.
    apply (z2i_Zq_transport_back _ _
             (qeq_imp_qeqT _ _
               (@Qmult_comp _ _
                           (Qeq_refl ((Z.of_nat (hl_lcm_upto K) # 1)%Q)) _ _
                           (@Qmult_comp _ _
                                       (Qeq_refl ((Z.of_nat (hl_lcm_upto K) # 1)%Q)) _ _
                                       (qeqT_imp_qeq _ _
                                         (z2a_Ifrom_app n _ _ 0)))))).
    rewrite map_length. rewrite seq_length. rewrite Nat.add_0_l.
    apply (z2i_Zq_transport_back _ _
             (qeq_imp_qeqT _ _
               (@Qmult_comp _ _
                           (Qeq_refl ((Z.of_nat (hl_lcm_upto K) # 1)%Q)) _ _
                           (@Qmult_comp _ _
                                       (Qeq_refl ((Z.of_nat (hl_lcm_upto K) # 1)%Q)) _ _
                                       (@Qplus_comp _ _
                                         (Qeq_refl (z2a_Ifrom n
                                             (map (fun m => (Z.of_nat (bkC (n + m) n) # 1)%Q)
                                                  (seq 0 (Datatypes.S M'))) 0)) _ _
                                         (qeqT_imp_qeq _ _
                                           (z2a_Ifrom_one n
                                              (Z.of_nat (bkC (n + Datatypes.S M') n) # 1)%Q
                                              (Datatypes.S M')))))))).
    assert (Hdist : (Z.of_nat (hl_lcm_upto K) # 1)%Q *

      ((Z.of_nat (hl_lcm_upto K) # 1)%Q *

      (z2a_Ifrom n

         (map (fun m => (Z.of_nat (bkC (n + m) n) # 1)%Q)

              (seq 0 (Datatypes.S M'))) 0 +

      (Z.of_nat (bkC (n + Datatypes.S M') n) # 1)%Q *

      pint_integral (pei_list (n + Datatypes.S M') n) *

      pint_integral (pei_list (n + Datatypes.S M') n))) ==

      (Z.of_nat (hl_lcm_upto K) # 1)%Q *

      ((Z.of_nat (hl_lcm_upto K) # 1)%Q *

      z2a_Ifrom n

         (map (fun m => (Z.of_nat (bkC (n + m) n) # 1)%Q)

              (seq 0 (Datatypes.S M'))) 0) +

      (Z.of_nat (hl_lcm_upto K) # 1)%Q *

      ((Z.of_nat (hl_lcm_upto K) # 1)%Q *

      ((Z.of_nat (bkC (n + Datatypes.S M') n) # 1)%Q *

      pint_integral (pei_list (n + Datatypes.S M') n) *

      pint_integral (pei_list (n + Datatypes.S M') n)))) by ring.

    apply (z2i_Zq_transport_back _ _ (qeq_imp_qeqT _ _ Hdist)).
    apply z2i_Zq_add.
    + assert (Hle := z2s_le_of_lebT _ _ HK).
      apply IH. apply z2s_lebT_of_le. lia.
    + apply (z2i_sq_bit _ (hl_lcm_upto K) (Z.of_nat (bkC (n + Datatypes.S M') n))).
      apply (z2i_d_bit n (Datatypes.S M') K). exact HK.
Defined.

(* Main integrality statement: d_{S(n+(n+M))}^2 * zb2_Isum n M is *)
(* integer-valued, linked to the aggregate identity z2a_agg_I. *)
Theorem z2i_d2_Isum : forall n M : nat,
  z2i_Zq ((Z.of_nat (hl_lcm_upto (Datatypes.S (n + (n + M)))) # 1)%Q *
          ((Z.of_nat (hl_lcm_upto (Datatypes.S (n + (n + M)))) # 1)%Q *
           zb2_Isum n M)).
Proof.
  intros n M.
  apply (z2i_Zq_transport _ _
           (qeq_imp_qeqT _ _
             (@Qmult_comp _ _
                         (Qeq_refl (Z.of_nat (hl_lcm_upto (Datatypes.S (n + (n + M)))) # 1)%Q) _ _
                         (@Qmult_comp _ _
                                     (Qeq_refl (Z.of_nat (hl_lcm_upto (Datatypes.S (n + (n + M)))) # 1)%Q) _ _
                                     (qeqT_imp_qeq _ _ (z2a_agg_I n M)))))).
  apply z2i_d2_fold_K.
  apply z2s_lebT_of_le. apply le_n.
Defined.

(* Value anchors of the integrality chain. *)
Lemma z2i_d_B_anchor : (Z.of_nat (hl_lcm_upto 3) # 1)%Q *
  pint_integral (pei_list 1 1) == (1 # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

Lemma z2i_d2_Isum_anchor : (Z.of_nat (hl_lcm_upto 4) # 1)%Q *
  ((Z.of_nat (hl_lcm_upto 4) # 1)%Q * zb2_Isum 1 1) == (6 # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 9.  Transfer face: from pointwise bounds to          *)
(* integral bounds.                                             *)
(* ============================================================ *)

(* Additive linearity of the monomial integral value. *)
Lemma z2t_mono_int_add : forall (a b : Q) (k : nat),
  QeqT (pint_monomial_int (a + b) k)
       (pint_monomial_int a k + pint_monomial_int b k).
Proof.
  intros a b k. unfold pint_monomial_int. apply pint_div_add_distr.
Defined.

(* Additive linearity of the definite integral (offset form; the *)
(* zero-padding semantics is self-consistent, no equal-length premise). *)
Lemma z2t_pint_add_from : forall (p q : list Q) (k : nat),
  QeqT (pint_integral_from (pint_add p q) k)
       (pint_integral_from p k + pint_integral_from q k).
Proof.
  intro p. induction p as [| a p' IH]; intros q k.
  - apply qeq_imp_qeqT. cbn [pint_add pint_integral_from]. ring.
  - apply qeq_imp_qeqT. cbn [pint_add]. destruct q as [| b q'].
    + cbn [pint_integral_from]. ring.
    + cbn [pint_integral_from].
      rewrite (qeqT_imp_qeq _ _ (z2t_mono_int_add a b k)).
      rewrite (qeqT_imp_qeq _ _ (IH q' (Datatypes.S k))). ring.
Defined.

(* Zero-offset assembly. *)
Lemma z2t_pint_add : forall p q : list Q,
  QeqT (pint_integral (pint_add p q))
       (pint_integral p + pint_integral q).
Proof.
  intros p q. unfold pint_integral. apply z2t_pint_add_from.
Defined.

(* Unit face: the integral of the constant function w equals w. *)
Lemma z2t_const_int : forall w : Q,
  QeqT (pint_integral (pint_scale w (pint_pow_poly 0))) w.
Proof.
  intro w. apply qeq_imp_qeqT.
  assert (Hs := qeqT_imp_qeq _ _ (pint_integral_scale w (pint_pow_poly 0))).
  assert (H1 := qeqT_imp_qeq _ _ (pint_integral_one)).
  rewrite Hs. rewrite H1. apply Qmult_1_r.
Defined.

(* y-integrated coefficient table of the segment column at fixed x. *)
Fixpoint z2t_gyint (l : list zb2_seg) (x : Q) : list Q :=
  match l with
  | nil => nil
  | s :: l' =>
      pint_add (pint_scale (fst s * pint_eval (fst (snd s)) x) (snd (snd s)))
               (z2t_gyint l' x)
  end.

(* x-integrated coefficient table (entrywise zb2_yint sums). *)
Fixpoint z2t_gtab (l : list zb2_seg) : list Q :=
  match l with
  | nil => nil
  | s :: l' => pint_add (zb2_yint s) (z2t_gtab l')
  end.

(* The y-table evaluated at y equals the segment column at (x,y). *)
Lemma z2t_gyint_eval : forall (l : list zb2_seg) (x y : Q),
  QeqT (pint_eval (z2t_gyint l x) y) (zb2_beval_l l x y).
Proof.
  intro l. induction l as [| s l' IH]; intros x y.
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [z2t_gyint zb2_beval_l].
    rewrite (qeqT_imp_qeq _ _ (pei_eval_add _ _ _)).
    rewrite (qeqT_imp_qeq _ _ (pei_eval_scale _ _ _)).
    rewrite (qeqT_imp_qeq _ _ (IH x y)).
    unfold zb2_beval. cbn [fst snd]. ring.
Defined.

(* Bite identity: integrating the y-table equals evaluating the x-table; *)
(* the two linear kernels commute, matching the Fubini-type skeleton. *)
Lemma z2t_gyint_integral : forall (l : list zb2_seg) (x : Q),
  QeqT (pint_integral (z2t_gyint l x)) (pint_eval (z2t_gtab l) x).
Proof.
  intro l. induction l as [| s l' IH]; intro x.
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [z2t_gyint z2t_gtab].
    rewrite (qeqT_imp_qeq _ _ (z2t_pint_add _ _)).
    rewrite (qeqT_imp_qeq _ _
              (pint_integral_scale (fst s * pint_eval (fst (snd s)) x)
                                   (snd (snd s)))).
    rewrite (qeqT_imp_qeq _ _ (IH x)).
    rewrite (qeqT_imp_qeq _ _ (pei_eval_add _ _ _)).
    unfold zb2_yint. rewrite (qeqT_imp_qeq _ _ (pei_eval_scale _ _ _)).
    cbn [fst snd]. ring.
Defined.

(* The segment-integral sum equals the integral of the x-table. *)
Lemma z2t_di_l_gtab : forall l : list zb2_seg,
  QeqT (zb2_di_l l) (pint_integral (z2t_gtab l)).
Proof.
  intro l. induction l as [| s l' IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [zb2_di_l z2t_gtab]. unfold zb2_di.
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _ (z2t_pint_add _ _)). reflexivity.
Defined.

(* Transfer theorem: a pointwise bound on the segment column transfers *)
(* to the integral sum, given the single-variable integral monotonicity *)
(* kernel as the explicit first premise. *)
Theorem z2t_di_l_le : forall (l : list zb2_seg) (w : Q),
  (forall p : list Q,
     (forall x : Q, QleT' 0 x -> QleT' x 1 -> QleT' (pint_eval p x) w) ->
     QleT' (pint_integral p) w) ->
  (forall x y : Q, QleT' 0 x -> QleT' x 1 -> QleT' 0 y -> QleT' y 1 ->
     QleT' (zb2_beval_l l x y) w) ->
  QleT' (zb2_di_l l) w.
Proof.
  intros l w core Hpt.
  assert (Hy : forall x : Q,
             QleT' 0 x -> QleT' x 1 -> QleT' (pint_integral (z2t_gyint l x)) w).
  { intros x Hx1 Hx2. apply core. intros y Hy1 Hy2.
    apply (z2s_qeqT_leT'_back _ _ _ (z2t_gyint_eval l x y)).
    apply Hpt; assumption. }
  assert (Hx : forall x : Q,
             QleT' 0 x -> QleT' x 1 -> QleT' (pint_eval (z2t_gtab l) x) w).
  { intros x Hx1 Hx2. apply (z2s_qeqT_leT' _ _ _ (z2t_gyint_integral l x)).
    apply Hy; assumption. }
  apply (z2s_qeqT_leT'_back _ _ _ (z2t_di_l_gtab l)).
  apply core. exact Hx.
Defined.

(* Integral weight bound: the truncated-integral sum is bounded by the *)
(* pointwise weight (1/4)(1/10)^m; the pointwise side comes from the *)
(* carrier decay face, the join from zb2_di_l_segl. *)
Theorem z2t_Isum_le_weight : forall (m M : nat),
  (forall p : list Q,
     (forall x : Q, QleT' 0 x -> QleT' x 1 ->
        QleT' (pint_eval p x) ((1 # 4) * q_pow (1 # 10) m)) ->
     QleT' (pint_integral p) ((1 # 4) * q_pow (1 # 10) m)) ->
  QleT' (zb2_Isum (Datatypes.S m) M) ((1 # 4) * q_pow (1 # 10) m).
Proof.
  intros m M core.
  apply (z2s_qeqT_leT' (zb2_di_l (zb2_segl (Datatypes.S m) M))
                       (zb2_Isum (Datatypes.S m) M)).
  - apply zb2_di_l_segl.
  - apply (z2t_di_l_le _ _ core).
    intros x y Hx1 Hx2 Hy1 Hy2.
    apply (zb2_dc_carrier_decay m M x y).
    + apply QleT'_to_Qle. exact Hx1.
    + apply QleT'_to_Qle. exact Hx2.
    + apply QleT'_to_Qle. exact Hy1.
    + apply QleT'_to_Qle. exact Hy2.
Defined.

(* Closing corollary: the integral-bound premise of the integrality *)
(* separation statement is supplied here; the weight is (1/4)(1/10)^m. *)
Corollary z2t_sep_small_core : forall (m M : nat) (d : Q),
  hl_le_t 8 m ->
  (forall p : list Q,
     (forall x : Q, QleT' 0 x -> QleT' x 1 ->
        QleT' (pint_eval p x) ((1 # 4) * q_pow (1 # 10) m)) ->
     QleT' (pint_integral p) ((1 # 4) * q_pow (1 # 10) m)) ->
  QleT' 0 d ->
  QleT' d (q_pow 3 (Datatypes.S m)) ->
  QltT (d * d * zb2_Isum (Datatypes.S m) M) 1.
Proof.
  intros m M d Hm core Hd0 Hd.
  apply (zb2_dc_sep_small m M d).
  - apply hl_le_t_to_le. exact Hm.
  - exact Hd0.
  - exact Hd.
  - apply (z2t_Isum_le_weight m M). exact core.
Defined.

(* Value anchors of the transfer face. *)
Lemma z2t_anchor_Isum_1_2 : QeqT (zb2_Isum 1 2) (59 # 1200)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma z2t_anchor_le_1_2 : QltT (zb2_Isum 1 2) (1 # 4)%Q.
Proof. vm_compute. reflexivity. Defined.

Lemma z2t_anchor_Isum_2_2 : QeqT (zb2_Isum 2 2) (439 # 176400)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma z2t_anchor_le_2_1 : QltT (zb2_Isum 2 2) (1 # 40)%Q.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 10.  Tail block: assumption audit of every theorem.  *)
(* ============================================================ *)

Print Assumptions z2s_idS_eq.
Print Assumptions z2s_id_of_eq.
Print Assumptions z2s_le_of_lebT.
Print Assumptions z2s_lebT_of_le.
Print Assumptions z2s_zle_of_zlebT.
Print Assumptions z2s_zlebT_of_zle.
Print Assumptions z2s_zlt_of_zltbT.
Print Assumptions z2s_zltbT_of_zlt.
Print Assumptions z2s_qeqT_sym.
Print Assumptions z2s_qeqT_trans.
Print Assumptions z2s_qeqT_leT'.
Print Assumptions z2s_qeqT_leT'_back.
Print Assumptions z2s_qeqT_div1.
Print Assumptions z2s_pos_image.
Print Assumptions z2s_term_pos.
Print Assumptions z2s_term_nonneg.
Print Assumptions z2s_ps_unfold.
Print Assumptions z2s_qeq_lt_r.
Print Assumptions z2s_ps_pos.
Print Assumptions z2s_ps_mono.
Print Assumptions z2s_beta0_ratio.
Print Assumptions z2s_term_bridge.
Print Assumptions z2s_Isum_bridge.
Print Assumptions z2s_ps_pos_via_Isum.
Print Assumptions z2s_range_mul.
Print Assumptions z2s_master_xy.
Print Assumptions z2s_master_rim.
Print Assumptions z2s_ps_anchor2.
Print Assumptions z2s_ps_anchor3.
Print Assumptions z2s_Isum_bridge_anchor.
Print Assumptions z2s_inv_pos.
Print Assumptions z2s_ltT_trans.
Print Assumptions z2s_qeq_ltT.
Print Assumptions z2s_qeq_ltT_r.
Print Assumptions z2s_ltT_wd.
Print Assumptions z2s_lt_plus_pos.
Print Assumptions z2s_ltT_plus_compat_r.
Print Assumptions z2s_lt_drop_pos.
Print Assumptions z2s_qeq_rotate.
Print Assumptions z2s_qeq_swap.
Print Assumptions z2s_qeq_split.
Print Assumptions z2s_qinv_pair_lt.
Print Assumptions z2s_inv_split.
Print Assumptions z2s_term_lt_split.
Print Assumptions z2s_ps_step_lt.
Print Assumptions z2s_ps_inv_dec.
Print Assumptions z2s_ps_tail_lt.
Print Assumptions z2s_ps_bounded.
Print Assumptions z2s_cauchy_mod.
Print Assumptions z2s_half_pow_anchor.
Print Assumptions z2a_eval_bkQ.
Print Assumptions z2a_coes_eval.
Print Assumptions z2a_beval_agg.
Print Assumptions z2a_Ifrom_one.
Print Assumptions z2a_Ifrom_app.
Print Assumptions z2a_Ifrom_IsumK.
Print Assumptions z2a_IsumK_zero.
Print Assumptions z2a_agg_I.
Print Assumptions z2a_agg_anchor.
Print Assumptions z2a_agg_anchor_compute.
Print Assumptions z2a_coes_eval_anchor.
Print Assumptions z2a_beval_agg_anchor.
Print Assumptions z2i_Zq_add.
Print Assumptions z2i_Zq_transport.
Print Assumptions z2i_Zq_transport_back.
Print Assumptions z2i_Zq_whole.
Print Assumptions z2i_Zq_mod.
Print Assumptions z2i_mod_nonneg.
Print Assumptions z2i_densum_nonneg.
Print Assumptions z2i_allZq_consE.
Print Assumptions z2i_allZq_consI.
Print Assumptions z2i_allZq_pow_poly.
Print Assumptions z2i_allZq_ztail.
Print Assumptions z2i_Zq_scale_m1_entry.
Print Assumptions z2i_allZq_scale_m1.
Print Assumptions z2i_allZq_add.
Print Assumptions z2i_allZq_pei.
Print Assumptions z2i_lcm_scale_from.
Print Assumptions z2i_sq_bit.
Print Assumptions z2i_lcm_chain_t.
Print Assumptions z2i_d_bit.
Print Assumptions z2i_d2_fold_K.
Print Assumptions z2i_d2_Isum.
Print Assumptions z2i_d_B_anchor.
Print Assumptions z2i_d2_Isum_anchor.
Print Assumptions z2t_mono_int_add.
Print Assumptions z2t_pint_add_from.
Print Assumptions z2t_pint_add.
Print Assumptions z2t_const_int.
Print Assumptions z2t_gyint_eval.
Print Assumptions z2t_gyint_integral.
Print Assumptions z2t_di_l_gtab.
Print Assumptions z2t_di_l_le.
Print Assumptions z2t_Isum_le_weight.
Print Assumptions z2t_sep_small_core.
Print Assumptions z2t_anchor_Isum_1_2.
Print Assumptions z2t_anchor_le_1_2.
Print Assumptions z2t_anchor_Isum_2_2.
Print Assumptions z2t_anchor_le_2_1.
