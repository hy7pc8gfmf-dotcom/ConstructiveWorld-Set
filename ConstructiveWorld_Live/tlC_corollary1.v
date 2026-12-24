(* Mission. Tailchain leaf/corollary face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith List.
Require Import cwb_cp89_lnkit.
Require Import leaf_machine.
Require Import leaf_constants.

Local Open Scope Q_scope.

(* =============== (2.37): the determinant and the two constants =============== *)

(* the determinant of the two linear equations *)
Definition tlC_det (A B C D : Q) : Q := (A * D - B * C)%Q.

(* the constants (2.37); Qdiv x y is x * / y *)
Definition tlC_L_plus (A B C D wp wm : Q) : Q :=
  Qdiv (D * wp - B * wm) (tlC_det A B C D).
Definition tlC_L_minus (A B C D wp wm : Q) : Q :=
  Qdiv (A * wm - C * wp) (tlC_det A B C D).

(* left sides of the two linear equations *)
Definition tlC_row_plus (A B Lp Lm : Q) : Q := (A * Lp + B * Lm)%Q.
Definition tlC_row_minus (C D Lp Lm : Q) : Q := (C * Lp + D * Lm)%Q.

(* right sides of (2.30) and (2.31) for constant bounds.  The bound functions
   are the constants Lp and Lm on the whole range of (2.28), so every value of
   a bound function in (2.30) and (2.31) is Lp or Lm and the sums collect into
   six rational numbers:
     sa1 = sum of 1/a_s over s- < s <= 1,
     sb1 = sum of 1/b_k and sc1 = sum of 1/c_k over k in I,
     sa2 = sum of 1/a_s over 1 < s <= s+,
     sb2 = sum of 1/b_k and sc2 = sum of 1/c_k over k in J.
   The range of the first sum is the one of (2.13), (2.15), (2.17) and of the
   printed (2.30) on page 318. *)
Definition tlC_fixed_plus (wp sa1 sb1 sc1 Lp Lm : Q) : Q :=
  (wp + sa1 * Lp - (sb1 * Lm - sc1 * Lp))%Q.
Definition tlC_fixed_minus (wm sa2 sb2 sc2 Lp Lm : Q) : Q :=
  (wm - sa2 * Lp + (sb2 * Lm - sc2 * Lp))%Q.

(* ============================ the determinant ============================ *)

(* A greater than C gives a positive determinant.  With C at least 0, D
   positive and D at least B, the decomposition
     AD - BC = D (A - C) + C (D - B)
   is the sum of a positive term and of a term at least 0. *)
Lemma tlC_det_pos : forall A B C D : Q,
  QltT C A -> QleT' 0 C -> QltT 0 D -> QleT' B D ->
  QltT 0 (tlC_det A B C D).
Proof.
  intros A B C D HAC HC0 HD0 HBD.
  apply qlt_imp_qltT.
  assert (HCA : (0 < A + - C)%Q).
  { apply (proj1 (Qlt_minus_iff C A)). exact (qltT_imp_lt _ _ HAC). }
  assert (HDB : (0 <= D + - B)%Q).
  { apply (proj1 (Qle_minus_iff B D)). exact (qleT_imp_le _ _ HBD). }
  assert (H1 : (0 < D * (A + - C))%Q).
  { apply Qmult_lt_0_compat; [exact (qltT_imp_lt _ _ HD0) | exact HCA]. }
  assert (H2 : (0 <= C * (D + - B))%Q).
  { apply Qmult_le_0_compat; [exact (qleT_imp_le _ _ HC0) | exact HDB]. }
  pose proof (Qplus_lt_le_compat 0 (D * (A + - C)) 0 (C * (D + - B)) H1 H2) as H4.
  rewrite (Qplus_0_l 0) in H4.
  assert (Hid : (D * (A + - C) + C * (D + - B) == tlC_det A B C D)%Q)
    by (unfold tlC_det; ring).
  rewrite <- Hid. exact H4.
Qed.

(* ================= (2.37) solves the two linear equations ================= *)

Lemma tlC_cramer : forall A B C D wp wm : Q,
  QltT 0 (tlC_det A B C D) ->
  QeqT (tlC_row_plus A B (tlC_L_plus A B C D wp wm) (tlC_L_minus A B C D wp wm)) wp
  * QeqT (tlC_row_minus C D (tlC_L_plus A B C D wp wm) (tlC_L_minus A B C D wp wm)) wm.
Proof.
  intros A B C D wp wm Hd.
  (* a positive determinant is not zero *)
  assert (Hnz : ~ (tlC_det A B C D == 0)%Q).
  { intro Hz.
    apply (Qlt_not_le 0 (tlC_det A B C D)); [exact (qltT_imp_lt _ _ Hd) |].
    apply qeq_imp_le. exact Hz. }
  unfold tlC_row_plus, tlC_row_minus, tlC_L_plus, tlC_L_minus.
  unfold tlC_det in *.
  split; apply qeq_imp_qeqT; field; exact Hnz.
Qed.

(* ====== transfer between (2.30), (2.31) and the two linear equations ====== *)
(* Under (2.17) and (2.18), written here as A = 1 - sa1 - sc1, B = sb1,
   C = sa2 + sc2, D = 1 - sb2, a pair (Lp, Lm) satisfies the two equations of
   (2.30) and (2.31) for constant bounds if and only if it satisfies the two
   linear equations. *)

Lemma tlC_rows_of_fixed : forall A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 Lp Lm : Q,
  QeqT A (1 - sa1 - sc1)%Q -> QeqT B sb1 -> QeqT C (sa2 + sc2)%Q -> QeqT D (1 - sb2)%Q ->
  QeqT Lp (tlC_fixed_plus wp sa1 sb1 sc1 Lp Lm) ->
  QeqT Lm (tlC_fixed_minus wm sa2 sb2 sc2 Lp Lm) ->
  QeqT (tlC_row_plus A B Lp Lm) wp * QeqT (tlC_row_minus C D Lp Lm) wm.
Proof.
  intros A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 Lp Lm HA HB HC HD Hf Hg.
  apply qeqT_imp_qeq in HA. apply qeqT_imp_qeq in HB.
  apply qeqT_imp_qeq in HC. apply qeqT_imp_qeq in HD.
  apply qeqT_imp_qeq in Hf. apply qeqT_imp_qeq in Hg.
  unfold tlC_fixed_plus in Hf. unfold tlC_fixed_minus in Hg.
  unfold tlC_row_plus, tlC_row_minus.
  split; apply qeq_imp_qeqT.
  - (* (2.30) for constant bounds says Lp - X == wp, with X = sa1 * Lp - (sb1 * Lm - sc1 * Lp) *)
    assert (Hsub : (Lp - (sa1 * Lp - (sb1 * Lm - sc1 * Lp)) == wp)%Q).
    { transitivity ((wp + sa1 * Lp - (sb1 * Lm - sc1 * Lp))
                    - (sa1 * Lp - (sb1 * Lm - sc1 * Lp)))%Q.
      - apply Qminus_comp; [exact Hf | reflexivity].
      - ring. }
    transitivity (Lp - (sa1 * Lp - (sb1 * Lm - sc1 * Lp)))%Q.
    + rewrite HA, HB. ring.
    + exact Hsub.
  - (* (2.31) for constant bounds says Lm + Y == wm, with Y = sa2 * Lp - (sb2 * Lm - sc2 * Lp) *)
    assert (Hsub : (Lm + (sa2 * Lp - (sb2 * Lm - sc2 * Lp)) == wm)%Q).
    { transitivity ((wm - sa2 * Lp + (sb2 * Lm - sc2 * Lp))
                    + (sa2 * Lp - (sb2 * Lm - sc2 * Lp)))%Q.
      - apply Qplus_comp; [exact Hg | reflexivity].
      - ring. }
    transitivity (Lm + (sa2 * Lp - (sb2 * Lm - sc2 * Lp)))%Q.
    + rewrite HC, HD. ring.
    + exact Hsub.
Qed.

Lemma tlC_fixed_of_rows : forall A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 Lp Lm : Q,
  QeqT A (1 - sa1 - sc1)%Q -> QeqT B sb1 -> QeqT C (sa2 + sc2)%Q -> QeqT D (1 - sb2)%Q ->
  QeqT (tlC_row_plus A B Lp Lm) wp -> QeqT (tlC_row_minus C D Lp Lm) wm ->
  QeqT Lp (tlC_fixed_plus wp sa1 sb1 sc1 Lp Lm)
  * QeqT Lm (tlC_fixed_minus wm sa2 sb2 sc2 Lp Lm).
Proof.
  intros A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 Lp Lm HA HB HC HD Hr Hs.
  apply qeqT_imp_qeq in HA. apply qeqT_imp_qeq in HB.
  apply qeqT_imp_qeq in HC. apply qeqT_imp_qeq in HD.
  apply qeqT_imp_qeq in Hr. apply qeqT_imp_qeq in Hs.
  unfold tlC_fixed_plus, tlC_fixed_minus.
  split; apply qeq_imp_qeqT.
  - (* the linear equation says Lp - X == wp, so wp + X == Lp *)
    assert (Hsub : (Lp - (sa1 * Lp - (sb1 * Lm - sc1 * Lp)) == wp)%Q).
    { transitivity (tlC_row_plus A B Lp Lm).
      - unfold tlC_row_plus. rewrite HA, HB. ring.
      - exact Hr. }
    rewrite <- Hsub. ring.
  - assert (Hsub : (Lm + (sa2 * Lp - (sb2 * Lm - sc2 * Lp)) == wm)%Q).
    { transitivity (tlC_row_minus C D Lp Lm).
      - unfold tlC_row_minus. rewrite HC, HD. ring.
      - exact Hs. }
    rewrite <- Hsub. ring.
Qed.

(* ============ (2.37) and the equations of (2.30), (2.31) for constants ============ *)

(* the constants (2.37) satisfy the two equations of (2.30) and (2.31) *)
Lemma tlC_formulas_solve_fixed : forall A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 : Q,
  QeqT A (1 - sa1 - sc1)%Q -> QeqT B sb1 -> QeqT C (sa2 + sc2)%Q -> QeqT D (1 - sb2)%Q ->
  QltT 0 (tlC_det A B C D) ->
  QeqT (tlC_L_plus A B C D wp wm)
       (tlC_fixed_plus wp sa1 sb1 sc1 (tlC_L_plus A B C D wp wm) (tlC_L_minus A B C D wp wm))
  * QeqT (tlC_L_minus A B C D wp wm)
       (tlC_fixed_minus wm sa2 sb2 sc2 (tlC_L_plus A B C D wp wm) (tlC_L_minus A B C D wp wm)).
Proof.
  intros A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 HA HB HC HD Hd.
  destruct (tlC_cramer A B C D wp wm Hd) as [Hc1 Hc2].
  exact (tlC_fixed_of_rows A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2
           (tlC_L_plus A B C D wp wm) (tlC_L_minus A B C D wp wm) HA HB HC HD Hc1 Hc2).
Qed.

(* a solution of the two linear equations is unique and equals (2.37) *)
Lemma tlC_solution_eq_formulas : forall A B C D wp wm Lp Lm : Q,
  QltT 0 (tlC_det A B C D) ->
  QeqT (tlC_row_plus A B Lp Lm) wp -> QeqT (tlC_row_minus C D Lp Lm) wm ->
  QeqT Lp (tlC_L_plus A B C D wp wm) * QeqT Lm (tlC_L_minus A B C D wp wm).
Proof.
  intros A B C D wp wm Lp Lm Hd H1 H2.
  assert (Hnz : ~ (tlC_det A B C D == 0)%Q).
  { intro Hz.
    apply (Qlt_not_le 0 (tlC_det A B C D)); [exact (qltT_imp_lt _ _ Hd) |].
    apply qeq_imp_le. exact Hz. }
  apply qeqT_imp_qeq in H1. apply qeqT_imp_qeq in H2.
  unfold tlC_row_plus in H1. unfold tlC_row_minus in H2.
  (* elimination of Lm in the first combination, of Lp in the second *)
  assert (E1 : (tlC_det A B C D * Lp == D * wp - B * wm)%Q).
  { transitivity (D * (A * Lp + B * Lm) - B * (C * Lp + D * Lm))%Q.
    - unfold tlC_det. ring.
    - rewrite H1, H2. reflexivity. }
  assert (E2 : (tlC_det A B C D * Lm == A * wm - C * wp)%Q).
  { transitivity (A * (C * Lp + D * Lm) - C * (A * Lp + B * Lm))%Q.
    - unfold tlC_det. ring.
    - rewrite H1, H2. reflexivity. }
  unfold tlC_L_plus, tlC_L_minus.
  split; apply qeq_imp_qeqT.
  - field [E1]. exact Hnz.
  - field [E2]. exact Hnz.
Qed.

(* ============= transport of the witness forms along QeqT ============= *)

Lemma tlC_qeqT_sym : forall a b : Q, QeqT a b -> QeqT b a.
Proof.
  intros a b Hab. apply qeq_imp_qeqT. apply Qeq_sym. exact (qeqT_imp_qeq a b Hab).
Qed.

Lemma tlC_qeqT_ltT_l : forall a b c : Q, QeqT a b -> QltT b c -> QltT a c.
Proof.
  intros a b c Hab Hbc.
  apply qlt_imp_qltT.
  apply (Qle_lt_trans a b c).
  - apply qeq_imp_le. exact (qeqT_imp_qeq a b Hab).
  - exact (qltT_imp_lt _ _ Hbc).
Qed.

Lemma tlC_qeqT_ltT_r : forall a b c : Q, QltT a b -> QeqT b c -> QltT a c.
Proof.
  intros a b c Hab Hbc.
  apply qlt_imp_qltT.
  apply (Qlt_le_trans a b c).
  - exact (qltT_imp_lt _ _ Hab).
  - apply qeq_imp_le. exact (qeqT_imp_qeq b c Hbc).
Qed.

(* ============================ (2.39), output face ============================ *)
(* Theorem 2 enters through its conclusion (2.34) for constant bounds, the
   last premise: with bounds Lp and Lm the two constants of Theorem 2 are the
   right sides tlC_fixed_plus and tlC_fixed_minus of (2.30) and (2.31).  For
   the pair of (2.37) these two sides are the constants themselves, so the
   estimate holds for the constants of (2.37). *)

Theorem tlC_corollary1 :
  forall (psi : Q -> Q) (N A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 : Q),
    QeqT A (1 - sa1 - sc1)%Q ->
    QeqT B sb1 ->
    QeqT C (sa2 + sc2)%Q ->
    QeqT D (1 - sb2)%Q ->
    QltT 0 (tlC_det A B C D) ->
    (forall Lp Lm : Q, forall x : Q, QleT' N x ->
       (QltT (tlC_fixed_minus wm sa2 sb2 sc2 Lp Lm) (Qdiv (psi x) x)
        * QltT (Qdiv (psi x) x) (tlC_fixed_plus wp sa1 sb1 sc1 Lp Lm))%type) ->
    forall x : Q, QleT' N x ->
      (QltT (tlC_L_minus A B C D wp wm) (Qdiv (psi x) x)
       * QltT (Qdiv (psi x) x) (tlC_L_plus A B C D wp wm))%type.
Proof.
  intros psi N A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 HA HB HC HD Hd Ht2 x Hx.
  destruct (tlC_formulas_solve_fixed A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2
             HA HB HC HD Hd) as [Hf Hg].
  destruct (Ht2 (tlC_L_plus A B C D wp wm) (tlC_L_minus A B C D wp wm) x Hx)
    as [Hlo Hhi].
  split.
  - exact (tlC_qeqT_ltT_l _ _ _ Hg Hlo).
  - exact (tlC_qeqT_ltT_r _ _ _ Hhi (tlC_qeqT_sym _ _ Hf)).
Qed.

(* (2.39) in bracket form.  The ratio psi(x)/x is not carried by a function
   here: the lower statement is read on a lower bracket lb and the upper
   statement on an upper bracket ub of the ratio, at the explicit depths Klo
   and Khi, which may be equal or different. *)
Lemma tlC_corollary1_bracket :
  forall (lb ub : nat -> Q -> Q) (Klo Khi : nat)
         (N A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 : Q),
    QeqT A (1 - sa1 - sc1)%Q ->
    QeqT B sb1 ->
    QeqT C (sa2 + sc2)%Q ->
    QeqT D (1 - sb2)%Q ->
    QltT 0 (tlC_det A B C D) ->
    (forall Lp Lm : Q, forall x : Q, QleT' N x ->
       (QltT (tlC_fixed_minus wm sa2 sb2 sc2 Lp Lm) (lb Klo x)
        * QltT (ub Khi x) (tlC_fixed_plus wp sa1 sb1 sc1 Lp Lm))%type) ->
    forall x : Q, QleT' N x ->
      (QltT (tlC_L_minus A B C D wp wm) (lb Klo x)
       * QltT (ub Khi x) (tlC_L_plus A B C D wp wm))%type.
Proof.
  intros lb ub Klo Khi N A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2
           HA HB HC HD Hd Ht2 x Hx.
  destruct (tlC_formulas_solve_fixed A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2
             HA HB HC HD Hd) as [Hf Hg].
  destruct (Ht2 (tlC_L_plus A B C D wp wm) (tlC_L_minus A B C D wp wm) x Hx)
    as [Hlo Hhi].
  split.
  - exact (tlC_qeqT_ltT_l _ _ _ Hg Hlo).
  - exact (tlC_qeqT_ltT_r _ _ _ Hhi (tlC_qeqT_sym _ _ Hf)).
Qed.

(* the form for one self-justified pair: if the estimate holds for constants
   Lp and Lm that already satisfy the two equations of (2.30) and (2.31), it
   holds for the constants of (2.37), which is the same pair *)
Lemma tlC_corollary1_of_solution :
  forall (psi : Q -> Q) (N A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 Lp Lm : Q),
    QeqT A (1 - sa1 - sc1)%Q ->
    QeqT B sb1 ->
    QeqT C (sa2 + sc2)%Q ->
    QeqT D (1 - sb2)%Q ->
    QltT 0 (tlC_det A B C D) ->
    QeqT Lp (tlC_fixed_plus wp sa1 sb1 sc1 Lp Lm) ->
    QeqT Lm (tlC_fixed_minus wm sa2 sb2 sc2 Lp Lm) ->
    (forall x : Q, QleT' N x ->
       (QltT Lm (Qdiv (psi x) x) * QltT (Qdiv (psi x) x) Lp)%type) ->
    forall x : Q, QleT' N x ->
      (QltT (tlC_L_minus A B C D wp wm) (Qdiv (psi x) x)
       * QltT (Qdiv (psi x) x) (tlC_L_plus A B C D wp wm))%type.
Proof.
  intros psi N A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 Lp Lm
           HA HB HC HD Hd Hf Hg Ht2 x Hx.
  destruct (tlC_rows_of_fixed A B C D wp wm sa1 sb1 sc1 sa2 sb2 sc2 Lp Lm
             HA HB HC HD Hf Hg) as [Hr Hs].
  destruct (tlC_solution_eq_formulas A B C D wp wm Lp Lm Hd Hr Hs) as [Hu Hv].
  destruct (Ht2 x Hx) as [Hlo Hhi].
  split.
  - exact (tlC_qeqT_ltT_l _ _ _ (tlC_qeqT_sym _ _ Hv) Hlo).
  - exact (tlC_qeqT_ltT_r _ _ _ Hhi Hu).
Qed.

(* ================= the instance: m = 17, N = 10^5, page 323 ================= *)

Definition tlC_N : Q := cp89_data_qN cp89_data_Nbig.

(* the reciprocal of a positive binary natural, and the sum over a list *)
Definition tlC_recip (n : N) : Q := Qmake (1 : Z) (cp89_data_Npos n).
Definition tlC_sum_recip (l : list N) : Q :=
  fold_right (fun n acc => Qplus (tlC_recip n) acc) cp89_data_Q0 l.
Definition tlC_second (sbc : N * N * N) : N :=
  match sbc with (_, b, _) => b end.
Definition tlC_third (sbc : N * N * N) : N :=
  match sbc with (_, _, c) => c end.

(* the six sums, over the tables a_up, a_lo, Ipairs and Jpairs *)
Definition tlC_sa1 : Q := tlC_sum_recip (map snd a_up).
Definition tlC_sa2 : Q := tlC_sum_recip (map snd a_lo).
Definition tlC_sb1 : Q := tlC_sum_recip (map tlC_second Ipairs).
Definition tlC_sc1 : Q := tlC_sum_recip (map tlC_third Ipairs).
Definition tlC_sb2 : Q := tlC_sum_recip (map tlC_second Jpairs).
Definition tlC_sc2 : Q := tlC_sum_recip (map tlC_third Jpairs).

(* the coefficients (2.17) and (2.18) as sums *)
Definition tlC_A_sum : Q := Qminus (Qminus cp89_data_Q1 tlC_sa1) tlC_sc1.
Definition tlC_B_sum : Q := tlC_sb1.
Definition tlC_C_sum : Q := Qplus tlC_sa2 tlC_sc2.
Definition tlC_D_sum : Q := Qminus cp89_data_Q1 tlC_sb2.

(* the pinned literals of the data module are these sums *)
Lemma tlC_ABCD_eq_sums :
  QeqT cp89_A tlC_A_sum
  * (QeqT cp89_B tlC_B_sum * (QeqT cp89_C tlC_C_sum * QeqT cp89_D tlC_D_sum)).
Proof.
  split; [vm_compute; apply id_refl |].
  split; [vm_compute; apply id_refl |].
  split; vm_compute; apply id_refl.
Qed.

(* the certified endpoints of omega and the constants (2.37) on the instance *)
Definition tlC_omega_plus : Q := cp89_data_omega_plus.
Definition tlC_omega_minus : Q := cp89_data_omega_minus.
Definition tlC_Lp : Q :=
  tlC_L_plus cp89_A cp89_B cp89_C cp89_D tlC_omega_plus tlC_omega_minus.
Definition tlC_Lm : Q :=
  tlC_L_minus cp89_A cp89_B cp89_C cp89_D tlC_omega_plus tlC_omega_minus.

(* the constants of (2.37) with A, B, C, D as the sums of (2.17) and (2.18)
   are tlC_Lp and tlC_Lm, and they satisfy the two equations of (2.30) and
   (2.31) for constant bounds; all four statements close by computation *)
Theorem tlC_L_formulas :
  (QeqT tlC_Lp
        (tlC_L_plus tlC_A_sum tlC_B_sum tlC_C_sum tlC_D_sum tlC_omega_plus tlC_omega_minus)
   * QeqT tlC_Lm
        (tlC_L_minus tlC_A_sum tlC_B_sum tlC_C_sum tlC_D_sum tlC_omega_plus tlC_omega_minus))
  * (QeqT tlC_Lp (tlC_fixed_plus tlC_omega_plus tlC_sa1 tlC_sb1 tlC_sc1 tlC_Lp tlC_Lm)
     * QeqT tlC_Lm (tlC_fixed_minus tlC_omega_minus tlC_sa2 tlC_sb2 tlC_sc2 tlC_Lp tlC_Lm)).
Proof.
  split.
  - split; vm_compute; apply id_refl.
  - split; vm_compute; apply id_refl.
Qed.

(* the sign table of the instance: A greater than C, B and C at least 0,
   D positive, D at least B *)
Lemma tlC_instance_signs :
  QltT cp89_C cp89_A
  * (QleT' 0 cp89_B
     * (QleT' 0 cp89_C * (QltT 0 cp89_D * QleT' cp89_B cp89_D))).
Proof.
  split; [vm_compute; apply id_refl |].
  split; [vm_compute; apply id_refl |].
  split; [vm_compute; apply id_refl |].
  split; vm_compute; apply id_refl.
Qed.

Lemma tlC_instance_det_pos_of_signs : QltT 0 (tlC_det cp89_A cp89_B cp89_C cp89_D).
Proof.
  destruct tlC_instance_signs as [H1 [H2 [H3 [H4 H5]]]].
  exact (tlC_det_pos cp89_A cp89_B cp89_C cp89_D H1 H3 H4 H5).
Qed.

(* the same positivity by direct computation *)
Lemma tlC_instance_det_pos : QltT 0 (tlC_det cp89_A cp89_B cp89_C cp89_D).
Proof. vm_compute. apply id_refl. Qed.

(* the constants of (2.37) sit inside the certified endpoints of the data *)
Lemma tlC_instance_Lp_le_cert : QleT' tlC_Lp Lplus_cert.
Proof. vm_compute. apply id_refl. Qed.

Lemma tlC_instance_Lm_ge_cert : QleT' Lminus_cert tlC_Lm.
Proof. vm_compute. apply id_refl. Qed.

(* the constants of (2.37) against the two constants of (2.41) *)
Lemma tlC_instance_Lp_lt_27_26 : QltT tlC_Lp cp89_data_c41u.
Proof. vm_compute. apply id_refl. Qed.

Lemma tlC_instance_Lm_gt_25_26 : QltT cp89_data_c41l tlC_Lm.
Proof. vm_compute. apply id_refl. Qed.

Lemma tlC_instance_Lm_lt_Lp : QltT tlC_Lm tlC_Lp.
Proof. vm_compute. apply id_refl. Qed.

(* (2.39) for the instance *)
Theorem tlC_corollary1_instance :
  forall psi : Q -> Q,
    (forall Lp Lm : Q, forall x : Q, QleT' tlC_N x ->
       (QltT (tlC_fixed_minus tlC_omega_minus tlC_sa2 tlC_sb2 tlC_sc2 Lp Lm)
             (Qdiv (psi x) x)
        * QltT (Qdiv (psi x) x)
               (tlC_fixed_plus tlC_omega_plus tlC_sa1 tlC_sb1 tlC_sc1 Lp Lm))%type) ->
    forall x : Q, QleT' tlC_N x ->
      (QltT tlC_Lm (Qdiv (psi x) x) * QltT (Qdiv (psi x) x) tlC_Lp)%type.
Proof.
  intros psi Ht2.
  apply (tlC_corollary1 psi tlC_N cp89_A cp89_B cp89_C cp89_D
           tlC_omega_plus tlC_omega_minus
           tlC_sa1 tlC_sb1 tlC_sc1 tlC_sa2 tlC_sb2 tlC_sc2).
  - exact (fst tlC_ABCD_eq_sums).
  - exact (fst (snd tlC_ABCD_eq_sums)).
  - exact (fst (snd (snd tlC_ABCD_eq_sums))).
  - exact (snd (snd (snd tlC_ABCD_eq_sums))).
  - exact tlC_instance_det_pos.
  - exact Ht2.
Qed.

(* (2.39) for the instance, in bracket form *)
Theorem tlC_corollary1_instance_bracket :
  forall (lb ub : nat -> Q -> Q) (Klo Khi : nat),
    (forall Lp Lm : Q, forall x : Q, QleT' tlC_N x ->
       (QltT (tlC_fixed_minus tlC_omega_minus tlC_sa2 tlC_sb2 tlC_sc2 Lp Lm) (lb Klo x)
        * QltT (ub Khi x)
               (tlC_fixed_plus tlC_omega_plus tlC_sa1 tlC_sb1 tlC_sc1 Lp Lm))%type) ->
    forall x : Q, QleT' tlC_N x ->
      (QltT tlC_Lm (lb Klo x) * QltT (ub Khi x) tlC_Lp)%type.
Proof.
  intros lb ub Klo Khi Ht2.
  apply (tlC_corollary1_bracket lb ub Klo Khi tlC_N cp89_A cp89_B cp89_C cp89_D
           tlC_omega_plus tlC_omega_minus
           tlC_sa1 tlC_sb1 tlC_sc1 tlC_sa2 tlC_sb2 tlC_sc2).
  - exact (fst tlC_ABCD_eq_sums).
  - exact (fst (snd tlC_ABCD_eq_sums)).
  - exact (fst (snd (snd tlC_ABCD_eq_sums))).
  - exact (snd (snd (snd tlC_ABCD_eq_sums))).
  - exact tlC_instance_det_pos.
  - exact Ht2.
Qed.

(* (2.39) for the instance, with the two constants of (2.41) in place of the
   constants of (2.37) *)
Lemma tlC_instance_conclusion_c41 :
  forall psi : Q -> Q,
    (forall Lp Lm : Q, forall x : Q, QleT' tlC_N x ->
       (QltT (tlC_fixed_minus tlC_omega_minus tlC_sa2 tlC_sb2 tlC_sc2 Lp Lm)
             (Qdiv (psi x) x)
        * QltT (Qdiv (psi x) x)
               (tlC_fixed_plus tlC_omega_plus tlC_sa1 tlC_sb1 tlC_sc1 Lp Lm))%type) ->
    forall x : Q, QleT' tlC_N x ->
      (QltT cp89_data_c41l (Qdiv (psi x) x) * QltT (Qdiv (psi x) x) cp89_data_c41u)%type.
Proof.
  intros psi Ht2 x Hx.
  destruct (tlC_corollary1_instance psi Ht2 x Hx) as [Hlo Hhi].
  split.
  - apply qlt_imp_qltT.
    exact (Qlt_trans cp89_data_c41l tlC_Lm (Qdiv (psi x) x)
             (qltT_imp_lt _ _ tlC_instance_Lm_gt_25_26) (qltT_imp_lt _ _ Hlo)).
  - apply qlt_imp_qltT.
    exact (Qlt_trans (Qdiv (psi x) x) tlC_Lp cp89_data_c41u
             (qltT_imp_lt _ _ Hhi) (qltT_imp_lt _ _ tlC_instance_Lp_lt_27_26)).
Qed.

(* the same in bracket form *)
Lemma tlC_instance_conclusion_c41_bracket :
  forall (lb ub : nat -> Q -> Q) (Klo Khi : nat),
    (forall Lp Lm : Q, forall x : Q, QleT' tlC_N x ->
       (QltT (tlC_fixed_minus tlC_omega_minus tlC_sa2 tlC_sb2 tlC_sc2 Lp Lm) (lb Klo x)
        * QltT (ub Khi x)
               (tlC_fixed_plus tlC_omega_plus tlC_sa1 tlC_sb1 tlC_sc1 Lp Lm))%type) ->
    forall x : Q, QleT' tlC_N x ->
      (QltT cp89_data_c41l (lb Klo x) * QltT (ub Khi x) cp89_data_c41u)%type.
Proof.
  intros lb ub Klo Khi Ht2 x Hx.
  destruct (tlC_corollary1_instance_bracket lb ub Klo Khi Ht2 x Hx) as [Hlo Hhi].
  split.
  - apply qlt_imp_qltT.
    exact (Qlt_trans cp89_data_c41l tlC_Lm (lb Klo x)
             (qltT_imp_lt _ _ tlC_instance_Lm_gt_25_26) (qltT_imp_lt _ _ Hlo)).
  - apply qlt_imp_qltT.
    exact (Qlt_trans (ub Khi x) tlC_Lp cp89_data_c41u
             (qltT_imp_lt _ _ Hhi) (qltT_imp_lt _ _ tlC_instance_Lp_lt_27_26)).
Qed.

(* ============================ closure audit ============================ *)

Print Assumptions tlC_det_pos.
Print Assumptions tlC_cramer.
Print Assumptions tlC_rows_of_fixed.
Print Assumptions tlC_fixed_of_rows.
Print Assumptions tlC_formulas_solve_fixed.
Print Assumptions tlC_solution_eq_formulas.
Print Assumptions tlC_qeqT_sym.
Print Assumptions tlC_qeqT_ltT_l.
Print Assumptions tlC_qeqT_ltT_r.
Print Assumptions tlC_corollary1.
Print Assumptions tlC_corollary1_bracket.
Print Assumptions tlC_corollary1_of_solution.
Print Assumptions tlC_ABCD_eq_sums.
Print Assumptions tlC_L_formulas.
Print Assumptions tlC_instance_signs.
Print Assumptions tlC_instance_det_pos_of_signs.
Print Assumptions tlC_instance_det_pos.
Print Assumptions tlC_instance_Lp_le_cert.
Print Assumptions tlC_instance_Lm_ge_cert.
Print Assumptions tlC_instance_Lp_lt_27_26.
Print Assumptions tlC_instance_Lm_gt_25_26.
Print Assumptions tlC_instance_Lm_lt_Lp.
Print Assumptions tlC_corollary1_instance.
Print Assumptions tlC_corollary1_instance_bracket.
Print Assumptions tlC_instance_conclusion_c41.
Print Assumptions tlC_instance_conclusion_c41_bracket.
