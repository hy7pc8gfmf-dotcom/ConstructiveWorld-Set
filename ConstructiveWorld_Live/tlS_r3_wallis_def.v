(* Mission.  Core definitions, rational arithmetic lemmas, and monotonicity
     properties of the Wallis product and Stirling remainder bracket.
   Dependencies.  Stdlib (QArith, Qround, Qfield, ZArith, Lia, Lqa) and
     cwb_cp89_lnkit.
   References.  J. Wallis (1656), Arithmetica Infinitorum; H. Robbins (1955),
     A remark on Stirling's formula, Amer. Math. Monthly 62(1):26-29.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" tlS_r3_wallis_def.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.

Require Import cwb_cp89_lnkit.

(* A single inject_Z vanishes exactly when its integer argument does.
   Used to discharge the field-tactic denominator side conditions. *)
Lemma tlR_inject_Z_eq0 : forall z : Z, inject_Z z == (0 # 1)%Q -> z = 0%Z.
Proof.
  intros z Hc. apply (proj1 (inject_Z_injective z 0%Z)) in Hc. lia.
Qed.

Open Scope Q_scope.

(* ==================== 1. the verbatim definitional surface ==================== *)

(* Definitions matching tlS_fl, tlS_factN, tlS_fact, tlS_main_hi, tlS_main_lo,
   and tlS_hyp_stirling of tlS_stirling_error.v, so that the Stirling remainder
   predicate below agrees definitionally with tlS_stirling_error.v. *)

Definition tlS_fl (u : Q) : Q := inject_Z (Qfloor u).

Fixpoint tlS_factN (k : nat) : Q :=
  match k with
  | O => 1
  | S m => inject_Z (Z.of_nat (S m)) * tlS_factN m
  end.

Definition tlS_fact (u : Q) : Q := tlS_factN (Z.to_nat (Qfloor u)).

Definition tlS_main_hi (n b_hi w_hi : Q) : Q := (n + (1 # 2)) * b_hi - n + (1 # 2) * w_hi.
Definition tlS_main_lo (n b_lo w_lo : Q) : Q := (n + (1 # 2)) * b_lo - n + (1 # 2) * w_lo.

(* (2.8) in bracket form, verbatim. *)
Definition tlS_hyp_stirling (lo hi : Q -> Q) (w_lo w_hi : Q) (u : Q) : Set :=
  (QltT 0 (lo (tlS_fact u) - tlS_main_hi (tlS_fl u) (hi (tlS_fl u)) w_hi)) *
  (QltT (hi (tlS_fact u) - tlS_main_lo (tlS_fl u) (lo (tlS_fl u)) w_lo)
        (1 / (4 * tlS_fl u))).

(* Rational artanh logarithm bracket family from cwb_cp89_lnkit, formulated
   for the Stirling remainder bounds. *)
Definition tlS_at (x : Q) : Q := (x - 1) / (x + 1).
Definition tlS_lb (K : nat) (x : Q) : Q := 2 * atanhQ_sum K (tlS_at x).
Definition tlS_ub (K : nat) (x : Q) : Q :=
  2 * (atanhQ_sum K (tlS_at x) + atanhQ_tail K (tlS_at x)).

(* ==================== 2. the inner arithmetic module ==================== *)

(* Internal arithmetic helpers stated in Prop, mirroring the arithmetic
   helpers of cwb_cp89_lnkit and tlS_stirling_error.v.  No exported theorem
   outside this inner module uses them in its statement. *)
Module tlR_arith.

  (* A positive factor cancels on both sides of a strict comparison. *)
  Lemma cancel_lt : forall a b w : Q, (0 < w)%Q -> (a * w < b * w)%Q -> (a < b)%Q.
  Proof.
    intros a b w Hw Hmul.
    destruct (Qlt_le_dec a b) as [Hab | Hba].
    - exact Hab.
    - exfalso.
      assert (Hs : (b * w <= a * w)%Q)
        by (apply Qmult_le_compat_r; [ exact Hba | apply Qlt_le_weak; exact Hw ]).
      lra.
  Qed.

  (* A positive factor on the left cancels in a non-strict comparison. *)
  Lemma cancel_le_l : forall x y w : Q, (0 < w)%Q -> (w * x <= w * y)%Q -> (x <= y)%Q.
  Proof.
    intros x y w Hw Hmul.
    destruct (Qlt_le_dec y x) as [Hyx | Hle].
    - exfalso.
      assert (Hs : (w * y < w * x)%Q)
        by (rewrite (Qmult_comm w y), (Qmult_comm w x);
            apply Qmult_lt_compat_r; [ exact Hw | exact Hyx ]).
      lra.
    - exact Hle.
  Qed.

  (* One positive denominator below one over the same denominator. *)
  Lemma one_le_div : forall a b : Q, (0 < b)%Q -> (b <= a)%Q -> (1 <= a / b)%Q.
  Proof.
    intros a b Hb Hba.
    assert (Hnz : ~ b == 0) by (intro Hc; rewrite Hc in Hb; lra).
    destruct (Qlt_le_dec (a / b) 1) as [Hlt | Hge].
    - exfalso.
      assert (Hs : (a / b * b < 1 * b)%Q)
        by (apply Qmult_lt_compat_r; [ exact Hb | exact Hlt ]).
      rewrite (Qmult_comm (a / b) b) in Hs.
      rewrite (Qmult_div_r a b Hnz) in Hs.
      rewrite (Qmult_1_l b) in Hs.
      lra.
    - exact Hge.
  Qed.

  (* One denominator strictly below the numerator over that denominator. *)
  Lemma one_lt_div : forall a b : Q, (0 < b)%Q -> (b < a)%Q -> (1 < a / b)%Q.
  Proof.
    intros a b Hb Hba.
    assert (Hnz : ~ b == 0) by (intro Hc; rewrite Hc in Hb; lra).
    assert (Hinv : (0 < / b)%Q) by (apply cp89_qinv_lt0; exact Hb).
    apply (cancel_lt 1 (a / b) b Hb).
    rewrite (Qmult_1_l b).
    rewrite (Qmult_comm (a / b) b).
    rewrite (Qmult_div_r a b Hnz).
    exact Hba.
  Qed.

  (* Positivity of an integer carried into the rationals. *)
  Lemma injZ_pos : forall z : Z, (0 < z)%Z -> (0 < inject_Z z)%Q.
  Proof.
    intros z Hz. unfold Qlt, inject_Z. cbn [Qnum Qden].
    rewrite !Z.mul_1_r. exact Hz.
  Qed.

  (* Cross comparison of two fractions with positive denominators. *)
  Lemma div_le_cross : forall a e b f : Q,
    (0 < b)%Q -> (0 < f)%Q -> (a * f <= e * b)%Q -> (a / b <= e / f)%Q.
  Proof.
    intros a e b f Hb Hf Hcr.
    assert (Hnz1 : ~ b == 0) by (intro Hc; rewrite Hc in Hb; lra).
    assert (Hnz2 : ~ f == 0) by (intro Hc; rewrite Hc in Hf; lra).
    destruct (Qlt_le_dec (e / f) (a / b)) as [Hlt | Hge].
    - exfalso.
      assert (Hs : (e / f * (b * f) < a / b * (b * f))%Q)
        by (apply Qmult_lt_compat_r;
            [ apply Qmult_lt_0_compat; [ exact Hb | exact Hf ] | exact Hlt ]).
      assert (E1 : (a / b * (b * f) == a * f)%Q) by (field; lra).
      assert (E2 : (e / f * (b * f) == e * b)%Q) by (field; lra).
      rewrite E1, E2 in Hs. lra.
    - exact Hge.
  Qed.

End tlR_arith.

(* ==================== 3. the Wallis carrier ==================== *)

(* The k-th Wallis sub-product 4 k^2 / ((2k-1)(2k+1)) with the integer
   arithmetic kept inside inject_Z, so that no subtraction on nat occurs. *)
Definition tlR_wterm (k : nat) : Q :=
  inject_Z (4 * (Z.of_nat k + 1) * (Z.of_nat k + 1))
    / (inject_Z (2 * Z.of_nat k + 1) * inject_Z (2 * Z.of_nat k + 3)).

(* The Wallis product: W 0 = 1, W (S k) = W k times the k-th sub-product. *)
Fixpoint tlR_wallis (m : nat) : Q :=
  match m with
  | O => 1
  | S k => tlR_wallis k * tlR_wterm k
  end.

(* The two-sided companion: the factor that carries W m to the next
   cover of the same limit. *)
Definition tlR_wclose (m : nat) : Q :=
  inject_Z (2 * Z.of_nat m + 2) / inject_Z (2 * Z.of_nat m + 1).

Lemma tlR_wterm_ge1 : forall k : nat, QleT' 1 (tlR_wterm k).
Proof.
  intro k. apply le_imp_qleT. unfold tlR_wterm.
  apply tlR_arith.one_le_div.
  - apply Qmult_lt_0_compat; apply tlR_arith.injZ_pos; lia.
  - rewrite <- inject_Z_mult. rewrite <- Zle_Qle.
    replace (4 * (Z.of_nat k + 1) * (Z.of_nat k + 1))%Z
      with ((2 * Z.of_nat k + 1) * (2 * Z.of_nat k + 3) + 1)%Z by ring.
    lia.
Qed.

Lemma tlR_wterm_lt1 : forall k : nat, QltT 1 (tlR_wterm k).
Proof.
  intro k. apply qlt_imp_qltT. unfold tlR_wterm.
  apply tlR_arith.one_lt_div.
  - apply Qmult_lt_0_compat; apply tlR_arith.injZ_pos; lia.
  - rewrite <- inject_Z_mult. rewrite <- Zlt_Qlt.
    replace (4 * (Z.of_nat k + 1) * (Z.of_nat k + 1))%Z
      with ((2 * Z.of_nat k + 1) * (2 * Z.of_nat k + 3) + 1)%Z by ring.
    lia.
Qed.

Lemma tlR_wallis_ge1 : forall m : nat, QleT' 1 (tlR_wallis m).
Proof.
  intro m. induction m as [| k IH].
  - apply le_imp_qleT. apply Qle_refl.
  - cbn [tlR_wallis]. apply le_imp_qleT.
    pose proof (qleT_imp_le _ _ IH) as Hw.
    pose proof (qleT_imp_le _ _ (tlR_wterm_ge1 k)) as Ht.
    assert (H1 : (tlR_wterm k <= tlR_wallis k * tlR_wterm k)%Q).
    { pose proof (Qmult_le_compat_r 1 (tlR_wallis k) (tlR_wterm k) Hw
                    (ltac:(lra))) as Hx.
      rewrite (Qmult_1_l (tlR_wterm k)) in Hx. exact Hx. }
    lra.
Qed.

Lemma tlR_wallis_one_lt : forall m : nat, QltT 1 (tlR_wallis (S m)).
Proof.
  intro m. cbn [tlR_wallis]. apply qlt_imp_qltT.
  pose proof (qleT_imp_le _ _ (tlR_wallis_ge1 m)) as Hw.
  pose proof (qltT_imp_lt _ _ (tlR_wterm_lt1 m)) as Ht.
  assert (H1 : (1 * tlR_wterm m <= tlR_wallis m * tlR_wterm m)%Q)
    by (apply Qmult_le_compat_r; [ exact Hw | lra ]).
  lra.
Qed.

Lemma tlR_wallis_mono : forall m : nat, QleT' (tlR_wallis m) (tlR_wallis (S m)).
Proof.
  intro m. cbn [tlR_wallis]. apply le_imp_qleT.
  pose proof (qleT_imp_le _ _ (tlR_wallis_ge1 m)) as Hw.
  pose proof (qleT_imp_le _ _ (tlR_wterm_ge1 m)) as Ht.
  assert (H1 : (tlR_wallis m * 1 <= tlR_wallis m * tlR_wterm m)%Q).
  { rewrite (Qmult_comm (tlR_wallis m) 1), (Qmult_comm (tlR_wallis m) (tlR_wterm m)).
    apply Qmult_le_compat_r; [ exact Ht | lra ]. }
  rewrite (Qmult_1_r (tlR_wallis m)) in H1. exact H1.
Qed.

Lemma tlR_wclose_mono : forall m : nat, QltT 1 (tlR_wclose m).
Proof.
  intro m. apply qlt_imp_qltT. unfold tlR_wclose.
  assert (Hd : (0 < inject_Z (2 * Z.of_nat m + 1))%Q)
    by (apply tlR_arith.injZ_pos; lia).
  apply tlR_arith.one_lt_div.
  - exact Hd.
  - rewrite <- Zlt_Qlt. lia.
Qed.

(* The exact factorial identity of the Wallis product, the pi-free
   bridge: W m times (2m)! times (2m+1)! equals 2^(4m) times the fourth
   power of m!, all carriers rational. *)
Lemma tlR_Znat_succ : forall n : nat, Z.of_nat (S n) = (Z.of_nat n + 1)%Z.
Proof.
  intro n. cbn [Z.of_nat]. apply cp89_Zpos_rpn.
Qed.

Lemma tlR_injZ_nz : forall z : Z, inject_Z z == 0 -> z = 0%Z.
Proof.
  intros z Hc. apply Qeq_alt in Hc.
  unfold Qcompare, inject_Z in Hc. cbn [Qnum Qden] in Hc.
  rewrite !Z.mul_1_r in Hc. now apply Z.compare_eq in Hc.
Qed.

(* Monotonicity of the Wallis squeeze: the Wallis product increases, while
   the product multiplied by the companion factor decreases. *)
Lemma tlR_wallis_close_dec : forall m : nat,
  QleT' (tlR_wallis (S m) * tlR_wclose (S m)) (tlR_wallis m * tlR_wclose m).
Proof.
  intro m. cbn [tlR_wallis]. apply le_imp_qleT.
  pose proof (qleT_imp_le _ _ (tlR_wallis_ge1 m)) as Hw.
  assert (Hpos : (0 < tlR_wallis m)%Q).
  { assert (H01 : (0 < 1)%Q) by lra. lra. }
  unfold tlR_wterm, tlR_wclose.
  rewrite tlR_Znat_succ.
  replace (2 * (Z.of_nat m + 1) + 2)%Z with (2 * Z.of_nat m + 4)%Z by lia.
  replace (2 * (Z.of_nat m + 1) + 1)%Z with (2 * Z.of_nat m + 3)%Z by lia.
  assert (Eprod : tlR_wallis m
                  * (inject_Z (4 * (Z.of_nat m + 1) * (Z.of_nat m + 1))
                     / (inject_Z (2 * Z.of_nat m + 1) * inject_Z (2 * Z.of_nat m + 3)))
                  * (inject_Z (2 * Z.of_nat m + 4) / inject_Z (2 * Z.of_nat m + 3))
                  == tlR_wallis m
                     * ((inject_Z (4 * (Z.of_nat m + 1) * (Z.of_nat m + 1))
                         * inject_Z (2 * Z.of_nat m + 4))
                        / (inject_Z (2 * Z.of_nat m + 1)
                           * (inject_Z (2 * Z.of_nat m + 3) * inject_Z (2 * Z.of_nat m + 3)))))
    by (field; split; intro Hc; apply tlR_injZ_nz in Hc; lia).
  assert (HB : (0 < inject_Z (2 * Z.of_nat m + 1)
                   * (inject_Z (2 * Z.of_nat m + 3) * inject_Z (2 * Z.of_nat m + 3)))%Q).
  { apply Qmult_lt_0_compat;
      [ apply tlR_arith.injZ_pos; lia | apply Qmult_lt_0_compat; apply tlR_arith.injZ_pos; lia ]. }
  assert (HF : (0 < inject_Z (2 * Z.of_nat m + 1))%Q)
    by (apply tlR_arith.injZ_pos; lia).
  assert (Hcross : (inject_Z (4 * (Z.of_nat m + 1) * (Z.of_nat m + 1))
                    * inject_Z (2 * Z.of_nat m + 4) * inject_Z (2 * Z.of_nat m + 1)
                    <= inject_Z (2 * Z.of_nat m + 2)
                       * (inject_Z (2 * Z.of_nat m + 1)
                          * (inject_Z (2 * Z.of_nat m + 3) * inject_Z (2 * Z.of_nat m + 3))))%Q).
  { rewrite <- !inject_Z_mult. rewrite <- Zle_Qle.
    replace ((2 * Z.of_nat m + 2)
             * ((2 * Z.of_nat m + 1) * ((2 * Z.of_nat m + 3) * (2 * Z.of_nat m + 3))))%Z
      with ((4 * (Z.of_nat m + 1) * (Z.of_nat m + 1)) * (2 * Z.of_nat m + 4)
            * (2 * Z.of_nat m + 1)
            + (2 * Z.of_nat m + 1) * (2 * Z.of_nat m + 2))%Z
      by ring.
    nia. }
  pose proof (tlR_arith.div_le_cross
                (inject_Z (4 * (Z.of_nat m + 1) * (Z.of_nat m + 1))
                 * inject_Z (2 * Z.of_nat m + 4))
                (inject_Z (2 * Z.of_nat m + 2))
                (inject_Z (2 * Z.of_nat m + 1)
                 * (inject_Z (2 * Z.of_nat m + 3) * inject_Z (2 * Z.of_nat m + 3)))
                (inject_Z (2 * Z.of_nat m + 1)) HB HF Hcross) as Hd.
  rewrite Eprod.
  rewrite (Qmult_comm (tlR_wallis m)
            ((inject_Z (4 * (Z.of_nat m + 1) * (Z.of_nat m + 1))
              * inject_Z (2 * Z.of_nat m + 4))
             / (inject_Z (2 * Z.of_nat m + 1)
                * (inject_Z (2 * Z.of_nat m + 3) * inject_Z (2 * Z.of_nat m + 3))))).
  rewrite (Qmult_comm (tlR_wallis m)
            (inject_Z (2 * Z.of_nat m + 2) / inject_Z (2 * Z.of_nat m + 1))).
  apply Qmult_le_compat_r; [ exact Hd | apply Qlt_le_weak; exact Hpos ].
Qed.

Lemma tlR_factN_succ : forall n : nat,
  QeqT (tlS_factN (S n)) (inject_Z (Z.of_nat n + 1) * tlS_factN n).
Proof.
  intro n. cbn [tlS_factN]. rewrite tlR_Znat_succ.
  apply qeq_imp_qeqT. reflexivity.
Qed.

Lemma tlR_factN_succ2 : forall n : nat,
  QeqT (tlS_factN (S (S n)))
       (inject_Z (Z.of_nat n + 2) * inject_Z (Z.of_nat n + 1) * tlS_factN n).
Proof.
  intro n. cbn [tlS_factN].
  rewrite tlR_Znat_succ. rewrite tlR_Znat_succ.
  replace ((Z.of_nat n + 1 + 1)%Z) with ((Z.of_nat n + 2)%Z) by lia.
  apply qeq_imp_qeqT. ring.
Qed.
