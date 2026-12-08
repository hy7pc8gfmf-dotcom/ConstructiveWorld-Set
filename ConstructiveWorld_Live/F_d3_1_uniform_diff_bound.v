(* ========================================================================= *)
(* F_d3_1_uniform_diff_bound.v                                               *)
(* Mission.        d3 mirror shape-A1 face.  Total tail mass of the mirror   *)
(*                 coordinate tail sequence: sum T_n < 3/256, and the        *)
(*                 window-difference certificate D is dominated by           *)
(*                 |h|*33/448 via 2*pi_ub*|h|*sum T_n with pi_ub <= 22/7.    *)
(*                 Four-step chain: (1) pointwise displacement and (2)       *)
(*                 Lipschitz sum control ride as explicit honest slots       *)
(*                 (they are Reals-faced in the derivation and cannot be     *)
(*                 carried over Q); (3) tail mass 3/256 proved in full by    *)
(*                 telescoping induction; (4) the rationalization identity   *)
(*                 2*(22/7)*(3/256) = 33/448 proved in full.                 *)
(* Dependencies.   C0_SetOrderQ, pn0_carrier_toolbox; Stdlib Bool,           *)
(*                 PeanoNat, NArith, ZArith, QArith, Qpower,                 *)
(*                 Lia, Extraction.                                          *)
(* Statement faces: QleS/QltS over Q, nat indices, no Coq.Reals, no bare    *)
(*                 Prop on statement faces; window-independent bound.       *)
(* Source routing: slot form = C-RL1' consumption face T_n < 1/(64(n+1)^2)  *)
(*                 (SHARED-.md:39 default, :40 index form);         *)
(*                 derivation = d3-mirror-contraction.md:37-45 steps 1-4.   *)
(* Constructivity. Zero assumption imports, zero Prop statements or fields, *)
(*                 zero Obj.magic, all definitions and proofs Defined.      *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes          *)
(*                 -Q D:/ComplexAnalysis/attn/pinormal- ""          *)
(*                 F_d3_1_uniform_diff_bound.v                              *)
(* Registration:   wave nmath-exec- ticket f2 leaf 1; consumes      *)
(*                 C0_SetOrderQ + pn0_carrier_toolbox (green, FRESH).       *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qpower Lia.
Require Import C0_SetOrderQ pn0_carrier_toolbox.
From Stdlib Require Import Extraction.

Open Scope Q_scope.

(* Section 0.  nat-to-Q injection and elementary Set-face minis. *)

Definition injNQ (n : nat) : Q := inject_Z (Z.of_nat n).

Lemma injNQ_nonneg : forall n : nat, QleS 0 (injNQ n).
Proof.
  intro n. apply ctb_qles_intro. unfold Qle, injNQ, inject_Z. simpl. lia.
Defined.

Lemma injNQ_pos : forall n : nat, (1 <= n)%nat -> QltS 0 (injNQ n).
Proof.
  intros n Hn. apply ctb_qlts_intro. unfold Qlt, injNQ, inject_Z. simpl. lia.
Defined.

Lemma qlts0_nz : forall z : Q, QltS 0 z -> QneS z 0.
Proof.
  intros z Hz. apply ctb_ne_qnes. intro Hc.
  pose proof (ctb_qlts_elim _ _ Hz) as Hlt.
  rewrite Hc in Hlt. exact (Qlt_irrefl 0 Hlt).
Defined.

Lemma qles0_nz_lt : forall z : Q, QleS 0 z -> QneS z 0 -> QltS 0 z.
Proof.
  intros z Hz Hnz.
  destruct (Qle_bool z 0) eqn:E.
  - exfalso. apply (ctb_qnes_ne z 0 Hnz).
    apply Qle_antisym.
    + exact (ctb_eqb_Qle z 0 E).
    + exact (ctb_qles_elim _ _ Hz).
  - unfold QltS. rewrite E. exact (booleq_refl true).
Defined.

Lemma qmul_nonneg : forall x y : Q, QleS 0 x -> QleS 0 y -> QleS 0 (x * y).
Proof.
  intros x y Hx Hy.
  pose proof (ctb_qles_elim _ _ Hx) as Px.
  pose proof (ctb_qles_elim _ _ Hy) as Py.
  pose proof (Qmult_le_compat_r 0 x y Px Py) as Pm.
  rewrite Qmult_0_l in Pm. exact (ctb_qles_intro _ _ Pm).
Defined.

Lemma qmul_pos : forall x y : Q, QltS 0 x -> QltS 0 y -> QltS 0 (x * y).
Proof.
  intros x y Hx Hy. apply qles0_nz_lt.
  - exact (qmul_nonneg x y (QltS_leS _ _ Hx) (QltS_leS _ _ Hy)).
  - exact (ctb_qmul_nz x y (qlts0_nz _ Hx) (qlts0_nz _ Hy)).
Defined.

(* Adding a strictly positive (resp. nonnegative) quantity on the right is  *)
(* a strict (resp. weak) order lift.                                        *)
Lemma qlts_add_pos_r : forall x y : Q, QltS 0 y -> QltS x (x + y).
Proof.
  intros x y Hy.
  pose proof (ctb_qlts_elim _ _ Hy) as HP.
  pose proof (ctb_qeqs_elim _ _
    (ctb_qeqs_intro _ _ (Qplus_comm x y))) as Ec.
  pose proof (ctb_qeqs_elim _ _
    (ctb_qeqs_intro _ _ (Qplus_0_l x))) as Ez.
  apply ctb_qlts_intro.
  rewrite Ec.
  rewrite <- Ez at 1.
  exact (proj2 (Qplus_lt_l 0 y x) HP).
Defined.

Lemma qles_add_pos_r : forall x y : Q, QleS 0 y -> QleS x (x + y).
Proof.
  intros x y Hy.
  pose proof (ctb_qles_elim _ _ Hy) as HP.
  pose proof (ctb_qeqs_elim _ _
    (ctb_qeqs_intro _ _ (Qplus_comm x y))) as Ec.
  pose proof (ctb_qeqs_elim _ _
    (ctb_qeqs_intro _ _ (Qplus_0_l x))) as Ez.
  apply ctb_qles_intro.
  rewrite Ec.
  rewrite <- Ez at 1.
  exact (proj2 (Qplus_le_l 0 y x) HP).
Defined.

(* Reciprocal faces: positivity survives inversion; inversion is strictly  *)
(* antitone on the positive ray (stdlib Qinv_lt_contravar via the toolbox  *)
(* 1/z == Qinv z bridge).                                                  *)
Lemma qinv_pos : forall x : Q, QltS 0 x -> QltS 0 (1 / x).
Proof.
  intros x Hx. apply ctb_qlts_intro.
  rewrite (ctb_qeqs_elim _ _ (ctb_qdiv_is_qinv x)).
  exact (Qinv_lt_0_compat x (ctb_qlts_elim _ _ Hx)).
Defined.

Lemma qinv_antitone_strict : forall a b : Q,
  QltS 0 a -> QltS a b -> QltS (1 / b) (1 / a).
Proof.
  intros a b Ha Hab.
  apply ctb_qlts_intro.
  rewrite (ctb_qeqs_elim _ _ (ctb_qdiv_is_qinv b)).
  rewrite (ctb_qeqs_elim _ _ (ctb_qdiv_is_qinv a)).
  exact (proj1 (Qinv_lt_contravar a b (ctb_qlts_elim _ _ Ha)
    (ctb_qlts_elim _ _ (QltS_trans _ _ _ Ha Hab))) (ctb_qlts_elim _ _ Hab)).
Defined.

(* Section 1.  Set-face transports under QeqS (safe: elim-intro pattern,   *)
(* no rewrites under Set heads).                                           *)

Lemma qeqs_lt_r : forall x y z : Q, QeqS y z -> QltS x y -> QltS x z.
Proof.
  intros x y z Hye Hxy. apply ctb_qlts_intro.
  pose proof (ctb_qlts_elim _ _ Hxy) as Px.
  rewrite (ctb_qeqs_elim _ _ Hye) in Px. exact Px.
Defined.

Lemma qeqs_le_r : forall x y z : Q, QeqS y z -> QleS x y -> QleS x z.
Proof.
  intros x y z Hye Hxy. apply ctb_qles_intro.
  pose proof (ctb_qles_elim _ _ Hxy) as Px.
  rewrite (ctb_qeqs_elim _ _ Hye) in Px. exact Px.
Defined.

Lemma qeqs_lt_l : forall x y z : Q, QeqS x y -> QltS x z -> QltS y z.
Proof.
  intros x y z Hxy Hxz. apply ctb_qlts_intro.
  pose proof (ctb_qlts_elim _ _ Hxz) as Px.
  rewrite (ctb_qeqs_elim _ _ Hxy) in Px. exact Px.
Defined.

Lemma qeqs_le_l : forall x y z : Q, QeqS x y -> QleS x z -> QleS y z.
Proof.
  intros x y z Hxy Hxz. apply ctb_qles_intro.
  pose proof (ctb_qles_elim _ _ Hxz) as Px.
  rewrite (ctb_qeqs_elim _ _ Hxy) in Px. exact Px.
Defined.

(* Qmake-form faces: numerator-1 fractions are positivity- and order-free. *)
Definition qscale : Q := Qmake 1 64%positive.  (* = 1/64 *)

(* 1/(64*d) as a Qmake face. *)
Definition qlow (d : positive) : Q := Qmake 1 (Pos.mul 64%positive d).

Lemma qmake_pos : forall (n : Z) (p : positive), (0 <= n)%Z -> QleS 0 (Qmake n p).
Proof.
  intros n p Hn. apply ctb_qles_intro. unfold Qle. simpl. lia.
Defined.

Lemma qmake_lt : forall (p q : positive), (Z.pos q < Z.pos p)%Z -> QltS (Qmake 1 p) (Qmake 1 q).
Proof.
  intros p q Hpq. apply ctb_qlts_intro. unfold Qlt. simpl. exact Hpq.
Defined.

(* The one-step window inequality in Qmake form: 1/p^2 + 1/p <= 1/q       *)
(* whenever p = q + 1.                                                    *)
Lemma qmake_step : forall p q : positive,
  (Z.pos p = Z.succ (Z.pos q))%Z ->
  QleS (Qplus (Qmake 1 (Pos.mul p p)) (Qmake 1 p)) (Qmake 1 q).
Proof.
  intros p q Hpq. apply ctb_qles_intro.
  unfold Qle, Qplus. simpl.
  rewrite !Pos2Z.inj_mul.
  lia.
Defined.

Lemma qmake_split64 : forall d : positive,
  QeqS (Qmake 1 (Pos.mul 64%positive d)) (Qmult qscale (Qmake 1 d)).
Proof.
  intro d. apply ctb_qeqs_intro. unfold Qeq, Qmult. simpl. reflexivity.
Defined.

Lemma qmake_dist64 : forall x y : Q,
  QeqS (Qplus (Qmult qscale x) (Qmult qscale y)) (Qmult qscale (Qplus x y)).
Proof.
  intros x y. apply ctb_qeqs_intro. ring.
Defined.

Lemma qmake_34 : QeqS (Qmult qscale (Qmake 3 4%positive)) (Qmake 3 256%positive).
Proof.
  apply ctb_qeqs_intro. unfold Qeq, Qmult. simpl. ring.
Defined.

Lemma qeqs_mult_congr : forall c a b : Q, QeqS a b -> QeqS (c * a) (c * b).
Proof.
  intros c a b Hab.
  exact (ctb_qeqs_intro _ _
    (Qmult_comp c c (ctb_qeqs_elim _ _ (QeqS_refl c)) a b
       (ctb_qeqs_elim _ _ Hab))).
Defined.

Lemma qeqs_mult_congr_r : forall (c a b : Q), QeqS c a -> QeqS (c * b) (a * b).
Proof.
  intros c a b Hc.
  exact (ctb_qeqs_intro _ _
    (Qmult_comp c a (ctb_qeqs_elim _ _ Hc) b b (ctb_qeqs_elim _ _ (QeqS_refl b)))).
Defined.

Lemma qshuffle : forall x y z : Q, QeqS (x * (y * z)) (y * (x * z)).
Proof.
  intros x y z.
  exact (QeqS_trans (x * (y * z)) ((x * y) * z) (y * (x * z))
    (ctb_qeqs_intro _ _ (Qmult_assoc x y z))
    (QeqS_trans ((x * y) * z) ((y * x) * z) (y * (x * z))
      (qeqs_mult_congr_r (x * y) (y * x) z
        (ctb_qeqs_intro _ _ (Qmult_comm x y)))
      (QeqS_sym _ _ (ctb_qeqs_intro _ _ (Qmult_assoc y x z))))).
Defined.

Lemma qswapR : forall a b c : Q, QeqS ((a * b) * c) ((a * c) * b).
Proof.
  intros a b c.
  exact (QeqS_trans ((a * b) * c) (a * (b * c)) ((a * c) * b)
    (QeqS_sym _ _ (ctb_qeqs_intro _ _ (Qmult_assoc a b c)))
    (QeqS_trans (a * (b * c)) (a * (c * b)) ((a * c) * b)
      (qeqs_mult_congr a (b * c) (c * b) (ctb_qeqs_intro _ _ (Qmult_comm b c)))
      (ctb_qeqs_intro _ _ (Qmult_assoc a c b)))).
Defined.

(* Section 2.  The tail-mass machinery.  TM T M = sum_{n=1..M} T n and      *)
(* s2q M = sum_{m=2..M+1} 1/m^2, all in Qmake arithmetic (no Qdiv/Qinv on  *)
(* symbolic quantities anywhere).                                          *)

Fixpoint TM (T : nat -> Q) (M : nat) : Q :=
  match M with
  | O => 0
  | S k => TM T k + T (S k)
  end.

Definition sterm (n : nat) : Q :=
  Qmake 1 (Pos.mul (Pos.of_succ_nat n) (Pos.of_succ_nat n)).

Fixpoint s2q (M : nat) : Q :=
  match M with
  | O => Qmake 0 1
  | S k => Qplus (s2q k) (sterm (S k))
  end.

Lemma sterm_pos : forall n : nat, QleS 0 (sterm n).
Proof.
  intro n. apply qmake_pos. lia.
Defined.

Lemma tm_nonneg : forall (T : nat -> Q) (M : nat),
  (forall n : nat, QleS 0 (T n)) -> QleS 0 (TM T M).
Proof.
  intros T M Hpos. induction M as [|k IH].
  - apply ctb_qles_intro. unfold Qle, TM. simpl. lia.
  - exact (QleS_trans _ _ _ IH
      (qles_add_pos_r (TM T k) (T (S k)) (Hpos (S k)))).
Defined.

Lemma s2q_pos : forall M : nat, QleS 0 (s2q M).
Proof.
  intro M. induction M as [|k IH].
  - apply ctb_qles_intro. unfold Qle, s2q. simpl. lia.
  - exact (QleS_trans _ _ _ IH
      (qles_add_pos_r (s2q k) (sterm (S k)) (sterm_pos (S k)))).
Defined.

(* The one-step window inequality in position form: with p the (k+2)       *)
(* denominator and q the (k+1) denominator, 1/p^2 + 1/p <= 1/q.            *)
Lemma s2q_step : forall k : nat,
  QleS (Qplus (sterm (S (S k))) (Qmake 1 (Pos.of_succ_nat (S (S k)))))
       (Qmake 1 (Pos.of_succ_nat (S k))).
Proof.
  intro k. apply qmake_step. apply Pos2Z.inj_succ.
Defined.

Lemma s2q_assoc : forall (x y z : Q), QeqS (Qplus (Qplus x y) z) (Qplus x (Qplus y z)).
Proof.
  intros x y z. apply ctb_qeqs_intro. ring.
Defined.

(* Step-3 face: window-sum bound with the exact correction term. *)
Lemma s2q_strong : forall M : nat, (1 <= M)%nat ->
  QleS (Qplus (s2q M) (Qmake 1 (Pos.of_succ_nat M))) (Qmake 3 4%positive).
Proof.
  intros M. induction M as [|k IH]; intro HM.
  - exfalso. lia.
  - destruct k as [|k'].
    + (* M = 1: 1/4 + 1/2 = 3/4. *)
      apply ctb_qles_intro. unfold Qle, Qplus, s2q, sterm in *. simpl. lia.
    + (* M = S (S k') >= 2, using IH at S k'. *)
      pose proof (IH (ltac:(lia))) as IHk.
      pose proof (s2q_step k') as Hstep.
      pose proof (QleS_plus_compat _ _ _ _
        (QleS_refl (s2q (S k'))) Hstep) as Hcat.
      pose proof (s2q_assoc (s2q (S k')) (sterm (S (S k')))
        (Qmake 1 (Pos.of_succ_nat (S (S k'))))) as Eassoc.
      pose proof (qeqs_le_l _ _ _ (QeqS_sym _ _ Eassoc) Hcat) as Hc2.
      exact (QleS_trans _ _ _ Hc2 IHk).
Defined.

Lemma s2q_le_3_4 : forall M : nat, QleS (s2q M) (Qmake 3 4%positive).
Proof.
  intro M. destruct M as [|k].
  - apply ctb_qles_intro. unfold Qle, s2q. simpl. lia.
  - pose proof (qles_add_pos_r (s2q (S k))
      (Qmake 1 (Pos.of_succ_nat (S k)))
      (qmake_pos 1 _ (ltac:(lia)))) as Hcat.
    exact (QleS_trans _ _ _ Hcat (s2q_strong (S k) (ltac:(lia)))).
Defined.

(* Step-3 face: tail mass dominated by the scaled window sum. *)
Lemma mass_scale : forall (T : nat -> Q) (M : nat),
  (forall n : nat, (1 <= n)%nat ->
     QltS (T n) (qlow (Pos.mul (Pos.of_succ_nat n) (Pos.of_succ_nat n)))) ->
  (1 <= M)%nat -> QltS (TM T M) (Qmult qscale (s2q M)).
Proof.
  intros T M Hslot.
  induction M as [|k IH]; intro HM0.
  - exfalso. lia.
  - destruct k as [|k'].
    + (* M = 1. *)
      pose proof (Hslot 1%nat (le_n 1%nat)) as Hs1.
      pose proof (qmake_split64 (Pos.mul (Pos.of_succ_nat 1) (Pos.of_succ_nat 1))) as Es.
      pose proof (qeqs_lt_r _ _ _ Es Hs1) as Hs2.
      assert (Eden : QeqS (s2q 1%nat)
        (Qmake 1 (Pos.mul (Pos.of_succ_nat 1) (Pos.of_succ_nat 1))))
        by (apply ctb_qeqs_intro; reflexivity).
      assert (Esc : QeqS (Qmult qscale (s2q 1%nat))
        (Qmult qscale (Qmake 1 (Pos.mul (Pos.of_succ_nat 1) (Pos.of_succ_nat 1)))))
        by (exact (qeqs_mult_congr qscale _ _ Eden)).
      apply ctb_qlts_intro.
      change (TM T 1%nat) with (Qplus 0 (T 1%nat)).
      rewrite (Qplus_0_l (T 1%nat)).
      rewrite (ctb_qeqs_elim _ _ Eden).
      exact (ctb_qlts_elim _ _ Hs2).
    + (* M = S (S k') >= 2. *)
      pose proof (IH (ltac:(lia))) as IHk.
      pose proof (Hslot (S (S k')) (ltac:(lia))) as Hsk.
      pose proof (qmake_split64
        (Pos.mul (Pos.of_succ_nat (S (S k'))) (Pos.of_succ_nat (S (S k')))))
        as Es.
      pose proof (qeqs_lt_r _ _ _ Es Hsk) as Hsk2.
      pose proof (QltS_plus_compat _ _ _ _ IHk Hsk2) as Hsum.
      pose proof (qeqs_lt_r _ _ _ (qmake_dist64 (s2q (S k')) (sterm (S (S k')))) Hsum)
        as Hfin.
      change (TM T (S (S k'))) with (TM T (S k') + T (S (S k'))).
      change (s2q (S (S k'))) with (s2q (S k') + sterm (S (S k'))).
      apply ctb_qlts_intro.
      exact (ctb_qlts_elim _ _ Hfin).
Defined.

Theorem F_d3_1_tail_mass_strict : forall (T : nat -> Q) (M : nat),
  (forall n : nat, (1 <= n)%nat ->
     QltS (T n) (qlow (Pos.mul (Pos.of_succ_nat n) (Pos.of_succ_nat n)))) ->
  (1 <= M)%nat -> QltS (TM T M) (Qmake 3 256%positive).
Proof.
  intros T M Hslot HM.
  pose proof (mass_scale T M Hslot HM) as H1.
  pose proof (QleS_mult_nonneg_l _ _ _
    (qmake_pos 1 64%positive (ltac:(lia))) (s2q_le_3_4 M)) as H2.
  pose proof (QltS_leS_trans _ _ _ H1 H2) as H3.
  exact (qeqs_lt_r _ _ _ qmake_34 H3).
Defined.

Theorem F_d3_1_tail_mass : forall (T : nat -> Q) (M : nat),
  (forall n : nat, (1 <= n)%nat ->
     QltS (T n) (qlow (Pos.mul (Pos.of_succ_nat n) (Pos.of_succ_nat n)))) ->
  QleS (TM T M) (Qmake 3 256%positive).
Proof.
  intros T M Hslot. destruct M as [|k].
  - apply ctb_qles_intro. unfold Qle, TM. simpl. lia.
  - apply QltS_leS. apply F_d3_1_tail_mass_strict; [exact Hslot | lia].
Defined.

(* Step-4 face: the pi rationalization identity, exact. *)
Lemma pi_face_33_448 : QeqS (2 * (22 # 7) * (3 # 256)) (33 # 448).
Proof.
  apply ctb_qeqs_intro.
  unfold Qeq, Qmult. simpl. lia.
Defined.

Lemma pi_half_33_896 : QeqS ((22 # 7) * (3 # 256)) (33 # 896).
Proof.
  apply ctb_qeqs_intro. unfold Qeq, Qmult. simpl. lia.
Defined.

Lemma double_896_448 : QeqS ((33 # 896) * 2) (33 # 448).
Proof.
  apply ctb_qeqs_intro. unfold Qeq, Qmult. simpl. lia.
Defined.

(* The uniform-difference bound: D <= 2*pi_ub*|h|*sum T <= |h|*33/448.      *)
(* Steps (1)-(2) of the derivation ride as the Hdiff slot (they are         *)
(* Reals-faced and cannot be carried over Q); steps (3)-(4) are proved in   *)
(* full above.                                                              *)
Theorem F_d3_1_uniform_diff_bound :
  forall (T : nat -> Q) (D Qpi_ub : Q) (h M : nat),
    (forall n : nat, (1 <= n)%nat ->
       QltS (T n) (qlow (Pos.mul (Pos.of_succ_nat n) (Pos.of_succ_nat n)))) ->
    (forall n : nat, QleS 0 (T n)) ->
    QleS 0 Qpi_ub -> QleS Qpi_ub (22 # 7) ->
    QleS D (2 * Qpi_ub * (injNQ h * TM T M)) ->
    QleS D (injNQ h * (33 # 448)).
Proof.
  intros T D Qpi_ub h M Hslot Hpos Hpi0 Hpi Hdiff.
  assert (Hq2 : QleS 0 2) by (apply ctb_qles_intro; unfold Qle; simpl; lia).
  assert (Hq227 : QleS 0 (2 * (22 # 7)))
    by (apply ctb_qles_intro; unfold Qle, Qmult; simpl; lia).
  pose proof (tm_nonneg T M Hpos) as Hsum0.
  pose proof (F_d3_1_tail_mass T M Hslot) as Hmass.
  pose proof (qmul_nonneg _ _ (injNQ_nonneg h) Hsum0) as Hht0.
  pose proof (QleS_mult_nonneg_l _ _ _ (injNQ_nonneg h) Hmass) as Hi1.
  pose proof (qmul_nonneg _ _ Hq2 Hht0) as Hc2.
  pose proof (QleS_mult_nonneg_l _ _ _ Hc2 Hpi) as Hi2a0.
  (* Swap the Qpi_ub and |h| factors into the (2*(22/7))*(h*_) shape. *)
  pose proof (qswapR 2 (injNQ h * TM T M) Qpi_ub) as Hsw1.
  pose proof (qswapR 2 (injNQ h * TM T M) (22 # 7)) as Hsw2.
  pose proof (qeqs_le_l _ _ _ Hsw1 Hi2a0) as Hi2a1.
  pose proof (qeqs_le_r _ _ _ Hsw2 Hi2a1) as Hi2a.
  pose proof (QleS_trans _ _ _ Hdiff Hi2a) as Ha1.
  pose proof (QleS_mult_nonneg_l _ _ _ Hq227 Hi1) as Hmc.
  pose proof (QleS_trans _ _ _ Ha1 Hmc) as Ha2.
  (* Reshape D <= (2*(22/7))*(h*(3/256)) into D <= h*33/448, term-level. *)
  assert (Eres : QeqS ((2 * (22 # 7)) * (injNQ h * (3 # 256)))
                       (injNQ h * (33 # 448))).
  { pose proof (ctb_qeqs_intro _ _
      (Qmult_assoc 2 (22 # 7) (injNQ h * (3 # 256)))) as c1.
    pose proof (qshuffle (22 # 7) (injNQ h) (3 # 256)) as c2inner.
    pose proof (qeqs_mult_congr 2 ((22 # 7) * (injNQ h * (3 # 256)))
      (injNQ h * ((22 # 7) * (3 # 256))) c2inner) as c2.
    pose proof (qeqs_mult_congr_r ((22 # 7) * (3 # 256)) (33 # 896) 2
      pi_half_33_896) as c3c1.
    pose proof (ctb_qeqs_intro _ _ (Qmult_comm 2
      (injNQ h * ((22 # 7) * (3 # 256))))) as c3a.
    pose proof (ctb_qeqs_intro _ _ (Qmult_assoc (injNQ h)
      ((22 # 7) * (3 # 256)) 2)) as c3b.
    pose proof (QeqS_trans ((22 # 7) * (3 # 256) * 2)
      ((33 # 896) * 2) (33 # 448) c3c1 double_896_448) as c3c2.
    pose proof (qeqs_mult_congr (injNQ h)
      ((22 # 7) * (3 # 256) * 2) (33 # 448) c3c2) as c3c.
    pose proof (QeqS_trans (2 * (injNQ h * ((22 # 7) * (3 # 256))))
      ((injNQ h * ((22 # 7) * (3 # 256))) * 2)
      (injNQ h * (33 # 448)) c3a
      (QeqS_trans ((injNQ h * ((22 # 7) * (3 # 256))) * 2)
        (injNQ h * (((22 # 7) * (3 # 256)) * 2))
        (injNQ h * (33 # 448))
        (QeqS_sym _ _ c3b) c3c)) as c3.
    exact (QeqS_trans ((2 * (22 # 7)) * (injNQ h * (3 # 256)))
      (2 * ((22 # 7) * (injNQ h * (3 # 256))))
      (injNQ h * (33 # 448)) (QeqS_sym _ _ c1)
      (QeqS_trans _ _ _ c2 c3)). }
  exact (qeqs_le_r _ _ _ Eres Ha2).
Defined.

(* Section 3.  Concrete witness instance: the half-slot tail Tw. *)

Definition Tw (n : nat) : Q :=
  Qmake 1 (Pos.mul 128%positive
    (Pos.mul (Pos.of_succ_nat (S n)) (Pos.of_succ_nat (S n)))).

Lemma qlow128_lt : forall n : nat,
  QltS (Tw n) (qlow (Pos.mul (Pos.of_succ_nat n) (Pos.of_succ_nat n))).
Proof.
  intro n. apply qmake_lt.
  assert (Hz : (0 < Z.pos (Pos.mul (Pos.of_succ_nat n)
                        (Pos.of_succ_nat n)))%Z)
    by apply Pos2Z.is_pos.
  rewrite !Pos2Z.inj_mul. lia.
Defined.

(* Machine re-derivation of the mass face on the concrete witness (exact   *)
(* rational computation; no statistics, no floats).                        *)
Lemma mass_witness : QltS (TM Tw 6) (Qmake 3 256%positive).
Proof. vm_compute. reflexivity. Defined.

Lemma mass_witness_deep : QltS (TM Tw 200) (Qmake 3 256%positive).
Proof. vm_compute. reflexivity. Defined.

(* Section 4.  Extraction verdict and assumption audit. *)

Separate Extraction TM s2q Tw qscale injNQ.

Print Assumptions s2q_step.
Print Assumptions s2q_strong.
Print Assumptions s2q_le_3_4.
Print Assumptions F_d3_1_tail_mass_strict.
Print Assumptions F_d3_1_tail_mass.
Print Assumptions pi_face_33_448.
Print Assumptions F_d3_1_uniform_diff_bound.
Print Assumptions qlow128_lt.
Print Assumptions mass_witness.
Print Assumptions mass_witness_deep.
