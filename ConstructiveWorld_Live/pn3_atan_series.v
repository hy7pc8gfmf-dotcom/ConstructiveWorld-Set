(* ========================================================================= *)
(* Mission:        The pure-Q arctan series face for the third layer.        *)
(*                 Partial sums atan_part as explicit alternating rational   *)
(*                 sums with instances x = 1/2, 1/5, 1/239; the alternating  *)
(*                 remainder lemma with bound x^(2K+3)/(2K+3) * 1/(1-x^2)    *)
(*                 rendered in its pure-Q Cauchy form over partial sums;     *)
(*                 the Machin pi/4 faces (pi4_part / pi_part) with explicit  *)
(*                 K-parameterized Q bracket lemmas; and the formal-power-   *)
(*                 series rearrangement face: both sides of atan a + atan b  *)
(*                 written as Q formal power series (the plain two-series    *)
(*                 face and the merged geometric-segment face) proved        *)
(*                 coefficient-wise equal at every cutoff by an explicit     *)
(*                 recurrence induction over the merged derivative series.   *)
(* Dependencies:   C0_SetOrderQ (QleS/QltS/QeqS carriers, QReal spine);      *)
(*                 Stdlib Bool, PeanoNat, NArith, ZArith, QArith, Qabs,      *)
(*                 Qminmax, Lia, Lqa.                                        *)
(* References:     J. Machin (1706); alternating-series remainder estimates; *)
(*                 C0_SetOrderQ for the Set-carried order dialect.           *)
(* Constructivity: Zero assumption imports; no Reals imports.  Main theorem statements   *)
(*                 are carried by QleS/QltS/QeqS and prod over Set; helper   *)
(*                 lemmas may state Prop-side Q facts (the carrier bridges   *)
(*                 to Qle/Qlt/Qeq and toolkit checks), and sgn_cases is the  *)
(*                 one Prop-face disjunction lemma (Defined), consumed       *)
(*                 only inside proofs.  The infinite-sum face of atan is     *)
(*                 deliberately left implicit: statements quantify over      *)
(*                 partial sums only, so every theorem is a finite           *)
(*                 rational identity or inequality.  All proofs Defined.     *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox root> "" pn3_atan_series.v                  *)
(* ========================================================================= *)

Require Import C0_SetOrderQ.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.

Open Scope Q_scope.

(* ---------------------------------------------------------------- *)
(* Section A.  Carrier bridges between QleS/QltS/QeqS and Qle/Qlt/Qeq *)
(* ---------------------------------------------------------------- *)

Lemma qeqS_imp : forall x y : Q, QeqS x y -> x == y.
Proof.
  intros x y H. apply Qeq_bool_iff. destruct H. reflexivity.
Defined.

Lemma qeqS_intro : forall x y : Q, x == y -> QeqS x y.
Proof.
  intros x y H. solve_QeqS.
Defined.

Lemma qleS_imp : forall x y : Q, QleS x y -> x <= y.
Proof.
  intros x y H. apply Qle_bool_iff. destruct H. reflexivity.
Defined.

Lemma qleS_intro : forall x y : Q, x <= y -> QleS x y.
Proof.
  intros x y H. solve_QleS.
Defined.

Lemma qltS_imp : forall x y : Q, QltS x y -> x < y.
Proof.
  intros x y H.
  destruct (Qle_bool y x) eqn:E.
  - exfalso.
    assert (Hb : negb (Qle_bool y x) = true) by (destruct H; reflexivity).
    rewrite E in Hb. discriminate Hb.
  - destruct (Qlt_le_dec x y) as [Hlt|Hle].
    + exact Hlt.
    + exfalso. apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E.
Defined.

Lemma qltS_of_lt : forall x y : Q, x < y -> QltS x y.
Proof.
  intros x y H. solve_QltS.
Defined.

Lemma qleS_of_le : forall x y : Q, (x <= y)%Q -> QleS x y.
Proof.
  intros x y H. unfold QleS. rewrite (proj2 (Qle_bool_iff x y) H).
  apply booleq_refl.
Defined.

Lemma qeqS_eq_arg : forall x y : Q, QeqS x y -> x == y.
Proof.
  intros x y H. unfold QeqS in H. destruct (Qeq_bool x y) eqn:E.
  - apply Qeq_bool_eq. exact E.
  - exfalso. inversion H.
Defined.

Lemma qeqS_sym : forall x y : Q, QeqS x y -> QeqS y x.
Proof.
  intros x y H. pose proof (qeqS_imp _ _ H) as E.
  apply qeqS_intro. apply Qeq_sym. exact E.
Defined.

Lemma qlt_neq0 : forall x : Q, QltS 0 x -> Qeq x 0 -> False.
Proof.
  intros x H Hzz.
  pose proof (qltS_imp _ _ H) as H'.
  rewrite Hzz in H'. exact (Qlt_irrefl 0 H').
Defined.

(* ---------------------------------------------------------------- *)
(* Section B.  Q arithmetic helpers                                   *)
(* ---------------------------------------------------------------- *)

Lemma qopp_invol : forall x : Q, Qeq (- (- x)) x.
Proof.
  intros [n d]. unfold Qopp, Qeq. simpl. ring.
Defined.

Lemma qle_mul_cancel_r : forall a b c : Q, QltS 0 c -> QleS (a * c) (b * c) -> QleS a b.
Proof.
  intros a b c Hc H.
  assert (Hci : c * Qinv c == 1).
  { apply Qmult_inv_r. intros Hzz. apply (qlt_neq0 c Hc Hzz). }
  pose proof (qleS_imp _ _ H) as H'.
  pose proof (qltS_imp _ _ Hc) as Hc'.
  assert (Hci0 : 0 <= Qinv c).
  { apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hc'. }
  assert (H2 : a * (c * Qinv c) <= b * (c * Qinv c)).
  { assert (E1 : a * (c * Qinv c) == (a * c) * Qinv c) by ring.
    assert (E2 : b * (c * Qinv c) == (b * c) * Qinv c) by ring.
    rewrite E1, E2.
    exact (Qmult_le_compat_r (a * c) (b * c) (Qinv c) H' Hci0). }
  rewrite Hci in H2. rewrite Qmult_1_r in H2. rewrite Qmult_1_r in H2.
  apply qleS_intro. exact H2.
Defined.

Lemma qle_mult_l : forall c a b : Q, QleS 0 c -> QleS a b -> QleS (c * a) (c * b).
Proof.
  intros c a b Hc H. apply qleS_intro.
  pose proof (qleS_imp _ _ Hc) as Hc'. pose proof (qleS_imp _ _ H) as H'.
  rewrite (Qmult_comm c a), (Qmult_comm c b).
  apply Qmult_le_compat_r; assumption.
Defined.

Lemma qle_mult_mono : forall a b a' b' : Q,
  QleS 0 a -> QleS a a' -> QleS 0 b -> QleS b b' -> QleS (a * b) (a' * b').
Proof.
  intros a b a' b' Ha Haa Hb Hbb.
  pose proof (qleS_imp _ _ Ha) as Ha'. pose proof (qleS_imp _ _ Haa) as Haa'.
  pose proof (qleS_imp _ _ Hb) as Hb'. pose proof (qleS_imp _ _ Hbb) as Hbb'.
  assert (Ha0 : 0 <= a') by lra.
  apply qleS_intro.
  apply (Qle_trans (a * b) (a' * b) (a' * b')).
  - exact (Qmult_le_compat_r a a' b Haa' Hb').
  - rewrite <- (Qmult_comm b a').
    rewrite (Qmult_comm a' b').
    exact (Qmult_le_compat_r b b' a' Hbb' Ha0).
Defined.

Lemma qle_mult_l_le : forall c a b : Q, Qle 0 c -> Qle a b -> Qle (c * a) (c * b).
Proof.
  intros c a b Hc H.
  exact (qleS_imp _ _ (qle_mult_l c a b (qleS_of_le _ _ Hc) (qleS_of_le _ _ H))).
Defined.

Lemma qle_mult_mono_le : forall a b a' b' : Q,
  Qle 0 a -> Qle a a' -> Qle 0 b -> Qle b b' -> Qle (a * b) (a' * b').
Proof.
  intros a b a' b' Ha Haa Hb Hbb.
  exact (qleS_imp _ _ (qle_mult_mono a b a' b'
           (qleS_of_le _ _ Ha) (qleS_of_le _ _ Haa)
           (qleS_of_le _ _ Hb) (qleS_of_le _ _ Hbb))).
Defined.

Lemma qinv_antitone : forall a b : Q, QltS 0 a -> QleS a b -> QleS (Qinv b) (Qinv a).
Proof.
  intros a b Ha Hab.
  assert (Ha' : QltS 0 a) by exact Ha.
  assert (Hab' : a <= b) by (apply qleS_imp; exact Hab).
  assert (Hb' : QltS 0 b).
  { apply qltS_of_lt.
    pose proof (qltS_imp _ _ Ha) as H0.
    pose proof (qleS_imp _ _ Hab) as H1. lra. }
  assert (HP : 0 < a * b) by (apply Qmult_lt_0_compat;
    [exact (qltS_imp _ _ Ha') | exact (qltS_imp _ _ Hb')]).
  assert (Hcb : Qeq (b * Qinv b) 1).
  { apply Qmult_inv_r. intros Hzz. apply (qlt_neq0 b Hb' Hzz). }
  assert (Hca : Qeq (a * Qinv a) 1).
  { apply Qmult_inv_r. intros Hzz. apply (qlt_neq0 a Ha' Hzz). }
  assert (E1 : Qinv b * (a * b) == a).
  { rewrite <- (Qmult_comm b a). rewrite Qmult_assoc.
    rewrite (Qmult_comm (Qinv b) b).
    rewrite Hcb. rewrite Qmult_1_l. reflexivity. }
  assert (E2 : Qinv a * (a * b) == b).
  { rewrite Qmult_assoc.
    rewrite (Qmult_comm (Qinv a) a).
    rewrite Hca. rewrite Qmult_1_l. reflexivity. }
  assert (Hkey : Qinv b * (a * b) <= Qinv a * (a * b)).
  { rewrite E1, E2. exact Hab'. }
  exact (qle_mul_cancel_r (Qinv b) (Qinv a) (a * b) (qltS_of_lt 0 (a * b) HP) (qleS_intro (Qinv b * (a * b)) (Qinv a * (a * b)) Hkey)).
Defined.

(* ---------------------------------------------------------------- *)
(* Section C.  natQ: nat-indexed rational constants                   *)
(* ---------------------------------------------------------------- *)

Definition natQ (n : nat) : Q := inject_Z (Z.of_nat n).

Lemma natQ_neq0 : forall n : nat, (1 <= n)%nat -> Qeq (natQ n) 0 -> False.
Proof.
  intros n Hn Hz. exfalso.
  assert (Hp : (0 < natQ n)%Q).
  { unfold Qlt, natQ, inject_Z. simpl. lia. }
  rewrite Hz in Hp. exact (Qlt_irrefl 0 Hp).
Defined.

Lemma natQ_succ : forall n : nat, QeqS (natQ (S n)) (natQ n + 1).
Proof.
  intro n. apply qeqS_intro. unfold natQ, inject_Z, Qeq. simpl. lia.
Defined.

Lemma natQ_double : forall n : nat, QeqS (natQ (2 * n)) ((2#1) * natQ n).
Proof.
  intro n. apply qeqS_intro. unfold natQ, inject_Z.
  rewrite Nat2Z.inj_mul. unfold Qeq. simpl. ring.
Defined.

Lemma natQ_inv_double : forall n : nat, (1 <= n)%nat ->
  QeqS ((1#2) * Qinv (natQ n)) (Qinv (natQ (2 * n))).
Proof.
  intros n Hn. apply qeqS_intro.
  rewrite (qeqS_imp _ _ (natQ_double n)).
  rewrite Qinv_mult_distr.
  assert (E2 : Qinv (2#1) == (1#2)) by (vm_compute; reflexivity).
  rewrite E2. reflexivity.

Defined.

Lemma natQ_inv_half : forall n : nat, (1 <= n)%nat ->
  QeqS (Qinv (natQ n)) ((2#1) * Qinv (natQ (2 * n))).
Proof.
  intros n Hn. apply qeqS_intro.
  rewrite (qeqS_imp _ _ (natQ_double n)).
  rewrite Qinv_mult_distr.
  assert (E2 : Qinv (2#1) == (1#2)) by (vm_compute; reflexivity).
  rewrite E2. ring.
Defined.

Lemma natQ_inv_antitone : forall n1 n2 : nat, (1 <= n1)%nat -> (n1 <= n2)%nat ->
  QleS (Qinv (natQ n2)) (Qinv (natQ n1)).
Proof.
  intros n1 n2 H1 H2.
  assert (Hp1 : QltS 0 (natQ n1)).
  { apply qltS_of_lt. unfold Qlt, natQ, inject_Z. simpl. lia. }
  assert (Hp2 : QltS 0 (natQ n2)).
  { apply qltS_of_lt. unfold Qlt, natQ, inject_Z. simpl. lia. }
  assert (Hle : QleS (natQ n1) (natQ n2)).
  { apply qleS_intro. unfold natQ, inject_Z, Qle in *. simpl in *. lia. }
  assert (HP : QltS 0 (natQ n1 * natQ n2)).
  { apply qltS_of_lt. apply Qmult_lt_0_compat;
      [exact (qltS_imp _ _ Hp1) | exact (qltS_imp _ _ Hp2)]. }
  assert (Hc2 : Qeq (natQ n2 * Qinv (natQ n2)) 1).
  { apply Qmult_inv_r. intros Hzz. apply (qlt_neq0 (natQ n2) Hp2 Hzz). }
  assert (Hc1 : Qeq (natQ n1 * Qinv (natQ n1)) 1).
  { apply Qmult_inv_r. intros Hzz. apply (qlt_neq0 (natQ n1) Hp1 Hzz). }
  assert (E1 : Qinv (natQ n2) * (natQ n1 * natQ n2) == natQ n1).
  { rewrite <- (Qmult_comm (natQ n2) (natQ n1)).
    rewrite Qmult_assoc.
    rewrite (Qmult_comm (Qinv (natQ n2)) (natQ n2)).
    rewrite Hc2. rewrite Qmult_1_l. reflexivity. }
  assert (E2 : Qinv (natQ n1) * (natQ n1 * natQ n2) == natQ n2).
  { rewrite Qmult_assoc.
    rewrite (Qmult_comm (Qinv (natQ n1)) (natQ n1)).
    rewrite Hc1. rewrite Qmult_1_l. reflexivity. }
  assert (Hkey : Qinv (natQ n2) * (natQ n1 * natQ n2)
                 <= Qinv (natQ n1) * (natQ n1 * natQ n2)).
  { rewrite E1, E2. exact (qleS_imp _ _ Hle). }
  apply (qle_mul_cancel_r (Qinv (natQ n2)) (Qinv (natQ n1)) (natQ n1 * natQ n2)).
  - exact HP.
  - apply qleS_intro. exact Hkey.
Defined.

Lemma natQ_pos : forall n : nat, (1 <= n)%nat -> QltS 0 (natQ n).
Proof.
  intros n Hn. apply qltS_of_lt. unfold Qlt, natQ, inject_Z, Qnum, Qden. simpl. lia.
Defined.

Lemma natQ_inv_pos : forall n : nat, (1 <= n)%nat -> QltS 0 (Qinv (natQ n)).
Proof.
  intros n Hn. apply qltS_of_lt. apply Qinv_lt_0_compat.
  apply qltS_imp. apply natQ_pos. exact Hn.
Defined.

(* ---------------------------------------------------------------- *)
(* Section D.  Qabs case analysis and triangle toolkit                *)
(* ---------------------------------------------------------------- *)

Lemma Qeq_le_helper : forall x y : Q, Qeq x y -> (x <= y)%Q.
Proof.
  intros x y H. unfold Qle, Qeq in *. simpl in *. lia.
Defined.

Lemma QeqS_Qabs_id : forall z : Q, QleS 0 z -> QeqS (Qabs z) z.
Proof.
  intros z H. unfold QeqS.
  rewrite (proj2 (Qeq_bool_iff (Qabs z) z) (Qabs_pos z (qleS_imp 0 z H))).
  apply booleq_refl.
Defined.

Lemma QeqS_Qabs_neg : forall z : Q, QleS z 0 -> QeqS (Qabs z) (- z).
Proof.
  intros z H. unfold QeqS.
  rewrite (proj2 (Qeq_bool_iff (Qabs z) (- z)) (Qabs_neg z (qleS_imp z 0 H))).
  apply booleq_refl.
Defined.

Lemma Qabs_eq_int : forall x : Q, (0 <= x)%Q -> Qabs x = x.
Proof.
  intros x H. destruct x as [xn xd].
  unfold Qabs, Qnum, Qden. simpl.
  unfold Qle in H. simpl in H.
  rewrite Z.mul_1_r in H.
  rewrite (Z.abs_eq xn H). reflexivity.
Defined.

Lemma Qabs_neg_int : forall x : Q, (x <= 0)%Q -> Qabs x = - x.
Proof.
  intros x H. destruct x as [xn xd].
  unfold Qabs, Qnum, Qden. simpl.
  unfold Qle in H. simpl in H.
  assert (Hle : (xn <= 0)%Z) by lia.
  rewrite (Z.abs_neq xn Hle). reflexivity.
Defined.

Lemma qabs_split : forall z : Q,
  sum (prod (QleS 0 z) (QeqS (Qabs z) z))
      (prod (QleS z 0) (QeqS (Qabs z) (- z))).
Proof.
  intros [yn yd]. unfold QeqS, QleS. simpl.
  destruct (Z.leb 0 yn) eqn:E.
  - apply inl. split.
    + assert (Hq : (0 <= (yn # yd))%Q).
      { unfold Qle. simpl. rewrite Z.mul_1_r.
        exact (proj1 (Z.leb_le 0 yn) E). }
      rewrite (proj2 (Qle_bool_iff 0 (yn # yd)) Hq). apply booleq_refl.
    + assert (Habeq : (Z.abs yn # yd) == (yn # yd)).
      { unfold Qeq. simpl.
        rewrite (Z.abs_eq yn (proj1 (Z.leb_le 0 yn) E)). reflexivity. }
      rewrite (proj2 (Qeq_bool_iff (Z.abs yn # yd) (yn # yd)) Habeq).
      apply booleq_refl.
  - apply inr. split.
    + assert (Hq : (yn # yd <= 0)%Q).
      { unfold Qle. simpl.
        assert (Hlt : (yn < 0)%Z) by (apply (proj1 (Z.leb_gt 0 yn) E)).
        lia. }
      rewrite (proj2 (Qle_bool_iff (yn # yd) 0) Hq). apply booleq_refl.
    + unfold Qabs, Qeq, Qnum, Qden. simpl.
      assert (Hle : (yn <= 0)%Z) by lia.
      assert (Habs : (Z.abs yn = - yn)%Z) by (apply (Z.abs_neq yn Hle)).
      assert (Habeq : (Z.abs yn # yd) == (- (yn # yd))).
      { unfold Qeq. simpl. rewrite Habs. reflexivity. }
      rewrite (proj2 (Qeq_bool_iff (Z.abs yn # yd) (- (yn # yd))) Habeq).
      apply booleq_refl.
Defined.

Lemma qabs_eq_id : forall y : Q, QleS 0 y -> Qabs y == y.
Proof.
  intros y H. apply (Qabs_pos y (qleS_imp 0 y H)).
Defined.

Lemma qabs_eq_opp : forall y : Q, QleS y 0 -> Qabs y == - y.
Proof.
  intros y H. apply (Qabs_neg y (qleS_imp y 0 H)).
Defined.


Lemma qabs_ge_self : forall x : Q, QleS x (Qabs x).
Proof.
  intro x. destruct (Qlt_le_dec 0 x) as [Hpos | Hneg].
  - apply qleS_of_le.
    assert (Habs : Qeq (Qabs x) x)
      by (apply (Qabs_pos x); exact (Qlt_le_weak 0 x Hpos)).
    exact (Qeq_le_helper x (Qabs x) (Qeq_sym (Qabs x) x Habs)).
  - apply qleS_of_le.
    assert (Habs : Qeq (Qabs x) (- x)) by (apply (Qabs_neg x); exact Hneg).
    assert (Hx1 : (x <= - x)%Q) by lra.
    exact (Qle_trans x (- x) (Qabs x) Hx1 (Qeq_le_helper (- x) (Qabs x) (Qeq_sym (Qabs x) (- x) Habs))).
Defined.

Lemma qabs_ge_opp : forall x : Q, QleS (- x) (Qabs x).
Proof.
  intro x. destruct (Qlt_le_dec 0 x) as [Hpos | Hneg].
  - apply qleS_of_le.
    assert (Habs : Qeq (Qabs x) x)
      by (apply (Qabs_pos x); exact (Qlt_le_weak 0 x Hpos)).
    assert (Hx1 : (- x <= x)%Q) by lra.
    exact (Qle_trans (- x) x (Qabs x) Hx1 (Qeq_le_helper x (Qabs x) (Qeq_sym (Qabs x) x Habs))).
  - apply qleS_of_le.
    assert (Habs : Qeq (Qabs x) (- x)) by (apply (Qabs_neg x); exact Hneg).
    exact (Qeq_le_helper (- x) (Qabs x) (Qeq_sym (Qabs x) (- x) Habs)).
Defined.

Lemma qabs_sum4 : forall a b c d : Q,
  QleS (Qabs (a + b + c + d)) (Qabs a + Qabs b + Qabs c + Qabs d).
Proof.
  intros a b c d. pose proof (qleS_imp _ _ (Qabs_triangle_S (a + b + c) d)) as H1.
  pose proof (qleS_imp _ _ (Qabs_triangle_S (a + b) c)) as H2.
  pose proof (qleS_imp _ _ (Qabs_triangle_S a b)) as H3.
  apply qleS_intro. lra.
Defined.

Lemma qabs_mult_ge0 : forall c u : Q, QleS 0 c -> QeqS (Qabs (c * u)) (c * Qabs u).
Proof.
  intros c u Hc.
  pose proof (qleS_imp _ _ Hc) as Hc'.
  destruct (qabs_split (c * u)) as [[H1 H2]|[H1 H2]];
  destruct (qabs_split u) as [[H3 H4]|[H3 H4]];
  apply qeqS_intro.
  - pose proof (qeqS_eq_arg (Qabs (c * u)) (c * u) H2) as H2q.
    pose proof (qeqS_eq_arg (Qabs u) u H4) as H4q.
    rewrite H2q, H4q. reflexivity.
  - pose proof (qleS_imp _ _ H3) as H3'.
    pose proof (qeqS_eq_arg (Qabs u) (- u) H4) as H4q.
    assert (Hup : c * u <= 0).
    { assert (Hstep : u * c <= 0 * c).
      { apply Qmult_le_compat_r; [exact H3' | exact Hc']. }
      rewrite Qmult_0_l in Hstep.
      rewrite (Qmult_comm u c) in Hstep. exact Hstep. }
    assert (Hcu : c * u == 0).
    { pose proof (qleS_imp _ _ H1) as Ha. lra. }
    assert (Ec : c * (- u) == - (c * u)) by ring.
    pose proof (qeqS_eq_arg (Qabs (c * u)) (c * u) H2) as H2q.
    rewrite H2q, H4q, Ec, Hcu. reflexivity.
  - assert (Hge : 0 <= c * u).
    { apply Qmult_le_0_compat; apply qleS_imp; assumption. }
    assert (Hcu : c * u == 0).
    { pose proof (qleS_imp _ _ H1) as Ha. lra. }
    pose proof (qeqS_eq_arg (Qabs (c * u)) (- (c * u)) H2) as H2q.
    pose proof (qeqS_eq_arg (Qabs u) u H4) as H4q.
    rewrite H2q, H4q, Hcu. reflexivity.
  - pose proof (qeqS_eq_arg (Qabs (c * u)) (- (c * u)) H2) as H2q.
    pose proof (qeqS_eq_arg (Qabs u) (- u) H4) as H4q.
    assert (Ec : c * (- u) == - (c * u)) by ring.
    rewrite H2q, H4q, Ec. reflexivity.
Defined.



Lemma qabs_comb4_le : forall u v : Q,
  QleS (Qabs (4 * u - v)) (4 * Qabs u + Qabs v).
Proof.
  intros u v. apply qleS_of_le.
  destruct (Qlt_le_dec 0 u) as [Hup | Hun];
  destruct (Qlt_le_dec 0 v) as [Hvp | Hvn];
  destruct (Qlt_le_dec 0 (4 * u - v)) as [Hwp | Hwn].
  - rewrite (Qabs_pos u (Qlt_le_weak 0 u Hup)).
    rewrite (Qabs_pos v (Qlt_le_weak 0 v Hvp)).
    rewrite (Qabs_eq_int (4 * u - v) (Qlt_le_weak 0 (4 * u - v) Hwp)).
    lra.
  - rewrite (Qabs_pos u (Qlt_le_weak 0 u Hup)).
    rewrite (Qabs_pos v (Qlt_le_weak 0 v Hvp)).
    rewrite (Qabs_neg_int (4 * u - v) Hwn).
    lra.
  - rewrite (Qabs_pos u (Qlt_le_weak 0 u Hup)).
    rewrite (Qabs_neg_int v Hvn).
    rewrite (Qabs_eq_int (4 * u - v) (Qlt_le_weak 0 (4 * u - v) Hwp)).
    lra.
  - rewrite (Qabs_pos u (Qlt_le_weak 0 u Hup)).
    rewrite (Qabs_neg_int v Hvn).
    rewrite (Qabs_neg_int (4 * u - v) Hwn).
    lra.
  - rewrite (Qabs_neg_int u Hun).
    rewrite (Qabs_pos v (Qlt_le_weak 0 v Hvp)).
    rewrite (Qabs_eq_int (4 * u - v) (Qlt_le_weak 0 (4 * u - v) Hwp)).
    lra.
  - rewrite (Qabs_neg_int u Hun).
    rewrite (Qabs_pos v (Qlt_le_weak 0 v Hvp)).
    rewrite (Qabs_neg_int (4 * u - v) Hwn).
    lra.
  - rewrite (Qabs_neg_int u Hun).
    rewrite (Qabs_neg_int v Hvn).
    rewrite (Qabs_eq_int (4 * u - v) (Qlt_le_weak 0 (4 * u - v) Hwp)).
    lra.
  - rewrite (Qabs_neg_int u Hun).
    rewrite (Qabs_neg_int v Hvn).
    rewrite (Qabs_neg_int (4 * u - v) Hwn).
    lra.
Defined.

(* ---------------------------------------------------------------- *)
(* Section E.  qpow_nat: nat-exponent rational powers                 *)
(* ---------------------------------------------------------------- *)

Fixpoint qpow_nat (x : Q) (k : nat) : Q :=
  match k return Q with
  | 0%nat => 1
  | S k2%nat => qpow_nat x k2 * x
  end.

Lemma qpow_nat_pos : forall (x : Q), QleS 0 x -> forall k : nat, QleS 0 (qpow_nat x k).
Proof.
  intros x Hx k. induction k as [|k IH].
  - apply qleS_intro. unfold Qle. simpl. lia.
  - simpl [qpow_nat]. apply qleS_intro. apply Qmult_le_0_compat.
    + exact (qleS_imp _ _ IH).
    + exact (qleS_imp _ _ Hx).
Defined.

Lemma qpow_nat_mul : forall (x : Q) (k1 k2 : nat),
  QeqS (qpow_nat x (k1 + k2)) (qpow_nat x k1 * qpow_nat x k2).
Proof.
  intros x k1 k2. induction k2 as [|k2 IH].
  - replace (k1 + 0)%nat with k1 by lia. simpl [qpow_nat].
    apply qeqS_intro. ring.
  - replace (k1 + S k2)%nat with (S (k1 + k2))%nat by lia.
    simpl [qpow_nat]. apply qeqS_intro.
    pose proof (qeqS_imp _ _ IH) as E. rewrite E. ring.
Defined.

Lemma qpow_nat_x2 : forall (x : Q) (k : nat),
  QeqS (qpow_nat x (2*k+2)) (qpow_nat x (2*k) * (x * x)).
Proof.
  intros x k. apply qeqS_intro.
  rewrite (qeqS_imp _ _ (qpow_nat_mul x (2*k) 2)).
  simpl [qpow_nat]. ring.
Defined.

Lemma qpow_nat_x2odd : forall (x : Q) (k : nat),
  QeqS (qpow_nat x (2*k+3)) (qpow_nat x (2*k+1) * (x * x)).
Proof.
  intros x k. apply qeqS_intro.
  replace (2*k+3)%nat with ((2*k+1)+2)%nat by lia.
  rewrite (qeqS_imp _ _ (qpow_nat_mul x (2*k+1) 2)).
  simpl [qpow_nat]. ring.
Defined.

Lemma qpow_nat_x4 : forall (x : Q) (k : nat),
  QeqS (qpow_nat x (2*k+5)) (qpow_nat x (2*k+1) * (x*x*x*x)).
Proof.
  intros x k. apply qeqS_intro.
  replace (2*k+5)%nat with ((2*k+1)+4)%nat by lia.
  rewrite (qeqS_imp _ _ (qpow_nat_mul x (2*k+1) 4)).
  simpl [qpow_nat]. ring.
Defined.

(* ---------------------------------------------------------------- *)
(* Section F.  sgn: the alternating sign sequence                     *)
(* ---------------------------------------------------------------- *)

Fixpoint sgn (k : nat) : Q :=
  match k return Q with
  | 0%nat => 1
  | S k'%nat => - sgn k'
  end.

Lemma sgn_0 : QeqS (sgn 0) 1.
Proof. apply qeqS_intro. reflexivity. Defined.

Lemma sgn_1 : QeqS (sgn 1) (-1).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma sgn_S : forall k : nat, QeqS (sgn (S k)) (- sgn k).
Proof. intro k. apply qeqS_intro. reflexivity. Defined.

Lemma sgn_sS : forall k : nat, QeqS (sgn (S (S k))) (sgn k).
Proof.
  intro k. apply qeqS_intro. simpl [sgn]. apply qopp_invol.
Defined.

Lemma sgn_cases : forall k : nat, sgn k == 1 \/ sgn k == -1.
Proof.
  induction k as [|k IH].
  - left. reflexivity.
  - destruct IH as [H|H].
    + right. simpl [sgn]. rewrite H. reflexivity.
    + left. simpl [sgn]. rewrite H. reflexivity.
Defined.

Lemma sgn_double : forall k : nat, QeqS (sgn (2 * k)) 1.
Proof.
  induction k as [|k IH].
  - replace (2*0)%nat with 0%nat by lia. exact sgn_0.
  - replace (2*(S k))%nat with (S (S (2*k)))%nat by lia.
    pose proof (qeqS_imp _ _ (sgn_sS (2*k))) as E.
    pose proof (qeqS_imp _ _ IH) as E2.
    apply qeqS_intro. rewrite E. exact E2.
Defined.

Lemma sgn_odd : forall k : nat, QeqS (sgn (2*k+1)) (-1).
Proof.
  induction k as [|k IH].
  - replace (2*0+1)%nat with 1%nat by lia. exact sgn_1.
  - replace (2*(S k)+1)%nat with (S (S (2*k+1)))%nat by lia.
    pose proof (qeqS_imp _ _ (sgn_sS (2*k+1))) as E.
    pose proof (qeqS_imp _ _ IH) as E2.
    apply qeqS_intro. rewrite E. exact E2.
Defined.

(* ---------------------------------------------------------------- *)
(* Section G.  The arctan series: terms and partial sums              *)
(* ---------------------------------------------------------------- *)

Fixpoint atan_term (x : Q) (k : nat) : Q :=
  match k return Q with
  | 0%nat => x
  | S k' => (- (x * x)) * atan_term x k' * (natQ (2*k'+1) * Qinv (natQ (2*k'+3)))
  end.

Fixpoint atan_part (x : Q) (K : nat) : Q :=
  match K return Q with
  | 0%nat => atan_term x 0
  | S K' => atan_part x K' + atan_term x (S K')
  end.

Lemma qmult_pair_comp : forall a b c d : Q, Qeq a b -> Qeq c d ->
  Qeq (a * c) (b * d).
Proof.
  intros a b c d H1 H2.
  destruct a as [an ad]; destruct b as [bn bd]; destruct c as [cn cd];
    destruct d as [dn dd].
  unfold Qeq in H1, H2. simpl in H1, H2.
  unfold Qeq, Qnum, Qden, Qmult. simpl.
  assert (D0 : (Z.pos (bd * dd))%Z = (Z.pos bd * Z.pos dd)%Z) by lia.
  assert (D0' : (Z.pos (ad * cd))%Z = (Z.pos ad * Z.pos cd)%Z) by lia.
  rewrite D0, D0'.
  assert (F1 : (an * cn * (Z.pos bd * Z.pos dd))%Z
               = ((an * Z.pos bd) * (cn * Z.pos dd))%Z) by ring.
  assert (F2 : (bn * dn * (Z.pos ad * Z.pos cd))%Z
               = ((bn * Z.pos ad) * (dn * Z.pos cd))%Z) by ring.
  rewrite F1, F2, H1, H2. reflexivity.
Defined.

Lemma qmult_comp_r : forall c a b : Q, Qeq a b -> Qeq (c * a) (c * b).
Proof.
  intros c a b H. exact (qmult_pair_comp c c a b (Qeq_refl c) H).
Defined.

Lemma qinv_squeeze_aux : forall (c u z : Q) (n : nat), (1 <= n)%nat ->
  Qeq (c * (u * Qinv (natQ n)) * (natQ n * z)) (c * u * z).
Proof.
  intros c u z n Hn.
  assert (EI : Qeq (natQ n * Qinv (natQ n)) 1).
  { apply Qmult_inv_r. intros Hzz. exact (natQ_neq0 n Hn Hzz). }
  assert (EI' : Qeq (Qinv (natQ n) * natQ n) 1).
  { exact (Qeq_trans _ _ _ (Qmult_comm (Qinv (natQ n)) (natQ n)) EI). }
  apply (Qeq_trans _ (c * (u * (Qinv (natQ n) * (natQ n * z)))) _).
  - exact (Qeq_trans _ _ _
      (Qeq_sym _ _ (Qmult_assoc c (u * Qinv (natQ n)) (natQ n * z)))
      (qmult_comp_r c ((u * Qinv (natQ n)) * (natQ n * z))
         (u * (Qinv (natQ n) * (natQ n * z)))
         (Qeq_sym _ _ (Qmult_assoc u (Qinv (natQ n)) (natQ n * z))))).
  - apply (Qeq_trans _ (c * (u * ((Qinv (natQ n) * natQ n) * z))) _).
    + exact (qmult_comp_r c (u * (Qinv (natQ n) * (natQ n * z)))
               (u * ((Qinv (natQ n) * natQ n) * z))
               (qmult_comp_r u (Qinv (natQ n) * (natQ n * z))
                  ((Qinv (natQ n) * natQ n) * z)
                  (Qmult_assoc (Qinv (natQ n)) (natQ n) z))).
    + apply (Qeq_trans _ (c * (u * z)) _).
      * exact (qmult_comp_r c (u * ((Qinv (natQ n) * natQ n) * z)) (u * z)
                  (qmult_comp_r u ((Qinv (natQ n) * natQ n) * z) z
                     (Qeq_trans _ _ _
                        (qmult_pair_comp (Qinv (natQ n) * natQ n) 1 z z
                           EI' (Qeq_refl z))
                        (Qmult_1_l z)))).
      * exact (Qmult_assoc c u z).
Defined.

Lemma atan_term_form : forall (x : Q) (k : nat),
  QeqS (atan_term x k) (sgn k * qpow_nat x (2*k+1) * Qinv (natQ (2*k+1))).
Proof.
  intros x k. induction k as [|k IH].
  - replace (2*0+1)%nat with 1%nat by lia.
    apply qeqS_intro. simpl [atan_term sgn qpow_nat].
    assert (E1 : Qinv (natQ 1) == 1) by (vm_compute; reflexivity).
    rewrite E1. ring.
  - apply qeqS_intro.
    replace (2*(S k)+1)%nat with (2*k+3)%nat by lia.
    simpl [atan_term sgn].
    rewrite (qeqS_imp _ _ (qpow_nat_x2odd x k)).
    pose proof (qeqS_imp _ _ IH) as E. rewrite E.
    assert (Hn1 : (1 <= 2*k+1)%nat) by lia.
    pose proof (qinv_squeeze_aux (- (x*x)) (sgn k * qpow_nat x (2*k+1))
                  (Qinv (natQ (2*k+3))) (2*k+1) Hn1) as Aux.
    rewrite Aux.
    destruct (sgn_cases k) as [Hs|Hs]; rewrite Hs;
      replace (k + (k + 0) + 3)%nat with (2*k+3)%nat by lia;
      set (W := Qinv (natQ (2*k+3))); ring.
Defined.

Lemma qeqS_trans : forall x y z : Q, QeqS x y -> QeqS y z -> QeqS x z.
Proof.
  intros x y z H1 H2.
  exact (qeqS_intro x z (Qeq_trans _ _ _ (qeqS_imp _ _ H1) (qeqS_imp _ _ H2))).
Defined.

Lemma qleS_comp_l : forall a b : Q, QeqS a b -> QleS 0 b -> QleS 0 a.
Proof.
  intros a b H Hb.
  pose proof (qleS_imp 0 b Hb) as Hb'.
  assert (Hba : (b <= a)%Q)
    by (apply (Qeq_le_helper b a (qeqS_imp _ _ (qeqS_sym a b H)))).
  apply qleS_of_le. apply (Qle_trans 0 b a Hb' Hba).
Defined.

Lemma qleS_comp_u : forall a b : Q, QeqS a b -> QleS b 0 -> QleS a 0.
Proof.
  intros a b H Hb.
  pose proof (qleS_imp b 0 Hb) as Hb'.
  assert (Hab : (a <= b)%Q) by (apply (Qeq_le_helper a b (qeqS_imp _ _ H))).
  apply qleS_of_le. apply (Qle_trans a b 0 Hab Hb').
Defined.

Lemma qleS_opp_0 : forall u : Q, QleS 0 u -> QleS (- u) 0.
Proof.
  intros u H. apply qleS_of_le.
  pose proof (qleS_imp 0 u H) as H'.
  assert (Huo : (- u <= 0)%Q) by lra. exact Huo.
Defined.

Lemma qopp_opp : forall u : Q, Qeq (- (- u)) u.
Proof.
  intros [un ud]. unfold Qeq, Qnum, Qden, Qopp. simpl. ring.
Defined.

Lemma Qeq_Qopp_comp : forall a b : Q, Qeq a b -> Qeq (- a) (- b).
Proof.
  intros a b H.
  destruct a as [an ad]; destruct b as [bn bd].
  unfold Qeq in H. simpl in H.
  unfold Qeq, Qnum, Qden, Qopp. simpl.
  assert (K1 : (Z.opp an * Z.pos bd)%Z = (Z.opp (an * Z.pos bd))%Z) by ring.
  assert (K2 : (Z.opp bn * Z.pos ad)%Z = (Z.opp (bn * Z.pos ad))%Z) by ring.
  rewrite K1, K2, H. reflexivity.
Defined.

Lemma QeqS_Qopp_comp : forall a b : Q, QeqS a b -> QeqS (- a) (- b).
Proof.
  intros a b H. apply qeqS_intro. exact (Qeq_Qopp_comp a b (qeqS_imp _ _ H)).
Defined.

Lemma QeqS_Qabs_comp : forall a b : Q, QeqS a b -> QeqS (Qabs a) (Qabs b).
Proof.
  intros a b H.
  destruct (qabs_split a) as [[H1a H2a] | [H1a H2a]].
  - assert (H1b : QleS 0 b)
      by exact (qleS_comp_l b a (qeqS_sym a b H) H1a).
    apply (qeqS_trans (Qabs a) a (Qabs b)).
    + exact H2a.
    + apply (qeqS_trans a b (Qabs b)).
      * exact H.
      * apply qeqS_intro. exact (Qeq_sym _ _ (qabs_eq_id b H1b)).
  - assert (H1b : QleS b 0)
      by exact (qleS_comp_u b a (qeqS_sym a b H) H1a).
    apply (qeqS_trans (Qabs a) (- a) (Qabs b)).
    + exact H2a.
    + apply (qeqS_trans (- a) (- b) (Qabs b)).
      * exact (QeqS_Qopp_comp a b H).
      * apply qeqS_intro. exact (Qeq_sym _ _ (qabs_eq_opp b H1b)).
Defined.

Lemma atan_term_abs_q : forall (x : Q) (k : nat), QleS 0 x ->
  Qeq (Qabs (atan_term x k)) (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1))).
Proof.
  intros x k Hx.
  assert (HX : QleS 0 (qpow_nat x (2*k+1))) by (apply qpow_nat_pos; exact Hx).
  assert (HN : QltS 0 (Qinv (natQ (2*k+1)))) by (apply natQ_inv_pos; lia).
  assert (HP : QleS 0 (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1)))).
  { apply qleS_intro. apply Qmult_le_0_compat.
    - exact (qleS_imp _ _ HX).
    - apply Qlt_le_weak. exact (qltS_imp _ _ HN). }
  pose proof (qeqS_imp _ _ (atan_term_form x k)) as EF.
  destruct (sgn_cases k) as [Hs|Hs].
  - assert (Hv : Qeq (atan_term x k)
                   (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1)))).
    { rewrite EF, Hs, (Qmult_1_l (qpow_nat x (2*k+1))). reflexivity. }
    assert (Hv0 : QleS 0 (atan_term x k)).
    { apply (qleS_comp_l (atan_term x k)
               (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1)))
               (qeqS_intro _ _ Hv) HP). }
    exact (Qeq_trans _ _ _ (qabs_eq_id (atan_term x k) Hv0) Hv).
  - assert (Hv : Qeq (atan_term x k)
                   (- (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1))))).
    { rewrite EF, Hs.
      set (P := qpow_nat x (2*k+1)).
      set (W := Qinv (natQ (2*k+1))). ring. }
    assert (Hv0 : QleS (atan_term x k) 0).
    { apply (qleS_comp_u (atan_term x k)
               (- (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1))))
               (qeqS_intro _ _ Hv)
               (qleS_opp_0 (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1))) HP)). }
    exact (Qeq_trans _ _ _ (qabs_eq_opp (atan_term x k) Hv0)
             (Qeq_trans _ _ _
                (Qeq_Qopp_comp (atan_term x k)
                   (- (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1)))) Hv)
                (qopp_opp (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1)))))).
Defined.

Lemma atan_term_abs : forall (x : Q) (k : nat), QleS 0 x ->
  QeqS (Qabs (atan_term x k)) (qpow_nat x (2*k+1) * Qinv (natQ (2*k+1))).
Proof.
  intros x k Hx. apply qeqS_intro. exact (atan_term_abs_q x k Hx).
Defined.

Fixpoint atan_seg (x : Q) (i M : nat) : Q :=
  match M return Q with
  | 0%nat => 0
  | S M' => atan_seg x i M' + atan_term x (i + M')
  end.

Fixpoint atan_segabs (x : Q) (i M : nat) : Q :=
  match M return Q with
  | 0%nat => 0
  | S M' => atan_segabs x i M' + qpow_nat x (2*(i+M')+1) * Qinv (natQ (2*(i+M')+1))
  end.

Lemma atan_part_diff : forall (x : Q) (K M : nat),
  QeqS (atan_part x (K + M) - atan_part x K) (atan_seg x (S K) M).
Proof.
  intros x K M. induction M as [|M IH].
  - replace (K + 0)%nat with K by lia.
    apply qeqS_intro. simpl [atan_seg]. ring.
  - replace (K + S M)%nat with (S (K + M))%nat by lia.
    replace (S K + M)%nat with (S (K + M))%nat by lia.
    pose proof (qeqS_imp _ _ IH) as E.
    apply qeqS_intro.
    apply (Qeq_trans _ ((atan_part x (K + M) + atan_term x (S (K + M)))
                          - atan_part x K) _).
    + reflexivity.
    + apply (Qeq_trans _ ((atan_part x (K + M) - atan_part x K)
                            + atan_term x (S (K + M))) _).
      * ring.
      * rewrite E. reflexivity.
Defined.

Lemma atan_seg_abs_triangle : forall (x : Q) (i M : nat),
  QleS (Qabs (atan_seg x i (S M))) (Qabs (atan_seg x i M) + Qabs (atan_term x (i + M))).
Proof.
  intros x i M. simpl [atan_seg].
  apply (Qabs_triangle_S (atan_seg x i M) (atan_term x (i + M))).
Defined.

Lemma atan_seg_abs_bound : forall (x : Q) (i M : nat), QleS 0 x ->
  QleS (Qabs (atan_seg x i M)) (atan_segabs x i M).
Proof.
  intros x i M Hx. induction M as [|M IH].
  - apply qleS_intro. simpl [atan_seg atan_segabs].
    unfold Qabs, Qle. simpl. lia.
  - apply qleS_intro.
    apply (Qle_trans _ (Qabs (atan_seg x i M)
                        + Qabs (atan_term x (i + M)))).
    + exact (qleS_imp _ _ (atan_seg_abs_triangle x i M)).
    + apply (Qle_trans _ (atan_segabs x i M
                            + (qpow_nat x (2*(i+M)+1)
                                 * Qinv (natQ (2*(i+M)+1))))).
      * apply Qplus_le_compat.
        -- exact (qleS_imp _ _ IH).
        -- apply (Qeq_le_helper (Qabs (atan_term x (i + M)))
                   (qpow_nat x (2*(i+M)+1) * Qinv (natQ (2*(i+M)+1)))
                   (qeqS_imp _ _ (atan_term_abs x (i + M) Hx))).
      * change (atan_segabs x i M
                  + (qpow_nat x (2*(i+M)+1) * Qinv (natQ (2*(i+M)+1)))
                <= atan_segabs x i M
                  + (qpow_nat x (2*(i+M)+1) * Qinv (natQ (2*(i+M)+1)))).
        apply Qle_refl.
Defined.

Fixpoint gsq (x : Q) (M : nat) : Q :=
  match M return Q with
  | 0%nat => 0
  | S M' => gsq x M' + qpow_nat x (2*M')
  end.

Lemma gsq_geom : forall (x : Q) (M : nat), QeqS (gsq x M * (1 - x*x)) (1 - qpow_nat x (2*M)).
Proof.
  intros x M. induction M as [|M IH].
  - apply qeqS_intro. simpl [gsq qpow_nat]. ring.
  - pose proof (qeqS_imp _ _ IH) as E.
    pose proof (qeqS_imp _ _ (qpow_nat_x2 x M)) as X2.
    apply qeqS_intro.
    replace (2*(S M))%nat with (2*M+2)%nat by lia.
    apply (Qeq_trans _ ((gsq x M + qpow_nat x (2*M)) * (1 - x*x)) _).
    + reflexivity.
    + apply (Qeq_trans _ (gsq x M * (1 - x*x)
                            + qpow_nat x (2*M) * (1 - x*x)) _).
      * ring.
      * apply (Qeq_trans _ (1 - qpow_nat x (2*M)
                              + qpow_nat x (2*M) * (1 - x*x)) _).
        -- rewrite E. reflexivity.
        -- rewrite X2. ring.
Defined.

Lemma gsq_bound : forall (x : Q), QleS 0 x -> QltS x 1 ->
  forall M : nat, QleS (gsq x M) (Qinv (1 - x*x)).
Proof.
  intros x Hx0 Hx1 M.
  assert (Hc : QltS 0 (1 - x*x)).
  { apply qltS_of_lt.
    pose proof (qltS_imp _ _ Hx1) as H1.
    pose proof (qleS_imp _ _ Hx0) as H0.
    assert (Hx1le : QleS x 1)
      by (apply qleS_of_le; apply (Qlt_le_weak x 1 H1)).
    pose proof (qleS_imp _ _ (qle_mult_l x x 1 Hx0 Hx1le)) as Hm.
    rewrite Qmult_1_r in Hm.
    assert (Hx2 : (x * x < 1)%Q) by (apply (Qle_lt_trans (x*x) x 1 Hm H1)).
    lra. }
  apply (qle_mul_cancel_r (gsq x M) (Qinv (1 - x*x)) (1 - x*x) Hc).
  apply qleS_intro.
  pose proof (qeqS_imp _ _ (gsq_geom x M)) as E. rewrite E.
  assert (E1 : Qinv (1 - x*x) * (1 - x*x) == 1).
  { apply (Qeq_trans _ ((1 - x*x) * Qinv (1 - x*x)) _).
    - apply Qmult_comm.
    - apply Qmult_inv_r. intros Hzz.
    pose proof (qltS_imp _ _ Hc) as Hc'. rewrite Hzz in Hc'.
    exact (Qlt_irrefl 0 Hc'). }
  rewrite E1.
  assert (HX : 0 <= qpow_nat x (2*M)) by (apply qleS_imp; apply qpow_nat_pos; exact Hx0).
  lra.
Defined.

Lemma atan_segabs_dom : forall (x : Q) (i M : nat), QleS 0 x ->
  QleS (atan_segabs x i M) (qpow_nat x (2*i+1) * Qinv (natQ (2*i+1)) * gsq x M).
Proof.
  intros x i M Hx. induction M as [|M IH].
  - apply qleS_intro. simpl [atan_segabs gsq]. rewrite Qmult_0_r. apply Qle_refl.
  - simpl [atan_segabs gsq].
    assert (EP : qpow_nat x (2*(i+M)+1) == qpow_nat x (2*i+1) * qpow_nat x (2*M)).
    { replace (2*(i+M)+1)%nat with ((2*i+1)+2*M)%nat by lia.
      rewrite (qeqS_imp _ _ (qpow_nat_mul x (2*i+1) (2*M))).
      reflexivity. }
    assert (ED : QleS (Qinv (natQ (2*(i+M)+1))) (Qinv (natQ (2*i+1)))).
    { apply natQ_inv_antitone; lia. }
    apply qleS_intro.
    apply (Qle_trans _
      (qpow_nat x (2*i+1) * Qinv (natQ (2*i+1)) * gsq x M
       + qpow_nat x (2*i+1) * qpow_nat x (2*M) * Qinv (natQ (2*i+1)))).
    + apply Qplus_le_compat.
      * exact (qleS_imp _ _ IH).
      * apply qle_mult_mono_le.
        -- exact (qleS_imp _ _ (qpow_nat_pos x Hx (2*(i+M)+1))).
        -- apply (Qeq_le_helper (qpow_nat x (2*(i+M)+1))
                   (qpow_nat x (2*i+1) * qpow_nat x (2*M))
                   EP).
        -- assert (Hnz : (1 <= 2*(i+M)+1)%nat) by lia.
           exact (Qlt_le_weak 0 (Qinv (natQ (2*(i+M)+1)))
                    (qltS_imp _ _ (natQ_inv_pos (2*(i+M)+1) Hnz))).
        -- exact (qleS_imp _ _ ED).
    + assert (Egroup : qpow_nat x (2*i+1) * Qinv (natQ (2*i+1)) * (gsq x M + qpow_nat x (2*M))
                    == qpow_nat x (2*i+1) * Qinv (natQ (2*i+1)) * gsq x M
                       + qpow_nat x (2*i+1) * qpow_nat x (2*M) * Qinv (natQ (2*i+1)))
        by ring.
      rewrite <- Egroup. apply Qle_refl.
Defined.

(* ---------------------------------------------------------------- *)
(* Section H.  The alternating remainder lemma (pure-Q Cauchy form)   *)
(* ---------------------------------------------------------------- *)

Lemma qleS_comp_r : forall a b c : Q, QeqS a b -> QleS b c -> QleS a c.
Proof.
  intros a b c H Hb.
  pose proof (qleS_imp b c Hb) as Hb'.
  assert (Hab : (a <= b)%Q) by (apply (Qeq_le_helper a b (qeqS_imp _ _ H))).
  apply qleS_of_le. apply (Qle_trans a b c Hab Hb').
Defined.

Lemma atan_seg_bound : forall (x : Q) (K M : nat),
  QleS 0 x -> QltS x 1 ->
  QleS (Qabs (atan_seg x (S K) M))
       (qpow_nat x (2*K+3) * Qinv (natQ (2*K+3)) * Qinv (1 - x*x)).
Proof.
  intros x K M Hx0 Hx1.
  apply qleS_intro.
  apply (Qle_trans _ (atan_segabs x (S K) M)).
  - exact (qleS_imp _ _ (atan_seg_abs_bound x (S K) M Hx0)).
  - apply (Qle_trans _
      (qpow_nat x (2*K+3) * Qinv (natQ (2*K+3)) * gsq x M)).
    + replace (2*K+3)%nat with (2*(S K)+1)%nat by lia.
      exact (qleS_imp _ _ (atan_segabs_dom x (S K) M Hx0)).
    + apply qle_mult_l_le.
      * apply Qmult_le_0_compat.
        -- exact (qleS_imp _ _ (qpow_nat_pos x Hx0 (2*K+3))).
        -- apply Qlt_le_weak. apply qltS_imp. apply natQ_inv_pos. lia.
      * exact (qleS_imp _ _ (gsq_bound x Hx0 Hx1 M)).
Defined.

Lemma atan_remainder : forall (x : Q) (K J : nat),
  QleS 0 x -> QltS x 1 -> (K <= J)%nat ->
  QleS (Qabs (atan_part x J - atan_part x K))
       (qpow_nat x (2*K+3) * Qinv (natQ (2*K+3)) * Qinv (1 - x*x)).
Proof.
  intros x K J Hx0 Hx1 HKJ.
  assert (HJ : J = (K + (J - K))%nat) by lia.
  pose proof (qeqS_imp _ _ (atan_part_diff x K (J - K))) as Ed.
  rewrite <- HJ in Ed.
  apply (qleS_comp_r (Qabs (atan_part x J - atan_part x K))
                     (Qabs (atan_seg x (S K) (J - K)))
                     (qpow_nat x (2*K+3) * Qinv (natQ (2*K+3))
                                * Qinv (1 - x*x))).
  - exact (QeqS_Qabs_comp _ _ (qeqS_intro _ _ Ed)).
  - exact (atan_seg_bound x K (J - K) Hx0 Hx1).
Defined.

(* ---------------------------------------------------------------- *)
(* Section I.  Closed instances x = 1/2, 1/5, 1/239                   *)
(* ---------------------------------------------------------------- *)

Lemma atan_part_half_3 : QeqS (atan_part (1#2) 3) (6229#13440).
Proof. vm_compute. reflexivity. Defined.

Lemma atan_part_fifth_2 : QeqS (atan_part (1#5) 2) (9253#46875).
Proof. vm_compute. reflexivity. Defined.

Lemma atan_part_239th_1 : QeqS (atan_part (1#239) 1) (171362#40955757).
Proof. vm_compute. reflexivity. Defined.

Lemma qpos_1_5 : QleS 0 (1#5).
Proof. apply qleS_intro. unfold Qle. simpl. lia. Defined.

Lemma qlt_1_5 : QltS (1#5) 1.
Proof. apply qltS_of_lt. unfold Qlt. simpl. lia. Defined.

Lemma qpos_1_239 : QleS 0 (1#239).
Proof. apply qleS_intro. unfold Qle. simpl. lia. Defined.

Lemma qlt_1_239 : QltS (1#239) 1.
Proof. apply qltS_of_lt. unfold Qlt. simpl. lia. Defined.

(* ---------------------------------------------------------------- *)
(* Section J.  The Machin faces and the explicit Q brackets for pi    *)
(* ---------------------------------------------------------------- *)

Definition mach_err (x : Q) (K : nat) : Q :=
  qpow_nat x (2*K+3) * Qinv (natQ (2*K+3)) * Qinv (1 - x*x).

Definition pi4_part (K : nat) : Q := 4 * atan_part (1#5) K - atan_part (1#239) K.

Definition pi4_width (K : nat) : Q := 4 * mach_err (1#5) K + mach_err (1#239) K.

Definition pi4_lo (K : nat) : Q := pi4_part K - pi4_width K.

Definition pi4_hi (K : nat) : Q := pi4_part K + pi4_width K.

Definition pi_part (K : nat) : Q := 4 * pi4_part K.

Definition pi_width (K : nat) : Q := 4 * pi4_width K.

Lemma pi4_squeeze : forall (K J : nat), (K <= J)%nat ->
  QleS (Qabs (pi4_part J - pi4_part K)) (pi4_width K).
Proof.
  intros K J H.
  apply qleS_intro.
  assert (E0 : pi4_part J - pi4_part K
               == 4 * (atan_part (1#5) J - atan_part (1#5) K)
                  - (atan_part (1#239) J - atan_part (1#239) K))
    by (unfold pi4_part; ring).
  rewrite E0.
  apply (Qle_trans _ (4 * Qabs (atan_part (1#5) J - atan_part (1#5) K)
                      + Qabs (atan_part (1#239) J - atan_part (1#239) K))).
  - exact (qleS_imp _ _ (qabs_comb4_le (atan_part (1#5) J - atan_part (1#5) K)
                             (atan_part (1#239) J - atan_part (1#239) K))).
  - unfold pi4_width, mach_err.
    pose proof (qleS_imp _ _ (atan_remainder (1#5) K J qpos_1_5 qlt_1_5 H)) as HA.
    pose proof (qleS_imp _ _ (atan_remainder (1#239) K J qpos_1_239 qlt_1_239 H)) as HB.
    unfold pi4_width, mach_err. lra.
Defined.

Lemma pi4_bracket : forall (K J : nat), (K <= J)%nat ->
  prod (QleS (pi4_lo K) (pi4_part J)) (QleS (pi4_part J) (pi4_hi K)).
Proof.
  intros K J H. pose proof (pi4_squeeze K J H) as Hs.
  destruct (qabs_split (pi4_part J - pi4_part K)) as [[Hw1 Hw2]|[Hw1 Hw2]].
  - split; apply qleS_intro;
      pose proof (qleS_imp _ _ Hs) as Hs';
      pose proof (qleS_imp _ _ Hw1) as Hw1';
      rewrite (qeqS_imp _ _ Hw2) in Hs'; unfold pi4_lo, pi4_hi; lra.
  - split; apply qleS_intro;
      pose proof (qleS_imp _ _ Hs) as Hs';
      pose proof (qleS_imp _ _ Hw1) as Hw1';
      rewrite (qeqS_imp _ _ Hw2) in Hs'; unfold pi4_lo, pi4_hi; lra.
Defined.

Lemma pi_squeeze : forall (K J : nat), (K <= J)%nat ->
  QleS (Qabs (pi_part J - pi_part K)) (pi_width K).
Proof.
  intros K J H.
  assert (E0 : pi_part J - pi_part K == 4 * (pi4_part J - pi4_part K))
    by (unfold pi_part; ring).
  apply (qleS_comp_r (Qabs (pi_part J - pi_part K))
                     (4 * Qabs (pi4_part J - pi4_part K))
                     (pi_width K)).
  - apply qeqS_intro.
    pose proof (Qabs_Qmult 4 (pi4_part J - pi4_part K)) as Hm.
    rewrite E0. rewrite Hm.
    assert (E4 : Qabs 4 == 4)
      by (apply qabs_eq_id; apply qleS_of_le; (unfold Qle; simpl; lia)).
    rewrite E4. reflexivity.
  - exact (qle_mult_l 4 (Qabs (pi4_part J - pi4_part K)) (pi4_width K)
             (qleS_of_le 4 4 (Qle_refl 4))
             (pi4_squeeze K J H)).
Defined.

Lemma pi_bracket : forall (K J : nat), (K <= J)%nat ->
  prod (QleS (pi_part K - pi_width K) (pi_part J))
       (QleS (pi_part J) (pi_part K + pi_width K)).
Proof.
  intros K J H. pose proof (pi_squeeze K J H) as Hs.
  destruct (qabs_split (pi_part J - pi_part K)) as [[Hw1 Hw2]|[Hw1 Hw2]].
  - split; apply qleS_intro;
      pose proof (qleS_imp _ _ Hs) as Hs';
      pose proof (qleS_imp _ _ Hw1) as Hw1';
      rewrite (qeqS_imp _ _ Hw2) in Hs'; lra.
  - split; apply qleS_intro;
      pose proof (qleS_imp _ _ Hs) as Hs';
      pose proof (qleS_imp _ _ Hw1) as Hw1';
      rewrite (qeqS_imp _ _ Hw2) in Hs'; lra.
Defined.

Lemma pi4_width_0_val : QeqS (pi4_width 0) (455057#40955040).
Proof. apply qeqS_intro. unfold pi4_width, mach_err. vm_compute. reflexivity. Defined.

(* The three Q-level tangent-map certificates of the Machin fold chain:
   doubling of 1/5, the difference step, and the final fold to 1. *)
Lemma mach_chain_double : QeqS (((1#5) + (1#5)) * Qinv (1 - (1#5) * (1#5))) (5#12).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma mach_chain_diff : QeqS (((5#12) - (1#239)) * Qinv (1 + (5#12) * (1#239))) (1183#2873).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma mach_chain_add : QeqS (((5#12) + (1183#2873)) * Qinv (1 - (5#12) * (1183#2873))) 1.
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* ---------------------------------------------------------------- *)
(* Section K.  The formal-power-series rearrangement face:            *)
(*   merged coefficients via the geometric-segment recurrence,        *)
(*   coefficient equality by symbolic induction, and the integrated   *)
(*   equality of partial sums at every cutoff.                        *)
(* ---------------------------------------------------------------- *)

Fixpoint mcpair (a b : Q) (m : nat) {struct m} : prod Q Q :=
  match m return prod Q Q with
  | 0%nat =>
      pair (a + b) ((a + b) * (a * b) - (a + b) * (a * a + b * b))
  | S m' =>
      match mcpair a b m' with
      | pair c0 c1 =>
          pair c1 (- (a * a + b * b) * c1 - (a * a) * (b * b) * c0)
      end
  end.

Definition merge_coeff (a b : Q) (m : nat) : Q := fst (mcpair a b m).

Lemma merge_coeff_SS : forall (a b : Q) (m : nat),
  Qeq (merge_coeff a b (S (S m)))
      (- (a * a + b * b) * merge_coeff a b (S m)
         - (a * a) * (b * b) * merge_coeff a b m).
Proof.
  intros a b m. unfold merge_coeff.
  cbn [mcpair].
  destruct (mcpair a b m) as [c0 c1].
  reflexivity.
Defined.

Lemma merge_coeff_id : forall (a b : Q) (m : nat),
  QeqS (sgn m * (qpow_nat a (2*m+1) + qpow_nat b (2*m+1))) (merge_coeff a b m).
Proof.
  intros a b m.
  assert (Hpair : forall m0 : nat,
    prod (QeqS (sgn m0 * (qpow_nat a (2*m0+1) + qpow_nat b (2*m0+1))) (merge_coeff a b m0))
         (QeqS (sgn (S m0) * (qpow_nat a (2*(S m0)+1) + qpow_nat b (2*(S m0)+1)))
               (merge_coeff a b (S m0)))).
  { intro m0. induction m0 as [|m0 IH].
    - split.
      + replace (2*0+1)%nat with 1%nat by lia.
        apply qeqS_intro. cbn [sgn qpow_nat].
        unfold merge_coeff. cbn [mcpair fst]. ring.
      + replace (2*(S 0)+1)%nat with 3%nat by lia.
        apply qeqS_intro. cbn [sgn qpow_nat].
        unfold merge_coeff. cbn [mcpair fst]. ring.
    - destruct IH as [IP1 IP2]. split.
      + exact IP2.
      + apply qeqS_intro.
        replace (2*(S (S m0))+1)%nat with (2*m0+5)%nat by lia.
        rewrite (qeqS_imp _ _ (qpow_nat_x4 a m0)).
        rewrite (qeqS_imp _ _ (qpow_nat_x4 b m0)).
        rewrite (merge_coeff_SS a b m0).
        rewrite <- (qeqS_imp _ _ IP2).
        replace (2*(S m0)+1)%nat with (2*m0+3)%nat by lia.
        rewrite (qeqS_imp _ _ (qpow_nat_x2odd a m0)).
        rewrite (qeqS_imp _ _ (qpow_nat_x2odd b m0)).
        rewrite (qeqS_imp _ _ (sgn_sS m0)).
        rewrite (qeqS_imp _ _ (sgn_S m0)).
        rewrite <- (qeqS_imp _ _ IP1).
        destruct (sgn_cases m0) as [Hs|Hs]; rewrite Hs; ring. }
  destruct (Hpair m) as [Hd _]. exact Hd.
Defined.

Fixpoint merge_part (a b : Q) (K : nat) {struct K} : Q :=
  match K return Q with
  | 0%nat => merge_coeff a b 0 * Qinv (natQ 1)
  | S K' => merge_part a b K' + merge_coeff a b (S K') * Qinv (natQ (2*(S K')+1))
  end.

Lemma merge_part_id : forall (a b : Q) (K : nat),
  QeqS (atan_part a K + atan_part b K) (merge_part a b K).
Proof.
  intros a b K. induction K as [|K IH].
  - apply qeqS_intro. cbn [atan_part atan_term merge_part merge_coeff fst mcpair].
    assert (E1 : Qinv (natQ 1) == 1) by (vm_compute; reflexivity).
    rewrite E1. ring.
  - apply qeqS_intro.
    apply (Qeq_trans _ ((atan_part a K + atan_part b K)
                        + (atan_term a (S K) + atan_term b (S K))) _).
    + cbn [atan_part]. ring.
    + apply (Qeq_trans _ (merge_part a b K
                          + (atan_term a (S K) + atan_term b (S K))) _).
      * rewrite (qeqS_imp _ _ IH). ring.
      * apply (Qeq_trans _ (merge_part a b K
                            + merge_coeff a b (S K) * Qinv (natQ (2*(S K)+1))) _).
        -- rewrite (qeqS_imp _ _ (atan_term_form a (S K))).
           rewrite (qeqS_imp _ _ (atan_term_form b (S K))).
           rewrite <- (qeqS_imp _ _ (merge_coeff_id a b (S K))).
           ring.
        -- reflexivity.
Defined.

(* Print the assumption audit of the main faces of this leaf. *)
Print Assumptions atan_remainder.
Print Assumptions merge_coeff_id.
Print Assumptions merge_part_id.
Print Assumptions pi4_squeeze.
Print Assumptions pi4_bracket.
Print Assumptions pi_squeeze.
Print Assumptions pi_bracket.
