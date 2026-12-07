(* ConstructiveWorld-Set -- logarithmic-search selection over mixed-rate Q algebra. *)

(** * UpReqMixLogB: Q-layer mixed-rate algebra with gallop/bsearch selectors.

    Mission.  The [mixb_] family: Q-arithmetic lemmas ([mixb_qmult_wd_l],
      [mixb_qbernoulli]), the decidable window test [mixb_qtest], the
      selectors [mixb_gallop]/[mixb_bsearch]/[mixb_sel], the step-count
      accounts ([mixb_gallop_account], [mixb_bsearch_account],
      [mixb_sel_count], [mixb_sel_scale]), and [mixb_k_select_log], which
      turns a budget certificate into an explicit station [k] with
      [tv_rpow kappa k * TV0 < budget], carried by [sigT].

    Dependencies.  Stdlib [QArith.Qring], [QArith.Qabs], [ZArith], [Lia],
      [Lqa]; modules [S01_BaseRing] through [S15_TailFEPUp],
      [UpTVDoeblin], [UpReqIterGeomRate] of this development.

    References.  This development, UpReqMixLogB.v; baseline module in
      ConstructiveWorld-Main, statement names carried over verbatim.

    Constructivity.  Definitions transparent; [Qed] closes only
      proposition-valued bridges.  The baseline monotonicity definition
      over the proposition sort is carried in expanded inline form at its
      four statement sites, so no statement face carries that sort; order
      predicates ride the decidable [Qle_bool]/[QltT] carriers.
      Extraction gives [Obj.magic] = 0; [coqchk] reports [Axioms: none].

    Build.  [coqc -native-compiler no -q -Q . "" UpReqMixLogB.v]; artifact
      starts with [436f7121 000160bc]. *)

From Stdlib Require Import QArith.Qring.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpTVDoeblin.
Require Import UpReqIterGeomRate.

Local Open Scope Q_scope.

(* ============================================================ *)
(* Part 0: Q/nat ring-arithmetic small lemmas                   *)
(* ============================================================ *)

Lemma mixb_q_12_pos : 0 < (1 # 2).
Proof. unfold Qlt. cbn. lia. Qed.

Lemma mixb_q_12_lt : (1 # 2) < 1.
Proof. unfold Qlt. cbn. lia. Qed.

Lemma mixb_q_2_pos : 0 < 2.
Proof. unfold Qlt. cbn. lia. Qed.

Lemma mixb_qle_0_1 : 0 <= 1.
Proof. unfold Qle. cbn. lia. Qed.

(* a <= b gives 0 <= b - a *)
Lemma mixb_qle_sub : forall a b : Q, a <= b -> 0 <= b - a.
Proof. intros a b H. lra. Qed.

(* order flip under negation, by linear arithmetic in the unit context *)
Lemma mixb_qle_opp : forall u v : Q, u <= v -> - v <= - u.
Proof. intros u v H. lra. Qed.

(* symmetry of Qeq, restated here so the file is insensitive to the exact export shape of S01/S02 *)
Lemma mixb_qeq_sym : forall x y : Q, x == y -> y == x.
Proof. intros x y H. unfold Qeq in *. cbn [Qnum Qden] in *. lia. Qed.

Lemma mixb_qeq_trans : forall x y z : Q, x == y -> y == z -> x == z.
Proof. intros x y z H1 H2. transitivity y. assumption. assumption. Qed.

(* 0 <= D gives A - D <= A *)
Lemma mixb_qsub_le_self : forall A D : Q, 0 <= D -> A - D <= A.
Proof. intros A D HD. lra. Qed.

(* right substitution of Qeq under <=, as a generic ring bridge; no bare rewrite *)
Lemma mixb_qle_eq_r : forall a b c : Q, b == c -> a <= b -> a <= c.
Proof.
  intros a b c Hbc Hab. apply (Qle_trans a b c).
  - exact Hab.
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. exact Hbc.
Qed.

Lemma mixb_qle_eq_l : forall a b c : Q, a == b -> b <= c -> a <= c.
Proof.
  intros a b c Hab Hbc. apply (Qle_trans a b c).
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. exact Hab.
  - exact Hbc.
Qed.

(* left multiplication preserves <=; restated here because stdlib Qmult_le_compat_l is not in scope *)
Lemma mixb_qmult_le_l : forall a x y : Q, x <= y -> 0 <= a -> a * x <= a * y.
Proof.
  intros a x y Hxy Ha.
  apply (Qle_trans (a * x) (x * a)).
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
  - apply (Qle_trans (x * a) (y * a)).
    + exact (Qmult_le_compat_r x y a Hxy Ha).
    + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
Qed.

(* right addition preserves Qeq, via Qplus_le_compat both ways plus antisymmetry *)
Lemma mixb_qplus_wd_r : forall a x y : Q, x == y -> a + x == a + y.
Proof.
  intros a x y H. apply Qle_antisym.
  - apply (Qplus_le_compat a a x y).
    + apply Qle_refl.
    + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. exact H.
  - apply (Qplus_le_compat a a y x).
    + apply Qle_refl.
    + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. apply mixb_qeq_sym. exact H.
Qed.

(* well-definedness of multiplication under Qeq; the proof splits on the sign of a and normalises each monomial by ring on the Qeq face *)
Lemma mixb_qmult_wd_l : forall a x y : Q, x == y -> a * x == a * y.
Proof.
  intros a x y Hxy.
  assert (Hx : x <= y) by (apply QleT'_to_Qle; apply qeq_le; apply qeq_imp_qeqT; exact Hxy).
  assert (Hy : y <= x) by (apply QleT'_to_Qle; apply qeq_le; apply qeq_imp_qeqT; apply mixb_qeq_sym; exact Hxy).
  destruct (Qle_bool 0 a) eqn:Ea0.
  - pose proof (proj1 (Qle_bool_iff 0 a) Ea0) as Ha0.
    apply Qle_antisym.
    + apply (Qle_trans (a * x) (x * a)).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
      * apply (Qle_trans (x * a) (y * a)).
        -- exact (Qmult_le_compat_r x y a Hx Ha0).
        -- apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
    + apply (Qle_trans (a * y) (y * a)).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
      * apply (Qle_trans (y * a) (x * a)).
        -- exact (Qmult_le_compat_r y x a Hy Ha0).
        -- apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
  - assert (Hn0 : ~ (0 <= a)).
    { intro Hc. assert (Ht : Qle_bool 0 a = true)
        by exact (proj2 (Qle_bool_iff 0 a) Hc).
      congruence. }
    assert (Ha0 : a <= 0) by lra.
    assert (H0a : 0 <= 0 - a) by lra.
    apply Qle_antisym.
    + apply (Qle_trans (a * x) ((- (x * (0 - a)))%Q)).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
      * apply (Qle_trans (- (x * (0 - a))) (- (y * (0 - a)))).
        -- exact (mixb_qle_opp (y * (0 - a)) (x * (0 - a))
                    (Qmult_le_compat_r y x (0 - a) Hy H0a)).
        -- apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
    + apply (Qle_trans (a * y) ((- (y * (0 - a)))%Q)).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
      * apply (Qle_trans (- (y * (0 - a))) (- (x * (0 - a)))).
        -- exact (mixb_qle_opp (x * (0 - a)) (y * (0 - a))
                    (Qmult_le_compat_r x y (0 - a) Hx H0a)).
        -- apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
Qed.

Lemma mixb_qmult_wd_r : forall a x y : Q, x == y -> x * a == y * a.
Proof.
  intros a x y Hxy.
  assert (Hx : x <= y) by (apply QleT'_to_Qle; apply qeq_le; apply qeq_imp_qeqT; exact Hxy).
  assert (Hy : y <= x) by (apply QleT'_to_Qle; apply qeq_le; apply qeq_imp_qeqT; apply mixb_qeq_sym; exact Hxy).
  destruct (Qle_bool 0 a) eqn:Ea0.
  - pose proof (proj1 (Qle_bool_iff 0 a) Ea0) as Ha0.
    apply Qle_antisym.
    + exact (Qmult_le_compat_r x y a Hx Ha0).
    + exact (Qmult_le_compat_r y x a Hy Ha0).
  - assert (Hn0 : ~ (0 <= a)).
    { intro Hc. assert (Ht : Qle_bool 0 a = true)
        by exact (proj2 (Qle_bool_iff 0 a) Hc).
      congruence. }
    assert (Ha0 : a <= 0) by lra.
    assert (H0a : 0 <= 0 - a) by lra.
    apply Qle_antisym.
    + apply (Qle_trans (x * a) ((- (x * (0 - a)))%Q)).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
      * apply (Qle_trans (- (x * (0 - a))) (- (y * (0 - a)))).
        -- exact (mixb_qle_opp (y * (0 - a)) (x * (0 - a))
                    (Qmult_le_compat_r y x (0 - a) Hy H0a)).
        -- apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
    + apply (Qle_trans (y * a) ((- (y * (0 - a)))%Q)).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
      * apply (Qle_trans (- (y * (0 - a))) (- (x * (0 - a)))).
        -- exact (mixb_qle_opp (x * (0 - a)) (y * (0 - a))
                    (Qmult_le_compat_r x y (0 - a) Hx H0a)).
        -- apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
Qed.

(* right substitution of Qeq preserves multiplication under <= *)
Lemma mixb_qmult_le_wd_r : forall a x y : Q, x == y -> 0 <= a -> a * x <= a * y.
Proof.
  intros a x y Hxy Ha.
  apply (Qle_trans (a * x) (x * a)).
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
  - apply (Qle_trans (x * a) (y * a)).
    + apply (Qmult_le_compat_r x y a).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. exact Hxy.
      * exact Ha.
    + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
Qed.

(* 0 <= a and 0 <= b give 0 <= a*b *)
Lemma mixb_qmult_ge0 : forall a b : Q, 0 <= a -> 0 <= b -> 0 <= a * b.
Proof.
  intros a b Ha Hb.
  apply (Qle_trans 0 (0 * b) (a * b)).
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. apply mixb_qeq_sym. apply Qmult_0_l.
  - exact (Qmult_le_compat_r 0 a b Ha Hb).
Qed.

(* bridge identity: v * z^-1 * z == v whenever 0 < z *)
Lemma mixb_qmul_inv_cancel : forall v z : Q, 0 < z -> v * Qinv z * z == v.
Proof.
  intros v z Hz.
  assert (Hne : ~ (z == 0)).
  { intro He. apply (Qlt_not_eq 0 z Hz). apply mixb_qeq_sym. exact He. }
  assert (Hinv : (z * Qinv z)%Q == 1) by (apply Qmult_inv_r; exact Hne).
  apply (mixb_qeq_trans (v * Qinv z * z) (v * (z * Qinv z))).
  - ring.
  - apply (mixb_qeq_trans (v * (z * Qinv z)) (v * 1)).
    + apply (mixb_qmult_wd_l v (z * Qinv z) 1 Hinv).
    + apply Qmult_1_r.
Qed.

(* strict halving: 0 < x gives x * 1/2 < x *)
Lemma mixb_qhalf_lt : forall x : Q, 0 < x -> x * (1 # 2) < x.
Proof.
  intros x Hx.
  assert (Heq : (x * (1 # 2) * 2)%Q == x%Q) by field.
  lra.
Qed.

(* positivity of powers of 2 *)
Lemma mixb_pow2_pos : forall m : nat, (1 <= 2 ^ m)%nat.
Proof.
  intro m. induction m as [| m IH].
  - cbn [Nat.pow]. lia.
  - cbn [Nat.pow]. lia.
Qed.

(* 1 <= u gives d <= u*d, for the width account; avoids a nonlinear certificate *)
Lemma mixb_le_mul_l : forall u d : nat, (1 <= u -> d <= u * d)%nat.
Proof.
  intros u d Hu.
  assert (H1 : (d * 1 <= d * u)%nat)
    by (apply (Nat.mul_le_mono_l 1 u d); exact Hu).
  replace (d * 1)%nat with d%nat in H1 by lia.
  replace (d * u)%nat with (u * d)%nat in H1 by lia.
  exact H1.
Qed.

(* div2 shift: div2(2*lo+x) = lo + div2 x *)
Lemma mixb_div2_shift : forall lo x : nat,
  (Nat.div2 (2 * lo + x) = lo + Nat.div2 x)%nat.
Proof.
  intros lo x. induction lo as [| lo IH].
  - replace (2 * 0 + x)%nat with (x)%nat by lia. rewrite Nat.div2_div. lia.
  - replace (2 * Datatypes.S lo + x)%nat with (Datatypes.S (Datatypes.S (2 * lo + x)))%nat by lia.
    cbn [Nat.div2]. rewrite IH. reflexivity.
Qed.

Lemma mixb_div2_le : forall d A : nat, (d <= 2 * A -> Nat.div2 d <= A)%nat.
Proof.
  intros d A H. rewrite Nat.div2_div.
  apply (Nat.div_le_upper_bound d 2%nat A); lia.
Qed.

Lemma mixb_div2_split : forall d A : nat, (d <= 2 * A -> d - Nat.div2 d <= A)%nat.
Proof.
  intros d A H.
  pose proof (Nat.div_mod d 2) as Hdm.
  pose proof (Nat.mod_upper_bound d 2) as Hm2.
  assert (H2 : (2 <> 0)%nat) by lia.
  pose proof (Hdm H2) as Hdm2. pose proof (Hm2 H2) as Hm2'.
  pose proof (mixb_div2_le d A H) as Hq.
  rewrite Nat.div2_div in Hq.
  rewrite Nat.div2_div.
  lia.
Qed.

(* ============================================================ *)
(* Part 1: Q core -- power accounts, a Q-Bernoulli restatement,  *)
(*   window test and its monotonicity                            *)
(* ============================================================ *)

Lemma mixb_qpow_nonneg : forall (q : Q) (m : nat), 0 <= q -> 0 <= igr_qpow q m.
Proof.
  intros q m Hq. induction m as [| m IH].
  - replace (igr_qpow q 0) with 1%Q by reflexivity. apply mixb_qle_0_1.
  - cbn [igr_qpow]. exact (mixb_qmult_ge0 q (igr_qpow q m) Hq IH).
Qed.

Lemma mixb_qpow_pos : forall (q : Q) (m : nat), 0 < q -> 0 < igr_qpow q m.
Proof.
  intros q m Hq. induction m as [| m IH].
  - replace (igr_qpow q 0) with 1%Q by reflexivity. unfold Qlt. cbn. lia.
  - cbn [igr_qpow]. exact (Qmult_lt_0_compat q (igr_qpow q m) Hq IH).
Qed.

(* exponent ceiling: q <= 1 gives q^m <= 1 *)
Lemma mixb_qpow_le_one : forall (q : Q) (m : nat),
  0 <= q -> q <= 1 -> igr_qpow q m <= 1.
Proof.
  intros q m Hq0 Hq1. induction m as [| m IH].
  - replace (igr_qpow q 0) with 1%Q by reflexivity. apply Qle_refl.
  - cbn [igr_qpow].
    apply (Qle_trans _ (1 * igr_qpow q m)%Q).
    + apply (Qmult_le_compat_r q 1 (igr_qpow q m)).
      * exact Hq1.
      * apply mixb_qpow_nonneg. exact Hq0.
    + apply (mixb_qle_eq_l (1 * igr_qpow q m) (igr_qpow q m) 1).
      * ring.
      * exact IH.
Qed.

(* one-step power decrease: q^(S m) <= q^m *)
Lemma mixb_qpow_dec : forall (q : Q) (m : nat),
  0 <= q -> q <= 1 -> igr_qpow q (Datatypes.S m) <= igr_qpow q m.
Proof.
  intros q m Hq0 Hq1. cbn [igr_qpow].
  apply (Qle_trans _ (1 * igr_qpow q m)%Q).
  - apply (Qmult_le_compat_r q 1 (igr_qpow q m)).
    + exact Hq1.
    + apply mixb_qpow_nonneg. exact Hq0.
  - apply (mixb_qle_eq_l (1 * igr_qpow q m) (igr_qpow q m) (igr_qpow q m)).
    + ring.
    + apply Qle_refl.
Qed.

(* general power decrease (j <= j'): q^j' <= q^j *)
Lemma mixb_qpow_dec_le : forall (q : Q) (j j' : nat),
  0 <= q -> q <= 1 -> (j <= j')%nat -> igr_qpow q j' <= igr_qpow q j.
Proof.
  intros q j j' Hq0 Hq1 Hle. induction Hle as [| j' Hle IH].
  - apply Qle_refl.
  - apply (Qle_trans _ (igr_qpow q j')).
    + apply (mixb_qpow_dec q j'); assumption.
    + exact IH.
Qed.

(* Q-Bernoulli restated for this file: q^(S m) * (1 + m*(1-q)) <= 1 whenever 0 < q <= 1, a pure Q-ring computation *)
Lemma mixb_qbernoulli : forall (q : Q) (m : nat),
  0 < q -> q <= 1 ->
  igr_qpow q (Datatypes.S m) * (1 + (Z.of_nat m # 1) * (1 - q)) <= 1.
Proof.
  intros q m Hq0 Hq1. induction m as [| m IH].
  - cbn [igr_qpow].
    assert (HZ : (Z.of_nat 0 # 1)%Q <= 0) by (unfold Qle; cbn; lia).
    assert (HZq : ((Z.of_nat 0 # 1) * (1 - q))%Q <= 0).
    { assert (Hq1le : 0 <= 1 - q) by exact (mixb_qle_sub q 1 Hq1).
      pose proof (Qmult_le_compat_r (Z.of_nat 0 # 1) 0 (1 - q) HZ Hq1le) as HH.
      assert (Hr0 : (0 * (1 - q))%Q == 0) by ring.
      rewrite Hr0 in HH. exact HH. }
    assert (HXle : (1 + (Z.of_nat 0 # 1) * (1 - q))%Q <= 1%Q).
    { apply (Qle_trans _ (1 + 0 * (1 - q))%Q).
      - apply (Qplus_le_compat 1 1 ((Z.of_nat 0 # 1) * (1 - q)) (0 * (1 - q))).
        + exact HZq.
        + apply (Qle_trans ((Z.of_nat 0 # 1) * (1 - q)) 0 (0 * (1 - q))).
          * exact HZq.
          * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. apply mixb_qeq_sym. apply Qmult_0_l.
      - assert (H1r : (1 + 0 * (1 - q))%Q == 1%Q) by ring.
        apply (mixb_qle_eq_l (1 + 0 * (1 - q)) 1 1 H1r).
        apply Qle_refl. }
    apply (Qle_trans _ (q * (1 + (Z.of_nat 0 # 1) * (1 - q)))%Q).
    + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
    + apply (Qle_trans _ (q * 1)%Q).
      * apply (mixb_qmult_le_l q (1 + (Z.of_nat 0 # 1) * (1 - q)) 1 HXle
                 (Qlt_le_weak 0 q Hq0)).
      * apply (mixb_qle_eq_l (q * 1) q 1).
        -- ring.
        -- exact Hq1.
  - cbn [igr_qpow].
    pose proof (mixb_qle_sub q 1 Hq1) as Hsq.
    assert (Hmpos : 0 <= (Z.of_nat (Datatypes.S m) # 1)).
    { unfold Qle. cbn. lia. }
    assert (Hm1 : (Z.of_nat (Datatypes.S m) # 1)%Q == ((Z.of_nat m # 1) + 1)%Q)
      by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; lia).
    assert (HA0 : 0 <= (Z.of_nat (Datatypes.S m) # 1) * (1 - q))
      by exact (mixb_qmult_ge0 (Z.of_nat (Datatypes.S m) # 1) (1 - q) Hmpos Hsq).
    assert (HAq : (Z.of_nat (Datatypes.S m) # 1) * (1 - q) * q
                  <= (Z.of_nat (Datatypes.S m) # 1) * (1 - q)).
    { apply (mixb_qle_eq_r ((Z.of_nat (Datatypes.S m) # 1) * (1 - q) * q)
               ((Z.of_nat (Datatypes.S m) # 1) * (1 - q) * 1)
               ((Z.of_nat (Datatypes.S m) # 1) * (1 - q))).
      - ring.
      - exact (mixb_qmult_le_l ((Z.of_nat (Datatypes.S m) # 1) * (1 - q)) q 1
                 Hq1 HA0). }
    assert (Hm1wd : (Z.of_nat (Datatypes.S m) # 1) * (1 - q)
                    == ((Z.of_nat m # 1) + 1) * (1 - q))
      by exact (mixb_qmult_wd_r (1 - q) (Z.of_nat (Datatypes.S m) # 1)
                  ((Z.of_nat m # 1) + 1)%Q Hm1).
    (* Hstep: q*(1+(m+1)s) = q+(m+1)s*q <= q+(m+1)s = 1+m*s with s := 1-q *)
    assert (Hstep : q * (1 + (Z.of_nat (Datatypes.S m) # 1) * (1 - q))
                    <= 1 + (Z.of_nat m # 1) * (1 - q)).
    { apply (Qle_trans _ (q + (Z.of_nat (Datatypes.S m) # 1) * (1 - q) * q)%Q).
      - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
      - apply (Qle_trans _ (q + (Z.of_nat (Datatypes.S m) # 1) * (1 - q))%Q).
        + apply (Qplus_le_compat q q
                   ((Z.of_nat (Datatypes.S m) # 1) * (1 - q) * q)
                   ((Z.of_nat (Datatypes.S m) # 1) * (1 - q))).
          * apply Qle_refl.
          * exact HAq.
        + apply (mixb_qle_eq_l (q + (Z.of_nat (Datatypes.S m) # 1) * (1 - q))
                   (q + ((Z.of_nat m # 1) + 1) * (1 - q))%Q
                   (1 + (Z.of_nat m # 1) * (1 - q))%Q).
          * apply (mixb_qplus_wd_r q
                     ((Z.of_nat (Datatypes.S m) # 1) * (1 - q))
                     (((Z.of_nat m # 1) + 1) * (1 - q)) Hm1wd).
          * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
    apply (Qle_trans _ ((q * (1 + (Z.of_nat (Datatypes.S m) # 1) * (1 - q)))
                          * (q * igr_qpow q m))%Q).
    + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
    + apply (Qle_trans _ ((1 + (Z.of_nat m # 1) * (1 - q)) * (q * igr_qpow q m))%Q).
      * exact (Qmult_le_compat_r
                 (q * (1 + (Z.of_nat (Datatypes.S m) # 1) * (1 - q)))
                 (1 + (Z.of_nat m # 1) * (1 - q)) (q * igr_qpow q m) Hstep
                 (mixb_qmult_ge0 q (igr_qpow q m) (Qlt_le_weak 0 q Hq0)
                    (mixb_qpow_nonneg q m (Qlt_le_weak 0 q Hq0)))).
      * cbn [igr_qpow] in IH.
        apply (mixb_qle_eq_l ((1 + (Z.of_nat m # 1) * (1 - q)) * (q * igr_qpow q m))
                 (q * igr_qpow q m * (1 + (Z.of_nat m # 1) * (1 - q)))%Q 1).
        -- ring.
        -- exact IH.
Qed.

(* decidable window test: kappa0^m * v <= b0, guarded by Qle_bool *)
Definition mixb_qtest (kappa0 v b0 : Q) (m : nat) : bool :=
  Qle_bool (Qmult (igr_qpow kappa0 m) v) b0.

(* monotonicity of the test (upward closed on the passing set); the
   premise is carried in expanded inline form at every statement site *)

Lemma mixb_qtest_mono : forall kappa0 v b0 : Q,
  0 < kappa0 -> kappa0 <= 1 -> 0 <= v ->
  forall j j' : nat, (j <= j')%nat ->
    mixb_qtest kappa0 v b0 j = true -> mixb_qtest kappa0 v b0 j' = true.
Proof.
  intros kappa0 v b0 Hk0 Hk1 Hv0 j j' Hjj Hj.
  unfold mixb_qtest in *. apply (proj2 (Qle_bool_iff _ _)).
  apply (Qle_trans _ (igr_qpow kappa0 j * v)%Q).
  - apply (Qmult_le_compat_r (igr_qpow kappa0 j') (igr_qpow kappa0 j) v).
    + apply (mixb_qpow_dec_le kappa0 j j');
        [lra | exact Hk1 | exact Hjj].
    + exact Hv0.
  - exact (proj1 (Qle_bool_iff _ _) Hj).
Qed.

(* window hit account: v <= K*(1-kappa0)*b0 with K >= 1 gives test(K) = true, by solving the Q-Bernoulli bound for K *)
Lemma mixb_window_test_true : forall (kappa0 v b0 : Q) (K : nat),
  0 < kappa0 -> kappa0 < 1 -> 0 <= v -> 0 < b0 -> (1 <= K)%nat ->
  Qle v ((Z.of_nat K # 1) * ((1 - kappa0) * b0)) ->
  mixb_qtest kappa0 v b0 K = true.
Proof.
  intros kappa0 v b0 K Hk0 Hk1 Hv0 Hb0 HK1 Hwin.
  destruct K as [| m]; [lia |].
  unfold mixb_qtest. apply (proj2 (Qle_bool_iff _ _)).
  pose proof (mixb_qbernoulli kappa0 m Hk0 (Qlt_le_weak kappa0 1 Hk1)) as Hbern.
  pose proof (mixb_qpow_nonneg kappa0 (Datatypes.S m) (Qlt_le_weak 0 kappa0 Hk0)) as Hpn.
  assert (Hb0nn : 0 <= b0) by exact (Qlt_le_weak 0 b0 Hb0).
  assert (Hbr : (Z.of_nat (Datatypes.S m) # 1) * (1 - kappa0)
                <= 1 + (Z.of_nat m # 1) * (1 - kappa0)).
  { assert (Hs : (Z.of_nat (Datatypes.S m) # 1)%Q == (1 + (Z.of_nat m # 1))%Q)
      by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; lia).
    apply (Qle_trans _ ((1 + (Z.of_nat m # 1)) * (1 - kappa0))).
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
      exact (mixb_qmult_wd_r (1 - kappa0) (Z.of_nat (Datatypes.S m) # 1)
               (1 + (Z.of_nat m # 1)) Hs).
    - apply (Qle_trans _ (1 * (1 - kappa0)
                            + (Z.of_nat m # 1) * (1 - kappa0))).
      + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
      + apply (Qplus_le_compat (1 * (1 - kappa0)) 1
                 ((Z.of_nat m # 1) * (1 - kappa0)) ((Z.of_nat m # 1) * (1 - kappa0))).
        * apply (mixb_qle_eq_l (1 * (1 - kappa0)) (1 - kappa0) 1).
          -- ring.
          -- lra.
        * apply Qle_refl. }
  apply (Qle_trans _ (igr_qpow kappa0 (Datatypes.S m)
                        * ((Z.of_nat (Datatypes.S m) # 1) * ((1 - kappa0) * b0)))%Q).
  - exact (mixb_qmult_le_l (igr_qpow kappa0 (Datatypes.S m)) v
             ((Z.of_nat (Datatypes.S m) # 1) * ((1 - kappa0) * b0)) Hwin Hpn).
  - apply (Qle_trans _ ((igr_qpow kappa0 (Datatypes.S m)
                            * (1 + (Z.of_nat m # 1) * (1 - kappa0))) * b0)%Q).
    + apply (Qle_trans _ (igr_qpow kappa0 (Datatypes.S m)
                             * ((1 + (Z.of_nat m # 1) * (1 - kappa0)) * b0))%Q).
      * apply (mixb_qmult_le_l (igr_qpow kappa0 (Datatypes.S m))
                  ((Z.of_nat (Datatypes.S m) # 1) * ((1 - kappa0) * b0))
                  ((1 + (Z.of_nat m # 1) * (1 - kappa0)) * b0)).
        -- apply (mixb_qle_eq_l ((Z.of_nat (Datatypes.S m) # 1)
                                    * ((1 - kappa0) * b0))
                    ((Z.of_nat (Datatypes.S m) # 1) * (1 - kappa0) * b0)
                    ((1 + (Z.of_nat m # 1) * (1 - kappa0)) * b0)).
           ** ring.
           ** exact (Qmult_le_compat_r
                       ((Z.of_nat (Datatypes.S m) # 1) * (1 - kappa0))
                       (1 + (Z.of_nat m # 1) * (1 - kappa0)) b0 Hbr Hb0nn).
        -- exact Hpn.
      * apply (mixb_qle_eq_l (igr_qpow kappa0 (Datatypes.S m)
                                   * ((1 + (Z.of_nat m # 1) * (1 - kappa0)) * b0))
                 ((igr_qpow kappa0 (Datatypes.S m)
                     * (1 + (Z.of_nat m # 1) * (1 - kappa0))) * b0)
                 ((igr_qpow kappa0 (Datatypes.S m)
                     * (1 + (Z.of_nat m # 1) * (1 - kappa0))) * b0)).
        -- ring.
        -- apply Qle_refl.
    + apply (Qle_trans _ (1 * b0)%Q).
      * exact (Qmult_le_compat_r (igr_qpow kappa0 (Datatypes.S m)
                     * (1 + (Z.of_nat m # 1) * (1 - kappa0))) 1 b0 Hbern Hb0nn).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
Qed.

(* ============================================================ *)
(* Part 2: search core -- galloping plus interval bisection      *)
(*   (all total, transparent); each layer spends at most one     *)
(*   test application per unit of fuel.                          *)
(* ============================================================ *)

Fixpoint mixb_gallop (test : nat -> bool) (f lo hi : nat) : ((nat * nat) * nat)%type :=
  match f with
  | Datatypes.O => ((lo, hi), 0%nat)
  | Datatypes.S f' =>
      if test hi
      then ((lo, hi), 1%nat)
      else let r := mixb_gallop test f' hi (hi + 2 * (hi - lo))%nat in
           ((fst (fst r), snd (fst r)), Datatypes.S (snd r))
  end.

Fixpoint mixb_bsearch (test : nat -> bool) (f lo hi : nat) : (nat * nat)%type :=
  match f with
  | Datatypes.O => (hi, 0%nat)
  | Datatypes.S f' =>
      if Nat.ltb lo (Nat.div2 (lo + hi)%nat)
      then (if test (Nat.div2 (lo + hi)%nat)
            then let r1 := mixb_bsearch test f' lo (Nat.div2 (lo + hi)%nat) in
                 (fst r1, Datatypes.S (snd r1))
            else let r2 := mixb_bsearch test f' (Nat.div2 (lo + hi)%nat) hi in
                 (fst r2, Datatypes.S (snd r2)))
      else (hi, 1%nat)
  end.

Definition mixb_sel (test : nat -> bool) (f1 f2 : nat) : (nat * nat)%type :=
  let g := mixb_gallop test f1 0%nat 1%nat in
  let b := mixb_bsearch test f2 (fst (fst g)) (snd (fst g)) in
  (fst b, (snd g + snd b)%nat).

(* hardening helpers: one-step unfolding frozen as equations plus a composition bridge, so later proofs never rely on raw cbn *)
Lemma mixb_gallop_S : forall (test : nat -> bool) (f lo hi : nat),
  mixb_gallop test (Datatypes.S f) lo hi =
  (if test hi
   then ((lo, hi), 1%nat)
   else (let r := mixb_gallop test f hi (hi + 2 * (hi - lo))%nat in
         ((fst (fst r), snd (fst r)), Datatypes.S (snd r)))).
Proof. intros test f lo hi.
  exact (eq_refl (if test hi
                  then ((lo, hi), 1%nat)
                  else (let r := mixb_gallop test f hi (hi + 2 * (hi - lo))%nat in
                        ((fst (fst r), snd (fst r)), Datatypes.S (snd r))))).
Qed.

Lemma mixb_bsearch_S : forall (test : nat -> bool) (f lo hi : nat),
  mixb_bsearch test (Datatypes.S f) lo hi =
  (if Nat.ltb lo (Nat.div2 (lo + hi)%nat)
   then (if test (Nat.div2 (lo + hi)%nat)
         then (let r1 := mixb_bsearch test f lo (Nat.div2 (lo + hi)%nat) in
               (fst r1, Datatypes.S (snd r1)))
         else (let r2 := mixb_bsearch test f (Nat.div2 (lo + hi)%nat) hi in
               (fst r2, Datatypes.S (snd r2))))
   else (hi, 1%nat)).
Proof. intros test f lo hi.
  exact (eq_refl (if Nat.ltb lo (Nat.div2 (lo + hi)%nat)
                  then (if test (Nat.div2 (lo + hi)%nat)
                        then (let r1 := mixb_bsearch test f lo (Nat.div2 (lo + hi)%nat) in
                              (fst r1, Datatypes.S (snd r1)))
                        else (let r2 := mixb_bsearch test f (Nat.div2 (lo + hi)%nat) hi in
                              (fst r2, Datatypes.S (snd r2))))
                  else (hi, 1%nat))).
Qed.

Lemma mixb_sel_eq : forall (test : nat -> bool) (f1 f2 l h c1 r c2 : nat),
  mixb_gallop test f1 0%nat 1%nat = ((l, h), c1) ->
  mixb_bsearch test f2 l h = (r, c2) ->
  mixb_sel test f1 f2 = (r, (c1 + c2)%nat).
Proof.
  intros test f1 f2 l h c1 r c2 Eg Eb.
  unfold mixb_sel. rewrite Eg. cbv zeta. cbn [fst snd]. rewrite Eb. cbv zeta.
  cbn [fst snd]. reflexivity.
Qed.

(* structural count: the number of predicate evaluations is at most the fuel; the load-bearing half of the magnitude theorem *)
Lemma mixb_gallop_c_le : forall (test : nat -> bool) (f lo hi : nat),
  (snd (mixb_gallop test f lo hi) <= f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - cbn [mixb_gallop fst snd]. lia.
  - cbn [mixb_gallop]. destruct (test hi).
    + cbn [fst snd]. lia.
    + cbv zeta. cbn [fst snd].
      specialize (IH hi (hi + 2 * (hi - lo))%nat). cbn [fst snd] in IH. lia.
Qed.

Lemma mixb_bsearch_c_le : forall (test : nat -> bool) (f lo hi : nat),
  (snd (mixb_bsearch test f lo hi) <= Datatypes.S f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - cbn [mixb_bsearch fst snd]. lia.
  - cbn [mixb_bsearch]. destruct (Nat.ltb lo (Nat.div2 (lo + hi)%nat)).
    + destruct (test (Nat.div2 (lo + hi)%nat)).
      * cbv zeta. cbn [fst snd].
        specialize (IH lo (Nat.div2 (lo + hi)%nat)). cbn [fst snd] in IH. lia.
      * cbv zeta. cbn [fst snd].
        specialize (IH (Nat.div2 (lo + hi)%nat) hi). cbn [fst snd] in IH. lia.
    + cbn [fst snd]. lia.
Qed.

(* magnitude theorem, counting half: comparisons <= S(f1+f2), the structural upper bound of 2*log2(K)+O(1) *)
Theorem mixb_sel_count : forall (test : nat -> bool) (f1 f2 : nat),
  (snd (mixb_sel test f1 f2) <= Datatypes.S (f1 + f2))%nat.
Proof.
  intros test f1 f2.
  destruct (mixb_gallop test f1 0%nat 1%nat) as [[l h] c1] eqn:Eg.
  destruct (mixb_bsearch test f2 l h) as [r c2] eqn:Eb.
  pose proof (mixb_gallop_c_le test f1 0%nat 1%nat) as H1.
  rewrite Eg in H1. cbn [fst snd] in H1.
  pose proof (mixb_bsearch_c_le test f2 l h) as H2.
  rewrite Eb in H2. cbn [fst snd] in H2.
  assert (Hs : mixb_sel test f1 f2 = (r, (c1 + c2)%nat))
    by exact (mixb_sel_eq test f1 f2 l h c1 r c2 Eg Eb).
  rewrite Hs. cbn [snd]. lia.
Qed.

(* ============================================================ *)
(* Part 3: search accounts -- reliability, minimality, magnitude *)
(*   (the three-account shape reused from the geometric-rate     *)
(*   module, with the monotonicity premise carried in expanded   *)
(*   inline form)                                                *)
(* ============================================================ *)

(* gallop width account: the final pair spans at most 2^(S f) times the initial width *)
Lemma mixb_gallop_width_le : forall (test : nat -> bool) (f lo hi l h c : nat),
  (lo < hi ->
  mixb_gallop test (Datatypes.S f) lo hi = ((l, h), c) ->
  h - l <= 2 ^ (Datatypes.S f) * (hi - lo))%nat.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi l h c Hlt Heq.
  - rewrite mixb_gallop_S in Heq. destruct (test hi) eqn:Ehi.
    + injection Heq; intros; subst. cbn [Nat.pow]. lia.
    + cbn [mixb_gallop] in Heq. cbv zeta in Heq. cbn [fst snd] in Heq.
      injection Heq; intros; subst. cbn [Nat.pow]. lia.
  - rewrite mixb_gallop_S in Heq. destruct (test hi) eqn:Ehi.
    + injection Heq; intros; subst. apply mixb_le_mul_l.
      apply mixb_pow2_pos.
    + destruct (mixb_gallop test (Datatypes.S f) hi (hi + 2 * (hi - lo))%nat)
        as [[l2 h2] c2] eqn:Eg2.
      cbv zeta in Heq. cbn [fst snd] in Heq.
      injection Heq; intros; subst.
      assert (Hlt2 : (hi < hi + 2 * (hi - lo))%nat) by lia.
      pose proof (IH hi (hi + 2 * (hi - lo))%nat l h c2 Hlt2 Eg2) as IHc.
      replace (hi + 2 * (hi - lo) - hi)%nat with (2 * (hi - lo))%nat in IHc
        by lia.
      cbn [Nat.pow] in IHc. cbn [Nat.pow].
      assert (Hb : (2 * (2 * 2 ^ f) * (hi - lo)
                    = (2 * 2 ^ f) * (2 * (hi - lo)))%nat) by lia.
      rewrite Hb. exact IHc.
Qed.

(* gallop reliability and minimality account: whenever k is reachable, k <= hi+(hi-lo)*2^f, the final pair brackets the passing segment; the fail-fallback branch is covered by reachability plus monotonicity, the benign overshoot of a total gallop *)
Lemma mixb_gallop_account : forall (test : nat -> bool) (f k lo hi l h c : nat),
  (forall j j' : nat, (j <= j')%nat -> test j = true -> test j' = true) -> (lo < hi)%nat -> test lo = false ->
  test k = true -> (forall j : nat, (j < k)%nat -> test j = false) ->
  (k <= hi + (hi - lo) * 2 ^ f)%nat ->
  mixb_gallop test (Datatypes.S f) lo hi = ((l, h), c) ->
  (l < h /\ test h = true /\ test l = false /\ c <= Datatypes.S f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros k lo hi l h c
    Hmono Hlt Hlo Htk Hmin Hreach Heq.
  - cbn [Nat.pow] in Hreach.
    rewrite mixb_gallop_S in Heq. destruct (test hi) eqn:Ehi.
    + injection Heq; intros; subst.
      split; [lia |]. split; [exact Ehi |]. split; [exact Hlo | lia].
    + cbn [mixb_gallop] in Heq. cbv zeta in Heq. cbn [fst snd] in Heq.
      injection Heq as Hl Hh Hc.
      assert (Hkhi : (hi < k)%nat).
      { destruct (Nat.le_gt_cases k hi) as [Hkle | Hkgt].
        - exfalso. rewrite (Hmono k hi Hkle Htk) in Ehi. discriminate Ehi.
        - exact Hkgt. }
      rewrite <- Hl, <- Hh, <- Hc.
      split; [lia |].
      split.
      * apply (Hmono k (hi + 2 * (hi - lo))%nat); [lia | exact Htk].
      * split; [exact Ehi | lia].
  - rewrite mixb_gallop_S in Heq. destruct (test hi) eqn:Ehi.
    + injection Heq; intros; subst.
      split; [lia |]. split; [exact Ehi |]. split; [exact Hlo | lia].
    + destruct (mixb_gallop test (Datatypes.S f) hi (hi + 2 * (hi - lo))%nat)
        as [[l2 h2] c2] eqn:Eg2.
      cbv zeta in Heq. cbn [fst snd] in Heq.
      injection Heq as Hl Hh Hc.
      assert (Hlt2 : (hi < hi + 2 * (hi - lo))%nat) by lia.
      assert (Hr2 : (k <= (hi + 2 * (hi - lo))
                       + ((hi + 2 * (hi - lo)) - hi) * 2 ^ f)%nat).
      { replace (2 ^ Datatypes.S f)%nat with (2 * 2 ^ f)%nat in Hreach
          by (cbn [Nat.pow]; lia).
        lia. }
      pose proof (IH k hi (hi + 2 * (hi - lo))%nat l2 h2 c2
                    Hmono Hlt2 Ehi Htk Hmin Hr2 Eg2) as Hacc.
      rewrite <- Hl, <- Hh, <- Hc.
      destruct Hacc as [H1 [H2 [H3 H4]]].
      split; [exact H1 |]. split; [exact H2 |]. split; [exact H3 | lia].
Qed.

(* bisection reliability and minimality account: with test lo=false, test hi=true and width <= 2^fuel, the answer is exactly the minimal passing station k; bracketing of k follows from monotonicity and minimality *)
Lemma mixb_bsearch_account : forall (test : nat -> bool) (f k lo hi r c : nat),
  (forall j j' : nat, (j <= j')%nat -> test j = true -> test j' = true) -> (lo < hi)%nat -> test lo = false -> test hi = true ->
  test k = true -> (forall j : nat, (j < k)%nat -> test j = false) ->
  (hi - lo <= 2 ^ f)%nat ->
  mixb_bsearch test f lo hi = (r, c) ->
  (r = k /\ c <= Datatypes.S f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros k lo hi r c
    Hmono Hlt Hlo Hhi Htk Hmin Hw Heq.
  - assert (Hklo : (lo < k)%nat).
    { destruct (Nat.le_gt_cases k lo) as [Hc | Hc].
      - exfalso. rewrite (Hmono k lo Hc Htk) in Hlo. discriminate Hlo.
      - exact Hc. }
    assert (Hkhi : (k <= hi)%nat).
    { destruct (Nat.le_gt_cases k hi) as [Hc | Hc].
      - exact Hc.
      - exfalso. rewrite (Hmin hi Hc) in Hhi. discriminate Hhi. }
    cbn [Nat.pow] in Hw. cbn [mixb_bsearch] in Heq.
    injection Heq; intros; subst.
    split; [lia | lia].
  - assert (Hklo : (lo < k)%nat).
    { destruct (Nat.le_gt_cases k lo) as [Hc | Hc].
      - exfalso. rewrite (Hmono k lo Hc Htk) in Hlo. discriminate Hlo.
      - exact Hc. }
    assert (Hkhi : (k <= hi)%nat).
    { destruct (Nat.le_gt_cases k hi) as [Hc | Hc].
      - exact Hc.
      - exfalso. rewrite (Hmin hi Hc) in Hhi. discriminate Hhi. }
    assert (H2 : (2 <> 0)%nat) by lia.
    pose proof (Nat.div_mod (lo + hi)%nat 2%nat H2) as Hdm.
    pose proof (Nat.mod_upper_bound (lo + hi)%nat 2%nat H2) as Hm.
    rewrite mixb_bsearch_S in Heq.
    destruct (Nat.ltb lo (Nat.div2 (lo + hi)%nat)) eqn:Eltb.
    + assert (Hmidlo : (lo < Nat.div2 (lo + hi)%nat)%nat)
        by (apply Nat.ltb_lt; exact Eltb).
      assert (Hmidhi : (Nat.div2 (lo + hi)%nat < hi)%nat).
      { rewrite Nat.div2_div. lia. }
      assert (Hwd : (hi - lo <= 2 * 2 ^ f)%nat).
      { replace (2 ^ Datatypes.S f)%nat with (2 * 2 ^ f)%nat in Hw
          by (cbn [Nat.pow]; lia).
        lia. }
      destruct (test (Nat.div2 (lo + hi)%nat)) eqn:Emid.
      * assert (Hkmid : (k <= Nat.div2 (lo + hi)%nat)%nat).
        { destruct (Nat.le_gt_cases k (Nat.div2 (lo + hi)%nat)) as [Hc | Hc].
          - exact Hc.
          - exfalso. rewrite (Hmin (Nat.div2 (lo + hi)%nat) Hc) in Emid.
            discriminate Emid. }
        assert (Hw2 : (Nat.div2 (lo + hi)%nat - lo <= 2 ^ f)%nat).
        { assert (Hsh : (Nat.div2 (lo + hi)%nat = lo + Nat.div2 (hi - lo)%nat)%nat).
          { replace (lo + hi)%nat with (2 * lo + (hi - lo))%nat by lia.
            apply mixb_div2_shift. }
          rewrite Hsh.
          replace (lo + Nat.div2 (hi - lo) - lo)%nat
            with (Nat.div2 (hi - lo))%nat by lia.
          apply mixb_div2_le. exact Hwd. }
        destruct (mixb_bsearch test f lo (Nat.div2 (lo + hi)%nat))
          as [r1 c1] eqn:E1.
        cbv zeta in Heq. cbn [fst snd] in Heq.
        injection Heq as Eqr Eqc.
        destruct (IH k lo (Nat.div2 (lo + hi)%nat) r1 c1
                    Hmono Hmidlo Hlo Emid Htk Hmin Hw2 E1) as [Hr1 Hc1].
        rewrite <- Eqr, <- Eqc.
        split; [exact Hr1 | lia].
      * assert (Hmidk : (Nat.div2 (lo + hi)%nat < k)%nat).
        { destruct (Nat.le_gt_cases k (Nat.div2 (lo + hi)%nat)) as [Hc | Hc].
          - exfalso. rewrite (Hmono k (Nat.div2 (lo + hi)%nat) Hc Htk) in Emid.
            discriminate Emid.
          - exact Hc. }
        assert (Hw2 : (hi - Nat.div2 (lo + hi)%nat <= 2 ^ f)%nat).
        { assert (Hsh : (Nat.div2 (lo + hi)%nat = lo + Nat.div2 (hi - lo)%nat)%nat).
          { replace (lo + hi)%nat with (2 * lo + (hi - lo))%nat by lia.
            apply mixb_div2_shift. }
          rewrite Hsh.
          replace (hi - (lo + Nat.div2 (hi - lo)))%nat
            with ((hi - lo) - Nat.div2 (hi - lo))%nat by lia.
          apply mixb_div2_split. exact Hwd. }
        destruct (mixb_bsearch test f (Nat.div2 (lo + hi)%nat) hi)
          as [r2 c2] eqn:E2.
        cbv zeta in Heq. cbn [fst snd] in Heq.
        injection Heq as Eqr Eqc.
        destruct (IH k (Nat.div2 (lo + hi)%nat) hi r2 c2
                    Hmono Hmidhi Emid Hhi Htk Hmin Hw2 E2) as [Hr2 Hc2].
        rewrite <- Eqr, <- Eqc.
        split; [exact Hr2 | lia].
    + assert (Hmle : (Nat.div2 (lo + hi)%nat <= lo)%nat)
        by (apply Nat.ltb_ge; exact Eltb).
      rewrite Nat.div2_div in Hmle.
      assert (Hheq : (hi = lo + 1)%nat) by lia.
      cbn [fst snd] in Heq. injection Heq; intros; subst.
      split; [lia | lia].
Qed.

(* magnitude theorem (machine-stated nat upper bound): with fuel two-phase S(S(log2 K)), the selector returns exactly the minimal passing station of the decidable test, and the number of predicate evaluations is at most 2*log2(K)+5 *)
Theorem mixb_sel_scale : forall (test : nat -> bool) (K k r c : nat),
  (forall j j' : nat, (j <= j')%nat -> test j = true -> test j' = true) -> test 0%nat = false ->
  test k = true -> (forall j : nat, (j < k)%nat -> test j = false) ->
  (1 <= k -> k <= K -> 2 <= K ->
  mixb_sel test (Datatypes.S (Datatypes.S (Nat.log2 K)))
           (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  r = k /\ c <= 2 * (Nat.log2 K) + 5)%nat.
Proof.
  intros test K k r c Hmono H0 Htk Hmin Hk1 HkK HK2 Hsel.
  pose proof (Nat.log2_spec K) as Hspec.
  assert (HK0 : (0 < K)%nat) by lia.
  specialize (Hspec HK0).
  assert (Hlt01 : (0 < 1)%nat) by exact (Nat.lt_0_succ 0).
  destruct (mixb_gallop test (Datatypes.S (Datatypes.S (Nat.log2 K))) 0%nat 1%nat)
    as [[l h] c1] eqn:Eg.
  destruct (mixb_bsearch test (Datatypes.S (Datatypes.S (Nat.log2 K))) l h)
    as [r2 c2] eqn:Eb.
  assert (Hselc : mixb_sel test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r2, (c1 + c2)%nat))
    by exact (mixb_sel_eq test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                (Datatypes.S (Datatypes.S (Nat.log2 K))) l h c1 r2 c2 Eg Eb).
  rewrite Hselc in Hsel. injection Hsel; intros; subst.
  assert (Hreach : (k <= 1 + (1 - 0) * 2 ^ (Datatypes.S (Nat.log2 K)))%nat).
  { replace (2 ^ Datatypes.S (Nat.log2 K))%nat
      with (2 * 2 ^ Nat.log2 K)%nat by (cbn [Nat.pow]; lia).
    destruct Hspec as [_ Hup]. cbn [Nat.pow] in Hup. lia. }
  pose proof (mixb_gallop_account test (Datatypes.S (Nat.log2 K)) k 0%nat 1%nat
                l h c1 Hmono Hlt01 H0 Htk Hmin Hreach Eg) as Hgl.
  destruct Hgl as [Hgl1 [Hgl2 [Hgl3 Hgl4]]].
  pose proof (mixb_gallop_width_le test (Datatypes.S (Nat.log2 K)) 0%nat 1%nat
                l h c1 Hlt01 Eg) as Hwd.
  replace (1 - 0)%nat with 1%nat in Hwd by lia.
  replace (2 ^ Datatypes.S (Datatypes.S (Nat.log2 K)) * 1)%nat
    with (2 ^ Datatypes.S (Datatypes.S (Nat.log2 K)))%nat in Hwd by lia.
  pose proof (mixb_bsearch_account test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                k l h r c2 Hmono Hgl1 Hgl3 Hgl2 Htk Hmin Hwd Eb) as Hbs.
  destruct Hbs as [Hbs1 Hbs2].
  split; [exact Hbs1 | lia].
Qed.

(* ============================================================ *)
(* Part 4: Real reduction shell -- const bridges, mu extraction, *)
(*   power bridge, window, return chain                          *)
(* ============================================================ *)

(* strict downward const-const drill: real_lt(const a)(const b) gives Qlt a b *)
Lemma mixb_const_lt_to_Qlt : forall a b : Q,
  real_lt (real_const a) (real_const b) -> Qlt a b.
Proof.
  intros a b Hlt. destruct Hlt as [eps [Heps [N HN]]].
  apply QltT_to_Qlt in Heps.
  specialize (HN N (NatLe_lift N N (Nat.le_refl N))).
  apply QltT_to_Qlt in HN.
  cbn [projT1 real_const] in HN.
  lra.
Qed.

(* const-const lift: Qlt a b gives real_lt(const a)(const b) *)
Lemma mixb_Qlt_const_lt : forall a b : Q,
  Qlt a b -> real_lt (real_const a) (real_const b).
Proof.
  intros a b Hlt.
  exists ((b - a) * (1 # 2))%Q. split.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat (b - a) (1 # 2)).
    + exact (proj1 (Qlt_minus_iff a b) Hlt).
    + exact mixb_q_12_pos.
  - exists 0%nat. intros n _. cbn [projT1 real_const].
    apply Qlt_to_QltT. apply mixb_qhalf_lt.
    exact (proj1 (Qlt_minus_iff a b) Hlt).
Qed.

(* const preserves order: Qle gives real_le, on either disjunct *)
Lemma mixb_qle_const_le : forall a b : Q,
  Qle a b -> real_le (real_const a) (real_const b).
Proof.
  intros a b H.
  assert (Eab : Qle_bool a b = true) by exact (proj2 (Qle_bool_iff a b) H).
  unfold real_le. destruct (Qle_bool b a) eqn:Eb.
  - right. intros eps Heps. exists 0%nat. intros n _. cbn [projT1 real_const].
    apply Qlt_to_QltT. apply QltT_to_Qlt in Heps.
    pose proof (proj1 (Qle_bool_iff b a) Eb) as Hba.
    apply (Qabs_case (a - b) (fun x => Qlt x eps)).
    + intro Hx0. assert (Hq : (Qabs (a - b))%Q == (a - b)%Q)
        by (apply Qabs_pos; exact Hx0). lra.
    + intro Hx0. assert (Hq : (Qabs (a - b))%Q == (- (a - b))%Q)
        by (apply Qabs_neg; exact Hx0). lra.
  - left. apply mixb_Qlt_const_lt.
    assert (Hn : ~ (b <= a)).
    { intro Hc. assert (Ht : Qle_bool b a = true)
        by exact (proj2 (Qle_bool_iff b a) Hc).
      congruence. }
    assert (Hab : a <= b) by exact (proj1 (Qle_bool_iff a b) Eab).
    lra.
Qed.

(* const identity drill: real_eq(const a)(const b) gives a == b, by contradiction on the two decidable order branches *)
Lemma mixb_const_eq_to_Qeq : forall a b : Q,
  real_eq (real_const a) (real_const b) -> a == b.
Proof.
  intros a b He.
  destruct (Qeq_dec a b) as [Heq | Hneq].
  - exact Heq.
  - exfalso.
    destruct (Qle_bool a b) eqn:Eab.
    + pose proof (proj1 (Qle_bool_iff a b) Eab) as Hab.
      assert (Hlt : Qlt a b).
      { destruct (Qle_lt_or_eq a b Hab) as [Hx | Hx];
          [exact Hx | exfalso; apply Hneq; exact Hx]. }
      pose proof (He (b - a)%Q
                    (Qlt_to_QltT 0 (b - a) (proj1 (Qlt_minus_iff a b) Hlt))) as HN.
      destruct HN as [N HN]. specialize (HN N (NatLe_lift N N (Nat.le_refl N))).
      cbn [projT1 real_const] in HN. apply QltT_to_Qlt in HN.
      apply (Qabs_case (a - b) (fun x => False)).
      * intro Hx0. assert (Hq : (Qabs (a - b))%Q == (a - b)%Q)
          by (apply Qabs_pos; exact Hx0).
        assert (Ha0 : a - b <= 0) by lra.
        lra.
      * intro Hx0. assert (Hq : (Qabs (a - b))%Q == (- (a - b))%Q)
          by (apply Qabs_neg; exact Hx0).
        lra.
    + assert (Hba : Qlt b a).
      { assert (Hn : ~ (a <= b)).
        { intro Hc. assert (Ht : Qle_bool a b = true)
            by exact (proj2 (Qle_bool_iff a b) Hc).
          congruence. }
        lra. }
      pose proof (He (a - b)%Q
                    (Qlt_to_QltT 0 (a - b) (proj1 (Qlt_minus_iff b a) Hba))) as HN.
      destruct HN as [N HN]. specialize (HN N (NatLe_lift N N (Nat.le_refl N))).
      cbn [projT1 real_const] in HN. apply QltT_to_Qlt in HN.
      apply (Qabs_case (a - b) (fun x => False)).
      * intro Hx0. assert (Hq : (Qabs (a - b))%Q == (a - b)%Q)
          by (apply Qabs_pos; exact Hx0).
        lra.
      * intro Hx0. assert (Hq : (Qabs (a - b))%Q == (- (a - b))%Q)
          by (apply Qabs_neg; exact Hx0).
        assert (Hab0 : 0 <= a - b) by lra.
        lra.
Qed.

(* const order drill: real_le(const a)(const b) gives Qle a b *)
Lemma mixb_const_le_to_Qle : forall a b : Q,
  real_le (real_const a) (real_const b) -> Qle a b.
Proof.
  intros a b H. unfold real_le in H. destruct H as [Hlt | Heq].
  - apply Qlt_le_weak. exact (mixb_const_lt_to_Qlt a b Hlt).
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. exact (mixb_const_eq_to_Qeq a b Heq).
Qed.

(* const distribution: const(a*b) == const a * const b, in the zero-difference reading of real_eq *)
Lemma mixb_const_mult : forall a b : Q,
  real_eq (real_const (a * b)) (real_mult (real_const a) (real_const b)).
Proof.
  intros a b. apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
  cbn [projT1 real_const real_mult] in *. ring.
Qed.

(* const power identity: tv_rpow(const q) m == const(igr_qpow q m), the power-form normalisation bridge *)
Lemma mixb_const_rpow_eq : forall (q : Q) (m : nat),
  real_eq (tv_rpow (real_const q) m) (real_const (igr_qpow q m)).
Proof.
  intros q m. induction m as [| m IH].
  - apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
    cbn [tv_rpow igr_qpow projT1 real_one real_const] in *. ring.
  - cbn [tv_rpow igr_qpow].
    apply (real_eq_trans _ (real_mult (real_const q) (real_const (igr_qpow q m)))).
    + apply (RealSetoid.real_eq_mult_compat (real_const q) (tv_rpow (real_const q) m)
               (real_const q) (real_const (igr_qpow q m))
               (real_eq_refl _) IH).
    + apply (real_eq_sym _ _). exact (mixb_const_mult q (igr_qpow q m)).
Qed.

Lemma mixb_zero_const_eq : real_eq real_zero (real_const 0).
Proof.
  apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
  cbn [projT1 real_zero real_const] in *. ring.
Qed.

(* positivity of powers, by one Real-side induction on tv_rpow *)
Lemma mixb_rpow_pos : forall (a : Real) (k : nat),
  real_lt real_zero a -> real_lt real_zero (tv_rpow a k).
Proof.
  intros a k Ha. induction k as [| k IH].
  - cbn [tv_rpow]. exact real_lt_zero_one.
  - cbn [tv_rpow]. exact (real_mult_pos_compat a (tv_rpow a k) Ha IH).
Qed.

(* power base change: with both sides positive and x <= y, the powers stay ordered *)
Lemma mixb_rpow_le : forall (x y : Real) (k : nat),
  real_lt real_zero x -> real_le x y -> real_lt real_zero y ->
  real_le (tv_rpow x k) (tv_rpow y k).
Proof.
  intros x y k Hx0 Hxy Hy0. induction k as [| k IH].
  - apply (RealSetoid.real_eq_le). apply (real_eq_refl real_one).
  - cbn [tv_rpow].
    apply (real_le_trans _ (real_mult y (tv_rpow x k))).
    + apply (real_le_mult_compat x y (tv_rpow x k) (mixb_rpow_pos x k Hx0) Hxy).
    + apply (real_le_trans _ (real_mult (tv_rpow x k) y)).
      * apply (RealSetoid.real_eq_le). exact (real_mult_comm y (tv_rpow x k)).
      * apply (real_le_trans _ (real_mult (tv_rpow y k) y)).
        -- apply (real_le_mult_compat (tv_rpow x k) (tv_rpow y k) y Hy0 IH).
        -- apply (RealSetoid.real_eq_le). exact (real_mult_comm (tv_rpow y k) y).
Qed.

(* mu extraction: mu := min(eps/2, 1/2), on the two Qle_bool branches, transparent and computable *)
Definition mixb_mu (eps : Q) : Q :=
  if Qle_bool (eps * (1 # 2)) (1 # 2) then eps * (1 # 2) else (1 # 2).

Lemma mixb_mu_pos : forall eps : Q, 0 < eps -> 0 < mixb_mu eps.
Proof.
  intros eps Heps. unfold mixb_mu.
  destruct (Qle_bool (eps * (1 # 2)) (1 # 2)).
  - apply (Qmult_lt_0_compat eps (1 # 2)); [exact Heps | exact mixb_q_12_pos].
  - exact mixb_q_12_pos.
Qed.

Lemma mixb_mu_le_half : forall eps : Q, mixb_mu eps <= (1 # 2).
Proof.
  intro eps. unfold mixb_mu.
  destruct (Qle_bool (eps * (1 # 2)) (1 # 2)) eqn:Eb.
  - exact (proj1 (Qle_bool_iff (eps * (1 # 2)) (1 # 2)) Eb).
  - apply Qle_refl.
Qed.

Lemma mixb_mu_le : forall eps : Q, mixb_mu eps <= eps * (1 # 2).
Proof.
  intro eps. unfold mixb_mu.
  destruct (Qle_bool (eps * (1 # 2)) (1 # 2)) eqn:EB.
  - apply Qle_refl.
  - assert (Hn : ~ (eps * (1 # 2) <= (1 # 2))).
    { intro Hc. assert (Ht : Qle_bool (eps * (1 # 2)) (1 # 2) = true)
        by exact (proj2 (Qle_bool_iff (eps * (1 # 2)) (1 # 2)) Hc).
      congruence. }
    lra.
Qed.

(* range account for kappa0 := 1 - mu on both branches *)
Lemma mixb_kappa0_pos : forall eps : Q, 0 < eps -> 0 < 1 - mixb_mu eps.
Proof.
  intros eps Heps.
  apply (proj1 (Qlt_minus_iff (mixb_mu eps) 1)).
  apply (Qle_lt_trans (mixb_mu eps) (1 # 2) 1).
  - apply mixb_mu_le_half.
  - exact mixb_q_12_lt.
Qed.

Lemma mixb_kappa0_lt_one : forall eps : Q, 0 < eps -> 1 - mixb_mu eps < 1.
Proof.
  intros eps Heps.
  apply (proj2 (Qlt_minus_iff (1 - mixb_mu eps) 1)).
  pose proof (mixb_mu_pos eps Heps). lra.
Qed.

(* kappa0 extraction bridge: the sigT certificate of real_lt kappa 1 gives real_lt kappa (const kappa0) with gap := mu *)
Lemma mixb_kappa0_bridge : forall (kappa : Real) (eps : Q) (N : nat),
  QltT 0 eps ->
  (forall n : nat, NatLe N n -> QltT eps (projT1 real_one n - projT1 kappa n)) ->
  real_lt kappa (real_const (1 - mixb_mu eps)).
Proof.
  intros kappa eps N Heps HN.
  exists (mixb_mu eps). split.
  - apply Qlt_to_QltT. exact (mixb_mu_pos eps (QltT_to_Qlt 0 eps Heps)).
  - exists N. intros n Hn.
    specialize (HN n Hn). apply QltT_to_Qlt in HN.
    cbn [projT1 real_one] in HN.
    cbn [projT1 real_const].
    apply Qlt_to_QltT.
    pose proof (mixb_mu_le eps) as Hmle.
    pose proof (mixb_mu_pos eps (QltT_to_Qlt 0 eps Heps)) as Hmpos.
    lra.
Qed.

(* b0 := eps_b/2 extraction bridge: a certificate of real_lt 0 budget gives real_lt (const b0) budget *)
Lemma mixb_b0_bridge : forall (budget : Real) (eps : Q) (N : nat),
  QltT 0 eps ->
  (forall n : nat, NatLe N n -> QltT eps (projT1 budget n - projT1 real_zero n)) ->
  real_lt (real_const (eps * (1 # 2))) budget.
Proof.
  intros budget eps N Heps HN.
  exists (eps * (1 # 2))%Q. split.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat eps (1 # 2)).
    + exact (QltT_to_Qlt 0 eps Heps).
    + exact mixb_q_12_pos.
  - exists N. intros n Hn. specialize (HN n Hn).
    cbn [projT1 real_zero] in HN.
    cbn [projT1 real_const].
    apply Qlt_to_QltT. apply QltT_to_Qlt in HN.
    lra.
Qed.

(* 0 <= TV0' bridge: TV0 nonnegative with an upper-bound certificate makes the certified value nonnegative *)
Lemma mixb_v_nonneg : forall (TV0 : Real) (v : Q),
  real_le real_zero TV0 -> real_le TV0 (real_const v) -> 0 <= v.
Proof.
  intros TV0 v Ha Hc. apply (mixb_const_le_to_Qle 0 v).
  apply (real_le_trans (real_const 0) real_zero (real_const v)).
  - apply (RealSetoid.real_eq_le). exact mixb_zero_const_eq.
  - apply (real_le_trans real_zero TV0 (real_const v) Ha Hc).
Qed.

Lemma mixb_qpos_const_lt : forall q : Q, 0 < q -> real_lt real_zero (real_const q).
Proof.
  intros q Hq. exists (q * (1 # 2))%Q. split.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat q (1 # 2)); [exact Hq | exact mixb_q_12_pos].
  - exists 0%nat. intros n _. cbn [projT1 real_const real_zero].
    apply Qlt_to_QltT. lra.
Qed.

(* Q predicate lift: test(k)=true gives real_le(tv_rpow(const kappa0) k * const v) (const b0) *)
Lemma mixb_qpow_test_le : forall (kappa0 v b0 : Q) (k : nat),
  Qle (igr_qpow kappa0 k * v) b0 ->
  real_le (real_mult (tv_rpow (real_const kappa0) k) (real_const v)) (real_const b0).
Proof.
  intros kappa0 v b0 k H.
  apply (real_le_trans _ (real_const (igr_qpow kappa0 k * v))).
  - apply (RealSetoid.real_eq_le).
    apply (real_eq_trans _ (real_mult (real_const (igr_qpow kappa0 k))
                             (real_const v))).
    + apply (RealSetoid.real_eq_mult_compat (tv_rpow (real_const kappa0) k)
               (real_const v) (real_const (igr_qpow kappa0 k)) (real_const v)
               (mixb_const_rpow_eq kappa0 k) (real_eq_refl _)).
    + apply (real_eq_sym _ _). exact (mixb_const_mult (igr_qpow kappa0 k) v).
  - apply mixb_qle_const_le. exact H.
Qed.

(* return chain: test(k)=true at the Q layer gives kappa^k * TV0 < budget strictly at the Real layer *)
Lemma mixb_real_chain : forall (kappa TV0 budget : Real) (kappa0 v b0 : Q) (k : nat),
  real_lt real_zero kappa -> real_le kappa (real_const kappa0) ->
  real_lt real_zero (real_const kappa0) ->
  real_le real_zero TV0 -> real_le TV0 (real_const v) ->
  real_lt (real_const b0) budget ->
  mixb_qtest kappa0 v b0 k = true ->
  real_lt (real_mult (tv_rpow kappa k) TV0) budget.
Proof.
  intros kappa TV0 budget kappa0 v b0 k Hk1 Hk0le Hc0pos Ha Htv Hbb Htest.
  assert (HQ : Qle (igr_qpow kappa0 k * v) b0).
  { unfold mixb_qtest in Htest. exact (proj1 (Qle_bool_iff _ _) Htest). }
  assert (Hstep1 : real_le (real_mult (tv_rpow kappa k) TV0)
                     (real_mult (tv_rpow (real_const kappa0) k) TV0)).
  { apply (real_le_mult_compat_weak (tv_rpow kappa k) (tv_rpow (real_const kappa0) k) TV0 Ha).
    apply (mixb_rpow_le kappa (real_const kappa0) k Hk1 Hk0le Hc0pos). }
  assert (Hstep2 : real_le (real_mult (tv_rpow (real_const kappa0) k) TV0)
                     (real_mult (tv_rpow (real_const kappa0) k) (real_const v))).
  { pose proof (real_le_mult_compat TV0 (real_const v) (tv_rpow (real_const kappa0) k)
                  (mixb_rpow_pos (real_const kappa0) k Hc0pos) Htv) as HT.
    apply (real_le_trans _ (real_mult TV0 (tv_rpow (real_const kappa0) k))).
    - apply (RealSetoid.real_eq_le). exact (real_mult_comm (tv_rpow (real_const kappa0) k) TV0).
    - apply (real_le_trans _ (real_mult (real_const v) (tv_rpow (real_const kappa0) k))).
      + exact HT.
      + apply (RealSetoid.real_eq_le).
        exact (real_mult_comm (real_const v) (tv_rpow (real_const kappa0) k)). }
  assert (Hstep3 : real_le (real_mult (tv_rpow (real_const kappa0) k) (real_const v))
                     (real_const b0))
    by exact (mixb_qpow_test_le kappa0 v b0 k HQ).
  apply (real_le_lt_trans _ (real_const b0)).
  - apply (real_le_trans _ (real_mult (tv_rpow (real_const kappa0) k) TV0)).
    + exact Hstep1.
    + exact (real_le_trans _ _ _ Hstep2 Hstep3).
  - exact Hbb.
Qed.

(* ============================================================ *)
(* Part 5: Q engine -- mixb_qsel and the composed account,       *)
(*   reusing the minimal-station scan of the geometric module    *)
(* ============================================================ *)

Lemma mixb_enum_le : forall (test : nat -> bool) (t k : nat),
  igr_k_enum test t = Some k -> (k <= t)%nat.
Proof.
  intros test t. induction t as [| m IH]; intros k Hk.
  - cbn [igr_k_enum] in Hk. destruct (test 0%nat).
    + injection Hk; intros; subst. lia.
    + discriminate Hk.
  - cbn [igr_k_enum] in Hk. destruct (igr_k_enum test m) eqn:Em.
    + injection Hk; intros; subst. specialize (IH _ eq_refl). lia.
    + destruct (test (Datatypes.S m)).
      * injection Hk; intros; subst. lia.
      * discriminate Hk.
Qed.

(* Q engine: fuel is allotted from log2 of the window K; transparent, purely Q-decidable *)
Definition mixb_qsel (kappa0 v b0 : Q) (K : nat) : (nat * nat)%type :=
  mixb_sel (mixb_qtest kappa0 v b0)
    (Datatypes.S (Datatypes.S (Nat.log2 K)))
    (Datatypes.S (Datatypes.S (Nat.log2 K))).

(* composed account: a passing station inside the window plus a failed test at 0 give: the returned station passes, everything below it fails, and the count is logarithmic *)
Lemma mixb_qsel_account_ex : forall (kappa0 v b0 : Q) (K r c : nat),
  0 < kappa0 -> kappa0 < 1 -> 0 <= v -> (2 <= K)%nat ->
  (exists k : nat, (k <= K)%nat /\ mixb_qtest kappa0 v b0 k = true) ->
  mixb_qtest kappa0 v b0 0%nat = false ->
  mixb_qsel kappa0 v b0 K = (r, c) ->
  mixb_qtest kappa0 v b0 r = true /\
  (forall j : nat, (j < r)%nat -> mixb_qtest kappa0 v b0 j = false) /\
  (c <= 2 * (Nat.log2 K) + 5)%nat.
Proof.
  intros kappa0 v b0 K r c Hk0 Hk1 Hv0 HK2 Hhit H0 Hsel.
  destruct Hhit as [k0 [Hk0K Hk0pass]].
  destruct (igr_k_enum (mixb_qtest kappa0 v b0) K) as [kmin|] eqn:Eenum.
  - pose proof (igr_k_enum_sound _ _ _ Eenum) as Hpass.
    pose proof (igr_k_enum_min _ _ _ Eenum) as Hmin.
    pose proof (mixb_enum_le _ _ _ Eenum) as HminK.
    assert (Hkmin1 : (1 <= kmin)%nat).
    { destruct kmin as [| m]; [rewrite H0 in Hpass; discriminate Hpass | lia]. }
    destruct (mixb_sel_scale (mixb_qtest kappa0 v b0) K kmin r c
                (mixb_qtest_mono kappa0 v b0 Hk0 (Qlt_le_weak kappa0 1 Hk1) Hv0)
                H0 Hpass Hmin Hkmin1 HminK HK2 Hsel) as [Hr Hc].
    split.
    + rewrite Hr. exact Hpass.
    + split.
      * intros j Hj. apply Hmin. rewrite Hr in Hj. exact Hj.
      * exact Hc.
  - exfalso.
    pose proof (igr_k_enum_none _ _ Eenum k0 Hk0K) as HF.
    rewrite Hk0pass in HF. discriminate HF.
Qed.

(* ============================================================ *)
(* Part 6: main routine -- mixb_k_select_log (sigT, Defined),    *)
(*   the <=-form variant, and the audit port                     *)
(* ============================================================ *)

Definition mixb_k_select_log (kappa TV0 budget : Real)
  (Hk1 : real_lt real_zero kappa) (Hk2 : real_lt kappa real_one)
  (Ha : real_le real_zero TV0) (Hb : real_lt real_zero budget)
  (Htv : sigT (fun v : Q => real_le TV0 (real_const v)))
  : sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  destruct Hk2 as [epsK [HepsK [NK HNK]]].
  destruct Hb as [epsB [HepsB [NB HNB]]].
  destruct Htv as [v Hvc].
  assert (Hk0 : 0 < 1 - mixb_mu epsK)
    by (apply mixb_kappa0_pos; exact (QltT_to_Qlt 0 epsK HepsK)).
  assert (Hk0lt : 1 - mixb_mu epsK < 1)
    by (apply mixb_kappa0_lt_one; exact (QltT_to_Qlt 0 epsK HepsK)).
  assert (Hb0 : 0 < epsB * (1 # 2)).
  { apply (Qmult_lt_0_compat epsB (1 # 2)).
    - exact (QltT_to_Qlt 0 epsB HepsB).
    - exact mixb_q_12_pos. }
  assert (Hk0le : real_le kappa (real_const (1 - mixb_mu epsK))).
  { apply (RealSetoid.real_lt_le_iff_req). left.
    exact (mixb_kappa0_bridge kappa epsK NK HepsK HNK). }
  assert (Hc0pos : real_lt real_zero (real_const (1 - mixb_mu epsK)))
    by exact (mixb_qpos_const_lt _ Hk0).
  assert (Hbb : real_lt (real_const (epsB * (1 # 2))) budget)
    by exact (mixb_b0_bridge budget epsB NB HepsB HNB).
  assert (Hv0 : 0 <= v) by exact (mixb_v_nonneg TV0 v Ha Hvc).
  destruct (mixb_qtest (1 - mixb_mu epsK) v (epsB * (1 # 2)) 0%nat) eqn:Hq0.
  - (* k := 0: TV0' <= b0 already meets the budget *)
    exists 0%nat.
    exact (mixb_real_chain kappa TV0 budget (1 - mixb_mu epsK) v (epsB * (1 # 2)) 0%nat
             Hk1 Hk0le Hc0pos Ha Hvc Hbb Hq0).
  - (* gallop plus bisection over the real_arch fallback window, with the Q engine pinpointing the station *)
    pose (k0 := (1 - mixb_mu epsK)%Q).
    pose (wb := ((1 - k0) * (epsB * (1 # 2)))%Q).
    assert (Hwbpos : 0 < wb).
    { pose proof (mixb_mu_pos epsK (QltT_to_Qlt 0 epsK HepsK)) as Hmu.
      unfold wb, k0.
      apply (Qmult_lt_0_compat (1 - (1 - mixb_mu epsK)) (epsB * (1 # 2)));
        [lra | exact Hb0]. }
    assert (Hwbne : ~ (wb == 0)).
    { intro He. apply (Qlt_not_eq 0 wb Hwbpos). apply mixb_qeq_sym. exact He. }
    destruct (real_arch (real_const (v * Qinv wb))) as [nA Hpair].
    destruct Hpair as [Hnge2 Harchlt].
    assert (Hqarch : Qlt (v * Qinv wb) (Z.of_nat nA # 1))
      by exact (mixb_const_lt_to_Qlt _ _ Harchlt).
    assert (Hwin : Qle v ((Z.of_nat nA # 1) * wb)).
    { apply Qlt_le_weak.
      apply (Qle_lt_trans v ((v * Qinv wb) * wb) ((Z.of_nat nA # 1) * wb)).
      - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. apply mixb_qeq_sym.
        exact (mixb_qmul_inv_cancel v wb Hwbpos).
      - exact (Qmult_lt_compat_r (v * Qinv wb) (Z.of_nat nA # 1) wb Hwbpos Hqarch). }
    assert (HpassnA : mixb_qtest (1 - mixb_mu epsK) v (epsB * (1 # 2)) nA = true).
    { apply (mixb_window_test_true (1 - mixb_mu epsK) v (epsB * (1 # 2)) nA
               Hk0 Hk0lt Hv0 Hb0); [pose proof (NatLe_drop 2 nA Hnge2); lia | exact Hwin]. }
    destruct (mixb_qsel (1 - mixb_mu epsK) v (epsB * (1 # 2)) nA) as [r c] eqn:Hsel.
    destruct (mixb_qsel_account_ex (1 - mixb_mu epsK) v (epsB * (1 # 2)) nA r c
                Hk0 Hk0lt Hv0 (NatLe_drop 2 nA Hnge2)
                (ex_intro _ nA (conj (Nat.le_refl nA) HpassnA)) Hq0 Hsel)
      as [Hrpass [Hrmin Hcnt]].
    exists r.
    exact (mixb_real_chain kappa TV0 budget (1 - mixb_mu epsK) v (epsB * (1 # 2)) r
             Hk1 Hk0le Hc0pos Ha Hvc Hbb Hrpass).
Defined.

Definition mixb_k_select_log_le (kappa TV0 budget : Real)
  (Hk1 : real_lt real_zero kappa) (Hk2 : real_lt kappa real_one)
  (Ha : real_le real_zero TV0) (Hb : real_lt real_zero budget)
  (Htv : sigT (fun v : Q => real_le TV0 (real_const v)))
  : sigT (fun k : nat => real_le (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  destruct (mixb_k_select_log kappa TV0 budget Hk1 Hk2 Ha Hb Htv) as [k Hk].
  exists k. apply (RealSetoid.real_lt_le_iff_req). left. exact Hk.
Defined.

(* ============================================================ *)
(* Audit port (all Closed expected)                              *)
(* ============================================================ *)

Print Assumptions mixb_k_select_log.
Print Assumptions mixb_k_select_log_le.
Print Assumptions mixb_sel_scale.
Print Assumptions mixb_sel_count.
Print Assumptions mixb_qsel_account_ex.
