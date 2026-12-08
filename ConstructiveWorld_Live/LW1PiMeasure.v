(* ========================================================================= *)
(* Module   : LW1PiMeasure                                                   *)
(* Mission. Explicit irrationality measure for pi in Set: rational height     *)
(*    h(q)=1+denominator, power budget C*h(q)^mu0+4 driving shared separation *)
(*    search, and two-way rendering between |pi_L - q| >= c0/h(q)^mu0 and an  *)
(*    in-budget hit; main statement pins mu0=2, C=2 with growth bound from    *)
(*    search upper bound; an escape-domain reform, real-layer certificate     *)
(*    face and factorial-rate anchor faces included.                          *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                  *)
(*    S10_KVQuantTrig, PiEnvelope, LW0LeibWindow, LW0MLicBridge,              *)
(*    LW5SepComplexity, UpReqIrrationalCriterion, u5c_dm_escape_to_dist_any,  *)
(*    LW2SepTransport, LW3ExclusionCalc, LW0PiIrrational (qualified); Stdlib  *)
(*    QArith/ZArith/Arith/Bool/Lia.                                           *)
(* References. This development; NsepBudgetVerify.v (header/audit format);    *)
(*    statement faces from same-named ConstructiveWorld-Main tree;            *)
(*    escape-to-real certificate mirrors landed uacm_pi_sep_alpha_guarded.    *)
(* Constructivity. All statement faces are Set-carried                        *)
(*    (Id/NatLe/sigT/And/QltT/QltT'/QleT'/real_lt); zero axioms, zero admits, *)
(*    zero classical logic; no Prop enters any Set carrier. Qed is confined   *)
(*    to the pure-Prop mechanical bridges (nat and Z order redirects, Qeq     *)
(*    redirect laws, equation unfoldings); every Set-face member closes with  *)
(*    Defined; in-proof Prop scaffolding only (explicit Q steps, lia on nat). *)
(* Build. coqc -native-compiler no -q -Q <development root> ""                *)
(*    LW1PiMeasure.v (single shot, no extra flags).                           *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               ZArith.ZArith.
From Stdlib Require Import Arith.Arith Bool.Bool Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import LW0LeibWindow.
Require Import LW0MLicBridge.
Require Import LW5SepComplexity.
Require Import UpReqIrrationalCriterion.
Require Import u5c_dm_escape_to_dist_any.
Require Import LW2SepTransport.
Require Import LW3ExclusionCalc.
Require LW0PiIrrational.

(* ============================================================ *)
(* Section 1. Height coordinate and the power-rate budget.       *)
(* ============================================================ *)

(* Rational height: h(q) := 1 + denominator (reduced form), always >= 2. *)
Definition lw1m_height (q : Q) : nat := Datatypes.S (Pos.to_nat (Qden (Qred q))).

Lemma lw1m_height_ge2 : forall q : Q, NatLe 2 (lw1m_height q).
Proof.
  intro q. apply NatLe_lift. unfold lw1m_height.
  pose proof (Pos2Nat.is_pos (Qden (Qred q))). lia.
Defined.

Fixpoint lw1m_hpow (q : Q) (mu : nat) : nat :=
  match mu with
  | O => 1%nat
  | Datatypes.S m => (lw1m_height q * lw1m_hpow q m)%nat
  end.

Lemma lw1m_hpow_S : forall (q : Q) (m : nat),
  lw1m_hpow q (Datatypes.S m) = (lw1m_height q * lw1m_hpow q m)%nat.
Proof. reflexivity. Qed.

(* Budget (decoupled from the searcher): fuel := C*h(q)^mu0 + 4. *)
Definition lw1m_fuel (q : Q) (mu0 C : nat) : nat := (C * lw1m_hpow q mu0 + 4)%nat.

(* Window order of this piece = shared search machinery with the explicit budget. *)
Definition lw1m_nsep (q : Q) (mu0 C : nat) : nat := lw5n_find q 0 (lw1m_fuel q mu0 C).

(* Growth lower bound: h >= 2 gives S n <= h^(S n). *)
Lemma lw1m_hpow_lb : forall (q : Q) (n : nat),
  (Datatypes.S n <= lw1m_hpow q (Datatypes.S n))%nat.
Proof.
  intros q n.
  pose proof (lw1m_height_ge2 q) as H2. apply NatLe_drop in H2.
  induction n as [| n IH].
  - rewrite (lw1m_hpow_S q 0). rewrite Nat.mul_1_r. lia.
  - rewrite (lw1m_hpow_S q (Datatypes.S n)).
    pose proof (Nat.mul_le_mono_l (Datatypes.S n) (lw1m_hpow q (Datatypes.S n))
                  (lw1m_height q) IH) as Ha.
    pose proof (Nat.mul_le_mono 2 (lw1m_height q) (Datatypes.S n) (Datatypes.S n)
                  H2 (Nat.le_refl (Datatypes.S n))) as Hm.
    lia.
Qed.

(* ============================================================ *)
(* Section 2. Pointwise-inversion accessory (definition layer).  *)
(* ============================================================ *)

Fixpoint lw1m_musearch (q : Q) (mu0 C e fuel : nat) : nat :=
  match fuel with
  | O => e
  | Datatypes.S f =>
      if Nat.leb (lw1m_nsep q mu0 C) (lw1m_hpow q e)
      then e else lw1m_musearch q mu0 C (Datatypes.S e) f
  end.

Definition lw1m_mu (q : Q) (mu0 C : nat) : nat :=
  lw1m_musearch q mu0 C 2 (lw1m_nsep q mu0 C).

Lemma lw1m_musearch_0 : forall (q : Q) (mu0 C e : nat),
  lw1m_musearch q mu0 C e 0 = e.
Proof. reflexivity. Qed.

Lemma lw1m_musearch_S : forall (q : Q) (mu0 C e f : nat),
  lw1m_musearch q mu0 C e (Datatypes.S f) =
  (if Nat.leb (lw1m_nsep q mu0 C) (lw1m_hpow q e)
   then e else lw1m_musearch q mu0 C (Datatypes.S e) f).
Proof. reflexivity. Qed.

(* Hit law of the inversion: with fuel started at e, the returned exponent
   e' satisfies nsep <= h^e' (self-contained machinery). *)
Lemma lw1m_musearch_hit : forall (q : Q) (mu0 C fuel e : nat),
  (lw1m_nsep q mu0 C <= lw1m_hpow q (e + fuel))%nat ->
  Id (Nat.leb (lw1m_nsep q mu0 C)
              (lw1m_hpow q (lw1m_musearch q mu0 C e fuel))) true.
Proof.
  intros q mu0 C fuel. induction fuel as [| f IH]; intros e Hle.
  - rewrite lw1m_musearch_0. rewrite Nat.add_0_r in Hle.
    exact (NatLe_lift (lw1m_nsep q mu0 C) (lw1m_hpow q e) Hle).
  - rewrite lw1m_musearch_S.
    destruct (Nat.leb (lw1m_nsep q mu0 C) (lw1m_hpow q e)) eqn:Eb; cbv iota.
    + rewrite Eb. apply id_refl.
    + rewrite (Nat.add_succ_r e f) in Hle.
      exact (IH (Datatypes.S e) Hle).
Defined.

(* Characterization: the returned exponent satisfies nsep <= h^exponent. *)
Lemma lw1m_mu_char : forall (q : Q) (mu0 C : nat),
  Id (Nat.leb (lw1m_nsep q mu0 C)
              (lw1m_hpow q (lw1m_mu q mu0 C))) true.
Proof.
  intros q mu0 C. unfold lw1m_mu.
  apply (lw1m_musearch_hit q mu0 C (lw1m_nsep q mu0 C) 2).
  change (2 + lw1m_nsep q mu0 C)%nat
    with (Datatypes.S (Datatypes.S (lw1m_nsep q mu0 C))).
  pose proof (lw1m_hpow_lb q (Datatypes.S (lw1m_nsep q mu0 C))) as H.
  lia.
Defined.

(* ============================================================ *)
(* Section 3. Main statement faces (Set carriers; mu0 and C sit *)
(* in assumption slots of sigT interface shape).                 *)
(* ============================================================ *)

(* Per-q hit face: true separation at the budgeted window order
   (Id = the S01 Set-face equality, bool carried). *)
Definition lw1m_hit_face (q : Q) (mu0 C : nat) : Set :=
  Id (lw5n_sep_dec q (lw1m_nsep q mu0 C)) true.

(* Hit supply slot (the distance-rate face of Section 3b closes it). *)
Definition lw1m_hit_supply (mu0 C : nat) : Set :=
  forall q : Q, lw1m_hit_face q mu0 C.

(* Main statement (order constraints carried by the S01 NatLe Set face;
   lw1m_fuel q mu0 C is the unfolded form of (C*h(q)^mu0 + 4)%nat). *)
Definition lw1m_measure_face : Set :=
  sigT (fun mu0 : nat =>
    sigT (fun _ : NatLe 2 mu0 =>
      sigT (fun C : nat =>
        forall q : Q,
          sigT (fun _ : lw1m_hit_face q mu0 C =>
            NatLe (lw1m_nsep q mu0 C) (lw1m_fuel q mu0 C))))).

(* Closed-form interface face (assumption slot in the shape of the
   landed separation members; the real_metric check lives in S03). *)
Definition lw1m_b_cert_face : Set :=
  forall a b : Q, QltT 0 (Qabs b) ->
    sigT (fun c : Q =>
      And (QltT 0 c)
          (real_lt (real_const c)
             (real_metric real_pi_geom (real_const (a / b))))).

(* ============================================================ *)
(* Section 3b. Distance-rate translation:                       *)
(* |pi_L - q| >= c0/h(q)^mu0 implies an in-budget hit.          *)
(* ============================================================ *)

(* Distance-point certificate (Q projection shape): the tail of the
   projection column stays at distance at least d from q. *)
Definition lw1m_dist_pt (q : Q) (d : Q) : Set :=
  sigT (fun N : nat => forall k : nat, NatLe N k ->
    QltT' d (Qabs (lw0m_xL k - q))).

(* Rate certificate: the distance-point certificate at d := c0/h(q)^mu0. *)
Definition lw1m_dist_face (q : Q) (mu0 : nat) (c0 : Q) : Set :=
  lw1m_dist_pt q ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q).

(* Rate order: the ceiling of x as an explicit window order. *)
Definition lw1m_dist_order (x : Q) : nat := Z.to_nat (Qceiling x).

Lemma lw1m_zround : forall n : nat, Z.to_nat (Z.of_nat n) = n.
Proof.
  intros n. apply Nat2Z.inj. apply Z2Nat.id. apply Nat2Z.is_nonneg.
Qed.

Lemma lw1m_zle_qle : forall a b : nat, (a <= b)%nat ->
  Qle ((Z.of_nat a # 1)%Q) ((Z.of_nat b # 1)%Q).
Proof.
  intros a b Hab. unfold Qle. cbn [Qnum Qden].
  rewrite !Z.mul_1_r. apply Nat2Z.inj_le. exact Hab.
Qed.

Lemma lw1m_snq_pos : forall n : nat, QltT' 0 ((Z.of_nat (Datatypes.S n) # 1)%Q).
Proof.
  intros n. apply Qlt_to_QltT'. unfold Qlt. cbn [Qnum Qden].
  rewrite !Z.mul_1_r.
  apply (proj1 (Nat2Z.inj_lt 0 (Datatypes.S n))).
  apply Nat.lt_0_succ.
Defined.

Lemma lw1m_snq_selfinv : forall n : nat,
  ((Z.of_nat (Datatypes.S n) # 1)%Q
   * Qinv ((Z.of_nat (Datatypes.S n) # 1)%Q) == (1 # 1))%Q.
Proof.
  intros n.
  change (Z.of_nat (Datatypes.S n)) with (Z.pos (Pos.of_succ_nat n)).
  unfold Qinv, Qmult, Qeq. cbn [Qnum Qden].
  rewrite !Z.mul_1_r. rewrite !Z.mul_1_l. reflexivity.
Qed.

Lemma lw1m_qnat_mul : forall a b : nat,
  ((Z.of_nat a # 1) * (Z.of_nat b # 1) == (Z.of_nat (a * b) # 1))%Q.
Proof.
  intros a b. unfold Qmult, Qeq. cbn [Qnum Qden].
  rewrite Nat2Z.inj_mul. rewrite !Z.mul_1_r. reflexivity.
Qed.

Lemma lw1m_hpow_ge1 : forall (q : Q) (m : nat), (1 <= lw1m_hpow q m)%nat.
Proof.
  intros q m. induction m as [| m IH].
  - apply Nat.le_refl.
  - rewrite lw1m_hpow_S.
    pose proof (lw1m_height_ge2 q) as H2. apply NatLe_drop in H2.
    apply (Nat.le_trans 1 (lw1m_height q)%nat
                         (lw1m_height q * lw1m_hpow q m)%nat).
    + exact (Nat.le_trans 1 2 (lw1m_height q) (Nat.le_succ_diag_r 1) H2).
    + apply (Nat.le_trans (lw1m_height q) (lw1m_height q * 1)%nat
                          (lw1m_height q * lw1m_hpow q m)%nat).
      * rewrite Nat.mul_1_r. apply Nat.le_refl.
      * apply (Nat.mul_le_mono (lw1m_height q) (lw1m_height q)
                               1 (lw1m_hpow q m)).
        -- apply Nat.le_refl.
        -- exact IH.
Qed.

Lemma lw1m_hpowQ_pos : forall (q : Q) (mu0 : nat),
  QltT' 0 ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q).
Proof.
  intros q mu0. apply Qlt_to_QltT'. unfold Qlt. cbn [Qnum Qden].
  rewrite !Z.mul_1_r.
  pose proof (lw1m_hpow_ge1 q mu0) as H1.
  apply (proj1 (Nat2Z.inj_lt 0 (lw1m_hpow q mu0))). exact H1.
Defined.

Lemma lw1m_dist_order_lb : forall x : Q, QltT' 0 x ->
  Qle x ((Z.of_nat (lw1m_dist_order x) # 1)%Q).
Proof.
  intros x Hx. apply lw5n_qltT'_qlt in Hx.
  unfold lw1m_dist_order.
  pose proof (Qle_ceiling x) as H.
  assert (H0 : (0 <= Qceiling x)%Z).
  { pose proof (Qlt_le_weak 0 x Hx) as Hxle.
    pose proof (Qle_trans 0 x (Qceiling x # 1)%Q Hxle H) as HH.
    unfold Qle in HH. cbn [Qnum Qden inject_Z] in HH.
    rewrite !Z.mul_1_r in HH. exact HH. }
  rewrite (Z2Nat.id (Qceiling x) H0). exact H.
Qed.

Lemma lw1m_dist_order_ub : forall (x : Q) (n : nat), QltT' 0 x ->
  Qle x ((Z.of_nat n # 1)%Q) -> (lw1m_dist_order x <= n)%nat.
Proof.
  intros x n Hx Hle.
  unfold lw1m_dist_order.
  assert (H0 : (0 <= Qceiling x)%Z).
  { pose proof (Qlt_le_weak 0 x (lw5n_qltT'_qlt 0 x Hx)) as Hxle.
    pose proof (Qle_trans 0 x (Qceiling x # 1)%Q Hxle (Qle_ceiling x)) as HH.
    unfold Qle in HH. cbn [Qnum Qden inject_Z] in HH.
    rewrite !Z.mul_1_r in HH. exact HH. }
  assert (Hc : (Qceiling x <= Z.of_nat n)%Z).
  { pose proof (Qceiling_resp_le x ((Z.of_nat n # 1)%Q) Hle) as HR.
    assert (Hzc : Qceiling ((Z.of_nat n # 1)%Q) = Z.of_nat n)
      by (change (Qceiling ((Z.of_nat n # 1)%Q))
            with (Qceiling (inject_Z (Z.of_nat n))); apply Qceiling_Z).
    rewrite Hzc in HR. exact HR. }
  rewrite <- (lw1m_zround n).
  exact (proj1 (Z2Nat.inj_le (Qceiling x) (Z.of_nat n) H0
                  (Nat2Z.is_nonneg n)) Hc).
Qed.

(* Rate-order to window-width seam: eps_(order(hpq/c0)) < c0/hpq. *)
Lemma lw1m_dist_order_eps : forall (q : Q) (mu0 : nat) (c0 : Q), QltT 0 c0 ->
  QltT' (lw5n_eps (lw1m_dist_order ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q))
        ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q).
Proof.
  intros q mu0 c0 Hc0.
  pose proof (lw1m_hpowQ_pos q mu0) as Hpq.
  pose proof (lw5n_qltT'_qlt 0 ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q) Hpq) as Hpql.
  assert (Hc0lt : Qlt 0 c0) by (exact (QltT_to_Qlt 0 c0 Hc0)).
  assert (Hc0ne : ~ (c0 == 0)).
  { intro He. apply (Qlt_not_eq 0 c0 Hc0lt). apply Qeq_sym. exact He. }
  assert (Hne_hpq : ~ ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q == 0)).
  { intro He. apply (Qlt_not_eq 0 _ Hpql). apply Qeq_sym. exact He. }
  assert (Hxp : QltT' 0 ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q).
  { apply Qlt_to_QltT'. unfold Qdiv.
    apply (Qmult_lt_0_compat (Z.of_nat (lw1m_hpow q mu0) # 1)%Q (Qinv c0)).
    - exact Hpql.
    - apply Qinv_lt_0_compat. exact Hc0lt. }
  assert (Hdpos : Qlt 0 ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q)).
  { apply (Qmult_lt_0_compat c0 (Qinv (Z.of_nat (lw1m_hpow q mu0) # 1)%Q)).
    - exact Hc0lt.
    - apply Qinv_lt_0_compat. exact Hpql. }
  set (n0 := lw1m_dist_order ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q) in *.
  pose proof (lw1m_dist_order_lb
                ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q Hxp) as Hlb.
  assert (Hsucc : Qlt ((Z.of_nat n0 # 1)%Q)
                      ((Z.of_nat (Datatypes.S n0) # 1)%Q)).
  { unfold Qlt. cbn [Qnum Qden]. rewrite !Z.mul_1_r.
    apply (proj1 (Nat2Z.inj_lt n0 (Datatypes.S n0))).
    apply Nat.lt_succ_diag_r. }
  assert (HxS : Qlt ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q
                    ((Z.of_nat (Datatypes.S n0) # 1)%Q)).
  { apply (Qle_lt_trans ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q
                        ((Z.of_nat n0 # 1)%Q)
                        ((Z.of_nat (Datatypes.S n0) # 1)%Q)).
    - exact Hlb.
    - exact Hsucc. }
  assert (Hdx : ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q
                 * ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q
                 == (1 # 1))%Q).
  { unfold Qdiv.
    rewrite <- (Qmult_assoc c0 (Qinv (Z.of_nat (lw1m_hpow q mu0) # 1)%Q)
                             ((Z.of_nat (lw1m_hpow q mu0) # 1) * Qinv c0)%Q).
    rewrite (Qmult_assoc (Qinv (Z.of_nat (lw1m_hpow q mu0) # 1)%Q)
                         ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q) (Qinv c0)).
    setoid_rewrite (Qmult_comm (Qinv (Z.of_nat (lw1m_hpow q mu0) # 1)%Q)
                               ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q)).
    rewrite (Qmult_inv_r (Z.of_nat (lw1m_hpow q mu0) # 1)%Q Hne_hpq).
    rewrite Qmult_1_l. apply (Qmult_inv_r c0 Hc0ne). }
  assert (Hdlt : Qlt ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q
                      * ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q)
                     ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q
                      * ((Z.of_nat (Datatypes.S n0) # 1)%Q))).
  { pose proof (Qmult_lt_compat_r ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q
                   ((Z.of_nat (Datatypes.S n0) # 1)%Q)
                   ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q) Hdpos HxS) as H0.
    setoid_rewrite (Qmult_comm ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q
                               ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q))
      in H0.
    setoid_rewrite (Qmult_comm ((Z.of_nat (Datatypes.S n0) # 1)%Q)
                               ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q))
      in H0.
    exact H0. }
  rewrite Hdx in Hdlt.
  assert (HposQ : Qlt 0 (Qinv ((Z.of_nat (Datatypes.S n0) # 1)%Q))).
  { apply Qinv_lt_0_compat.
    exact (lw5n_qltT'_qlt 0 ((Z.of_nat (Datatypes.S n0) # 1)%Q)
             (lw1m_snq_pos n0)). }
  pose proof (Qmult_lt_compat_r (1 # 1)%Q
                 ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q
                  * (Z.of_nat (Datatypes.S n0) # 1)%Q)
                 (Qinv (Z.of_nat (Datatypes.S n0) # 1)%Q) HposQ Hdlt) as HM.
  setoid_replace ((1 # 1) * Qinv (Z.of_nat (Datatypes.S n0) # 1)%Q)%Q
    with (lw5n_eps n0) in HM by (apply Qmult_1_l).
  setoid_replace (((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q
                   * (Z.of_nat (Datatypes.S n0) # 1)%Q)
                  * Qinv (Z.of_nat (Datatypes.S n0) # 1)%Q)%Q
    with ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q) in HM
    by (rewrite <- Qmult_assoc;
        setoid_replace ((Z.of_nat (Datatypes.S n0) # 1)%Q
                        * Qinv (Z.of_nat (Datatypes.S n0) # 1)%Q)%Q
          with (1 # 1)%Q by (apply lw1m_snq_selfinv);
        apply Qmult_1_r).
  exact (Qlt_to_QltT (lw5n_eps n0)
           ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q) HM).
Defined.

(* Far distance implies out-of-window: in-window would give point-closeness
   (lw5n_inwin_close_pt), contradicting the distance certificate. *)
Lemma lw1m_dist_outwin : forall (q : Q) (n : nat) (d : Q),
  QltT' (lw5n_eps n) d -> lw1m_dist_pt q d -> Id (lw5n_sep_dec q n) true.
Proof.
  intros q n d Hwidth Hcert.
  destruct (lw5n_inwin q n) eqn:Ewin.
  - exfalso.
    assert (Ein : leiblw_Id (lw5n_inwin q n) true)
      by (apply leiblw_id_eq; exact Ewin).
    pose proof (lw5n_eps_pos n) as Heps0.
    destruct (lw5n_inwin_close_pt q n (lw5n_eps n) Heps0 Ein) as [N1 Hcl].
    destruct Hcert as [N2 Hcer].
    pose proof (lw5n_qltT'_qlt _ _
                  (Hcl (N1 + N2)%nat
                     (NatLe_lift N1 (N1 + N2)%nat (Nat.le_add_r N1 N2)))) as HA.
    pose proof (lw5n_qltT'_qlt _ _
                  (Hcer (N1 + N2)%nat
                     (NatLe_lift N2 (N1 + N2)%nat (Nat.le_add_l N2 N1)))) as HB.
    apply lw5n_qltT'_qlt in Hwidth.
    assert (Hchain : Qlt d (lw5n_eps n)).
    { apply (Qlt_trans d (Qabs (lw0m_xL (N1 + N2)%nat - q)) (lw5n_eps n)).
      - exact HB.
      - exact HA. }
    exact (Qlt_not_eq d d (Qlt_trans d (lw5n_eps n) d Hchain Hwidth)
             (Qeq_refl d)).
  - unfold lw5n_sep_dec. rewrite Ewin. apply id_refl.
Defined.

(* In-budget hit: the distance-rate certificate plus the budget caliber
   (1 < C*c0) imply lw1m_hit_face. *)
Lemma lw1m_dist_to_nsep : forall (mu0 C : nat) (c0 : Q) (q : Q),
  QltT 0 c0 -> QltT (1 # 1) (c0 * (Z.of_nat C # 1)%Q) ->
  lw1m_dist_face q mu0 c0 -> lw1m_hit_face q mu0 C.
Proof.
  intros mu0 C c0 q Hc0 Hcal Hcert.
  pose proof (lw1m_hpowQ_pos q mu0) as Hpq.
  pose proof (lw5n_qltT'_qlt 0 ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q) Hpq) as Hpql.
  assert (Hc0lt : Qlt 0 c0) by (exact (QltT_to_Qlt 0 c0 Hc0)).
  assert (Hc0ne : ~ (c0 == 0)).
  { intro He. apply (Qlt_not_eq 0 c0 Hc0lt). apply Qeq_sym. exact He. }
  assert (Hinvpos : Qlt 0 (Qinv c0)) by (apply Qinv_lt_0_compat; exact Hc0lt).
  assert (Hinvlt : Qlt (Qinv c0) ((Z.of_nat C # 1)%Q)).
  { pose proof (Qmult_lt_compat_r (1 # 1)%Q
                   (c0 * (Z.of_nat C # 1)%Q) (Qinv c0) Hinvpos
                   (QltT_to_Qlt (1 # 1) (c0 * (Z.of_nat C # 1)%Q) Hcal)) as HM.
    setoid_replace ((1 # 1) * Qinv c0)%Q with (Qinv c0) in HM
      by (apply Qmult_1_l).
    setoid_replace ((c0 * (Z.of_nat C # 1)%Q) * Qinv c0)%Q
      with ((Z.of_nat C # 1)%Q) in HM
      by (rewrite <- (Qmult_assoc c0 (Z.of_nat C # 1)%Q (Qinv c0));
          setoid_rewrite (Qmult_comm (Z.of_nat C # 1)%Q (Qinv c0));
          rewrite (Qmult_assoc c0 (Qinv c0) (Z.of_nat C # 1)%Q);
          setoid_rewrite (Qmult_inv_r c0 Hc0ne);
          apply Qmult_1_l).
    exact HM. }
  assert (Hxp : QltT' 0 ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q).
  { apply Qlt_to_QltT'. unfold Qdiv.
    apply (Qmult_lt_0_compat (Z.of_nat (lw1m_hpow q mu0) # 1)%Q (Qinv c0)).
    - exact Hpql.
    - apply Qinv_lt_0_compat. exact Hc0lt. }
  assert (Hxlt : Qlt ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q
                     ((Z.of_nat (C * lw1m_hpow q mu0 + 4) # 1)%Q)).
  { pose proof (Qmult_lt_compat_r (Qinv c0) ((Z.of_nat C # 1)%Q)
                   ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q) Hpql Hinvlt) as H1.
    setoid_rewrite (Qmult_comm (Qinv c0)
                               ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q)) in H1.
    setoid_rewrite (Qmult_comm ((Z.of_nat C # 1)%Q)
                               ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q)) in H1.
    setoid_replace ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q * (Z.of_nat C # 1)%Q)
      with ((Z.of_nat (lw1m_hpow q mu0 * C) # 1)%Q) in H1
      by (apply lw1m_qnat_mul).
    assert (Hle : ((lw1m_hpow q mu0 * C) <= (C * lw1m_hpow q mu0 + 4))%nat).
    { rewrite (Nat.mul_comm (lw1m_hpow q mu0) C).
      apply (Nat.le_trans _ (C * lw1m_hpow q mu0)%nat _).
      - apply Nat.le_refl.
      - apply Nat.le_add_r. }
    pose proof (lw1m_zle_qle (lw1m_hpow q mu0 * C)
                  (C * lw1m_hpow q mu0 + 4) Hle) as H2.
    apply (Qlt_le_trans ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q
                        ((Z.of_nat (lw1m_hpow q mu0 * C) # 1)%Q)
                        ((Z.of_nat (C * lw1m_hpow q mu0 + 4) # 1)%Q)).
    - exact H1.
    - exact H2. }
  pose proof (lw1m_dist_order_ub ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q
                (C * lw1m_hpow q mu0 + 4)%nat Hxp
                (Qlt_le_weak _ _ Hxlt)) as Hbudget.
  pose proof (lw1m_dist_order_eps q mu0 c0 Hc0) as Hwidth0.
  pose proof (lw1m_dist_outwin q
                (lw1m_dist_order ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q)
                ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q)
                Hwidth0 Hcert) as Hout.
  unfold lw1m_hit_face, lw1m_nsep, lw1m_fuel.
  assert (Hout' : leiblw_Id
                    (lw5n_sep_dec q
                       (lw1m_dist_order
                          ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q)) true).
  { destruct Hout. apply leiblw_id_intro. }
  destruct (lw5n_find_hit q (C * lw1m_hpow q mu0 + 4)%nat 0
              (lw1m_dist_order ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q)
              (NatLe_lift 0
                 (lw1m_dist_order ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q)
                 (Nat.le_0_l _))
              (NatLe_lift
                 (lw1m_dist_order ((Z.of_nat (lw1m_hpow q mu0) # 1) / c0)%Q)
                 (0 + (C * lw1m_hpow q mu0 + 4))%nat Hbudget)
              Hout') as [Hhit _].
  leiblw_id_inv_in Hhit.
  rewrite Hhit. apply id_refl.
Defined.

(* Closed-form closure premise face: the closure carried by lw1m_b_cert_face
   alone equals the domination chain c(q) >= c0*h^(-mu0). *)
Definition lw1m_dom_face : Set :=
  forall (Hb : lw1m_b_cert_face) (mu0 C : nat) (c0 : Q),
    QltT 0 c0 -> QltT (1 # 1) (c0 * (Z.of_nat C # 1)%Q) ->
    forall q : Q, lw1m_dist_face q mu0 c0.

(* Main theorem: actual use of lw1m_b_cert_face (through the premise face)
   plus the explicit rate order mu0 = 2, C = 2; the growth component closes
   by the machinery upper bound (lw5n_find_ub), the hit component through
   lw1m_dist_to_nsep. *)
Theorem lw1m_measure_main :
  lw1m_b_cert_face -> lw1m_dom_face -> lw1m_measure_face.
Proof.
  intros Hb Hdom.
  exists (Datatypes.S (Datatypes.S 0)).
  exists (NatLe_lift 2 2 (Nat.le_refl 2)).
  exists (Datatypes.S (Datatypes.S 0)).
  assert (Hc01 : QltT 0 (1 # 1)) by exact id_refl.
  assert (Hcal : QltT (1 # 1)
                   ((1 # 1) * (Z.of_nat (Datatypes.S (Datatypes.S 0)) # 1)%Q))
    by exact id_refl.
  intro q.
  exists (lw1m_dist_to_nsep (Datatypes.S (Datatypes.S 0))
            (Datatypes.S (Datatypes.S 0)) (1 # 1)%Q q Hc01 Hcal
            (Hdom Hb (Datatypes.S (Datatypes.S 0))
               (Datatypes.S (Datatypes.S 0)) (1 # 1)%Q Hc01 Hcal q)).
  unfold lw1m_nsep, lw1m_fuel.
  pose proof (lw5n_find_ub q
                (Datatypes.S (Datatypes.S 0)
                 * lw1m_hpow q (Datatypes.S (Datatypes.S 0)) + 4)%nat 0) as Hub.
  rewrite Nat.add_0_l in Hub. exact Hub.
Defined.

(* ============================================================ *)
(* Section 4. Real-layer bridge members for the certificate.    *)
(* The bridge real packages lw0m_xL under the tail-control and  *)
(* vanishing members of LW0MLicBridge; it shares its sequence   *)
(* with cauchy_real_pi_leibniz, so the channel of LW3Exclusion  *)
(* plus the transport of LW2SepTransport move the separation to *)
(* the geometric representation.                                *)
(* ============================================================ *)

Definition lw1m_piL_real : Real :=
  existT (fun u : Qseq => cauchy u) lw0m_xL
    (lic_seq_cauchy lw0m_xL lw0m_e lw0m_tail_bounded_pi lw0m_vanish_pi).

Lemma lw1m_piL_eq_cauchy_piL : real_eq lw1m_piL_real cauchy_real_pi_leibniz.
Proof.
  intros eps Heps. exists O. intros n _.
  unfold lw1m_piL_real. cbn [projT1].
  unfold lw0m_xL.
  unfold cauchy_real_pi_leibniz. cbn [projT1].
  apply (qltT_eq_compat_l 0%Q (Qabs (lp_four * lp_odd n - lp_four * lp_odd n))
           eps).
  - apply qeq_imp_qeqT. apply (Qeq_sym _ _).
    apply (Qeq_trans _ (Qabs 0)%Q 0%Q).
    + apply Qabs_wd. ring.
    + apply Qeq_refl.
  - exact Heps.
Defined.

Lemma lw1m_piL_eq_pi_geom : real_eq lw1m_piL_real real_pi_geom.
Proof.
  apply (real_eq_trans lw1m_piL_real cauchy_real_pi_leibniz real_pi_geom).
  - exact lw1m_piL_eq_cauchy_piL.
  - apply real_eq_sym. exact lw3x_channel_f1_closed.
Defined.

(* ============================================================ *)
(* Section 5. Escape-domain reform (quantified-domain shrink).  *)
(* ============================================================ *)

(* Domain predicate: q escapes the tail-controlled window at some order N
   with margin 2*c0. *)
Definition lw1m_escape_face (q : Q) (c0 : Q) : Set :=
  sigT (fun N : nat =>
    And (NatLe 1 N)
        (QltT (lw0m_e N + 2 * c0) (Qabs ((lw0m_xL N - q)%Q)))).

(* Threshold comparison: h(q)^mu0 >= 1 gives c0/h(q)^mu0 <= c0; the
   reciprocal monotonicity is discharged by contradiction (1 < 1 after
   multiplying both sides by the positive h^mu0), explicit Q stepping. *)
Lemma lw1m_div_hpow_le : forall (q : Q) (mu0 : nat) (c0 : Q),
  QltT 0 c0 ->
  QleT' ((c0 / (Z.of_nat (lw1m_hpow q mu0) # 1))%Q) c0.
Proof.
  intros q mu0 c0 Hc0.
  pose proof (lw1m_hpowQ_pos q mu0) as Hpq.
  pose proof (lw5n_qltT'_qlt 0 ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q) Hpq) as Hpql.
  assert (Hc0lt : Qlt 0 c0) by (exact (QltT_to_Qlt 0 c0 Hc0)).
  assert (Hpne : ~ ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q == 0)).
  { intro He. apply (Qlt_not_eq 0 _ Hpql). apply Qeq_sym. exact He. }
  pose proof (lw1m_zle_qle 1 (lw1m_hpow q mu0) (lw1m_hpow_ge1 q mu0)) as Hge1q.
  assert (Hinv_le_1 : Qle (Qinv ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q)) (1 # 1)).
  { destruct (Qlt_le_dec (1 # 1) (Qinv ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q)))
      as [Hlt | Hle].
    - exfalso.
      pose proof (Qmult_lt_compat_r (1 # 1)
                    (Qinv ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q))
                    ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q)
                    (lw5n_qltT'_qlt 0 _ Hpq) Hlt) as Hm.
      rewrite Qmult_1_l in Hm.
      rewrite <- (Qmult_comm (Z.of_nat (lw1m_hpow q mu0) # 1)
                             (Qinv (Z.of_nat (lw1m_hpow q mu0) # 1))) in Hm.
      rewrite Qmult_inv_r in Hm by exact Hpne.
      exact (Qlt_not_eq (1 # 1) (1 # 1)
               (Qle_lt_trans (1 # 1)
                  ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q) (1 # 1)
                  Hge1q Hm) (Qeq_refl (1 # 1))).
    - exact Hle. }
  apply Qle_to_QleT'. unfold Qdiv.
  pose proof (Qmult_le_compat_r (Qinv ((Z.of_nat (lw1m_hpow q mu0) # 1)%Q))
                (1 # 1) c0 Hinv_le_1 (Qlt_le_weak 0 c0 Hc0lt)) as Hle2.
  rewrite Qmult_1_l in Hle2.
  rewrite (Qmult_comm c0 (Qinv (Z.of_nat (lw1m_hpow q mu0) # 1))).
  exact Hle2.
Defined.

(* Escape implies distance-rate: tail control gives |xL k - xL N| < e N
   (k >= N); the triangle inequality gives |xL k - q| >= |xL N - q| -
   |xL k - xL N| > (e N + 2*c0) - e N = 2*c0, and 2*c0 > c0 >= c0/h^mu0,
   so every tail point stays strictly above the threshold. *)
Lemma lw1m_escape_to_dist : forall (q : Q) (c0 : Q) (mu0 : nat),
  QltT 0 c0 -> lw1m_escape_face q c0 -> lw1m_dist_face q mu0 c0.
Proof.
  intros q c0 mu0 Hc0 [N [HN1 Hwin]].
  pose proof (lw1m_div_hpow_le q mu0 c0 Hc0) as Hthr.
  pose proof (QleT'_to_Qle _ _ Hthr) as HthrQ.
  assert (Hc0lt : Qlt 0 c0) by (exact (QltT_to_Qlt 0 c0 Hc0)).
  assert (H12 : QltT (1 # 1) (2 # 1)) by exact id_refl.
  assert (Htwo : Qlt c0 (2 * c0)).
  { pose proof (Qmult_lt_compat_r (1 # 1) (2 # 1) c0 Hc0lt
                  (QltT_to_Qlt (1 # 1) (2 # 1) H12)) as Hm.
    rewrite Qmult_1_l in Hm. exact Hm. }
  pose proof (QltT_to_Qlt _ _ Hwin) as Hwin'.
  unfold lw1m_dist_face, lw1m_dist_pt.
  exists N. intros k HkN.
  pose proof (NatLe_drop N k HkN) as Hle.
  pose proof (NatLe_drop 1 N HN1) as HN1n.
  pose proof (QltT_to_Qlt _ _
    (lw0m_tail_bounded_pi N k HN1n Hle)) as Htail.
  pose proof (Qabs_triangle (lw0m_xL k - q) (lw0m_xL N - lw0m_xL k)) as Htri0.
  assert (HabsEq : Qabs (((lw0m_xL k - q) + (lw0m_xL N - lw0m_xL k))%Q)
                 == Qabs ((lw0m_xL N - q)%Q))
    by (apply Qabs_wd; ring).
  rewrite HabsEq in Htri0.
  assert (HabsEq2 : Qabs ((lw0m_xL N - lw0m_xL k)%Q)
                  == Qabs ((lw0m_xL k - lw0m_xL N)%Q)).
  { rewrite <- (Qabs_opp (lw0m_xL k - lw0m_xL N)). apply Qabs_wd. ring. }
  rewrite HabsEq2 in Htri0.
  pose proof (Qlt_le_trans (lw0m_e N + 2 * c0) (Qabs (lw0m_xL N - q))
                (Qabs (lw0m_xL k - q) + Qabs (lw0m_xL k - lw0m_xL N))
                Hwin' Htri0) as Hcomb.
  pose proof (proj2 (Qplus_lt_r (Qabs (lw0m_xL k - lw0m_xL N)) (lw0m_e N)
                      (Qabs (lw0m_xL k - q))) Htail) as Hbnd.
  pose proof (Qlt_trans _ _ _ Hcomb Hbnd) as Htot.
  setoid_replace (Qabs (lw0m_xL k - q) + lw0m_e N)
    with (lw0m_e N + Qabs (lw0m_xL k - q)) in Htot
    by (apply Qplus_comm).
  pose proof (proj1 (Qplus_lt_r (2 * c0) (Qabs (lw0m_xL k - q)) (lw0m_e N))
                Htot) as Hlow.
  pose proof (Qlt_trans c0 (2 * c0) (Qabs (lw0m_xL k - q)) Htwo Hlow)
    as Hmid.
  apply Qlt_to_QltT'. unfold Qdiv.
  exact (Qle_lt_trans _ c0 _ HthrQ Hmid).
Defined.

(* Escape-domain version of the premise face: the quantified domain shrinks
   to the escape face, the mu0 slot stays parameterized. *)
Definition lw1m_dom_face_r2 : Set :=
  forall (mu0 : nat) (c0 : Q),
    QltT 0 c0 ->
    forall q : Q,
      lw1m_escape_face q c0 -> lw1m_dist_face q mu0 c0.

(* Measure statement, escape-domain version: mu0 = 2, C = 2, c0 = 1. *)
Definition lw1m_measure_face_r2 : Set :=
  sigT (fun mu0 : nat =>
    sigT (fun _ : NatLe 2 mu0 =>
      sigT (fun C : nat =>
        forall q : Q,
          lw1m_escape_face q (1 # 1)%Q ->
          sigT (fun _ : lw1m_hit_face q mu0 C =>
            NatLe (lw1m_nsep q mu0 C) (lw1m_fuel q mu0 C))))).

(* Premise-free main theorem: the escape premise folds into the per-q slot,
   supply closes through the escape bridge and the in-budget hit lemma;
   the budget component follows lw5n_find_ub. *)
Theorem lw1m_measure_main_r2 : lw1m_measure_face_r2.
Proof.
  exists (Datatypes.S (Datatypes.S 0)).
  exists (NatLe_lift 2 2 (Nat.le_refl 2)).
  exists (Datatypes.S (Datatypes.S 0)).
  assert (Hc01 : QltT 0 (1 # 1)) by exact id_refl.
  assert (Hcal : QltT (1 # 1)
                   ((1 # 1) * (Z.of_nat (Datatypes.S (Datatypes.S 0)) # 1)%Q))
    by exact id_refl.
  intro q. intro Hesc.
  exists (lw1m_dist_to_nsep (Datatypes.S (Datatypes.S 0))
            (Datatypes.S (Datatypes.S 0)) (1 # 1)%Q q Hc01 Hcal
            (lw1m_escape_to_dist q (1 # 1)%Q (Datatypes.S (Datatypes.S 0))
               Hc01 Hesc)).
  unfold lw1m_nsep, lw1m_fuel.
  pose proof (lw5n_find_ub q
                (Datatypes.S (Datatypes.S 0)
                 * lw1m_hpow q (Datatypes.S (Datatypes.S 0)) + 4)%nat 0) as Hub.
  rewrite Nat.add_0_l in Hub. exact Hub.
Defined.

(* ============================================================ *)
(* Section 6. Real-layer certificate face (escape domain).      *)
(* ============================================================ *)

(* Real-layer certificate for escape rationals: an explicit positive Q
   constant c strictly smaller than the real distance between pi_geom and q. *)
Definition lw1m_bcert_face (q : Q) : Set :=
  sigT (fun c : Q => And (QltT 0 c)
          (real_lt (real_const c)
             (real_metric real_pi_geom (real_const q)))).

(* Escape implies the real-layer certificate: the guard premise is the
   escape face; the supply closes on landed members (the escape-to-distance
   member with the bridge real, the same-sequence identity with the Cauchy
   limit of the Leibniz column, the channel and the transport). *)
Theorem lw1m_escape_bcert :
  forall (a b : Q) (c0 : Q),
    QltT 0 (Qabs b) ->
    QltT 0 c0 ->
    lw1m_escape_face (a / b)%Q c0 -> lw1m_bcert_face (a / b)%Q.
Proof.
  intros a b c0 Hb Hc0 [N [HN1 Hwin]].
  pose proof (NatLe_drop 1 N HN1) as HN1n.
  pose proof (QltT_to_Qlt _ _ Hwin) as HgQ.
  pose proof (QltT_to_Qlt 0 c0 Hc0) as Hc0Q.
  assert (Hc2 : Qlt 0 (2 * c0)%Q).
  { apply (Qmult_lt_0_compat (2 # 1)%Q c0).
    - unfold Qlt. cbn [Qnum Qden]. lia.
    - exact Hc0Q. }
  assert (Hesc : QltT (lw0m_e N) (Qabs ((a / b - lw0m_xL N)%Q))).
  { apply Qlt_to_QltT.
    rewrite (Qabs_Qminus (a / b) (lw0m_xL N)).
    apply (Qle_lt_trans _ (lw0m_e N + 2 * c0)%Q _).
    - apply Qlt_le_weak.
      pose proof (proj2 (Qplus_lt_r 0%Q (2 * c0)%Q (lw0m_e N)) Hc2) as Hp.
      rewrite (Qplus_0_r (lw0m_e N)) in Hp.
      exact Hp.
    - exact HgQ. }
  assert (Hmarg : QleT' ((c0 + c0)%Q)
                    ((Qabs ((a / b - lw0m_xL N)%Q) - lw0m_e N)%Q)).
  { apply Qle_to_QleT'.
    rewrite (Qabs_Qminus (a / b) (lw0m_xL N)).
    pose proof (proj2 (Qplus_lt_l (lw0m_e N + 2 * c0)%Q
                        (Qabs ((lw0m_xL N - a / b)%Q)) (- (lw0m_e N)))
                 HgQ) as Hs.
    assert (Hcancel : ((lw0m_e N + 2 * c0) + (- (lw0m_e N)) == (2 * c0))%Q)
      by ring.
    rewrite Hcancel in Hs.
    assert (Hcc : ((c0 + c0) == (2 * c0))%Q) by ring.
    rewrite Hcc.
    apply Qlt_le_weak. exact Hs. }
  destruct (dmec_escape_to_dist_any lw0m_xL lw0m_e lw0m_tail_bounded_pi
              lw0m_vanish_pi (a / b)%Q N HN1n Hesc c0 Hc0 Hmarg)
    as [c [Hcpos HsepL]].
  exists (c / 2)%Q. split.
  - exact (lw3x_c2_pos c Hcpos).
  - exact (lw2t_sep_transport_sym real_pi_geom lw1m_piL_real (a / b)%Q c Hcpos
             (real_eq_sym lw1m_piL_real real_pi_geom lw1m_piL_eq_pi_geom)
             HsepL).
Defined.

(* ============================================================ *)
(* Section 7. Factorial-rate anchor faces.                      *)
(* ============================================================ *)

(* Factorial-rate anchor: the separation threshold is
   c0/((h+1)*(2h+22)!) - the factorial-rate replacement of the power budget. *)
Definition lw1m_fface (q : Q) (c0 : Q) : Set :=
  lw1m_dist_pt q
    ((c0 / ((Z.of_nat (lw1m_height q + 1) # 1)%Q
            * q_fact (2 * lw1m_height q + 22))%Q)%Q).

(* Threshold positivity: c0 > 0 and (h+1)*(2h+22)! > 0 give a positive
   threshold; positivity is closed under product and quotient, explicit Q
   stepping throughout. *)
Lemma lw1m_fface_thr_pos : forall (q : Q) (c0 : Q),
  QltT 0 c0 ->
  QltT 0 ((c0 / ((Z.of_nat (lw1m_height q + 1) # 1)%Q
                  * q_fact (2 * lw1m_height q + 22))%Q)%Q).
Proof.
  intros q c0 Hc0.
  assert (Hc0lt : Qlt 0 c0) by (exact (QltT_to_Qlt 0 c0 Hc0)).
  pose proof (NatLe_drop 2 (lw1m_height q) (lw1m_height_ge2 q)) as Hh2.
  assert (H31 : (3 <= lw1m_height q + 1)%nat) by lia.
  assert (H13 : (1 <= 3)%nat) by lia.
  pose proof (lw1m_zle_qle 1 3 H13) as Hq13.
  pose proof (lw1m_zle_qle 3 (lw1m_height q + 1) H31) as Hq3x.
  assert (H01 : Qlt 0 (1 # 1)) by exact (QltT_to_Qlt 0 (1 # 1) id_refl).
  pose proof (Qlt_le_trans 0 (1 # 1) ((3 # 1)%Q) H01 Hq13) as H03.
  assert (HxA : Qlt 0 ((Z.of_nat (lw1m_height q + 1) # 1)%Q))
    by exact (Qlt_le_trans 0 ((3 # 1)%Q)
                ((Z.of_nat (lw1m_height q + 1) # 1)%Q) H03 Hq3x).
  pose proof (q_fact_pos (2 * lw1m_height q + 22)) as HxB.
  assert (Hx : Qlt 0 (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                       * q_fact (2 * lw1m_height q + 22))%Q)).
  { destruct (Qlt_le_dec 0 (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                             * q_fact (2 * lw1m_height q + 22))%Q))
      as [Hyes | Hno]; [exact Hyes | exfalso].
    pose proof (Qmult_lt_compat_r 0
                  ((Z.of_nat (lw1m_height q + 1) # 1)%Q)
                  (q_fact (2 * lw1m_height q + 22))
                  (QltT_to_Qlt _ _ HxB) HxA) as Hp.
    rewrite Qmult_0_l in Hp.
    exact (Qlt_not_le 0 _ Hp Hno). }
  assert (Hxne : ~ (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                     * q_fact (2 * lw1m_height q + 22))%Q == 0)).
  { intro He. apply (Qlt_not_eq 0 _ Hx). apply Qeq_sym. exact He. }
  assert (Hinv : Qlt 0 (Qinv (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                               * q_fact (2 * lw1m_height q + 22))%Q))).
  { destruct (Qlt_le_dec 0 (Qinv (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                                   * q_fact (2 * lw1m_height q + 22))%Q)))
      as [Hyes | Hno]; [exact Hyes | exfalso].
    pose proof (Qmult_le_compat_r (Qinv (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                                         * q_fact (2 * lw1m_height q + 22))%Q))
                  0 (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                      * q_fact (2 * lw1m_height q + 22))%Q)
                  Hno (Qlt_le_weak 0 _ Hx)) as Hle.
    rewrite (Qmult_comm (Qinv (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                                * q_fact (2 * lw1m_height q + 22))%Q))
                  (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                    * q_fact (2 * lw1m_height q + 22))%Q)) in Hle.
    rewrite Qmult_inv_r in Hle by exact Hxne.
    rewrite Qmult_0_l in Hle.
    exact (Qlt_not_le 0 (1 # 1) H01 Hle). }
  unfold Qdiv.
  pose proof (Qmult_lt_compat_r 0 c0
                (Qinv (((Z.of_nat (lw1m_height q + 1) # 1)%Q
                        * q_fact (2 * lw1m_height q + 22))%Q))
                Hinv Hc0lt) as Hfin.
  rewrite Qmult_0_l in Hfin.
  exact (Qlt_to_QltT 0 _ Hfin).
Defined.

(* Factorial-dominance chain: q_pow (10/3) n <= q_fact n (n >= 22) --
   direct instantiation of the qualified factorial-dominance supply. *)
Theorem lw1m_ffact_dominates : forall b k : nat,
  QleT' (q_pow (10 # 3) (LW0PiIrrational.lw0_n_select b k))
        (q_fact (LW0PiIrrational.lw0_n_select b k)).
Proof.
  intros b k. exact (LW0PiIrrational.lw0_n_select_dominated b k).
Defined.

(* w0 core inequality: the quantitative core of the factorial-polynomial
   weak bound -- direct instantiation of the qualified supply. *)
Theorem lw1m_w0_lt1 : forall t : nat,
  QltT (q_pow (5 # 9) (22 + 2 * t) * (100 # 9)
        * LW0PiIrrational.lw0_q_of_nat (23 + 2 * t))
       (LW0PiIrrational.lw0_q_of_nat (24 + 2 * t)
        * q_pow (LW0PiIrrational.lw0_q_of_nat (11 + t)) (11 + t)).
Proof.
  intro t. exact (LW0PiIrrational.lw0_pi_w0_lt1_core t).
Defined.

(* ============================================================ *)
(* Section 8. Exit checks.                                      *)
(* ============================================================ *)

Check lw1m_height.
Check lw1m_nsep.
Check lw1m_measure_face.
Check lw1m_b_cert_face.
Check lw1m_measure_main.
Check lw1m_dist_face.
Check lw1m_dist_to_nsep.
Check lw1m_dom_face.
Check lw1m_escape_face.
Check lw1m_escape_to_dist.
Check lw1m_dom_face_r2.
Check lw1m_measure_face_r2.
Check lw1m_measure_main_r2.
Check lw1m_bcert_face.
Check lw1m_escape_bcert.
Check lw1m_fface.
Check lw1m_fface_thr_pos.
Check lw1m_ffact_dominates.
Check lw1m_w0_lt1.
Check LW0PiIrrational.lw0_n_select.
Check LW0PiIrrational.lw0_n_select_dominated.
Check LW0PiIrrational.lw0_pi_w0_lt1_core.

(* ============================================================ *)
(* Section 9. Assumption audit: one line per statement carrier. *)
(* ============================================================ *)

Print Assumptions lw1m_height_ge2.
Print Assumptions lw1m_hpow_S.
Print Assumptions lw1m_hpow_lb.
Print Assumptions lw1m_musearch_0.
Print Assumptions lw1m_musearch_S.
Print Assumptions lw1m_musearch_hit.
Print Assumptions lw1m_mu_char.
Print Assumptions lw1m_snq_pos.
Print Assumptions lw1m_snq_selfinv.
Print Assumptions lw1m_qnat_mul.
Print Assumptions lw1m_hpow_ge1.
Print Assumptions lw1m_hpowQ_pos.
Print Assumptions lw1m_dist_order_lb.
Print Assumptions lw1m_dist_order_ub.
Print Assumptions lw1m_dist_order_eps.
Print Assumptions lw1m_dist_outwin.
Print Assumptions lw1m_dist_to_nsep.
Print Assumptions lw1m_measure_main.
Print Assumptions lw1m_piL_eq_cauchy_piL.
Print Assumptions lw1m_piL_eq_pi_geom.
Print Assumptions lw1m_div_hpow_le.
Print Assumptions lw1m_escape_to_dist.
Print Assumptions lw1m_measure_main_r2.
Print Assumptions lw1m_escape_bcert.
Print Assumptions lw1m_fface_thr_pos.
Print Assumptions lw1m_ffact_dominates.
Print Assumptions lw1m_w0_lt1.
Print Assumptions lw1m_zround.
