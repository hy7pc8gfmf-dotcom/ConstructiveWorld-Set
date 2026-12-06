(* ========================================================================= *)
(* Module   : lw0leaf_lw01                                                   *)
(* Mission. Constructive separation of the geometric pi constant from any    *)
(*   rational q := a / b.  A decidable bool gate opens the outer branch      *)
(*   when the window width (lw0m_e N + 2*c0) is strictly below the point     *)
(*   distance Qabs (lw0m_xL N - q); under that guard together with           *)
(*   QltT 0 c0 and QltT 0 (Qabs b), the module produces a witness c with     *)
(*   QltT 0 c and real_lt (real_const c)                                     *)
(*   (real_metric real_pi_geom (real_const (a / b))), a sigT-carried         *)
(*   intermediate form on the way to the unconditional separation of         *)
(*   pi_geom from every rational.                                            *)
(* Dependencies. Stdlib QArith.QArith, QArith.Qabs, QArith.Qminmax, Lia,     *)
(*   ZArith; development members S01_BaseRing, S02_CauchyComplete,           *)
(*   S03_QExp, S10_KVQuantTrig, PiEnvelope, UpReqIrrationalCriterion,        *)
(*   UpReqAltSumPos, LW2TrigBridge, LW0MLicBridge, LW0PiIrrational.          *)
(* References. UpReqIrrationalCriterion (lic_tail_bounded, lic_metric_proj), *)
(*   LW0MLicBridge (lw0m_xL, lw0m_e, lw0m_tail_bounded_pi,                   *)
(*   lw0m_metric_congr), LW2TrigBridge (lw2_channel_f1_closed),              *)
(*   S10_KVQuantTrig (real_pi_geom, cauchy_real_pi_leibniz,                  *)
(*   real_pi_leibniz_proj), S03_QExp (real_metric).                          *)
(* Constructivity. All conclusions live in Set (sigT, And, QltT, real_lt);   *)
(*   proofs are constructive, every declared statement is closed under the   *)
(*   global context, and [coqchk] reports [Axioms: none].                    *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <leaf dir> ""       *)
(*   lw0leaf_lw01.v                                                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import Lia ZArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import UpReqIrrationalCriterion.
Require Import UpReqAltSumPos.
Require Import LW2TrigBridge.
Require Import LW0MLicBridge.
Require Import LW0PiIrrational.

Section LW0LeibSeparationSkel.

(* ============================================================ *)
(* Section 0. Decidable gate predicate and Qabs elimination      *)
(*   helpers (the Q-decidable face of the outer branch).         *)
(* ============================================================ *)

(* Gate: the outer branch opens when the three-way comparison puts the       *)
(* window width (e N + 2*c0) strictly below the point distance               *)
(* Qabs (xL N - q); the result is a bool, decidable, and checkable by        *)
(* vm_compute on concrete instances.                                         *)
Definition leibsep_gate_open (q : Q) (N : nat) (c0 : Q) : bool :=
  match (lw0m_e N + 2 * c0) ?= Qabs ((lw0m_xL N - q)%Q) with
  | Lt => true
  | _ => false
  end.

(* Gate truth implies the guard premise on the Set face (QltT).  QltT is a   *)
(* Set-valued Id form; the CompareSpec eliminator does not target Set, so    *)
(* the comparison inductive is analyzed by a direct destruct instead: the    *)
(* Eq and Gt branches contradict gate truth and close by discriminate, and   *)
(* the Lt branch is restored through the defining form of Qlt.               *)
Lemma leibsep_gate_open_true : forall (q : Q) (N : nat) (c0 : Q),
  leibsep_gate_open q N c0 = true ->
  QltT (lw0m_e N + 2 * c0) (Qabs ((lw0m_xL N - q)%Q)).
Proof.
  intros q N c0 H. unfold leibsep_gate_open in H.
  destruct (lw0m_e N + 2 * c0 ?= Qabs ((lw0m_xL N - q)%Q))%Q eqn:Hcmp.
  - discriminate H.
  - apply Qlt_to_QltT. apply Qlt_alt. exact Hcmp.
  - discriminate H.
Qed.

(* ============================================================ *)
(* Section 0 continued. Purely constructive Q linear-order       *)
(*   toolkit: well-foundedness bridges for Qlt/Qle, positivity   *)
(*   literals, the opp swap, the summation lemmas, and the nat   *)
(*   positivity family.                                         *)
(* ============================================================ *)

Lemma leibsep_qlt_wd2 : forall a b c e : Q,
  a == c -> b == e -> Qlt a b -> Qlt c e.
Proof.
  intros a b c e Hac Hbe H.
  rewrite <- Hac. rewrite <- Hbe. exact H.
Qed.

Lemma leibsep_qle_wd2 : forall a b c e : Q,
  a == c -> b == e -> Qle a b -> Qle c e.
Proof.
  intros a b c e Hac Hbe H.
  rewrite <- Hac. rewrite <- Hbe. exact H.
Qed.

Lemma leibsep_qlt_minus : forall x y : Q, Qlt x y -> Qlt 0 (y - x).
Proof. intros x y H. exact (proj1 (Qlt_minus_iff x y) H). Qed.

Lemma leibsep_qlt_of_minus : forall x y : Q, Qlt 0 (y - x) -> Qlt x y.
Proof. intros x y H. exact (proj2 (Qlt_minus_iff x y) H). Qed.

Lemma leibsep_qle_minus : forall x y : Q, Qle x y -> Qle 0 (y - x).
Proof. intros x y H. exact (proj1 (Qle_minus_iff x y) H). Qed.

Lemma leibsep_qle_of_minus : forall x y : Q, Qle 0 (y - x) -> Qle x y.
Proof. intros x y H. exact (proj2 (Qle_minus_iff x y) H). Qed.

Lemma leibsep_qlt_1 : Qlt 0 1.
Proof. unfold Qlt. simpl. reflexivity. Qed.

Lemma leibsep_qlt_half : Qlt 0 (1 # 2).
Proof. unfold Qlt. simpl. reflexivity. Qed.

Lemma leibsep_qlt_half_1 : Qlt (1 # 2) 1.
Proof. unfold Qlt. simpl. reflexivity. Qed.

Lemma leibsep_qlt_5 : Qlt 0 (5 # 1).
Proof. unfold Qlt. simpl. reflexivity. Qed.

Lemma leibsep_qlt_84 : Qlt 0 (84 # 1).
Proof. unfold Qlt. simpl. reflexivity. Qed.

Lemma leibsep_qle_half : Qle 0 (1 # 2).
Proof. unfold Qle. simpl. discriminate. Qed.

Lemma leibsep_qle_one : Qle 0 1.
Proof. unfold Qle. simpl. discriminate. Qed.

Lemma leibsep_qlt_of_half : forall x : Q, Qlt 0 x -> Qlt 0 ((1 # 2) * x).
Proof.
  intros x Hx.
  pose proof (Qmult_lt_compat_r 0 (1 # 2) x Hx leibsep_qlt_half) as Hp.
  rewrite (Qmult_0_l x) in Hp. exact Hp.
Qed.

Lemma leibsep_qle_opp_swap : forall b s : Q, Qle (- b) s -> Qle (- s) b.
Proof.
  intros b s H.
  apply (leibsep_qle_wd2 (Qopp s) (Qopp (Qopp b)) (Qopp s) b
           (Qeq_refl (Qopp s)) (Qopp_involutive b)).
  exact (Qopp_le_compat (Qopp b) s H).
Qed.

Lemma leibsep_qlt_sum_weak : forall X Y : Q, Qlt 0 X -> Qle 0 Y -> Qlt 0 (X + Y).
Proof.
  intros X Y HX HY.
  assert (Ecomm : (Y + X)%Q == (X + Y)%Q) by ring.
  apply (leibsep_qlt_wd2 0 (Y + X)%Q 0 (X + Y)%Q (Qeq_refl 0) Ecomm).
  apply (Qlt_le_trans 0 X (Y + X)%Q HX).
  apply (leibsep_qle_wd2 (0 + X)%Q (Y + X)%Q X (Y + X)%Q
           (Qplus_0_l X) (Qeq_refl (Y + X)%Q)).
  exact (proj2 (Qplus_le_l 0 Y X) HY).
Qed.

Lemma leibsep_qlt_sum : forall X Y : Q, Qlt 0 X -> Qlt 0 Y -> Qlt 0 (X + Y).
Proof.
  intros X Y HX HY.
  apply leibsep_qlt_sum_weak; [ exact HX | apply Qlt_le_weak; exact HY ].
Qed.

Lemma leibsep_nat_pos_add : forall k X : nat, (1 <= k)%nat -> (0 < k + X)%nat.
Proof.
  intros k X Hk.
  apply (Nat.le_trans 1 k (k + X)%nat Hk (Nat.le_add_r k X)).
Qed.

Lemma leibsep_nat_pos2 : forall a : nat, (0 < 2 * a + 2)%nat.
Proof.
  intros a. rewrite Nat.add_comm.
  apply (leibsep_nat_pos_add 2 (2 * a)).
  apply Nat.le_succ_diag_r.
Qed.

Lemma leibsep_nat_pos3 : forall a : nat, (0 < 2 * a + 3)%nat.
Proof.
  intros a. rewrite Nat.add_comm.
  apply (leibsep_nat_pos_add 3 (2 * a)).
  apply (Nat.le_trans 1 2 3 (Nat.le_succ_diag_r 1) (Nat.le_succ_diag_r 2)).
Qed.

Lemma leibsep_nat_pos23 : forall a b : nat, (0 < 2 * a + 2 * b + 3)%nat.
Proof.
  intros a b. rewrite Nat.add_comm.
  apply (leibsep_nat_pos_add 3 (2 * a + 2 * b)%nat).
  apply (Nat.le_trans 1 2 3 (Nat.le_succ_diag_r 1) (Nat.le_succ_diag_r 2)).
Qed.

Lemma leibsep_nat_pos24 : forall a b : nat, (0 < 2 * a + 2 * b + 4)%nat.
Proof.
  intros a b. rewrite Nat.add_comm.
  apply (leibsep_nat_pos_add 4 (2 * a + 2 * b)%nat).
  apply (Nat.le_trans 1 2 4 (Nat.le_succ_diag_r 1)
           (Nat.le_trans 2 3 4 (Nat.le_succ_diag_r 2) (Nat.le_succ_diag_r 3))).
Qed.

(* The Qlt facts above lift to the Set face through Qlt_to_QltT. *)
Lemma leibsep_qabs_low : forall d t : Q, Qlt (Qabs d) t -> Qlt (- t) d.
Proof.
  intros d t H.
  destruct (Qlt_le_dec d 0) as [Hd | Hd].
  - assert (Habs : Qabs d == (- d)%Q)
      by (apply Qabs_neg; apply Qlt_le_weak; exact Hd).
    assert (Hdlt : Qlt (- d) t)
      by (apply (leibsep_qlt_wd2 (Qabs d) t (- d) t
                  Habs (Qeq_refl t) H)).
    assert (Hdpos : Qlt 0 (- d)%Q)
      by (apply (leibsep_qlt_wd2 0 (0 - d)%Q 0 (- d)%Q
                  (Qeq_refl 0) (Qplus_0_l (- d)%Q)
                  (leibsep_qlt_minus d 0 Hd))).
    apply QltT_to_Qlt. apply q_abs_gt_neg.
    + apply Qlt_to_QltT. exact (Qlt_trans 0 (- d) t Hdpos Hdlt).
    + apply Qlt_to_QltT. exact H.
  - assert (Habs : Qabs d == d) by (apply Qabs_pos; exact Hd).
    assert (Hdlt : Qlt d t)
      by (apply (leibsep_qlt_wd2 (Qabs d) t d t Habs (Qeq_refl t) H)).
    apply QltT_to_Qlt. apply q_abs_gt_neg.
    + apply Qlt_to_QltT. exact (Qle_lt_trans 0 d t Hd Hdlt).
    + apply Qlt_to_QltT. exact H.
Qed.

(* ============================================================ *)
(* Section 1. Part A: the Q-level outer-branch kernel.  The      *)
(*   guard (e N + 2*c0 < |xL N - q|) together with tail control  *)
(*   (|xL m - xL N| < e N for m >= N, N >= 1) collapses the      *)
(*   triangle to |xL m - q| > 2*c0 for every m >= N, with the    *)
(*   witness N itself.                                           *)
(* ============================================================ *)

Lemma leibsep_q_kernel_guarded :
  forall (q : Q) (N : nat) (c0 : Q),
    (1 <= N)%nat ->
    QltT (lw0m_e N + 2 * c0) (Qabs ((lw0m_xL N - q)%Q)) ->
    sigT (fun M : nat => forall m : nat, NatLe M m ->
      QltT (2 * c0)%Q (Qabs ((lw0m_xL m - q)%Q))).
Proof.
  intros q N c0 HN1 Hguard.
  exists N. intros m Hm.
  apply Qlt_to_QltT.
  assert (Htail : Qlt (Qabs ((lw0m_xL m - lw0m_xL N)%Q)) (lw0m_e N)).
  { apply QltT_to_Qlt.
    exact (lw0m_tail_bounded_pi N m HN1 (NatLe_drop _ _ Hm)). }
  assert (Hgr : Qlt (lw0m_e N + 2 * c0) (Qabs ((lw0m_xL N - q)%Q)))
    by (apply QltT_to_Qlt; exact Hguard).
  (* Triangle: xL N - q = (xL m - q) + (xL N - xL m); collapse under Qabs. *)
  assert (Htri0 : Qle (Qabs (((lw0m_xL m - q) + (lw0m_xL N - lw0m_xL m))%Q))
                      (Qabs ((lw0m_xL m - q)%Q)
                       + Qabs ((lw0m_xL N - lw0m_xL m)%Q)))
    by apply Qabs_triangle.
  assert (HabsEq : Qabs (((lw0m_xL m - q) + (lw0m_xL N - lw0m_xL m))%Q)
                   == Qabs ((lw0m_xL N - q)%Q))
    by (apply Qabs_wd; ring).
  rewrite HabsEq in Htri0.
  (* Tail alignment through Qabs_Qminus (precedent in UpReqIrrationalCriterion). *)
  rewrite (Qabs_Qminus (lw0m_xL N) (lw0m_xL m)) in Htri0.
  pose proof (Qlt_le_trans _ _ _ Hgr Htri0) as H1.
  pose proof (proj2 (Qplus_lt_r (Qabs ((lw0m_xL m - lw0m_xL N)%Q))
                      (lw0m_e N) (Qabs ((lw0m_xL m - q)%Q))) Htail) as H2.
  pose proof (leibsep_qlt_minus _ _ (Qlt_trans _ _ _ H1 H2)) as Hp.
  assert (E : ((Qabs ((lw0m_xL m - q)%Q)
                + lw0m_e N)
               - (lw0m_e N + 2 * c0))%Q
              == (Qabs ((lw0m_xL m - q)%Q) - 2 * c0)%Q) by ring.
  rewrite E in Hp.
  exact (leibsep_qlt_of_minus _ _ Hp).
Qed.

(* ============================================================ *)
(* Section 2. Part B: the lift bridges.                          *)
(*   1. Metric projection of the Leibniz pi column:              *)
(*      projT1 (real_metric pi_L (const q)) k = |xL k - q|, via  *)
(*      lic_metric_proj plus the definitional projection         *)
(*      real_pi_leibniz_proj.                                    *)
(*   2. Metric transport to pi_geom: real_eq pi_geom pi_L        *)
(*      (lw2_channel_f1_closed, premise-free), pointwise in eps  *)
(*      through lw0m_metric_congr.                               *)
(* ============================================================ *)

Lemma leibsep_piL_metric_proj : forall (q : Q) (k : nat),
  projT1 (real_metric cauchy_real_pi_leibniz (real_const q)) k
    == Qabs ((lw0m_xL k - q)%Q).
Proof.
  intros q k.
  rewrite (lic_metric_proj cauchy_real_pi_leibniz q k).
  rewrite (qeqT_imp_qeq _ _ (real_pi_leibniz_proj k)).
  reflexivity.
Qed.

Lemma leibsep_metric_pi_transport : forall (q eps : Q), QltT 0 eps ->
  sigT (fun Nr : nat => forall m : nat, NatLe Nr m ->
    QltT (Qabs (projT1 (real_metric real_pi_geom (real_const q)) m
                  - Qabs ((lw0m_xL m - q)%Q))) eps).
Proof.
  intros q eps Heps.
  destruct (lw0m_metric_congr real_pi_geom cauchy_real_pi_leibniz
              (real_const q) lw2_channel_f1_closed eps Heps) as [Nr HNr].
  exists Nr. intros m Hm.
  (* Definitional closure: projT1 (real_metric pi_L (const q)) m is          *)
  (* convertible with Qabs (xL m - q), since lic_metric_proj and             *)
  (* real_pi_leibniz_proj each close by reflexivity; HNr therefore matches   *)
  (* this statement as-is, and exact closes without rewriting on the QltT    *)
  (* index face.                                                             *)
  exact (HNr m Hm).
Qed.

(* ============================================================ *)
(* Section 3. The alpha-form guarded intermediate theorem.       *)
(*   The conclusion is shaped exactly like the final form (sigT  *)
(*   c with QltT 0 c and real_lt c (|pi_geom - a/b|)); the gate  *)
(*   condition sits in an explicit premise position and is       *)
(*   discharged by the beta chain once the inner branch closes,  *)
(*   yielding the unconditional form.  The witness is c := c0;   *)
(*   the eps position (1/2)*c0 comes from the transport, the     *)
(*   whole Q-level chain is purely constructive, and the exit    *)
(*   returns to the Set face.                                    *)
(* ============================================================ *)

Theorem leibsep_pi_sep_alpha_guarded :
  forall (a b : Q) (N : nat) (c0 : Q),
    QltT 0 (Qabs b) ->
    (1 <= N)%nat ->
    QltT 0 c0 ->
    QltT (lw0m_e N + 2 * c0) (Qabs ((lw0m_xL N - a / b)%Q)) ->
    sigT (fun c : Q => And (QltT 0 c)
            (real_lt (real_const c)
               (real_metric real_pi_geom (real_const (a / b))))).
Proof.
  intros a b N c0 Hb HN1 Hc0 Hguard.
  destruct (leibsep_q_kernel_guarded (a / b)%Q N c0 HN1 Hguard) as [M HM].
  assert (Heps2 : QltT 0 ((1 # 2) * c0)%Q).
  { apply Qlt_to_QltT.
    assert (Hc0' : Qlt 0 c0) by (apply QltT_to_Qlt; exact Hc0).
    pose proof (leibsep_qlt_of_half c0 Hc0') as Hp. exact Hp. }
  destruct (leibsep_metric_pi_transport (a / b)%Q ((1 # 2) * c0)%Q Heps2)
    as [Nr HNr].
  exists c0. split.
  - exact Hc0.
  - exists ((1 # 2) * c0)%Q. split.
    + exact Heps2.
    + exists (Nat.max M Nr). intros n Hn.
      assert (HMaxM : NatLe M n).
      { apply NatLe_lift.
        pose proof (NatLe_drop (Nat.max M Nr) n Hn) as Hmax.
        apply (Nat.le_trans M (Nat.max M Nr) n (Nat.le_max_l M Nr) Hmax). }
      assert (HMaxN : NatLe Nr n).
      { apply NatLe_lift.
        pose proof (NatLe_drop (Nat.max M Nr) n Hn) as Hmax.
        apply (Nat.le_trans Nr (Nat.max M Nr) n (Nat.le_max_r M Nr) Hmax). }
      pose proof (QltT_to_Qlt _ _ (HM n HMaxM)) as Hk.
      pose proof (QltT_to_Qlt _ _ (HNr n HMaxN)) as Ht.
      pose proof (leibsep_qabs_low _ _ Ht) as Htlo.
      (* After restating in the pure c0 form, exact closes by conversion:     *)
      (* projT1 (real_const c0) n is convertible with c0 (real_const is a     *)
      (* transparent definition); a Qeq rewrite cannot hit the QltT index     *)
      (* face, as in Section 2.                                               *)
      assert (Hfin : Qlt ((1 # 2) * c0)
                     (projT1 (real_metric real_pi_geom (real_const (a / b))) n
                      - c0)%Q).
      { pose proof (leibsep_qlt_minus _ _ Hk) as HX.
        pose proof (leibsep_qlt_minus _ _ Htlo) as HY0.
        assert (EY : ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                       - Qabs ((lw0m_xL n - (a / b)%Q)%Q))
                      - - ((1 # 2) * c0))%Q
                     == ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                          - Qabs ((lw0m_xL n - (a / b)%Q)%Q)) + (1 # 2) * c0)%Q) by ring.
        assert (ESUM : (Qabs ((lw0m_xL n - (a / b)%Q)%Q) - 2 * c0
                        + ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                           - Qabs ((lw0m_xL n - (a / b)%Q)%Q)) + (1 # 2) * c0))%Q
                       == ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                            - c0) - (1 # 2) * c0)%Q) by ring.
        assert (HS : Qlt 0 ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                             - c0) - (1 # 2) * c0)%Q).
        { apply (leibsep_qlt_wd2 0
                   (Qabs ((lw0m_xL n - (a / b)%Q)%Q) - 2 * c0
                    + ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                        - Qabs ((lw0m_xL n - (a / b)%Q)%Q)) + (1 # 2) * c0))%Q
                   0
                   ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                     - c0) - (1 # 2) * c0)%Q
                   (Qeq_refl 0) ESUM).
          apply (leibsep_qlt_sum (Qabs ((lw0m_xL n - (a / b)%Q)%Q) - 2 * c0)%Q
                   ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                     - Qabs ((lw0m_xL n - (a / b)%Q)%Q)) + (1 # 2) * c0)%Q).
          - exact HX.
          - exact (leibsep_qlt_wd2 0
                     ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                       - Qabs ((lw0m_xL n - (a / b)%Q)%Q))
                      - - ((1 # 2) * c0))%Q
                     0
                     ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                       - Qabs ((lw0m_xL n - (a / b)%Q)%Q)) + (1 # 2) * c0)%Q
                     (Qeq_refl 0) EY HY0). }
        exact (proj2 (Qlt_minus_iff ((1 # 2) * c0)
                        ((projT1 (real_metric real_pi_geom (real_const (a / b))) n
                          - c0)%Q)) HS). }
      apply Qlt_to_QltT. exact Hfin.
Qed.

(* Two concrete open-gate instances, spot-checked by vm_compute: the witness  *)
(* chain is genuinely computed, not vacuous.  For q := 0: e 1 = 5/3 below    *)
(* |xL 1 - 0| = 304/105, with c0 := 1/10.  For q := 3: N := 25, e 25 = 5/51, *)
(* and |xL 25 - 3| is about 0.134, above 5/51 + 1/500.                        *)
Lemma leibsep_gate_sample_zero :
  leibsep_gate_open 0%Q 1%nat (1 # 10)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma leibsep_gate_sample_three :
  leibsep_gate_open 3%Q 25%nat (1 # 1000)%Q = true.
Proof. vm_compute. reflexivity. Qed.

End LW0LeibSeparationSkel.

(* ============================================================ *)
(* Section 4. Inner-branch region (Part C: the Niven slack       *)
(*   chain).  The statement face below is frozen here as the     *)
(*   target for the later construction stages.                   *)
(* ============================================================ *)
(* Two-branch engine shell: the gate decision runs the Q three-way            *)
(* comparison of |xL N - q| against (e N + 2*c0).  The outer branch (Lt) is   *)
(* closed above; the inner branch (Le) is discharged by the Niven slack       *)
(* chain, eliminating Id false true into the same sigT goal.  The chain's     *)
(* premise |pi - q| <= delta lives inside the decidable branch, and its       *)
(* contradiction is produced by the mathematical engine itself, not quoted    *)
(* from a globally false statement.                                           *)
(*                                                                            *)
(* Frozen statement, form one (the final alpha form; to be named             *)
(* leibsep_pi_rational_unconditional and merged with the Section 3 theorem    *)
(* once the beta chain discharges the guard):                                 *)
(*   Theorem leibsep_pi_rational_unconditional :                              *)
(*     forall a b : Q,                                                        *)
(*       QltT 0 (Qabs b) ->                                                   *)
(*       sigT (fun c : Q => And (QltT 0 c)                                    *)
(*               (real_lt (real_const c)                                      *)
(*                  (real_metric real_pi_geom (real_const (a / b))))).        *)
(*                                                                            *)
(* Frozen statement, form two (the unconditional Q-level kernel,            *)
(* the inner engine of the final form):                                       *)
(*   Theorem leibsep_q_kernel :                                               *)
(*     forall q : Q,                                                          *)
(*       sigT (fun c : Q => And (QltT 0 c)                                    *)
(*         (sigT (fun N : nat => forall m : nat, NatLe N m ->                 *)
(*           QltT c (Qabs ((lw0m_xL m - q)%Q))))).                            *)
(*                                                                            *)
(* Frozen statement, form three (lic interface form, the                    *)
(* premise-free variant of the escape-window member lw0m_escape_at_cond of   *)
(* LW0LicAdapt; one-line rehoming lifts it to the unconditional form):        *)
(*   Lemma leibsep_escape_window_at :                                         *)
(*     forall a b : Q,                                                        *)
(*       QltT 0 (Qabs b) ->                                                   *)
(*       sigT (fun n : nat => And ((1 <= n)%nat)                              *)
(*               (QltT (lw0m_e n) (Qabs ((a / b - lw0m_xL n)%Q)))).           *)
(*                                                                            *)
(* Open items feeding the later stages (names follow the source development): *)
(*  G4a pin slack member: |sin q| <= delta' and cos q <= -1 + delta', as      *)
(*    the slack forms of lw0_pi_pin_sin_zero and of the cos pin member,       *)
(*    with the S10 cauchy_real_sin tail family plus lw0_pitB_conv_sin_tail    *)
(*    and lw0_sin_plus_eq_compat.                                             *)
(*  G4b W-band (10/3 + delta) slack family: slack versions of the four        *)
(*    lw0_Wb members, namely decr, ratio_bound, lt01, altseq_cauchy.          *)
(*  G3 premise-free re-supply of the q band (prerequisite of G4b):            *)
(*    real_pi_geom_gt_three and real_pi_geom_lt_ten_thirds in S10, with the   *)
(*    lw0_real_lt_const_Qlt transport.                                        *)
(*  G4c IBP telescope slack members (the single core): lw0_pitB_bridge,       *)
(*    the lw0_pi_transport_Wb_K baseline, its ht_gap bearer, and              *)
(*    lw0_pitB_pair_telescope; the assume-position gap there is to be         *)
(*    promoted to a theorem (fallback if the two stages do not close: keep    *)
(*    the alpha guarded form with the gap carried in an explicit premise      *)
(*    position).                                                              *)
(*  G4d two-sided squeeze gate: integrality via lw0_K_integer, the            *)
(*    premise-free lw0_pi_contra_gate, lw0_pi_w0_lt1_core together with the   *)
(*    d0 amplification, and the lw0_n_select family;                          *)
(*    1 - Lambda(delta, n) < K / q_fact n < Lambda(delta, n) with             *)
(*    Lambda < 1/2 yields Id false true.                                      *)
(*  G6 canonical-pair helper family: lw0_pi_b_den_pos and                     *)
(*    lw0_pi_qdiv_one_self, by direct substitution.                           *)
(*  G5 bridge between the leiblw column and the pi_L column (optional,        *)
(*    footnote-level linkage only): leiblw_S_SS and lp_pair.                  *)
(*  Closed: G1 (lw0m_metric_congr available upstream), G2 (Section 2          *)
(*    leibsep_piL_metric_proj), G0 (the Section 3 alpha guarded form).        *)
(* ============================================================ *)
