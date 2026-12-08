(* LW0LeibSeparation -- pi_geom separation leaf; five-field header (English).
   Mission (Purpose): for every rational a/b, the unconditional explicit distance
   separation of pi_geom. This piece closes the whole outer branch of the
   two-branch engine: Q bool exit gate -> Q kernel outer branch (window-distance
   three-point inequality) -> lifting bridges (pi_L metric projection + pi_geom
   cross-shore transport) -> alpha guarded-form theorem (guard premise explicit;
   conclusion literally isomorphic to the 550 case-1 final form; witness c
   computed by the guard, never by a vacuous premise). Inner branch (Niven
   slack chain G4a-d): statement face frozen in the section 4 comments,
   continued by slices S3-S5; no unclosed statement is landed here.
   Source: Main repo Local piece LW0LeibSeparation, md5 prefix eb42d364 (final-form isomorphic), line span 1-5723.
   Dependencies (Depends): S01_BaseRing, S02_CauchyComplete, S03_QExp,
   S10_KVQuantTrig, PiEnvelope, UpReqIrrationalCriterion, UpReqAltSumPos,
   LW2TrigBridge, LW0MLicBridge, LW0PiIrrational; Stdlib QArith, Lia, ZArith.
   References: 550 source II.1/III/VI; UpReqIrrationalCriterion.v :237/:242/:247/:277; LW0LicAdapt.v :58/:98.
   Constructivity: zero axiom declarations, zero proof abandonment; every
   closed statement ends with Print Assumptions = Closed; statement face
   Set-carried with no Prop leakage; in-proof Prop (Qlt/Qle) is scaffold only,
   exits return to Set via QltT; witness c := c0 comes from the bool exit gate
   (550 VI.4 special clause).
   Build: rocq c -native-compiler no -q -Q . "" Local/LW0LeibSeparation.v
   (cpu_guard wrapped, Local logical prefix). Gate status: measured in this
   wave -- compile rc=0, PA Closed, probe magic=0, gate4 FAIL=0, CJK zero.
   Custodian: LeibSep seed seat, December 2026. *)
(* Alignment anchors: UpReqIrrationalCriterion.v :237-280 | LW0MLicBridge.v :16/:20/:28/:72 | LW2TrigBridge.v :132 | S10_KVQuantTrig.v :3038/:8559 | S02_CauchyComplete.v :465/:534/:929. *)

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
(* Section 0: exit gate and Qabs-elimination micro-lemmas (outer-branch Q decidable face). *)
(* ============================================================ *)

(* Exit gate: the outer-branch opening decision takes the Lt case of the Qcompare *)
(* three-way split (window distance e N plus doubled precision 2*c0 strictly below the point distance |xL N - q|; bool-valued, decidable, instance-checkable by vm_compute). *)
Definition leibsep_gate_open (q : Q) (N : nat) (c0 : Q) : bool :=
  match (lw0m_e N + 2 * c0) ?= Qabs ((lw0m_xL N - q)%Q) with
  | Lt => true
  | _ => false
  end.

(* Gate true => guard premise holds (Set-level QltT). Route: QltT is Set-valued (S02 Id form); *)
(* CompareSpec elimination into Set is illegal (first-compile red, measured) -- instead induct on the comparison itself and destruct directly: *)
(* Eq/Gt branches contradict the gate-true assumption and close by discriminate; the Lt branch is recovered from the definitional Qlt form. *)
(* ============================================================ *)
(* Section 0': purely constructive Q linear-order toolkit (micro-elimination face: shore-swap bridges + positivity literals + opp shore-swap *)
(* + summation helpers + nat positivity family; all pre-verified via the probe581 checks). *)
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

(* then lift to Set via Qlt_to_QltT. *)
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

(* Qabs upper bound => one-sided lower bound (extracted the same way as the Habs2 segment of window piece leiblw_S_tail_two_sided). *)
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
    exact (QltT_to_Qlt (- t)%Q d
            (q_abs_gt_neg d t
              (Qlt_to_QltT 0 t (Qlt_trans 0 (- d) t Hdpos Hdlt))
              (Qlt_to_QltT (Qabs d) t H))).
  - assert (Habs : Qabs d == d) by (apply Qabs_pos; exact Hd).
    assert (Hdlt : Qlt d t)
      by (apply (leibsep_qlt_wd2 (Qabs d) t d t Habs (Qeq_refl t) H)).
    exact (QltT_to_Qlt (- t)%Q d
            (q_abs_gt_neg d t
              (Qlt_to_QltT 0 t (Qle_lt_trans 0 d t Hd Hdlt))
              (Qlt_to_QltT (Qabs d) t H))).
Qed.

(* ============================================================ *)
(* Section 1, part A: Q kernel outer branch (micro proof chain of 550 source section III part A) *)
(* guard e N + 2*c0 < |xL N - q| plus tail control |xL m - xL N| < e N (m >= N >= 1) *)
(* => triangle collapse |xL m - q| > 2*c0 (for all m >= N; witness N itself). *)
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
  (* Triangle: xL N - q = (xL m - q) + (xL N - xL m), collapsed under the absolute value *)
  assert (Htri0 : Qle (Qabs (((lw0m_xL m - q) + (lw0m_xL N - lw0m_xL m))%Q))
                      (Qabs ((lw0m_xL m - q)%Q)
                       + Qabs ((lw0m_xL N - lw0m_xL m)%Q)))
    by apply Qabs_triangle.
  assert (HabsEq : Qabs (((lw0m_xL m - q) + (lw0m_xL N - lw0m_xL m))%Q)
                   == Qabs ((lw0m_xL N - q)%Q))
    by (apply Qabs_wd; ring).
  rewrite HabsEq in Htri0.
  (* Tail-control alignment: Qabs_Qminus (eq-based; in-tree precedent UpReqIrrationalCriterion :271) *)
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
(* Section 2, part B: lifting bridges (550 source section III part B; gap G2 discharged here) *)
(* (1) pi_L metric projection: projT1 (real_metric pi_L (const q)) k = |xL k - q| *)
(* (via the generic lic_metric_proj plus the definitional projection real_pi_leibniz_proj). *)
(* (2) pi_geom cross-shore transport: real_eq pi_geom pi_L (zero-premise lw2_channel_f1_closed) *)
(* made pointwise in eps via lw0m_metric_congr. *)
(* ============================================================ *)

Lemma leibsep_piL_metric_proj : forall (q : Q) (k : nat),
  projT1 (real_metric cauchy_real_pi_leibniz (real_const q)) k
    == Qabs ((lw0m_xL k - q)%Q).
Proof.
  intros q k.
  rewrite (lic_metric_proj cauchy_real_pi_leibniz q k).
  rewrite (qeqT_imp_qeq (projT1 cauchy_real_pi_leibniz k)
            (lp_four * lp_odd k) (real_pi_leibniz_proj k)).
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
  (* Theorematic closure: projT1 (real_metric pi_L (const q)) m === Qabs (lw0m_xL m - q) *)
(* is the definitional identity of lic_metric_proj + real_pi_leibniz_proj (both close by reflexivity), *)
(* so HNr and this statement are convertible -- exact closes directly, with zero rewrites touching the QltT type index. *)
  exact (HNr m Hm).
Qed.

(* ============================================================ *)
(* Section 3: alpha guarded-form intermediate delivery theorem (550 source gap G0 = the acceptance item of this piece) *)
(* conclusion literally isomorphic to the case-1 final form (sigT c, QltT 0 c and real_lt c (|pi_geom - a/b|)); *)
(* guard assumption = the exit condition at an explicit premise position; once the inner branch closes in S3-S5, the beta chain discharges the guard into the unconditional form. *)
(* witness c := c0: the precision (1#2)*c0 slot takes the transport eps; the whole Q-level chain closes constructively and exits back to Set. *)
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
      (* after the pure-c0-form statement, exact closes by conversion: projT1 (real_const c0) n === c0 *)
      (* (real_const is definitionally transparent; Qeq-rewriting cannot hit the QltT type index, same as above). *)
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

(* Two true-gate instances (vm_compute spot checks: machine-kernel endorsement that the witness chain computes genuinely, not vacuously); *)
(* q := 0：e 1 ＝ 5/3 < |xL 1 − 0| ＝ 304/105，c0 := 1/10；                   *)
(* q := 3：N := 25，e 25 ＝ 5/51，|xL 25 − 3| ≈ 0.134 > 5/51 + 1/500）。       *)
Lemma leibsep_gate_sample_zero :
  leibsep_gate_open 0%Q 1%nat (1 # 10)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma leibsep_gate_sample_three :
  leibsep_gate_open 3%Q 25%nat (1 # 1000)%Q = true.
Proof. vm_compute. reflexivity. Qed.

End LW0LeibSeparationSkel.

(* ============================================================ *)
(* Section 4: inner-branch zone (part C: Niven slack chain -- construction ground of slices S3-S5, statement face frozen) *)
(* ============================================================ *)
(* Two-branch engine shell (550 source II.3/III): the exit decision Qcompare (|xL N - q|) *)
(* (e N + 2*c0) three-way split -- the outer branch (Lt) is closed above; the inner branch (<=) is derived by the Niven slack chain *)
(* eliminating Id false true into the same sigT target (that chain's premise |pi - q| <= delta is an assumption *)
(* inside a decidable branch; its contradiction is produced by the mathematical engine, not a global vacuous formula -- loud declaration per 550 VI.4). *)
(*                                                                            *)
(* [S5 landing face 1: the case-1 final form (verbatim 550 II.1; landing name leibsep_pi_rational_ *)
(* unconditional; it merges with the section 3 theorem after the beta guard discharge)] *)
(*   Theorem leibsep_pi_rational_unconditional :                              *)
(*     forall a b : Q,                                                        *)
(*       QltT 0 (Qabs b) ->                                                   *)
(*       sigT (fun c : Q => And (QltT 0 c)                                    *)
(*               (real_lt (real_const c)                                      *)
(*                  (real_metric real_pi_geom (real_const (a / b))))).        *)
(*                                                                            *)
(* [S5 companion 2: the case-2 kernel unconditional form (verbatim 550 II.1 with the prefix changed; the in-piece engine of the final form)] *)
(*   Theorem leibsep_q_kernel :                                               *)
(*     forall q : Q,                                                          *)
(*       sigT (fun c : Q => And (QltT 0 c)                                    *)
(*         (sigT (fun N : nat => forall m : nat, NatLe N m ->                 *)
(*           QltT c (Qabs ((lw0m_xL m - q)%Q))))).                            *)
(*                                                                            *)
(* [S5 companion 3: the case-3 lic interface form (the premise-free version of LW0LicAdapt lw0m_escape_at_cond :98; *)
(* a one-line transplant lifts it to the unconditional form; 550 II.1 case 3 / IV.4)] *)
(*   Lemma leibsep_escape_window_at :                                         *)
(*     forall a b : Q,                                                        *)
(*       QltT 0 (Qabs b) ->                                                   *)
(*       sigT (fun n : nat => And ((1 <= n)%nat)                              *)
(*               (QltT (lw0m_e n) (Qabs ((a / b - lw0m_xL n)%Q)))).           *)
(*                                                                            *)
(* [Gap handover list (input of S3-S5; coordinates measured against 550 source I/III)] *)
(* G4a pin slack pieces: |sin q| <= delta' and cos q <= -1 + delta' (slack versions of lw0_pi_pin_sin_zero :9814/ *)
(* _pin_cos_neg_one :9825; the S10 cauchy_real_sin tail-piece family and *)
(*    lw0_pitB_conv_sin_tail :7610＋lw0_sin_plus_eq_compat :746）。            *)
(* G4b W-band (10/3+delta) slack family: slack versions of the four pieces lw0_Wb :1336 family decr/ratio_bound/lt01/ *)
(* altseq_cauchy (:2096/:1614/:1704/:1955). *)
(* G3 q-band zero-premise resupply (prerequisite of G4b): real_pi_geom_gt_three S10 :9375 and *)
(* real_pi_geom_lt_ten_thirds S10 :9392, with shore swap via lw0_real_lt_const_Qlt :5385. *)
(* G4c IBP telescope slack pieces (a single core throughout): lw0_pitB_bridge :7138, *)
(* lw0_pi_transport_Wb_K :13797 baseline, lw0_pi_transport_Wb_K_ht_gap :9786 *)
(* carrier, lw0_pitB_pair_telescope :10010; the GAPASUME assumption slots :9788-9792 become *)
(* theorems (if both slices fail to close: fall back to the alpha guarded form with the assumption slots carried explicitly; 550 section V retreat path). *)
(* G4d two-shore squeeze gate: lw0_K_integer :5369 integrality and lw0_pi_contra_gate :6212 *)
(* (zero-premise, direct) and lw0_pi_w0_lt1_core :5664 with d0 amplification and the lw0_n_select :5521 *)
(* family; 1 - Lambda(delta,n) < K/q_fact n < Lambda(delta,n) and Lambda < 1/2 => Id false true. *)
(* G6 canonical-pair micro family: lw0_pi_b_den_pos :9679 / lw0_pi_qdiv_one_self :9686 direct substitution. *)
(* G5 leiblw column <-> pi_L column bridge (optional, footnote linkage only): leiblw_S_SS :171 + lp_pair. *)
(* Discharged: G1 (lw0m_metric_congr in tree), G2 (section 2 leibsep_piL_metric_proj), *)
(* G0 (section 3 alpha guarded form). *)
(* ============================================================ *)

(* ============================================================ *)
(* Section 5, gap G3: zero-premise resupply of the q band (550 source III gap G3; handover list item 3) *)
(* the q band (3-delta, 10/3+delta) no longer depends on the real_eq guard premise: only the S10 zero-premise pi *)
(* two-shore bounds (real_pi_geom_gt_three :9375 / real_pi_geom_lt_ten_thirds *)
(* :9392) and the "metric band of q" assumption (final wrapped eps-def form; the :5.D window bridge supplies *)
(* its zero-premise reachable form from the Q-level exit-gate data). Baseline contrast = the main piece lw0_pi_asm_q_bounds *)
(* :5442 (real_eq premise-contaminated family; deprecated, untouched); the shore-swap piece lw0_real_lt_const_ *)
(* Qlt :5385 same-style cbn recipe is reused inside proofs. *)
(* ============================================================ *)

(* Two-shore extraction of the Qabs upper bound (the <= dual of section 0 leibsep_qabs_low). *)
Lemma leibsep_qabs_le_two : forall d t : Q,
  Qle (Qabs d) t -> And (QleT' d t) (QleT' (- t) d).
Proof.
  intros d t H.
  destruct (Qlt_le_dec d 0) as [Hd | Hd].
  - assert (Habs : Qabs d == (- d)%Q)
      by (apply Qabs_neg; apply Qlt_le_weak; exact Hd).
    rewrite Habs in H. split.
    + exact (Qle_to_QleT' _ _ (Qle_trans d (- d)%Q t
               (Qle_trans d 0 (- d)%Q (Qlt_le_weak d 0 Hd)
                  (Qopp_le_compat d 0 (Qlt_le_weak d 0 Hd))) H)).
    + exact (Qle_to_QleT' _ _ (leibsep_qle_wd2 (Qopp t) (Qopp (Qopp d)) (Qopp t) d
               (Qeq_refl (Qopp t)) (Qopp_involutive d)
               (Qopp_le_compat (- d)%Q t H))).
  - assert (Habs : Qabs d == d) by (apply Qabs_pos; exact Hd).
    rewrite Habs in H. split.
    + exact (Qle_to_QleT' _ _ H).
    + exact (Qle_to_QleT' _ _ (Qle_trans (- t)%Q 0 d
               (Qopp_le_compat 0 t (Qle_trans 0 d t Hd H)) Hd)).
Qed.

(* [G3 main piece] metric band => two-shore q band. Premise-free version of lw0_pi_asm_q_bounds :5442 *)
(* slack form: left shore 3-delta < q, right shore q < 10/3+delta; the pi two-shore bounds are in-tree zero-premise, and the metric band *)
(* is an assumption form inside a decidable branch (loud-declaration caliber of 550 VI.4); witnesses take the four-index max pointwise. *)
Lemma leibsep_q_band :
  forall (q delta : Q),
    QltT 0 delta ->
    (forall eps : Q, QltT 0 eps ->
      sigT (fun N : nat => forall m : nat, NatLe N m ->
        QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) (delta + eps)%Q)) ->
    And (QltT (3 - delta)%Q q) (QltT q (10 / 3 + delta)%Q).
Proof.
  intros q delta Hdel Hband.
  destruct real_pi_geom_gt_three as [eps3 [Heps3 [N3 HN3]]].
  destruct real_pi_geom_lt_ten_thirds as [eps10 [Heps10 [N10 HN10]]].
  assert (He3 : Qlt 0 (eps3 * (1 # 2))%Q).
  { assert (H3 : Qlt 0 eps3) by (apply QltT_to_Qlt; exact Heps3).
    pose proof (leibsep_qlt_of_half eps3 H3) as Hp.
    exact (leibsep_qlt_wd2 0 ((1 # 2) * eps3) 0 (eps3 * (1 # 2))
             (Qeq_refl 0) (Qmult_comm (1 # 2) eps3) Hp). }
  destruct (Hband (eps3 * (1 # 2))%Q) as [Nb1 Hb1].
  { apply Qlt_to_QltT. exact He3. }
  assert (He10 : Qlt 0 (eps10 * (1 # 2))%Q).
  { assert (H10 : Qlt 0 eps10) by (apply QltT_to_Qlt; exact Heps10).
    pose proof (leibsep_qlt_of_half eps10 H10) as Hp.
    exact (leibsep_qlt_wd2 0 ((1 # 2) * eps10) 0 (eps10 * (1 # 2))
             (Qeq_refl 0) (Qmult_comm (1 # 2) eps10) Hp). }
  destruct (Hband (eps10 * (1 # 2))%Q) as [Nb2 Hb2].
  { apply Qlt_to_QltT. exact He10. }
  assert (HMb1 : (Nb1 <= Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))%nat).
  { apply (Nat.le_trans Nb1 (Nat.max Nb1 N3)
             (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
             (Nat.le_max_l Nb1 N3)
             (Nat.le_max_l (Nat.max Nb1 N3) (Nat.max Nb2 N10))). }
  assert (HM3 : (N3 <= Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))%nat).
  { apply (Nat.le_trans N3 (Nat.max Nb1 N3)
             (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
             (Nat.le_max_r Nb1 N3)
             (Nat.le_max_l (Nat.max Nb1 N3) (Nat.max Nb2 N10))). }
  assert (HMb2 : (Nb2 <= Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))%nat).
  { apply (Nat.le_trans Nb2 (Nat.max Nb2 N10)
             (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
             (Nat.le_max_l Nb2 N10)
             (Nat.le_max_r (Nat.max Nb1 N3) (Nat.max Nb2 N10))). }
  assert (HM10 : (N10 <= Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))%nat).
  { apply (Nat.le_trans N10 (Nat.max Nb2 N10)
             (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
             (Nat.le_max_r Nb2 N10)
             (Nat.le_max_r (Nat.max Nb1 N3) (Nat.max Nb2 N10))). }
  pose proof (HN3 (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
              (NatLe_lift _ _ HM3)) as Hpi3.
  cbn [projT1 real_const] in Hpi3.
  pose proof (QltT_to_Qlt _ _ Hpi3) as Hpi3'.
  pose proof (QltT_to_Qlt _ _ Heps3) as Heps3'.
  destruct (leibsep_qabs_le_two _ _
             (QleT'_to_Qle _ _
                (Hb1 (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
                   (NatLe_lift _ _ HMb1)))) as [Hb1a Hb1b].
  pose proof (HN10 (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
              (NatLe_lift _ _ HM10)) as Hpi10.
  cbn [projT1 real_const] in Hpi10.
  pose proof (QltT_to_Qlt _ _ Hpi10) as Hpi10'.
  pose proof (QltT_to_Qlt _ _ Heps10) as Heps10'.
  destruct (leibsep_qabs_le_two _ _
             (QleT'_to_Qle _ _
                (Hb2 (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
                   (NatLe_lift _ _ HMb2)))) as [Hb2a Hb2b].
  split.
  - apply Qlt_to_QltT.
    apply (leibsep_qlt_of_minus (3 - delta)%Q q).
    pose proof (leibsep_qlt_minus _ _ Hpi3') as HX.
    pose proof (leibsep_qle_minus _ _ (QleT'_to_Qle _ _ Hb1a)) as HY.
    pose proof (leibsep_qlt_of_half eps3 Heps3') as Hh.
    assert (E1 : ((1 # 2) * eps3
                  + (((projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - 3) - eps3)
                     + (delta + eps3 * (1 # 2)
                        - (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))))%Q
                 == (q - (3 - delta))%Q) by ring.
    apply (leibsep_qlt_wd2 0
             ((1 # 2) * eps3
              + (((projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - 3) - eps3)
                 + (delta + eps3 * (1 # 2)
                    - (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))))%Q
             0 (q - (3 - delta))%Q (Qeq_refl 0) E1).
    exact (leibsep_qlt_sum _ _ Hh (leibsep_qlt_sum_weak _ _ HX HY)).
  - apply Qlt_to_QltT.
    apply (leibsep_qlt_of_minus q (10 / 3 + delta)%Q).
    pose proof (leibsep_qlt_minus _ _ Hpi10') as HX.
    assert (Hb2b' : Qle (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)))%Q
                      (delta + eps10 * (1 # 2))%Q).
    { assert (H1 : Qle (- (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))
                     (delta + eps10 * (1 # 2))%Q)
        by exact (leibsep_qle_opp_swap (delta + eps10 * (1 # 2))
                    (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q)%Q (QleT'_to_Qle _ _ Hb2b)).
      assert (E0 : (Qopp (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))%Q
                   == (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)))%Q) by ring.
      exact (leibsep_qle_wd2 (Qopp (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))
               (delta + eps10 * (1 # 2))%Q
               (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))) (delta + eps10 * (1 # 2))%Q
               E0 (Qeq_refl (delta + eps10 * (1 # 2))%Q) H1). }
    pose proof (leibsep_qle_minus _ _ Hb2b') as HY.
    pose proof (leibsep_qlt_of_half eps10 Heps10') as Hh.
    assert (E2 : ((1 # 2) * eps10
                  + (((10 / 3 - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))) - eps10)
                     + (delta + eps10 * (1 # 2)
                        - (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))))))%Q
                 == ((10 / 3 + delta) - q)%Q) by ring.
    apply (leibsep_qlt_wd2 0
             ((1 # 2) * eps10
              + (((10 / 3 - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))) - eps10)
                 + (delta + eps10 * (1 # 2)
                    - (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))))))%Q
             0 ((10 / 3 + delta) - q)%Q (Qeq_refl 0) E2).
    exact (leibsep_qlt_sum _ _ Hh (leibsep_qlt_sum_weak _ _ HX HY)).
Qed.

(* G3 right-shore reduced form (consumed by G4b): q < 10/3+delta => QleT' q (10/3+delta). *)
Lemma leibsep_q_band_upper_QleT' : forall (q delta : Q),
  QltT 0 delta ->
  (forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m : nat, NatLe N m ->
      QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) (delta + eps)%Q)) ->
  QleT' q (10 / 3 + delta)%Q.
Proof.
  intros q delta Hdel Hband.
  destruct (leibsep_q_band q delta Hdel Hband) as [_ Hhi].
  apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hhi.
Qed.

(* G3 left-shore corollary (positivity half): delta < 3 and the metric band => q > 0. *)
Lemma leibsep_q_band_pos : forall (q delta : Q),
  QltT delta 3 -> QltT 0 delta ->
  (forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m : nat, NatLe N m ->
      QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) (delta + eps)%Q)) ->
  QltT 0 q.
Proof.
  intros q delta Hd3 Hdel Hband.
  destruct (leibsep_q_band q delta Hdel Hband) as [Hlo _].
  apply Qlt_to_QltT.
  pose proof (QltT_to_Qlt _ _ Hlo) as Hlo'.
  pose proof (QltT_to_Qlt _ _ Hd3) as Hd3'.
  exact (Qlt_trans 0 (3 - delta)%Q q (leibsep_qlt_minus _ _ Hd3') Hlo').
Qed.

(* [G3 window bridge] Q-level sequence-point window + tail control (zero-premise lw0m_tail_bounded_pi) => metric band: *)
(* the zero-premise reachable form of the G3 main-piece assumption slot -- exit-gate data of either branch can feed it directly. *)
Lemma leibsep_metric_band_of_window : forall (q w : Q) (N : nat),
  (1 <= N)%nat ->
  QltT (Qabs ((lw0m_xL N - q)%Q)) w ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun N2 : nat => forall m : nat, NatLe N2 m ->
    QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) (w + lw0m_e N + eps)%Q).
Proof.
  intros q w N HN1 Hwin eps Heps.
  destruct (leibsep_metric_pi_transport q eps Heps) as [Nr HNr].
  exists (Nat.max N Nr). intros m Hm.
  assert (HmN : (N <= m)%nat).
  { pose proof (NatLe_drop (Nat.max N Nr) m Hm) as Hmax.
    apply (Nat.le_trans N (Nat.max N Nr) m (Nat.le_max_l N Nr) Hmax). }
  assert (HmNr : (Nr <= m)%nat).
  { pose proof (NatLe_drop (Nat.max N Nr) m Hm) as Hmax.
    apply (Nat.le_trans Nr (Nat.max N Nr) m (Nat.le_max_r N Nr) Hmax). }
  pose proof (HNr m (NatLe_lift _ _ HmNr)) as Htr.
  pose proof (QltT_to_Qlt _ _ Htr) as Htr'.
  pose proof (QltT_to_Qlt _ _ Hwin) as Hwin'.
  assert (Htail : Qlt (Qabs ((lw0m_xL m - lw0m_xL N)%Q)) (lw0m_e N)).
  { apply QltT_to_Qlt. exact (lw0m_tail_bounded_pi N m HN1 HmN). }
  assert (Htri : Qle (Qabs ((lw0m_xL m - q)%Q)) (w + lw0m_e N)%Q).
  { assert (Ht0 : Qle (Qabs (((lw0m_xL N - q) + (lw0m_xL m - lw0m_xL N))%Q))
                      (Qabs ((lw0m_xL N - q)%Q)
                       + Qabs ((lw0m_xL m - lw0m_xL N)%Q)))
      by apply Qabs_triangle.
    assert (HabsEq : Qabs (((lw0m_xL N - q) + (lw0m_xL m - lw0m_xL N))%Q)
                   == Qabs ((lw0m_xL m - q)%Q))
      by (apply Qabs_wd; ring).
    rewrite HabsEq in Ht0.
    pose proof (proj2 (Qplus_le_l (Qabs ((lw0m_xL N - q)%Q)) w
                        (Qabs ((lw0m_xL m - lw0m_xL N)%Q)))
                 (Qlt_le_weak _ _ Hwin')) as H3a.
    pose proof (proj2 (Qplus_lt_r (Qabs ((lw0m_xL m - lw0m_xL N)%Q))
                        (lw0m_e N) w) Htail) as H3b.
    exact (Qlt_le_weak _ _
             (Qle_lt_trans (Qabs ((lw0m_xL m - q)%Q)) _ _
               Ht0 (Qle_lt_trans _ _ _ H3a H3b))). }
  apply (qleT'_trans (Qabs ((projT1 real_pi_geom m - q)%Q))
                     (projT1 (real_metric real_pi_geom (real_const q)) m)
                     (w + lw0m_e N + eps)%Q).
  - apply qeq_leT'. apply qeq_imp_qeqT. symmetry. apply (lic_metric_proj real_pi_geom q m).
  - apply Qle_to_QleT'.
    destruct (leibsep_qabs_le_two
                (projT1 (real_metric real_pi_geom (real_const q)) m
                 - Qabs ((lw0m_xL m - q)%Q))%Q eps (Qlt_le_weak _ _ Htr')) as [Hd1 Hd2].
    pose proof (leibsep_qle_minus _ _ (QleT'_to_Qle _ _ Hd1)) as Hp.
    assert (E : ((Qabs ((lw0m_xL m - q)%Q) + eps)
                 - projT1 (real_metric real_pi_geom (real_const q)) m)%Q
                == (eps - (projT1 (real_metric real_pi_geom (real_const q)) m
                           - Qabs ((lw0m_xL m - q)%Q)))%Q) by ring.
    apply (Qle_trans _ (Qabs ((lw0m_xL m - q)%Q) + eps)%Q _).
    + apply (leibsep_qle_of_minus _ _). rewrite E. exact Hp.
    + exact (proj2 (Qplus_le_l (Qabs ((lw0m_xL m - q)%Q))
                     (w + lw0m_e N)%Q eps) Htri).
Qed.

(* ============================================================ *)
(* Section 6, gap G4b: W-band (10/3+delta) slack family (550 source III part C.2; handover item 4) *)
(* baseline lw0_Wb_ratio_bound :1614 / _lt01 :1704 / _seq_dec_strict: *)
(* every q <= 10/3 is relaxed to q <= 10/3+delta, and the rate constant 25/27 is replaced by the explicit rho(delta) := *)
(* (10/3+delta)^2 * (5/84) (computable closed form; at delta = 0, rho = 125/189 < 25/27, a tighter bound). *)
(* the nat-polynomial fact behind cross-multiplication, 84*(n+2j+2)(n+2j+3) <= *)
(* 5*(2j+2)(2j+3)(2n+2j+3)(2n+2j+4) (n >= 2; equality at (n,j) = (2,0)), closes via nia *)
(* and lifts to Q monotonically through q_of_nat. The altseq assembly site = the generic piece lw0_altseq_cauchy *)
(* :1955 (explicit vanish assumption slots, consumed by G4c/S4); this piece does not land it again. *)
(* ============================================================ *)

Lemma leibsep_qnat_mul : forall a b : nat,
  lw0_q_of_nat (a * b)%nat == lw0_q_of_nat a * lw0_q_of_nat b.
Proof.
  intros a b. unfold lw0_q_of_nat, Qmult, Qeq.
  rewrite Nat2Z.inj_mul. reflexivity.
Qed.

Lemma leibsep_Wb_poly_nat : forall (n j : nat), (2 <= n)%nat ->
  (84 * (n + 2*j+2) * (n+2*j+3) <=
   5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4))%nat.
Proof.
  intros n j Hn. destruct n as [|[|u]];
    [ destruct (Nat.nle_succ_0 1 Hn)
    | destruct (Nat.nle_succ_0 0 (proj2 (Nat.succ_le_mono 1 0) Hn)) | ].
  nia.
Qed.

(* Rate-bound core: q^2 * X * 84 <= Y * Qd^2 * 5 (q <= Qd multiplied with the nat-polynomial fact). *)
Lemma leibsep_Wb_cross : forall (q Qd : Q) (n j : nat),
  QltT 0 q -> QleT' q Qd -> (2 <= n)%nat ->
  QleT' (q * q * lw0_q_of_nat (n + 2*j+2) * lw0_q_of_nat (n + 2*j+3) * (84 # 1))
        (lw0_q_of_nat (2*j+2) * lw0_q_of_nat (2*j+3) * lw0_q_of_nat (2*n+2*j+3)
         * lw0_q_of_nat (2*n+2*j+4) * (Qd * Qd) * (5 # 1))%Q.
Proof.
  intros q Qd n j Hq Hband Hn.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  assert (Hqq : QleT' (q * q) (Qd * Qd)).
  { apply (lw0_qcompat4 q Qd q Qd); assumption. }
  assert (Hpoly : QleT' (lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3)))
                        (lw0_q_of_nat
                          (5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4))))
    by (apply lw0_q_of_nat_le_mono; apply (leibsep_Wb_poly_nat n j Hn)).
  assert (Hnn1 : QleT' 0 (q * q)).
  { apply Qle_to_QleT'. apply Qlt_le_weak.
    apply Qmult_lt_0_compat; apply QltT_to_Qlt; exact Hq. }
  assert (Hnn2 : QleT' 0 (lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3))))
    by (apply lw0_q_of_nat_nonneg).
  pose proof (lw0_qcompat4 (q * q) (Qd * Qd)
               (lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3)))
               (lw0_q_of_nat
                 (5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4)))
               Hnn1 Hqq Hnn2 Hpoly) as Hcomb.
  assert (EnL : (q * q * lw0_q_of_nat (n + 2*j+2) * lw0_q_of_nat (n + 2*j+3)
                 * (84 # 1))%Q ==
                ((q * q) * lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3)))%Q).
  { rewrite !leibsep_qnat_mul.
    assert (Eq84 : lw0_q_of_nat 84 == (84 # 1)) by reflexivity.
    rewrite Eq84. ring. }
  assert (EnR : ((Qd * Qd)
                 * lw0_q_of_nat (5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4)))%Q ==
                (lw0_q_of_nat (2*j+2) * lw0_q_of_nat (2*j+3) * lw0_q_of_nat (2*n+2*j+3)
                 * lw0_q_of_nat (2*n+2*j+4) * (Qd * Qd) * (5 # 1))%Q).
  { rewrite !leibsep_qnat_mul.
    assert (Eq5 : lw0_q_of_nat 5 == (5 # 1)) by reflexivity.
    rewrite Eq5. ring. }
  apply (qleT'_trans
          (q * q * lw0_q_of_nat (n + 2*j+2) * lw0_q_of_nat (n + 2*j+3) * (84 # 1))
          ((q * q) * lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3)))).
  - apply qeq_leT'. apply qeq_imp_qeqT. exact EnL.
  - apply (qleT'_trans _
            ((Qd * Qd)
             * lw0_q_of_nat (5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4)))).
    + exact Hcomb.
    + apply qeq_leT'. apply qeq_imp_qeqT. exact EnR.
Qed.

(* G4b piece 1: slack version of the rate bound (differential rewrite of baseline lw0_Wb_ratio_bound :1614). *)
Lemma leibsep_Wb_ratio_bound_slack : forall (b q d : Q) (n j : nat),
  QleT' 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QleT' (lw0_Wb b q n (Datatypes.S j))
        (lw0_Wb b q n j * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))%Q.
Proof.
  intros b q d n j Hb0 Hq Hband Hn.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  assert (HQd : QleT' 0 (10 / 3 + d)%Q)
    by (apply (qleT'_trans (0 # 1) q); assumption).
  assert (HQd2 : QleT' 0 ((10 / 3 + d) * (10 / 3 + d))%Q).
  { apply (qleT'_trans (0 # 1) (0 * (10 / 3 + d))%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_r); [exact HQd | exact HQd]. }
  assert (HRho0 : QleT' 0 (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))).
  { apply (qleT'_trans (0 # 1) (0 * Qinv (84 # 1))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_r (0 # 1) ((10 / 3 + d) * (10 / 3 + d) * (5 # 1))
               (Qinv (84 # 1))).
      + apply (qleT'_trans (0 # 1) (0 * (5 # 1))).
        * apply qeq_leT'. apply qeq_imp_qeqT. ring.
        * apply (lw0_qcompat_r (0 # 1) ((10 / 3 + d) * (10 / 3 + d)) (5 # 1)).
          -- exact HQd2.
          -- apply Qle_to_QleT'. apply Qlt_le_weak. exact leibsep_qlt_5.
      + apply Qle_to_QleT'. apply Qlt_le_weak. apply Qinv_lt_0_compat.
        exact leibsep_qlt_84. }
  assert (Hden : QltT 0 (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                         lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. apply qmult_ltT_0_compat.
      + apply qmult_ltT_0_compat; apply lw0_q_of_nat_lt0T;
          [ apply leibsep_nat_pos2 | apply leibsep_nat_pos3 ].
      + apply lw0_q_of_nat_lt0T. apply leibsep_nat_pos23.
    - apply QltT_to_Qlt. apply lw0_q_of_nat_lt0T. apply leibsep_nat_pos24. }
  assert (Hnnqq : QleT' 0 (q * q)).
  { apply Qle_to_QleT'. apply Qlt_le_weak.
    apply Qmult_lt_0_compat; apply QltT_to_Qlt; exact Hq. }
  assert (Hnum0 : QleT' 0 ((q * q * lw0_q_of_nat (n + 2*j + 2))
                           * lw0_q_of_nat (n + 2*j + 3))).
  { apply (qleT'_trans (0 # 1) (0 * lw0_q_of_nat (n + 2*j + 3))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_r).
      + apply (qleT'_trans (0 # 1) (0 * lw0_q_of_nat (n + 2*j + 2))).
        * apply qeq_leT'. apply qeq_imp_qeqT. ring.
        * apply (lw0_qcompat_r); [exact Hnnqq | apply lw0_q_of_nat_nonneg].
      + apply lw0_q_of_nat_nonneg. }
  assert (Hratio0 : QleT' 0 (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
                       / (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                          lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))).
  { apply (qleT'_trans (0 # 1)
            (0 * Qinv (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                       lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_r).
      + exact Hnum0.
      + apply Qle_to_QleT'. apply Qlt_le_weak. apply Qinv_lt_0_compat.
        apply QltT_to_Qlt. exact Hden. }
  apply (qleT'_trans (lw0_Wb b q n (Datatypes.S j))
          (lw0_Wb b q n j *
           (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
            / (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
               lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))))).
  - apply qeq_leT'. apply qeq_imp_qeqT. apply (lw0_Wb_ratio_eq b q n j).
  - apply (qleT'_trans
            (lw0_Wb b q n j *
             (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
              / (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                 lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))))
            (lw0_Wb b q n j *
             (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))).
    + apply (lw0_qcompat_l
              (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
               / (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                  lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))
              (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
              (lw0_Wb b q n j)).
      * apply (lw0_frac_le
                 (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3))
                 (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                  lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))
                 (((10 / 3 + d) * (10 / 3 + d)) * (5 # 1)) (84 # 1)).
        -- exact Hden.
        -- apply Qlt_to_QltT. exact leibsep_qlt_84.
        -- apply (qleT'_trans
                   (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
                    * (84 # 1))
                   (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                    lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4) *
                    ((10 / 3 + d) * (10 / 3 + d)) * (5 # 1))
                   (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                    lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4) *
                    (((10 / 3 + d) * (10 / 3 + d)) * (5 # 1)))).
           ++ apply (leibsep_Wb_cross q (10 / 3 + d)%Q n j Hq Hband Hn).
           ++ apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * exact (lw0_Wb_nonneg b q n j Hb0 Hq0).
      * exact Hratio0.
    + apply qeq_leT'. apply qeq_imp_qeqT. reflexivity.
Qed.

(* G4b piece 2: strict first-pair slack version (baseline lw0_Wb_lt01 :1704; explicit premise rho < 1). *)
Lemma leibsep_Wb_lt01_slack : forall (b q d : Q) (n : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QltT (lw0_Wb b q n 1) (lw0_Wb b q n 0).
Proof.
  intros b q d n Hb0 Hq Hband Hn Hrho1.
  apply Qlt_to_QltT.
  assert (Hb : QleT' (lw0_Wb b q n 1)
                     (lw0_Wb b q n 0 * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))))
    by (apply leibsep_Wb_ratio_bound_slack;
        [apply lw0_QltT_le; exact Hb0 | exact Hq | exact Hband | exact Hn]).
  assert (HW0pos : Qlt 0 (lw0_Wb b q n 0))
    by (apply QltT_to_Qlt; apply lw0_Wb_pos; assumption).
  assert (Hlt : Qlt (lw0_Wb b q n 0 * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
                    (lw0_Wb b q n 0))
    by (apply lw0_mul_lt_one; [exact HW0pos | apply QltT_to_Qlt; exact Hrho1]).
  apply (Qle_lt_trans (lw0_Wb b q n 1)
          (lw0_Wb b q n 0 * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
          (lw0_Wb b q n 0)).
  - apply QleT'_to_Qle. exact Hb.
  - exact Hlt.
Qed.

(* G4b piece 3: strict termwise-decrease slack version (baseline lw0_Wb_seq_dec_strict). *)
Lemma leibsep_Wb_seq_dec_strict_slack : forall (b q d : Q) (n j : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QltT (lw0_Wb b q n (Datatypes.S j)) (lw0_Wb b q n j).
Proof.
  intros b q d n j Hb0 Hq Hband Hn Hrho1.
  apply Qlt_to_QltT.
  assert (Hb : QleT' (lw0_Wb b q n (Datatypes.S j))
                     (lw0_Wb b q n j * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))))
    by (apply leibsep_Wb_ratio_bound_slack;
        [apply lw0_QltT_le; exact Hb0 | exact Hq | exact Hband | exact Hn]).
  assert (HWjpos : Qlt 0 (lw0_Wb b q n j))
    by (apply QltT_to_Qlt; apply lw0_Wb_pos; assumption).
  assert (Hlt : Qlt (lw0_Wb b q n j * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
                    (lw0_Wb b q n j))
    by (apply lw0_mul_lt_one; [exact HWjpos | apply QltT_to_Qlt; exact Hrho1]).
  apply (Qle_lt_trans (lw0_Wb b q n (Datatypes.S j))
          (lw0_Wb b q n j * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
          (lw0_Wb b q n j)).
  - apply QleT'_to_Qle. exact Hb.
  - exact Hlt.
Qed.

(* ============================================================ *)
(* Section 7, gap G4a: pin slack pieces (550 source III part C.1; handover list item 2) *)
(* the quantitative core of slack-izing the Niven chain endpoint values: pointwise Lipschitz of the sin/cos partial sums under the displacement q-p -- *)
(* Lipschitz -- of the baselines lw0_pi_pin_sin_zero :9814 / _cos_neg_one :9825, *)
(* the eq endpoint values; slack-izing needs |sin q - sin p| <= |q-p| * sum B^{2j}/(2j)! and *)
(* the corresponding cos family; the termwise difference bounds come from S10 sc_sin_term_diff :1854 / *)
(* sc_cos_term_diff :1907 (in-tree pieces of batch 2, round 2); this piece assembles the sums. The constants *)
(* leibsep_abssum/_cos are explicit computable Fixpoints (vm_compute instance-check sites). *)
(* Interface note: sin_partial/cos_partial are the projections of cauchy_real_sin/cos *)
(* (S10 :2420/:2426 projection pieces); the Niven chain (G4c/S4) instantiates at n_sel. *)
(* ============================================================ *)

Fixpoint leibsep_abssum (B : Q) (n : nat) : Q :=
  match n with
  | 0%nat => q_pow B (2 * 0)%nat / q_fact (2 * 0)%nat
  | Datatypes.S m => leibsep_abssum B m
                     + (q_pow B (2 * Datatypes.S m)%nat / q_fact (2 * Datatypes.S m)%nat)
  end.

Fixpoint leibsep_abssum_cos (B : Q) (n : nat) : Q :=
  match n with
  | 0%nat => 0
  | Datatypes.S m => leibsep_abssum_cos B m
                     + (q_pow B (Datatypes.S (2 * m))%nat / q_fact (Datatypes.S (2 * m))%nat)
  end.

(* G4a piece 1: pointwise Lipschitz of the sin partial sum (pin slack core, sine face). *)
Lemma leibsep_sin_partial_lipschitz : forall (x y B : Q) (n : nat),
  QleT' 0 B -> QleT' (Qabs x) B -> QleT' (Qabs y) B ->
  QleT' (Qabs (sin_partial n x - sin_partial n y))
        (Qabs (x - y) * leibsep_abssum B n)%Q.
Proof.
  intros x y B n HB Hx Hy.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ HB) as HB'.
  pose proof (QleT'_to_Qle _ _ Hx) as Hx'.
  pose proof (QleT'_to_Qle _ _ Hy) as Hy'.
  induction n as [| n IH].
  - simpl. apply QleT'_to_Qle. apply (sc_sin_term_diff x y B 0); assumption.
  - simpl sin_partial. simpl leibsep_abssum.
    apply (Qle_trans _ (Qabs (sin_partial n x - sin_partial n y)
                        + Qabs (sin_term (Datatypes.S n) x
                                - sin_term (Datatypes.S n) y))).
    + assert (Halg : (Qabs ((sin_partial n x + sin_term (Datatypes.S n) x)
                            - (sin_partial n y + sin_term (Datatypes.S n) y)))%Q ==
                     (Qabs ((sin_partial n x - sin_partial n y)
                            + (sin_term (Datatypes.S n) x
                               - sin_term (Datatypes.S n) y)))%Q)
        by (apply Qabs_wd; ring).
      rewrite Halg. apply Qabs_triangle.
    + assert (Heq : (Qabs (x - y) * leibsep_abssum B (Datatypes.S n))%Q ==
                    (Qabs (x - y) * leibsep_abssum B n
                     + Qabs (x - y)
                       * (q_pow B (2 * Datatypes.S n) / q_fact (2 * Datatypes.S n)))%Q)
        by (simpl; ring).
      rewrite Heq. apply Qplus_le_compat.
      * exact IH.
      * apply QleT'_to_Qle. apply (sc_sin_term_diff x y B (Datatypes.S n)); assumption.
Qed.

(* G4a piece 2: pointwise Lipschitz of the cos partial sum (pin slack core, cosine face, endpoint -1 slack-ized). *)
Lemma leibsep_cos_partial_lipschitz : forall (x y B : Q) (n : nat),
  QleT' 0 B -> QleT' (Qabs x) B -> QleT' (Qabs y) B ->
  QleT' (Qabs (cos_partial n x - cos_partial n y))
        (Qabs (x - y) * leibsep_abssum_cos B n)%Q.
Proof.
  intros x y B n HB Hx Hy.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ HB) as HB'.
  pose proof (QleT'_to_Qle _ _ Hx) as Hx'.
  pose proof (QleT'_to_Qle _ _ Hy) as Hy'.
  induction n as [| n IH].
  - simpl leibsep_abssum_cos.
    assert (Hz : cos_term 0 x - cos_term 0 y == 0)
      by (unfold cos_term; simpl; ring).
    rewrite Hz. rewrite Qmult_0_r. apply Qle_refl.
  - simpl cos_partial. simpl leibsep_abssum_cos.
    apply (Qle_trans _ (Qabs (cos_partial n x - cos_partial n y)
                        + Qabs (cos_term (Datatypes.S n) x
                                - cos_term (Datatypes.S n) y))).
    + assert (Halg : (Qabs ((cos_partial n x + cos_term (Datatypes.S n) x)
                            - (cos_partial n y + cos_term (Datatypes.S n) y)))%Q ==
                     (Qabs ((cos_partial n x - cos_partial n y)
                            + (cos_term (Datatypes.S n) x
                               - cos_term (Datatypes.S n) y)))%Q)
        by (apply Qabs_wd; ring).
      rewrite Halg. apply Qabs_triangle.
    + assert (Heq : (Qabs (x - y) * leibsep_abssum_cos B (Datatypes.S n))%Q ==
                    (Qabs (x - y) * leibsep_abssum_cos B n
                     + Qabs (x - y)
                       * (q_pow B (Datatypes.S (2 * n)) / q_fact (Datatypes.S (2 * n))))%Q)
        by (simpl; ring).
      rewrite Heq. apply Qplus_le_compat.
      * exact IH.
      * apply QleT'_to_Qle. apply (sc_cos_term_diff x y B n); assumption.
Qed.

(* Exit checks *)
Check leibsep_gate_open_true.
Check leibsep_q_kernel_guarded.
Check leibsep_piL_metric_proj.
Check leibsep_metric_pi_transport.
Check leibsep_pi_sep_alpha_guarded.
Check leibsep_qabs_le_two.
Check leibsep_q_band.
Check leibsep_q_band_upper_QleT'.
Check leibsep_q_band_pos.
Check leibsep_metric_band_of_window.
Check leibsep_qnat_mul.
Check leibsep_Wb_poly_nat.
Check leibsep_Wb_cross.
Check leibsep_Wb_ratio_bound_slack.
Check leibsep_Wb_lt01_slack.
Check leibsep_Wb_seq_dec_strict_slack.
Check leibsep_abssum.
Check leibsep_abssum_cos.
Check leibsep_sin_partial_lipschitz.
Check leibsep_cos_partial_lipschitz.

(* End-of-piece Print Assumptions (G4 gate: closed pieces all Closed -- after the window piece section 12 face) *)
Print Assumptions leibsep_gate_open_true.
Print Assumptions leibsep_qabs_low.
Print Assumptions leibsep_q_kernel_guarded.
Print Assumptions leibsep_piL_metric_proj.
Print Assumptions leibsep_metric_pi_transport.
Print Assumptions leibsep_pi_sep_alpha_guarded.
Print Assumptions leibsep_gate_sample_zero.
Print Assumptions leibsep_gate_sample_three.
Print Assumptions leibsep_qabs_le_two.
Print Assumptions leibsep_q_band.
Print Assumptions leibsep_q_band_upper_QleT'.
Print Assumptions leibsep_q_band_pos.
Print Assumptions leibsep_metric_band_of_window.
Print Assumptions leibsep_qnat_mul.
Print Assumptions leibsep_Wb_poly_nat.
Print Assumptions leibsep_Wb_cross.
Print Assumptions leibsep_Wb_ratio_bound_slack.
Print Assumptions leibsep_Wb_lt01_slack.
Print Assumptions leibsep_Wb_seq_dec_strict_slack.
Print Assumptions leibsep_sin_partial_lipschitz.
Print Assumptions leibsep_cos_partial_lipschitz.

(* ============================================================ *)
(* Section 8: gap G4b-vanish + gap G4c: IBP telescope slack (550 source III part C.3; *)
(* all three increments of the 561 handover list consumed). Shape-audit ledger (in-tree supply pieces, measured line numbers): *)
(* lw0_geom_lin_lb :1743 (Bernoulli linear lower bound c^j >= 1+j(c-1)); *)
(* lw0_Wb_vanish :2320 (the full eq-version vanish recipe: ceiling witness of rate 25/27 + *)
(* reciprocal comparison lw0_inv_le :1301 + threshold multiply-through Qmult_lt_compat_r); *)
(* lw0_altseq_rem_le :1932 (generic W alternating remainder two-sided window |acc| <= W m); *)
(* lw0_altseq_cauchy :1955 (explicit vanish assumption slot = the supply position of G4b-vanish); *)
(* lw0_pitB_pair_telescope :10010 (zero-premise IBP telescope identity); *)
(* lw0_pitB_pair_rtail_vanish :13462 (zero-pi-premise tail vanish); *)
(* S03 q_arch_geom :405 (Set-level archimedean -- avoids the Qround ceiling). *)
(* G4b-vanish = the generic geometric-decay witness of 0<rho(d)<1 (rate 25/27 replaced by rho(d) := *)
(* (10/3+d)^2 * 5/84; rho<1 when d < sqrt(84/5)-10/3 ~= 1.094, far inside the engine region delta = 2eN+2c0 -> 0 -- *)
(* the 561 note). G4c = termwise slack recursion (W(j+k) <= W(j)*rho^k, *)
(* the explicit Q-level form of the integration-by-parts recursion) -> telescope sum closure (Q-level finite-sum alternating *)
(* remainder two-sided window) -> the G4c main piece = the slack-version theorem of the GAPASUME assumption slots :9788-9792: *)
(* the endpoint correction terms |F(q)|*t + |F'(q)|*s and the zero-premise tail window enter the squeeze -- the eq version needs *)
(* sin q = 0 / cos q = -1 (pi premises); the slack version carries the endpoint slacks in explicit s/t slots *)
(* (S5 instantiates at n_sel via the G4a Lipschitz + metric band); from here on the assumption slots become theorems. *)
(* Loud declaration: the s/t slots are assumption forms inside decidable branches, not statement premises *)
(* (caliber of 550 VI.4). *)
(* ============================================================ *)

(* Utility piece A: Qabs three-term triangle (generic core of the G4c main-piece three-point inequality). *)
Lemma leibsep_abs3_split : forall A B C : Q,
  QleT' (Qabs (A + B + C)) (Qabs A + Qabs B + Qabs C).
Proof.
  intros A B C. apply Qle_to_QleT'.
  apply (Qle_trans _ (Qabs A + Qabs (B + C))).
  - setoid_replace (A + B + C) with (A + (B + C)) by ring.
    apply Qabs_triangle.
  - setoid_replace (Qabs A + Qabs B + Qabs C)
      with (Qabs A + (Qabs B + Qabs C)) by ring.
    apply Qplus_le_compat.
    + apply Qle_refl.
    + apply Qabs_triangle.
Qed.

(* Utility piece B: nonnegativity/positivity of the rate rho(d) := (10/3+d)^2 * 5/84 (generalization of the *)
(* HRho0/HRho segments in the proof of 561 piece 9 -- the sq face splits by the sign of 10/3+d). *)
Lemma leibsep_rho_nonneg : forall d : Q,
  QleT' 0 (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))%Q.
Proof.
  intros d.
  assert (Hsq : QleT' 0 ((10 / 3 + d) * (10 / 3 + d))%Q).
  { destruct (Qlt_le_dec (10 / 3 + d) 0) as [Hn | Hp].
    - assert (H0 : QleT' (10 / 3 + d) 0)
        by (apply Qle_to_QleT'; apply Qlt_le_weak; exact Hn).
      assert (Hneg : QleT' 0 (-(10 / 3 + d))%Q).
      { pose proof (lw0_opp_le_swap (10 / 3 + d) 0 H0) as Hsw.
        apply (qleT'_trans 0 (- 0)%Q (-(10 / 3 + d))).
        + apply qeq_leT'. apply qeq_imp_qeqT. ring.
        + exact Hsw. }
      apply (qleT'_trans (0 # 1) (-(10 / 3 + d) * -(10 / 3 + d))%Q
                         ((10 / 3 + d) * (10 / 3 + d))%Q).
      + apply (lw0_qmul_le0T _ _ Hneg Hneg).
      + apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - assert (Hpos : QleT' 0 (10 / 3 + d))
        by (apply Qle_to_QleT'; exact Hp).
      apply (lw0_qmul_le0T _ _ Hpos Hpos). }
  assert (Hfrac : QleT' 0 ((5 # 1) / (84 # 1))%Q).
  { apply Qle_to_QleT'. apply Qlt_le_weak. unfold Qdiv.
    apply Qmult_lt_0_compat.
    - exact leibsep_qlt_5.
    - apply Qinv_lt_0_compat. exact leibsep_qlt_84. }
  assert (Hrho0 : QleT' 0 (((10 / 3 + d) * (10 / 3 + d))%Q
                           * ((5 # 1) / (84 # 1))%Q))
    by exact (lw0_qmul_le0T _ _ Hsq Hfrac).
  apply (qleT'_trans (0 # 1) _ _ Hrho0).
  apply qeq_leT'. apply qeq_imp_qeqT. unfold Qdiv. apply Qmult_assoc.
Qed.

Lemma leibsep_rho_pos : forall d : Q, QltT 0 (10 / 3 + d)%Q ->
  QltT 0 (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))%Q.
Proof.
  intros d Hd. apply Qlt_to_QltT. unfold Qdiv. apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat.
    + apply Qmult_lt_0_compat; apply QltT_to_Qlt; exact Hd.
    + exact leibsep_qlt_5.
  - apply Qinv_lt_0_compat. exact leibsep_qlt_84.
Qed.

(* Utility piece C: q_pow reciprocal identity (generalized form of Hpowinv of lw0_Wb_vanish :2327). *)
Lemma leibsep_qpow_recip_mul : forall (x : Q) (k : nat),
  ~ (x == 0)%Q -> q_pow x k * q_pow (Qinv x) k == 1%Q.
Proof.
  intros x k Hx.
  rewrite (lw0_q_pow_mult x (Qinv x) k).
  assert (E : x * Qinv x == 1%Q) by (apply Qmult_inv_r; exact Hx).
  rewrite E. apply lw0_q_pow_one.
Qed.

(* G4b-vanish core: generic geometric-decay witness (0<rho<1, C >= 0, eps>0 => exists N, forall j>=N, *)
(* C*rho^j < eps). Generalization of the lw0_Wb_vanish recipe: rate 25/27 replaced by arbitrary rho; the ceiling *)
(* witness is replaced by S03 q_arch_geom (Set-level archimedean, avoids Qround); the reciprocal comparison follows *)
(* lw0_inv_le; the threshold multiply-through follows Qmult_lt_compat_r + lw0_div_lt. *)
Lemma leibsep_geom_pow_vanish : forall (rho C eps : Q),
  QltT 0 rho -> QltT rho 1 -> QleT' 0 C -> QltT 0 eps ->
  sigT (fun N : nat => forall j : nat, (N <= j)%nat -> QltT (C * q_pow rho j) eps).
Proof.
  intros rho C eps Hr0 Hr1 HC0 Heps.
  assert (Hr0ne : ~ (rho == 0)%Q)
    by (intro Hc; destruct (qltT_not_eq_zero rho Hr0 (qeq_imp_qeqT rho 0 Hc))).
  assert (Hr1le : QleT' rho 1)
    by (apply Qle_to_QleT'; apply Qlt_le_weak; apply QltT_to_Qlt; exact Hr1).
  assert (Hinvpos : Qlt 0 (Qinv rho))
    by (apply Qinv_lt_0_compat; apply QltT_to_Qlt; exact Hr0).
  assert (H01 : QltT 0 1) by (apply Qlt_to_QltT; exact leibsep_qlt_1).
  assert (Hc1 : QleT' 1 (Qinv rho)).
  { apply (qleT'_trans 1 (/ 1)%Q (Qinv rho)).
    - apply qeq_leT'. apply qeq_imp_qeqT. reflexivity.
    - exact (lw0_inv_le rho 1 Hr0 H01 Hr1le). }
  assert (Hc1lt : Qlt 1 (Qinv rho)).
  { pose proof (Qmult_lt_compat_r rho 1 (Qinv rho) Hinvpos
                  (QltT_to_Qlt _ _ Hr1)) as H.
    assert (E : rho * Qinv rho == 1%Q) by (apply Qmult_inv_r; exact Hr0ne).
    rewrite E in H. rewrite (Qmult_1_l (Qinv rho)) in H.
    exact H. }
  assert (Hcm1pos : QltT 0 (Qinv rho - 1)%Q)
    by (apply Qlt_to_QltT; exact (leibsep_qlt_minus _ _ Hc1lt)).
  assert (Hr1m : QltT 0 (1 - rho)%Q)
    by (apply Qlt_to_QltT;
        exact (leibsep_qlt_minus _ _ (QltT_to_Qlt _ _ Hr1))).
  assert (Hjnat : forall j' : nat, QltT 0 (lw0_q_of_nat (Datatypes.S j')))
    by (intros j'; apply lw0_q_of_nat_lt0T_S).
  assert (Hjq : forall j' : nat,
            QltT 0 (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))%Q).
  { intros j'; apply qmult_ltT_0_compat; [ apply Hjnat | exact Hcm1pos ]. }
  assert (Hcpos : forall j' : nat,
            QltT 0 (q_pow (Qinv rho) (Datatypes.S j'))).
  { intros j'; apply lw0_q_pow_pos; apply Qlt_to_QltT; exact Hinvpos. }
  assert (HD0 : QltT 0 ((1 - rho) * eps)%Q).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat;
      [ apply QltT_to_Qlt; exact Hr1m | apply QltT_to_Qlt; exact Heps ]. }
  assert (HDne : ~ ((1 - rho) * eps == 0)%Q)
    by (intro Hc; destruct (qltT_not_eq_zero ((1 - rho) * eps) HD0 (qeq_imp_qeqT ((1 - rho) * eps) 0 Hc))).
  destruct (q_arch_geom (C * rho * Qinv ((1 - rho) * eps)%Q)) as [N0 HN0].
  exists (Datatypes.S N0)%nat. intros j Hj.
  destruct j as [| j']; [ destruct (Nat.nle_succ_0 N0 Hj) | ].
  assert (HjN : NatLe N0 j').
  { apply NatLe_lift. exact (proj2 (Nat.succ_le_mono N0 j') Hj). }
  specialize (HN0 j' HjN).
  assert (Ej : (j' + 1)%nat = Datatypes.S j') by (apply Nat.add_1_r).
  rewrite Ej in HN0.
  (* HN0 : QleT' (2·A) (j#1)，A := C·ρ·/D，D := (1−ρ)·eps *)
  assert (HN0a : QleT' (2 * (C * rho * Qinv ((1 - rho) * eps)))%Q
                       (lw0_q_of_nat (Datatypes.S j'))).
  { apply (qleT'_trans (2 * (C * rho * Qinv ((1 - rho) * eps)))
                       (Qmult (1 + 1)%Q (C * rho * Qinv ((1 - rho) * eps)))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - exact HN0. }
  assert (HD1 : QltT 0 (lw0_q_of_nat (Datatypes.S j') * (1 - rho))%Q).
  { apply qmult_ltT_0_compat; [ apply Hjnat | exact Hr1m ]. }
  assert (HeJp : QltT 0 (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))%Q).
  { apply qmult_ltT_0_compat; [ exact Heps | exact HD1 ]. }
  (* Multiply-through: 2*A*D == 2*C*rho => 2*C*rho <= j*D *)
  assert (HE1 : (2 * (C * rho * Qinv ((1 - rho) * eps))
                 * ((1 - rho) * eps))%Q == (2 * (C * rho))%Q).
  { rewrite <- (Qmult_assoc 2 (C * rho * Qinv ((1 - rho) * eps))
                             ((1 - rho) * eps)).
    rewrite <- (Qmult_assoc (C * rho) (Qinv ((1 - rho) * eps))
                         ((1 - rho) * eps)).
    rewrite (Qmult_comm (Qinv ((1 - rho) * eps)) ((1 - rho) * eps)).
    rewrite (Qmult_inv_r ((1 - rho) * eps) HDne). ring. }
  assert (HN2 : Qle (2 * (C * rho))%Q
                    (lw0_q_of_nat (Datatypes.S j') * ((1 - rho) * eps))%Q).
  { apply QleT'_to_Qle in HN0a.
    apply (Qle_trans _
            ((2 * (C * rho * Qinv ((1 - rho) * eps)) * ((1 - rho) * eps))%Q)).
    - rewrite <- HE1. apply Qle_refl.
    - apply Qmult_le_compat_r; [ exact HN0a
                               | apply Qlt_le_weak; apply QltT_to_Qlt
                               ; exact HD0 ]. }
  assert (HN3 : QleT' (2 * (C * rho))
                      (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))%Q).
  { apply (qleT'_trans (2 * (C * rho))
                       (lw0_q_of_nat (Datatypes.S j') * ((1 - rho) * eps))%Q).
    - apply Qle_to_QleT'. exact HN2.
    - apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  (* Half-threshold: C*rho <= (1/2)*j*D < j*D *)
  assert (Hhalf : QleT' (C * rho)
                        ((1 # 2) * (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))%Q).
  { apply (qleT'_trans (C * rho)
                       ((1 # 2) * (2 * (C * rho)))
                       ((1 # 2) * (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_l (2 * (C * rho))
                           (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))
                           (1 # 2)).
      + exact HN3.
      + apply Qle_to_QleT'. exact leibsep_qle_half.
      + apply Qle_to_QleT'. apply Qmult_le_0_compat;
          [ exact leibsep_qle_half
          | apply Qmult_le_0_compat;
            [ exact (QleT'_to_Qle _ _ HC0)
            | apply QleT'_to_Qle; apply lw0_QltT_le; exact Hr0 ] ]. }
  assert (Hhalf2 : QltT ((1 # 2) * (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))
                        (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
  { assert (Hm : Qlt ((eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))) * (1 # 2))
                     (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))
      by (apply lw0_mul_lt_one;
            [ apply QltT_to_Qlt; exact HeJp | exact leibsep_qlt_half_1 ]).
    apply (lw0_leT'_ltT_trans _
            ((eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))) * (1 # 2))
            (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply Qlt_to_QltT. exact Hm. }
  assert (Hlt : QltT (C * rho)
                     (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))
    by exact (lw0_leT'_ltT_trans _ _ _ Hhalf Hhalf2).
  (* Upper-bound chain: rho^k == /c^k <= /(j*(c-1)) == rho * /j(1-rho); reciprocal substitution between c-1 and rho *)
  assert (kA : ((Qinv rho - 1) * rho == 1 - rho)%Q).
  { change (((Qinv rho + Qopp 1) * rho) == (1 + Qopp rho))%Q.
    rewrite Qmult_plus_distr_l.
    rewrite (Qmult_comm (Qinv rho) rho).
    rewrite (Qmult_inv_r rho Hr0ne).
    ring. }
  assert (Hrecip : q_pow (Qinv rho) (Datatypes.S j') * q_pow rho (Datatypes.S j') == 1%Q).
  { pose proof (leibsep_qpow_recip_mul (Qinv rho) (Datatypes.S j')) as HR.
    assert (Hne : ~ (Qinv rho == 0)%Q)
      by (intro Hc; apply Hr0ne; rewrite <- (Qinv_involutive rho); rewrite Hc; reflexivity).
    specialize (HR Hne).
    rewrite (Qinv_involutive rho) in HR. exact HR. }
  assert (HPne : ~ (q_pow (Qinv rho) (Datatypes.S j') == 0)%Q)
    by (intro Hc; destruct (qltT_not_eq_zero _ (Hcpos j') (qeq_imp_qeqT _ _ Hc))).
  assert (EP : (q_pow rho (Datatypes.S j')
               == Qinv (q_pow (Qinv rho) (Datatypes.S j')))%Q).
  { apply (Qeq_trans _
            (q_pow rho (Datatypes.S j')
             * (q_pow (Qinv rho) (Datatypes.S j')
                * Qinv (q_pow (Qinv rho) (Datatypes.S j'))))).
    - rewrite (Qmult_inv_r (q_pow (Qinv rho) (Datatypes.S j')) HPne). ring.
    - rewrite Qmult_assoc.
      rewrite (Qmult_comm (q_pow rho (Datatypes.S j'))
                          (q_pow (Qinv rho) (Datatypes.S j'))).
      rewrite Hrecip. ring. }
  assert (Hlow : QleT' (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
                       (q_pow (Qinv rho) (Datatypes.S j'))).
  { apply (qleT'_trans (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
                       (1 + lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
                       (q_pow (Qinv rho) (Datatypes.S j'))).
    - apply Qle_to_QleT'.
      apply (leibsep_qle_of_minus _
               (1 + lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))%Q).
      assert (E : ((1 + lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
                   - lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))%Q
                  == (1 # 1)) by ring.
      rewrite E. exact leibsep_qle_one.
    - exact (lw0_geom_lin_lb (Qinv rho) (Datatypes.S j') Hc1). }
  assert (Hinv2 : QleT' (Qinv (q_pow (Qinv rho) (Datatypes.S j')))
                        (Qinv (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))))
    by exact (lw0_inv_le _ _ (Hjq j') (Hcpos j') Hlow).
  assert (F2 : (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))%Q
               == (lw0_q_of_nat (Datatypes.S j') * (1 - rho) * Qinv rho)%Q).
  { apply (Qeq_trans _
            ((lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
             * (rho * Qinv rho))%Q).
    - rewrite (Qmult_inv_r rho Hr0ne). ring.
    - rewrite <- (Qmult_assoc (lw0_q_of_nat (Datatypes.S j'))
                              (Qinv rho - 1) (rho * Qinv rho)).
      rewrite (Qmult_assoc (Qinv rho - 1) rho (Qinv rho)).
      rewrite kA. ring. }
  assert (Hup2 : QleT' (C * Qinv (q_pow (Qinv rho) (Datatypes.S j')))
                       (C * rho * Qinv (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
  { apply (qleT'_trans (C * Qinv (q_pow (Qinv rho) (Datatypes.S j')))
                       (C * Qinv (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1)))
                       (C * rho * Qinv (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
    - exact (lw0_qcompat_l _ _ C Hinv2 HC0
               (Qle_to_QleT' _ _
                 (Qlt_le_weak _ _
                   (Qinv_lt_0_compat _ (QltT_to_Qlt _ _ (Hcpos j')))))).
    - apply qeq_leT'. apply qeq_imp_qeqT. rewrite F2. rewrite Qinv_mult_distr.
      rewrite (Qinv_involutive rho). ring. }
  apply (lw0_leT'_ltT_trans (C * q_pow rho (Datatypes.S j'))
                            (C * rho * Qinv (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))
                            eps).
  - apply (qleT'_trans (C * q_pow rho (Datatypes.S j'))
                       (C * Qinv (q_pow (Qinv rho) (Datatypes.S j')))
                       (C * rho * Qinv (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
    + apply qeq_leT'. apply qeq_imp_qeqT. rewrite <- EP. reflexivity.
    + exact Hup2.
  - exact (lw0_div_lt (C * rho) eps
            (lw0_q_of_nat (Datatypes.S j') * (1 - rho)) HD1 Hlt).
Qed.

(* G4c piece 1: IBP termwise slack recursion -- the explicit Q-level form of the integration-by-parts recursion: *)
(* the k-step IBP termwise slack W(j+k) <= W(j)*rho^k (telescoping of the one-step rate bound of 561 piece 9). *)
Lemma leibsep_Wb_ibp_pow_slack : forall (b q d : Q) (n j k : nat),
  QleT' 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QleT' (lw0_Wb b q n (j + k))
        (lw0_Wb b q n j
         * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) k)%Q.
Proof.
  intros b q d n j k Hb0 Hq Hband Hn.
  induction k as [| k IH].
  - assert (Ek : (j + 0)%nat = j) by (apply Nat.add_0_r). rewrite Ek.
    apply qeq_leT'. apply qeq_imp_qeqT. cbn [q_pow]. ring.
  - assert (Esk : (j + Datatypes.S k)%nat = Datatypes.S (j + k))
      by (apply Nat.add_succ_r).
    rewrite Esk.
    apply (qleT'_trans
            (lw0_Wb b q n (Datatypes.S (j + k)))
            (lw0_Wb b q n (j + k)
             * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
            (lw0_Wb b q n j
             * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
                     (Datatypes.S k))).
    + exact (leibsep_Wb_ratio_bound_slack b q d n (j + k) Hb0 Hq Hband Hn).
    + apply (qleT'_trans
              (lw0_Wb b q n (j + k)
               * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
              (lw0_Wb b q n j
               * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) k
               * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
              (lw0_Wb b q n j
               * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
                       (Datatypes.S k))).
      * apply (lw0_qcompat_r _ _ _ IH).
        apply (leibsep_rho_nonneg d).
      * apply qeq_leT'. apply qeq_imp_qeqT.
        change (q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
                     (Datatypes.S k))
          with ((((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
                * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) k).
        ring.
Qed.

(* G4b-vanish main piece: the geometric-decay witness 0<rho(d)<1 -- a slack-version supply for the *)
(* vanish slot of lw0_altseq_cauchy :1955 (discharges the new handover gap added by 561). *)
Lemma leibsep_Wb_vanish_slack : forall (b q d : Q) (n : nat) (eps : Q),
  QleT' 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QltT 0 eps ->
  sigT (fun N : nat => forall j : nat, (N <= j)%nat -> QltT (lw0_Wb b q n j) eps).
Proof.
  intros b q d n eps Hb0 Hq Hband Hn Hrho1 Heps.
  assert (Hq0 : QltT 0 (10 / 3 + d)%Q)
    by exact (lw0_ltT_leT_trans 0%Q q (10 / 3 + d)%Q Hq Hband).
  assert (Hr0 : QltT 0 (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
    by exact (leibsep_rho_pos d Hq0).
  assert (HW0 : QleT' 0 (lw0_Wb b q n 0))
    by (apply lw0_Wb_nonneg; [ exact Hb0 | apply lw0_QltT_le; exact Hq ]).
  destruct (leibsep_geom_pow_vanish
              (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
              (lw0_Wb b q n 0) eps Hr0 Hrho1 HW0 Heps) as [N HN].
  exists N. intros j Hj.
  apply (lw0_leT'_ltT_trans (lw0_Wb b q n j)
            (lw0_Wb b q n 0
             * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) j)
            eps).
  - pose proof (leibsep_Wb_ibp_pow_slack b q d n 0 j Hb0 Hq Hband Hn) as HP.
    assert (Ej : (0 + j)%nat = j) by (apply Nat.add_0_l).
    rewrite Ej in HP. exact HP.
  - exact (HN j Hj).
Qed.

(* G4b-vanish assembly: Cauchy witness of the alternating partial sums of the slack W family -- all three slots of lw0_altseq_cauchy *)
(* (nonneg lw0_Wb_seq_nonneg / decreasing = piece 3 of 561 / vanishing = the main piece of this section) are fully wired. *)
Lemma leibsep_Wb_altseq_cauchy_slack : forall (b q d : Q) (n : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  cauchy (fun m : nat => altsum (lw0_Wb b q n) m).
Proof.
  intros b q d n Hb0 Hq Hband Hn Hrho1.
  apply (lw0_altseq_cauchy (lw0_Wb b q n)).
  - intros k. exact (lw0_Wb_seq_nonneg b q n k (lw0_QltT_le b Hb0) Hq).
  - intros k. apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
    exact (leibsep_Wb_seq_dec_strict_slack b q d n k Hb0 Hq Hband Hn Hrho1).
  - exact (fun eps Heps => leibsep_Wb_vanish_slack b q d n eps
                               (lw0_QltT_le b Hb0) Hq Hband
                               Hn Hrho1 Heps).
Qed.

(* G4c piece 2: telescope sum closure (Q-level finite sums): two-sided window of the alternating remainder -- the Wb-family slack counterpart of the window piece *)
(* leiblw_S_pair_abs_t :1611 (generic lw0_altseq_rem_le *)
(* + slack decrease wired in; lw0_altsum_add :1863 splits the sum). *)
Lemma leibsep_telescope_pair_window : forall (b q d : Q) (n m r : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QleT' (Qabs (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m))
        (lw0_Wb b q n m).
Proof.
  intros b q d n m r Hb0 Hq Hband Hn Hrho1.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  assert (Eadd : altsum (lw0_Wb b q n) (m + r) ==
                 altsum (lw0_Wb b q n) m
                 + altsum_acc (altsum_sgp m) (lw0_Wb b q n) m r)
    by (apply lw0_altsum_add).
  assert (Ed : (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m)%Q ==
               altsum_acc (altsum_sgp m) (lw0_Wb b q n) m r)
    by (rewrite Eadd; ring).
  apply (qleT'_trans
          (Qabs (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m))
          (Qabs (altsum_acc (altsum_sgp m) (lw0_Wb b q n) m r))
          (lw0_Wb b q n m)).
  - apply (qeq_leT' _ _ (qeq_imp_qeqT _ _ (Qabs_wd _ _ Ed))).
  - exact (lw0_altseq_rem_le (lw0_Wb b q n)
             (fun k => lw0_Wb_seq_nonneg b q n k (lw0_QltT_le b Hb0) Hq)
             (fun k => Qle_to_QleT' _ _ (Qlt_le_weak _ _
               (QltT_to_Qlt _ _
                 (leibsep_Wb_seq_dec_strict_slack b q d n k Hb0 Hq Hband Hn Hrho1))))
             m r).
Qed.

(* G4c piece 2 corollary: rate-form vanish window -- after N, the window width of any finite-sum segment is squeezed below eps. *)
Lemma leibsep_telescope_vanish_window : forall (b q d : Q) (n : nat) (eps : Q),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QltT 0 eps ->
  sigT (fun N : nat => forall m r : nat, (N <= m)%nat ->
    QltT (Qabs (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m)) eps).
Proof.
  intros b q d n eps Hb0 Hq Hband Hn Hrho1 Heps.
  destruct (leibsep_Wb_vanish_slack b q d n eps (lw0_QltT_le b Hb0) Hq Hband
              Hn Hrho1 Heps) as [N HN].
  exists N. intros m r Hm.
  apply (lw0_leT'_ltT_trans
          (Qabs (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m))
          (lw0_Wb b q n m) eps).
  - exact (leibsep_telescope_pair_window b q d n m r Hb0 Hq Hband Hn Hrho1).
  - exact (HN m Hm).
Qed.

(* G4c piece 3: three-point inequality of the endpoint correction terms (slack-version telescope body, zero premises): *)
(* lw0_pitB_pair_telescope :10010 identity + Qabs three-term triangle -- *)
(* |pair(f,sigma_m)(q) - K| <= |F(q)|*|sigma'_m(q)+1| + |F'(q)|*|sigma_m(q)| + |tail term|. *)
Lemma leibsep_pair_slack_bound : forall (q : Q) (n m : nat),
  QleT' (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                           (lw0_sin_qp m) q
                - lw0_K (Qnum q) (Zpos (Qden q)) n))
        (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
         * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
         + Qabs (qpoly_eval (qpoly_deriv
                  (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
           * Qabs (qpoly_eval (lw0_sin_qp m) q)
         + Qabs (lw0_pitB_pair_rtail q n m))%Q.
Proof.
  intros q n m.
  pose proof (lw0_pitB_pair_telescope q n m) as HT.
  assert (HE : (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                            (lw0_sin_qp m) q
                - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q
               == ((-1)%Q
                    * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                    * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                   + qpoly_eval (qpoly_deriv
                          (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                     * qpoly_eval (lw0_sin_qp m) q
                   + lw0_pitB_pair_rtail q n m)%Q)
    by (rewrite HT; ring).
  apply (qleT'_trans
          (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs ((-1)%Q
                  * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                  * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                 + qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                   * qpoly_eval (lw0_sin_qp m) q
                 + lw0_pitB_pair_rtail q n m))).
  - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. exact HE.
  - apply (qleT'_trans
            (Qabs ((-1)%Q
                    * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                    * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                   + qpoly_eval (qpoly_deriv
                          (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                     * qpoly_eval (lw0_sin_qp m) q
                   + lw0_pitB_pair_rtail q n m))
            (Qabs ((-1)%Q
                    * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                    * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                     * qpoly_eval (lw0_sin_qp m) q)
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * Qabs (qpoly_eval (lw0_sin_qp m) q)
             + Qabs (lw0_pitB_pair_rtail q n m))).
    + exact (leibsep_abs3_split _ _ _).
    + apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite (Qabs_Qmult
                ((-1)%Q * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
                (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)).
      rewrite (Qabs_Qmult (-1)%Q
                (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)).
      rewrite (Qabs_Qmult
                (qpoly_eval (qpoly_deriv
                       (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
                (qpoly_eval (lw0_sin_qp m) q)).
      assert (E1 : Qabs (-1)%Q == 1%Q) by reflexivity.
      rewrite E1. ring.
Qed.

(* G4c main piece: the slack-version theorem of the GAPASUME assumption slots (the second premise of *)
(* lw0_pi_transport_Wb_K_ht_gap :9788-9792) -- the eq version (lw0_pitB_pair_conv_K :13631) needs *)
(* sin q = 0 / cos q = -1 (pi premises); the slack version carries the endpoint slacks in explicit s/t slots: *)
(*   ∀eps>0 ∃M ∀m≥M，|pair(f,σ_m)(q) − K| ≤ |F(q)|·t + |F′(q)|·s + eps   *)
(* (tail vanish uses the zero-pi-premise lw0_pitB_pair_rtail_vanish :13462; the endpoint slots *)
(* are assumption forms inside decidable branches -- loud-declaration caliber of 550 VI.4). *)
Lemma leibsep_G4c_pair_slack_window : forall (q : Q) (n : nat) (s t : Q),
  (forall m : nat,
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat,
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M : nat => forall m : nat, NatLe M m ->
    QleT' (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * t
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * s
           + eps)%Q).
Proof.
  intros q n s t Hs Ht eps Heps.
  destruct (lw0_pitB_pair_rtail_vanish q n eps Heps) as [Mt HMt].
  exists Mt. intros m Hm.
  pose proof (leibsep_pair_slack_bound q n m) as HB.
  apply (qleT'_trans
          (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * Qabs (qpoly_eval (lw0_sin_qp m) q)
           + Qabs (lw0_pitB_pair_rtail q n m))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * t
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * s
           + eps)).
  - exact HB.
  - apply (qleT'_trans
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * Qabs (qpoly_eval (lw0_sin_qp m) q)
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * t
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * s
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * t
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * s
             + eps)).
    + apply qleT'_plus_compat.
      * apply qleT'_plus_compat.
        -- exact (lw0_qcompat_l
                    (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q
                           + (1 # 1)%Q))
                    t
                    (Qabs (qpoly_eval
                             (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)
                             q))
                    (Ht m)
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))).
        -- exact (lw0_qcompat_l
                    (Qabs (qpoly_eval (lw0_sin_qp m) q))
                    s
                    (Qabs (qpoly_eval
                             (qpoly_deriv
                                (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n))
                             q))
                    (Hs m)
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))).
      * apply qleT'_refl.
    + apply qleT'_plus_compat.
      * apply qleT'_refl.
      * apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
        exact (HMt m Hm).
Qed.

(* Exit checks (nine new pieces of section 8 + three utility pieces) *)
Check leibsep_abs3_split.
Check leibsep_rho_nonneg.
Check leibsep_rho_pos.
Check leibsep_qpow_recip_mul.
Check leibsep_geom_pow_vanish.
Check leibsep_Wb_ibp_pow_slack.
Check leibsep_Wb_vanish_slack.
Check leibsep_Wb_altseq_cauchy_slack.
Check leibsep_telescope_pair_window.
Check leibsep_telescope_vanish_window.
Check leibsep_pair_slack_bound.
Check leibsep_G4c_pair_slack_window.

(* End-of-piece Print Assumptions (per-fire all-Closed assertion for the new section 8 pieces) *)
Print Assumptions leibsep_abs3_split.
Print Assumptions leibsep_rho_nonneg.
Print Assumptions leibsep_rho_pos.
Print Assumptions leibsep_qpow_recip_mul.
Print Assumptions leibsep_geom_pow_vanish.
Print Assumptions leibsep_Wb_ibp_pow_slack.
Print Assumptions leibsep_Wb_vanish_slack.
Print Assumptions leibsep_Wb_altseq_cauchy_slack.
Print Assumptions leibsep_telescope_pair_window.
Print Assumptions leibsep_telescope_vanish_window.
Print Assumptions leibsep_pair_slack_bound.
Print Assumptions leibsep_G4c_pair_slack_window.
(* ============================================================ *)
(* Section 9, slice 600: G4c tail-restricted re-cut pieces + pointwise slot supply group (slice 600) *)
(* verdict of the fifth-round review [refuted, as measured]: the original G4c slot form (a uniform bound over all m) forces s >= |sigma_1(q)| ~= |q| and *)
(* t >= |sigma'_1(q)+1| = 2, while |F_n(q)|/|F'_n(q)| grows factorially in n (vm_compute *)
(* evidence |F_2(1)| = 11 = 4!/2!-1 and |F'_2(1)| = -6; F_n = sum_k (-1)^k f_n^{(2k)} whose *)
(* leading term f^{(2n)}(q) carries coefficient (2n)!*(+-1)/n! -- structural factorial growth) -- the *)
(* "O(1) slot values + super-exponential suppression" squeeze gap diverges in n; the original round-5 route is infeasible. The correct re-cut = the three pieces of this slice: *)
(* (1) B: recut the G4c slots into the m >= M0 tail-restricted form (the squeeze consumes the slots only at large m, so the slot bounds *)
(* may take a small delta' -- the original :1547 piece stays untouched (statement face frozen; historical note position). *)
(* (2) C/C': tail-stable bounds of |sigma_m(q)| / |sigma'_m(q)+1| at m >= M0 (base-point values + tail pieces), *)
(* supply chain lw0_sin_qp_eval :3561 / lw0_pitB_conv_sin_tail :7610 / *)
(* lw0_sin_qp_deriv_eval :3974 / lw0_pitB_conv_cos_tail :8191, all Check-verified *)
(* (third-round note: the cos tail-piece bound has exponent 2*M, not S(2*M) -- not verbatim-identical text; this piece consumes the actual form). *)
(* Follow-up entries (next baton): the pin half (metric band |pi - q| <= delta' => small slots, real-level *)
(* sin Lipschitz + sin_series_real tail pieces, shape window S10) + an explicit factorial upper-bound piece for F_n *)
(* + the delta'/n_sel co-design (delta' <~ room/|F_n(q)|, n_sel takes q_fact(n)W_0 < 1/2) *)
(* + the beta squeeze assembly (K integrality lw0_K_integer + lw0_pi_contra_gate direct substitution). *)
(* lra/lia forbidden within budget; the three new leibsep_ names are collision-free. *)
(* ============================================================ *)

(* ===== B piece: G4c tail-restricted re-cut (m >= M0 slot form; the correct form after the round-5 refutation -- the squeeze consumes slots only at large m) ===== *)
Lemma leibsep_G4c_pair_slack_window_from : forall (q : Q) (n : nat) (s t : Q) (M0 : nat),
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M : nat => forall m : nat, NatLe M m ->
    QleT' (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * t
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * s
           + eps)%Q).
Proof.
  intros q n s t M0 Hs Ht eps Heps.
  destruct (lw0_pitB_pair_rtail_vanish q n eps Heps) as [Mt HMt].
  exists (Nat.max M0 Mt). intros m Hm.
  pose proof (NatLe_drop (Nat.max M0 Mt) m Hm) as Hmax.
  assert (HmM0 : (M0 <= m)%nat).
  { apply (Nat.le_trans M0 (Nat.max M0 Mt) m (Nat.le_max_l M0 Mt) Hmax). }
  assert (HmMt : (Mt <= m)%nat).
  { apply (Nat.le_trans Mt (Nat.max M0 Mt) m (Nat.le_max_r M0 Mt) Hmax). }
  pose proof (leibsep_pair_slack_bound q n m) as HB.
  apply (qleT'_trans
          (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * Qabs (qpoly_eval (lw0_sin_qp m) q)
           + Qabs (lw0_pitB_pair_rtail q n m))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * t
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * s
           + eps)).
  - exact HB.
  - apply (qleT'_trans
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * Qabs (qpoly_eval (lw0_sin_qp m) q)
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * t
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * s
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * t
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * s
             + eps)).
    + apply qleT'_plus_compat.
      * apply qleT'_plus_compat.
        -- exact (lw0_qcompat_l
                    (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q
                           + (1 # 1)%Q))
                    t
                    (Qabs (qpoly_eval
                             (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)
                             q))
                    (Ht m HmM0)
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))).
        -- exact (lw0_qcompat_l
                    (Qabs (qpoly_eval (lw0_sin_qp m) q))
                    s
                    (Qabs (qpoly_eval
                             (qpoly_deriv
                                (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n))
                             q))
                    (Hs m HmM0)
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))).
      * apply qleT'_refl.
    + apply qleT'_plus_compat.
      * apply qleT'_refl.
      * apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
        exact (HMt m (NatLe_lift _ _ HmMt)).
Qed.

(* ===== C piece: sin_qp tail stability (m >= M slot-supply core; lw0_sin_qp_eval :3561 shore swap + :7610 tail piece) ===== *)
Lemma leibsep_sin_qp_tail_stable : forall (q : Q) (M D : nat),
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  QleT' (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q))
        (Qabs (qpoly_eval (lw0_sin_qp M) q)
         + 2 * (q_pow (Qabs q) (Datatypes.S (2 * M))
                / q_fact (Datatypes.S (2 * M)))%Q)%Q.
Proof.
  intros q M D Hr.
  pose proof (lw0_pitB_conv_sin_tail q M D Hr) as Htail.
  assert (Htri : QleT' (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q))
                       (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                              - qpoly_eval (lw0_sin_qp M) q)%Q
                        + Qabs (qpoly_eval (lw0_sin_qp M) q))).
  { apply Qle_to_QleT'.
    assert (Ht2 : Qle (Qabs ((qpoly_eval (lw0_sin_qp (M + D)) q
                              - qpoly_eval (lw0_sin_qp M) q)%Q
                             + qpoly_eval (lw0_sin_qp M) q))
                      (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                             - qpoly_eval (lw0_sin_qp M) q)%Q
                       + Qabs (qpoly_eval (lw0_sin_qp M) q)))
      by apply Qabs_triangle.
    assert (Heq : (qpoly_eval (lw0_sin_qp (M + D)) q
                   - qpoly_eval (lw0_sin_qp M) q)%Q
                  + qpoly_eval (lw0_sin_qp M) q
                  == qpoly_eval (lw0_sin_qp (M + D)) q) by ring.
    rewrite Heq in Ht2. exact Ht2. }
  assert (Hbrg : QleT' (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                              - qpoly_eval (lw0_sin_qp M) q)%Q)
                       (Qabs (sin_partial (M + D) q - sin_partial M q))).
  { apply qeq_leT'. apply qeq_imp_qeqT.
    rewrite (lw0_sin_qp_eval (M + D) q). rewrite (lw0_sin_qp_eval M q).
    reflexivity. }
  assert (Hswap : QleT' (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                              - qpoly_eval (lw0_sin_qp M) q)%Q
                        + Qabs (qpoly_eval (lw0_sin_qp M) q))
                       (Qabs (qpoly_eval (lw0_sin_qp M) q)
                        + Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                               - qpoly_eval (lw0_sin_qp M) q)%Q)).
  { apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hstep : QleT' (Qabs (qpoly_eval (lw0_sin_qp M) q)
                         + Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                                - qpoly_eval (lw0_sin_qp M) q)%Q)
                        (Qabs (qpoly_eval (lw0_sin_qp M) q)
                         + 2 * (q_pow (Qabs q) (Datatypes.S (2 * M))
                                / q_fact (Datatypes.S (2 * M)))%Q)).
  { apply qleT'_plus_compat.
    - apply qleT'_refl.
    - exact (qleT'_trans _ _ _ Hbrg Htail). }
  exact (qleT'_trans _ _ _ Htri (qleT'_trans _ _ _ Hswap Hstep)).
Qed.

(* ===== C' piece: cos_qp_deriv tail stability (form verified in the third round: the cos tail-piece bound has exponent 2*M, not S(2*M)) ===== *)
Lemma leibsep_cos_qp_deriv_tail_stable : forall (q : Q) (M D : nat),
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q + (1 # 1)%Q))
        (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q + (1 # 1)%Q)
         + 2 * (q_pow (Qabs q) (2 * M) / q_fact (2 * M))%Q)%Q.
Proof.
  intros q M D Hr.
  pose proof (lw0_pitB_conv_cos_tail q M D Hr) as Htail.
  apply (qleT'_trans
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q + (1 # 1)%Q))
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                 - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)%Q
           + Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q + (1 # 1)%Q))
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q + (1 # 1)%Q)
           + 2 * (q_pow (Qabs q) (2 * M) / q_fact (2 * M))%Q)%Q).
  - apply Qle_to_QleT'.
    assert (Heq2 : Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                         + (1 # 1)%Q)
                   == Qabs ((qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                             - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)
                            + (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q
                               + (1 # 1)%Q))%Q)
      by (apply Qabs_wd; ring).
    rewrite Heq2. apply Qabs_triangle.
  - assert (Hbrg : QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                              - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)%Q)
                           (Qabs (cos_partial (M + D) q - cos_partial M q))).
    { apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite (lw0_sin_qp_deriv_eval (M + D) q).
      rewrite (lw0_sin_qp_deriv_eval M q). reflexivity. }
    assert (Hswap : QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                              - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)%Q
                        + Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q
                                + (1 # 1)%Q))
                       (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q
                              + (1 # 1)%Q)
                        + Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                               - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)%Q)).
    { apply qeq_leT'. apply qeq_imp_qeqT. ring. }
    apply (qleT'_trans _ _ _ Hswap).
    apply qleT'_plus_compat.
    + apply qleT'_refl.
    + exact (qleT'_trans _ _ _ Hbrg Htail).
Qed.

(* Exit checks (three new pieces of slice 600) *)
Check leibsep_G4c_pair_slack_window_from.
Check leibsep_sin_qp_tail_stable.
Check leibsep_cos_qp_deriv_tail_stable.

(* End-of-piece Print Assumptions (per-fire all-Closed assertion for the three new pieces of slice 600) *)
Print Assumptions leibsep_G4c_pair_slack_window_from.
Print Assumptions leibsep_sin_qp_tail_stable.
Print Assumptions leibsep_cos_qp_deriv_tail_stable.

(* ============================================================ *)
(* Section 10, slice 605: pin-half dual-slot supply + alternating two shores + beta squeeze contradiction engine *)
(* (second baton of the S5/S6 aggregate; fuel face of the G4d squeeze gate; activation of cases 1/2 is left to the next baton) *)
(* quantitative note: the two assumptions Hup/Hlow of leibsep_beta_contra are the engine side of the *)
(* quantitative self-check formulas of 600 section III -- the explicit choices of delta'/n_sel/N0 and the explicit *)
(* factorial upper-bound piece of Phi(n,|q|) (shape window lw0_qp_ai_abs_bound :4055) are the next-baton entries. *)
(* ============================================================ *)
(* ---------- Abs self-standing pair (K2 two-direction extraction core) ---------- *)

Lemma leibsep_abs_ge_self : forall x : Q, QleT' x (Qabs x).
Proof.
  intros x. apply (Qabs_case x (fun y => QleT' x y)).
  - intros _. apply qleT'_refl.
  - intros Hx0. apply (qleT'_trans x 0%Q (Qopp x)).
    + apply Qle_to_QleT'. exact Hx0.
    + apply (qleT'_trans (Qopp 0)%Q (Qopp x) (Qopp x)).
      * apply lw0_opp_le_swap. apply Qle_to_QleT'. exact Hx0.
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

Lemma leibsep_abs_ge_opp : forall x : Q, QleT' (Qopp (Qabs x)) x.
Proof.
  intros x. apply (Qabs_case x (fun y => QleT' (Qopp y) x)).
  - intros Hx0. apply (qleT'_trans (Qopp x) (Qopp 0)%Q x).
    + apply lw0_opp_le_swap. apply Qle_to_QleT'. exact Hx0.
    + apply (qleT'_trans (Qopp 0)%Q 0%Q x).
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * apply Qle_to_QleT'. exact Hx0.
  - intros Hx0. apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* ---------- P1 sin slot supply: pointwise form of the metric band => |sigma_m(q)| small for all m>=M2 ---------- *)
Lemma leibsep_sin_slot_from_band : forall (q w : Q) (N M : nat),
  QltT 0 w ->
  (N <= M)%nat ->
  (forall m : nat, (N <= m)%nat ->
     QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) w) ->
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M2 : nat => forall m : nat, (M2 <= m)%nat ->
    QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q))
          (Qabs ((q - projT1 real_pi_geom M2)%Q)
           * leibsep_abssum (Qabs q + w) M2
           + eps
           + 2 * (q_pow (Qabs q) (Datatypes.S (2 * M2))
                  / q_fact (Datatypes.S (2 * M2)))%Q)%Q).
Proof.
  intros q w N M Hw HNM Hband Hratio eps Heps.
  destruct (pi_geom_sin_pi_zero eps Heps) as [N1 HN1].
  exists (Nat.max M N1). intros m Hm.
  assert (HmM2 : (M <= Nat.max M N1)%nat) by apply Nat.le_max_l.
  assert (HmN1 : (N1 <= Nat.max M N1)%nat) by apply Nat.le_max_r.
  assert (HmN : (N <= Nat.max M N1)%nat)
    by exact (Nat.le_trans N M (Nat.max M N1) HNM HmM2).
  pose proof (Hband (Nat.max M N1) HmN) as Hbx.
  assert (HB0 : QleT' 0 (Qabs q + w)%Q).
  { apply (qleT'_trans 0%Q ((0 + 0)%Q) ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply Qle_to_QleT'. apply Qabs_nonneg.
      + apply lw0_QltT_le. exact Hw. }
  assert (HBq : QleT' (Qabs q) (Qabs q + w)%Q).
  { apply (qleT'_trans (Qabs q) ((Qabs q + 0)%Q) ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply qleT'_refl.
      + apply lw0_QltT_le. exact Hw. }
  assert (HBx : QleT' (Qabs (projT1 real_pi_geom (Nat.max M N1)))
                      (Qabs q + w)%Q).
  { apply (qleT'_trans (Qabs (projT1 real_pi_geom (Nat.max M N1)))
                       (Qabs ((projT1 real_pi_geom (Nat.max M N1) - q + q)%Q))
                       ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. ring.
    - apply (qleT'_trans
              (Qabs ((projT1 real_pi_geom (Nat.max M N1) - q + q)%Q))
              ((Qabs ((projT1 real_pi_geom (Nat.max M N1) - q)%Q)
                + Qabs q)%Q)
              ((Qabs q + w)%Q)).
      + apply Qle_to_QleT'. apply Qabs_triangle.
      + apply (qleT'_trans
                ((Qabs ((projT1 real_pi_geom (Nat.max M N1) - q)%Q)
                  + Qabs q)%Q)
                ((w + Qabs q)%Q)
                ((Qabs q + w)%Q)).
        * apply qleT'_plus_compat; [exact Hbx | apply qleT'_refl].
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hr2 : forall j : nat, (Nat.max M N1 <= j)%nat ->
    QleT' (2 * q_pow (Qabs q) 2)
          (lw0_q_of_nat (Datatypes.S (2 * j))
           * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
  { intros j Hj. apply Hratio. exact (Nat.le_trans M (Nat.max M N1) j HmM2 Hj). }
  assert (Hex : sigT (fun D : nat => m = (Nat.max M N1 + D)%nat)).
  { exists (m - Nat.max M N1)%nat. rewrite Nat.add_comm. symmetry.
    apply Nat.sub_add. exact Hm. }
  destruct Hex as [D HD]. subst m.
  apply (qleT'_trans
          (Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1 + D)) q))
          (Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1)) q)
           + 2 * (q_pow (Qabs q) (Datatypes.S (2 * Nat.max M N1))
                  / q_fact (Datatypes.S (2 * Nat.max M N1)))%Q)
          (Qabs ((q - projT1 real_pi_geom (Nat.max M N1))%Q)
           * leibsep_abssum (Qabs q + w) (Nat.max M N1)
           + eps
           + 2 * (q_pow (Qabs q) (Datatypes.S (2 * Nat.max M N1))
                  / q_fact (Datatypes.S (2 * Nat.max M N1)))%Q)).
  - exact (leibsep_sin_qp_tail_stable q (Nat.max M N1) D Hr2).
  - apply qleT'_plus_compat.
    + apply (qleT'_trans
              (Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1)) q))
              (Qabs ((sin_partial (Nat.max M N1) q
                      - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
               + Qabs (sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))))
              (Qabs ((q - projT1 real_pi_geom (Nat.max M N1))%Q)
               * leibsep_abssum (Qabs q + w) (Nat.max M N1)
               + eps)%Q).
      * apply (qleT'_trans
                (Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1)) q))
                (Qabs ((sin_partial (Nat.max M N1) q
                        - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                       + sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
                ((Qabs ((sin_partial (Nat.max M N1) q
                         - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
                  + Qabs (sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))))%Q)).
        -- apply qeq_leT'. apply qeq_imp_qeqT.
          assert (HE2 : Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1)) q)
                        == Qabs ((sin_partial (Nat.max M N1) q
                                  - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                                 + sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
            by (apply Qabs_wd; rewrite (lw0_sin_qp_eval (Nat.max M N1) q); ring).
          exact HE2.
        -- apply Qle_to_QleT'.
          exact (Qabs_triangle (sin_partial (Nat.max M N1) q
                                - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                               (sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))).
      * apply Qle_to_QleT'.
        apply Qplus_le_compat.
        -- exact (QleT'_to_Qle _ _
                    (leibsep_sin_partial_lipschitz q (projT1 real_pi_geom (Nat.max M N1))
                       (Qabs q + w)%Q (Nat.max M N1) HB0 HBq HBx)).
        -- apply Qlt_le_weak.
           apply (leibsep_qlt_wd2
                   (Qabs (projT1 (cauchy_real_sin real_pi_geom) (Nat.max M N1)
                          - projT1 real_zero (Nat.max M N1)))
                   eps
                   (Qabs (sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))))
                   eps).
           ++ apply Qabs_wd. rewrite (qeqT_imp_qeq _ _ (real_sin_proj _ _)).
              cbn [projT1 real_zero]. ring.
           ++ apply Qeq_refl.
           ++ apply QltT_to_Qlt.
              exact (HN1 (Nat.max M N1) (NatLe_lift _ _ HmN1)).
    + apply qleT'_refl.
Qed.

(* ---------- P2 cos slot supply (isomorphic form; tail exponent 2*M2 as verified in the third round) ---------- *)
Lemma leibsep_cos_slot_from_band : forall (q w : Q) (N M : nat),
  QltT 0 w ->
  (N <= M)%nat ->
  (forall m : nat, (N <= m)%nat ->
     QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) w) ->
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M2 : nat => forall m : nat, (M2 <= m)%nat ->
    QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))
          (Qabs ((q - projT1 real_pi_geom M2)%Q)
           * leibsep_abssum_cos (Qabs q + w) M2
           + eps
           + 2 * (q_pow (Qabs q) (2 * M2)
                  / q_fact (2 * M2))%Q)%Q).
Proof.
  intros q w N M Hw HNM Hband Hratio eps Heps.
  destruct (pi_geom_cos_pi_neg_one eps Heps) as [N1 HN1].
  exists (Nat.max M N1). intros m Hm.
  assert (HmM2 : (M <= Nat.max M N1)%nat) by apply Nat.le_max_l.
  assert (HmN1 : (N1 <= Nat.max M N1)%nat) by apply Nat.le_max_r.
  assert (HmN : (N <= Nat.max M N1)%nat)
    by exact (Nat.le_trans N M (Nat.max M N1) HNM HmM2).
  pose proof (Hband (Nat.max M N1) HmN) as Hbx.
  assert (HB0 : QleT' 0 (Qabs q + w)%Q).
  { apply (qleT'_trans 0%Q ((0 + 0)%Q) ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply Qle_to_QleT'. apply Qabs_nonneg.
      + apply lw0_QltT_le. exact Hw. }
  assert (HBq : QleT' (Qabs q) (Qabs q + w)%Q).
  { apply (qleT'_trans (Qabs q) ((Qabs q + 0)%Q) ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply qleT'_refl.
      + apply lw0_QltT_le. exact Hw. }
  assert (HBx : QleT' (Qabs (projT1 real_pi_geom (Nat.max M N1)))
                      (Qabs q + w)%Q).
  { apply (qleT'_trans (Qabs (projT1 real_pi_geom (Nat.max M N1)))
                       (Qabs ((projT1 real_pi_geom (Nat.max M N1) - q + q)%Q))
                       ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. ring.
    - apply (qleT'_trans
              (Qabs ((projT1 real_pi_geom (Nat.max M N1) - q + q)%Q))
              ((Qabs ((projT1 real_pi_geom (Nat.max M N1) - q)%Q)
                + Qabs q)%Q)
              ((Qabs q + w)%Q)).
      + apply Qle_to_QleT'. apply Qabs_triangle.
      + apply (qleT'_trans
                ((Qabs ((projT1 real_pi_geom (Nat.max M N1) - q)%Q)
                  + Qabs q)%Q)
                ((w + Qabs q)%Q)
                ((Qabs q + w)%Q)).
        * apply qleT'_plus_compat; [exact Hbx | apply qleT'_refl].
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hr2 : forall j : nat, (Nat.max M N1 <= j)%nat ->
    QleT' (2 * q_pow (Qabs q) 2)
          (lw0_q_of_nat (Datatypes.S (2 * j))
           * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
  { intros j Hj. apply Hratio. exact (Nat.le_trans M (Nat.max M N1) j HmM2 Hj). }
  assert (Hex : sigT (fun D : nat => m = (Nat.max M N1 + D)%nat)).
  { exists (m - Nat.max M N1)%nat. rewrite Nat.add_comm. symmetry.
    apply Nat.sub_add. exact Hm. }
  destruct Hex as [D HD]. subst m.
  apply (qleT'_trans
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1 + D))) q + (1 # 1)%Q))
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1))) q + (1 # 1)%Q)
           + 2 * (q_pow (Qabs q) (2 * Nat.max M N1)
                  / q_fact (2 * Nat.max M N1))%Q)
          (Qabs ((q - projT1 real_pi_geom (Nat.max M N1))%Q)
           * leibsep_abssum_cos (Qabs q + w) (Nat.max M N1)
           + eps
           + 2 * (q_pow (Qabs q) (2 * Nat.max M N1)
                  / q_fact (2 * Nat.max M N1))%Q)).
  - exact (leibsep_cos_qp_deriv_tail_stable q (Nat.max M N1) D Hr2).
  - apply qleT'_plus_compat.
    + apply (qleT'_trans
              (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1))) q + (1 # 1)%Q))
              (Qabs ((cos_partial (Nat.max M N1) q
                      - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
               + Qabs (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                       + (1 # 1)%Q))
              (Qabs ((q - projT1 real_pi_geom (Nat.max M N1))%Q)
               * leibsep_abssum_cos (Qabs q + w) (Nat.max M N1)
               + eps)%Q).
      * apply (qleT'_trans
                (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1))) q + (1 # 1)%Q))
                (Qabs ((cos_partial (Nat.max M N1) q
                        - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                       + (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                          + (1 # 1)%Q))%Q)
                ((Qabs ((cos_partial (Nat.max M N1) q
                         - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
                  + Qabs (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                          + (1 # 1)%Q))%Q)).
        -- apply qeq_leT'. apply qeq_imp_qeqT.
          assert (HE2 : Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1))) q
                              + (1 # 1)%Q)
                        == Qabs ((cos_partial (Nat.max M N1) q
                                  - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                                 + (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                                    + (1 # 1)%Q))%Q)
            by (apply Qabs_wd; rewrite (lw0_sin_qp_deriv_eval (Nat.max M N1) q); ring).
          exact HE2.
        -- assert (Htri : Qle (Qabs ((cos_partial (Nat.max M N1) q
                               - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                              + (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                                 + (1 # 1)%Q))%Q)
                          (Qabs ((cos_partial (Nat.max M N1) q
                                  - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
                           + Qabs (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                                   + (1 # 1)%Q)%Q))
            by apply Qabs_triangle.
          apply Qle_to_QleT'. exact Htri.
      * apply Qle_to_QleT'.
        apply Qplus_le_compat.
        -- exact (QleT'_to_Qle _ _
                    (leibsep_cos_partial_lipschitz q (projT1 real_pi_geom (Nat.max M N1))
                       (Qabs q + w)%Q (Nat.max M N1) HB0 HBq HBx)).
        -- apply Qlt_le_weak.
           apply (leibsep_qlt_wd2
                   (Qabs (projT1 (cauchy_real_cos real_pi_geom) (Nat.max M N1)
                          - projT1 (real_const (Qopp (1 # 1))%Q) (Nat.max M N1)))
                   eps
                   (Qabs (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                          + (1 # 1)%Q))
                   eps).
           ++ apply Qabs_wd. rewrite (qeqT_imp_qeq _ _ (real_cos_proj _ _)).
              cbn [projT1 real_const]. ring.
           ++ apply Qeq_refl.
           ++ apply QltT_to_Qlt.
              exact (HN1 (Nat.max M N1) (NatLe_lift _ _ HmN1)).
    + apply qleT'_refl.
Qed.

(* ---------- K1 alternating two-shore micro pieces ---------- *)
Lemma leibsep_altsum_two_shore : forall W : nat -> Q,
  (forall k : nat, QleT' 0 (W k)) ->
  (forall k : nat, QleT' (W (Datatypes.S k)) (W k)) ->
  forall m : nat,
    And (QleT' (W 0%nat - W 1%nat)%Q (altsum W (Datatypes.S m)))
        (QleT' (altsum W (Datatypes.S m)) (W 0%nat)).
Proof.
  intros W H0 Hd m.
  pose proof (lw0_altsum_add W 1%nat m) as Hadd.
  assert (Eidx : (1 + m)%nat = Datatypes.S m) by reflexivity.
  rewrite Eidx in Hadd.
  assert (E01 : altsum W 1%nat == W 0%nat)
    by (cbn [altsum altsum_acc altsum_sgp]; now rewrite Qplus_0_r).
  assert (Esgp : altsum_sgp 1%nat = false) by reflexivity.
  rewrite Esgp in Hadd.
  destruct (lw0_acc_quad W H0 Hd m 1%nat) as [Q1 [Q2 [Q3 Q4]]].
  split.
  - apply (qleT'_trans (W 0%nat - W 1%nat)%Q
                       (W 0%nat + Qopp (W 1%nat))%Q
                       (altsum W (Datatypes.S m))).
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
    + apply (qleT'_trans (W 0%nat + Qopp (W 1%nat))%Q
                         (W 0%nat + altsum_acc false W 1%nat m)%Q
                         (altsum W (Datatypes.S m))).
      * apply qleT'_plus_compat; [apply qleT'_refl | exact Q4].
      * apply qeq_leT'. apply qeq_imp_qeqT. rewrite Hadd, E01. ring.
  - apply (qleT'_trans (altsum W (Datatypes.S m))
                       (W 0%nat + altsum_acc false W 1%nat m)%Q
                       (W 0%nat)).
    + apply qeq_leT'. apply qeq_imp_qeqT. rewrite Hadd, E01. reflexivity.
    + apply (qleT'_trans (W 0%nat + altsum_acc false W 1%nat m)%Q
                         (W 0%nat + 0)%Q (W 0%nat)).
      * apply qleT'_plus_compat; [apply qleT'_refl | exact Q3].
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.
(* ---------- K2 beta squeeze contradiction engine (abstract quantitative face) ---------- *)
Lemma leibsep_beta_contra : forall (q : Q) (n : nat) (s t : Q) (M0 : nat) (eps : Q),
  QltT 0 ((Zpos (Qden q) # 1)%Q) ->
  QltT 0 q ->
  QleT' q (10 / 3)%Q ->
  (2 <= n)%nat ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
  QltT 0 eps ->
  QltT (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
        + (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t
           + Qabs (qpoly_eval (qpoly_deriv
                    (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s
           + eps)%Q) 1 ->
  QltT (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t
        + Qabs (qpoly_eval (qpoly_deriv
                 (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s
        + eps)
       (q_fact n * (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                    - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat))%Q ->
  Id false true.
Proof.
  intros q n s t M0 eps Hb Hq Hq103 Hn Hs Ht Heps Hup Hlow.
  pose (c := (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t
              + Qabs (qpoly_eval (qpoly_deriv
                       (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s
              + eps)%Q).
  assert (Hb0 : QleT' 0 ((Zpos (Qden q) # 1)%Q))
    by (apply lw0_QltT_le; exact Hb).
  assert (Hnn : forall k : nat, QleT' 0 (lw0_Wb (Zpos (Qden q) # 1)%Q q n k)).
  { intros k. apply lw0_Wb_seq_nonneg; [exact Hb0 | exact Hq]. }
  assert (Hdc : forall k : nat,
    QleT' (lw0_Wb (Zpos (Qden q) # 1)%Q q n (Datatypes.S k))
          (lw0_Wb (Zpos (Qden q) # 1)%Q q n k)).
  { intros k. apply lw0_Wb_seq_decr;
      [exact Hb0 | exact Hq | exact Hq103 | exact Hn]. }
  destruct (leibsep_G4c_pair_slack_window_from q n s t M0 Hs Ht eps Heps) as [Mt HMt].
  pose proof (HMt Mt (NatLe_lift Mt Mt (Nat.le_refl Mt))) as Hg.
  assert (Hr0le : Qle 0%Q (q_fact n)).
  { apply Qlt_le_weak. exact (QltT_to_Qlt _ _ (q_fact_pos n)). }
  assert (Hr0 : ~ q_fact n == 0%Q).
  { intro Hc. apply (Qlt_not_eq 0 (q_fact n) (QltT_to_Qlt _ _ (q_fact_pos n))). symmetry. exact Hc. }
  assert (HE0 : forall x : Q, ((1 / q_fact n) * x) * q_fact n == x).
  { intros x. unfold Qdiv.
    rewrite Qmult_1_l.
    rewrite (Qmult_comm (/ q_fact n) x).
    rewrite <- Qmult_assoc.
    rewrite (Qmult_comm (/ q_fact n) (q_fact n)).
    rewrite (Qmult_inv_r (q_fact n) Hr0).
    apply Qmult_1_r. }
  destruct (leibsep_altsum_two_shore (lw0_Wb (Zpos (Qden q) # 1)%Q q n) Hnn Hdc Mt)
    as [HloA HhiA].
  pose proof (lw0_pitB_bridge Mt (Zpos (Qden q) # 1)%Q q n) as Hbr.
  assert (HA : QleT' (1 / q_fact n
                      * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                    (lw0_sin_qp Mt) q)%Q
                     (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
  { apply (qleT'_trans
            (1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                          (lw0_sin_qp Mt) q)%Q
            (altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) (Datatypes.S Mt))
            (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
    - apply qeq_leT'. apply qeq_imp_qeqT. symmetry. exact Hbr.
    - exact HhiA. }
  assert (HB : QleT' ((1 / q_fact n
                       * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                     (lw0_sin_qp Mt) q) * q_fact n)%Q
                     (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat * q_fact n)%Q).
  { apply Qle_to_QleT'.
    apply Qmult_le_compat_r.
    - exact (QleT'_to_Qle _ _ HA).
    - exact Hr0le. }
  assert (HU : QleT' (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                           (lw0_sin_qp Mt) q)
                     (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
  { apply (qleT'_trans
            (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q)
            ((1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                              (lw0_sin_qp Mt) q) * q_fact n)%Q
            (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
    - apply qeq_leT'. apply qeq_imp_qeqT. symmetry. apply HE0.
    - apply (qleT'_trans
              ((1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                (lw0_sin_qp Mt) q) * q_fact n)%Q
              (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat * q_fact n)%Q
              (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
      + exact HB.
      + apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (HA2 : QleT' (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                       - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat)%Q
                      (1 / q_fact n
                       * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                     (lw0_sin_qp Mt) q)%Q).
  { apply (qleT'_trans
            (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
             - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat)%Q
            (altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) (Datatypes.S Mt))
            (1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                          (lw0_sin_qp Mt) q)%Q).
    - exact HloA.
    - apply qeq_leT'. apply qeq_imp_qeqT. exact Hbr. }
  assert (HB2 : QleT' ((lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                        - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat) * q_fact n)%Q
                      ((1 / q_fact n
                        * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                      (lw0_sin_qp Mt) q) * q_fact n)%Q).
  { apply Qle_to_QleT'.
    apply Qmult_le_compat_r.
    - exact (QleT'_to_Qle _ _ HA2).
    - exact Hr0le. }
  assert (HL : QleT' (q_fact n * (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                                  - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat))%Q
                     (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                   (lw0_sin_qp Mt) q)).
  { apply (qleT'_trans
            (q_fact n * (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                         - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat))%Q
            ((lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
              - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat) * q_fact n)%Q
            (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (qleT'_trans
              ((lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat) * q_fact n)%Q
              ((1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                (lw0_sin_qp Mt) q) * q_fact n)%Q
              (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q)).
      + exact HB2.
      + apply qeq_leT'. apply qeq_imp_qeqT. apply HE0. }
  assert (Hdom : QleT' ((lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                              (lw0_sin_qp Mt) q
                        - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q) c).
  { exact (qleT'_trans _ _ _ (leibsep_abs_ge_self _) Hg). }
  assert (Hdom' : QleT' ((lw0_K (Qnum q) (Zpos (Qden q)) n
                          - lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                        (lw0_sin_qp Mt) q)%Q) c).
  { apply (qleT'_trans
            ((lw0_K (Qnum q) (Zpos (Qden q)) n
              - lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                            (lw0_sin_qp Mt) q)%Q)
            (Qopp (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                               (lw0_sin_qp Mt) q
                   - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)
            c).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (qleT'_trans
              (Qopp (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                 (lw0_sin_qp Mt) q
                     - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)
              (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                 (lw0_sin_qp Mt) q
                     - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)
              c).
      + apply (qleT'_trans
                (Qopp (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                   (lw0_sin_qp Mt) q
                       - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)
                (Qopp (Qopp (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                                (lw0_sin_qp Mt) q
                                    - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)))
                (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                   (lw0_sin_qp Mt) q
                       - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)).
        * apply lw0_opp_le_swap.
          exact (leibsep_abs_ge_opp
                  (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                               (lw0_sin_qp Mt) q
                    - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q).
        * apply qeq_leT'. apply qeq_imp_qeqT. ring.
      + exact Hg. }
  assert (HPU1 : QleT' (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp Mt) q)
                       (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q).
  { apply (qleT'_trans
            (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q)
            ((lw0_K (Qnum q) (Zpos (Qden q)) n
              + (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q
                 - lw0_K (Qnum q) (Zpos (Qden q)) n))%Q)
            (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat; [apply qleT'_refl | exact Hdom]. }
  assert (HKU : QleT' (lw0_K (Qnum q) (Zpos (Qden q)) n)
                      (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat + c)%Q).
  { apply (qleT'_trans
            (lw0_K (Qnum q) (Zpos (Qden q)) n)
            ((lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q
              + (lw0_K (Qnum q) (Zpos (Qden q)) n
                 - lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                               (lw0_sin_qp Mt) q))%Q)
            (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat + c)%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat; [exact HU | exact Hdom']. }
  assert (H1K : QltT (lw0_K (Qnum q) (Zpos (Qden q)) n) 1).
  { apply Qlt_to_QltT.
    exact (Qle_lt_trans _ _ _ (QleT'_to_Qle _ _ HKU) (QltT_to_Qlt _ _ Hup)). }
  assert (HLOW2 : QleT' (q_fact n * (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                                     - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat))%Q
                        (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q).
  { exact (qleT'_trans _ _ _ HL HPU1). }
  assert (Hlt1 : Qlt c (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q).
  { exact (Qlt_le_trans _ _ _ (QltT_to_Qlt _ _ Hlow) (QleT'_to_Qle _ _ HLOW2)). }
  assert (H0K : Qlt 0%Q (lw0_K (Qnum q) (Zpos (Qden q)) n)).
  { apply (leibsep_qlt_wd2 0%Q
             ((lw0_K (Qnum q) (Zpos (Qden q)) n + c) - c)%Q
             0%Q (lw0_K (Qnum q) (Zpos (Qden q)) n)).
    - apply Qeq_refl.
    - assert (HE : ((lw0_K (Qnum q) (Zpos (Qden q)) n + c) - c)%Q
                   == lw0_K (Qnum q) (Zpos (Qden q)) n) by ring.
      exact HE.
    - exact (proj1 (Qlt_minus_iff c
                      (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q) Hlt1). }
  destruct (lw0_K_integer (Qnum q) (Zpos (Qden q)) n) as [z Hz].
  exact (lw0_pi_contra_gate (lw0_K (Qnum q) (Zpos (Qden q)) n) z
           (Qlt_to_QltT _ _ H0K) H1K Hz).
Qed.

(* ===== Exit checks (six pieces of slice 605) ===== *)
Check leibsep_abs_ge_self.
Check leibsep_abs_ge_opp.
Check leibsep_sin_slot_from_band.
Check leibsep_cos_slot_from_band.
Check leibsep_altsum_two_shore.
Check leibsep_beta_contra.

(* ===== End-of-piece Print Assumptions (per-fire all-Closed assertion for the six pieces of slice 605) ===== *)
Print Assumptions leibsep_abs_ge_self.
Print Assumptions leibsep_abs_ge_opp.
Print Assumptions leibsep_sin_slot_from_band.
Print Assumptions leibsep_cos_slot_from_band.
Print Assumptions leibsep_altsum_two_shore.
Print Assumptions leibsep_beta_contra.
Require Import UpReqBanachAdd.
From Stdlib Require Import ArithRing.

(* ---------- Basic bridge micro pieces ---------- *)

(* Qeq to Qle (the stdlib Qeq_le route is refuted; Qle targets can use a plain rewrite) *)
Lemma leibsep_qeq_le : forall x y : Q, x == y -> x <= y.
Proof.
  intros x y H. rewrite H. apply Qle_refl.
Qed.

Lemma leibsep_alt_abs_one : forall j : nat, Qabs (lw0_alt j) == 1%Q.
Proof.
  induction j as [|j IH].
  - reflexivity.
  - cbn [lw0_alt]. rewrite Qabs_opp. exact IH.
Qed.

(* qsum triangle *)
Lemma leibsep_qsum_abs_tri : forall (g : nat -> Q) (m : nat),
  QleT' (Qabs (lw0_qsum g m)) (lw0_qsum (fun j => Qabs (g j)) m).
Proof.
  intros g m. induction m as [|m IH].
  - cbn [lw0_qsum]. apply qleT'_refl.
  - apply (qleT'_trans
            (Qabs (lw0_qsum g m + g (Datatypes.S m)))
            (Qabs (lw0_qsum g m) + Qabs (g (Datatypes.S m)))
            (lw0_qsum (fun j => Qabs (g j)) (Datatypes.S m))).
    + apply Qle_to_QleT'. apply Qabs_triangle.
    + apply qleT'_plus_compat; [exact IH | apply qleT'_refl].
Qed.

(* qsum termwise bound loosening *)
Lemma leibsep_qsum_le : forall (g h : nat -> Q) (m : nat),
  (forall j : nat, QleT' (g j) (h j)) ->
  QleT' (lw0_qsum g m) (lw0_qsum h m).
Proof.
  intros g h m H. induction m as [|m IH].
  - cbn [lw0_qsum]. apply H.
  - cbn [lw0_qsum]. apply qleT'_plus_compat; [exact IH | apply H].
Qed.

(* qsum nonneg-term monotonicity in length (zero-extended tail) *)
Lemma leibsep_qsum_mono_len : forall (g : nat -> Q) (m : nat),
  (forall j : nat, QleT' 0 (g j)) ->
  QleT' (lw0_qsum g m) (lw0_qsum g (Datatypes.S m)).
Proof.
  intros g m H. cbn [lw0_qsum].
  apply (qleT'_trans (lw0_qsum g m) (lw0_qsum g m + 0)
          (lw0_qsum g (Datatypes.S m))).
  - apply qeq_leT'. apply qeq_imp_qeqT. ring.
  - apply qleT'_plus_compat; [apply qleT'_refl | apply H].
Qed.

(* qsum closed form for constant functions *)
Lemma leibsep_qsum_const : forall (u : Q) (m : nat),
  lw0_qsum (fun _ => u) m == lw0_q_of_nat (Datatypes.S m) * u.
Proof.
  intros u m. induction m as [|m IH].
  - cbn [lw0_qsum].
    assert (H1 : lw0_q_of_nat 1 == 1%Q) by reflexivity.
    rewrite H1. ring.
  - cbn [lw0_qsum].
    replace (Datatypes.S (Datatypes.S m))%nat
      with ((Datatypes.S m) + 1)%nat by lia.
    rewrite (lw0_pitS_qof_add (Datatypes.S m) 1).
    rewrite IH.
    assert (H1 : lw0_q_of_nat 1 == 1%Q) by reflexivity.
    rewrite H1.
    ring.
Qed.

(* qsum head-term separation (assembly piece for the eval-coef expansion) *)
Lemma leibsep_qsum_shift : forall (g h : nat -> Q) (a x : Q) (J : nat),
  g 0%nat == a ->
  (forall i : nat, g (Datatypes.S i) == x * h i) ->
  lw0_qsum g (Datatypes.S J) == a + x * lw0_qsum h J.
Proof.
  intros g h a x J H0 HS. induction J as [|J IH].
  - cbn [lw0_qsum]. rewrite H0, HS. cbn [lw0_qsum]. ring.
  - cbn [lw0_qsum]. rewrite IH, HS. cbn [lw0_qsum]. ring.
Qed.

(* qsum-coef expansion of eval (exists-J form -- avoids the table-length chain) *)
Lemma leibsep_eval_qsum_coef : forall (p : qpoly) (x : Q),
  sigT (fun J : nat =>
    qpoly_eval p x == lw0_qsum (fun j => lw0_coef j p * q_pow x j) J).
Proof.
  intros p x. induction p as [|a p IH].
  - exists 1%nat.
    cbn [qpoly_eval lw0_qsum lw0_coef q_pow]. ring.
  - destruct IH as [J HJ]. exists (Datatypes.S J).
    cbn [qpoly_eval]. symmetry. rewrite HJ.
    apply (leibsep_qsum_shift
             (fun j => lw0_coef j (cons a p) * q_pow x j)
             (fun i => lw0_coef i p * q_pow x i) a x J).
    + cbn [lw0_coef q_pow]. ring.
    + intros i. cbn [lw0_coef q_pow]. ring.
Qed.

(* binom nonnegative / zero out of range / factorial domination *)
Lemma leibsep_binom_nonneg : forall n k : nat, QleT' 0 (bpa_binom n k).
Proof.
  induction n as [|n IH]; intros k.
  - destruct k as [|k'].
    + reflexivity.
    + cbn [bpa_binom]. apply qleT'_refl.
  - destruct k as [|k'].
    + reflexivity.
    + apply (qleT'_trans 0 (0 + 0)
              (bpa_binom n k' + bpa_binom n (Datatypes.S k'))).
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * apply qleT'_plus_compat; [apply IH | apply IH].
Qed.

Lemma leibsep_binom_out : forall n k : nat, (n < k)%nat -> bpa_binom n k == 0%Q.
Proof.
  induction n as [|n IH]; intros k Hk.
  - destruct k as [|k']; [lia | reflexivity].
  - destruct k as [|k']; [lia | ].
    cbn [bpa_binom].
    rewrite (IH k' ltac:(lia)).
    rewrite (IH (Datatypes.S k') ltac:(lia)).
    ring.
Qed.

(* nat->Q successor-form >= 1 micro piece (Qcompare eliminator: literal branch by reflexivity, Gt branch by a Z-level contradiction) *)
(* qofnat_ge_one = the in-pool ready piece lw0_q_of_nat_ge_one :407 substituted directly (the V1 rule); not rebuilt *)


(* q_fact ≥ 1 *)
Lemma leibsep_qfact_ge_one : forall n : nat, QleT' 1 (q_fact n).
Proof.
  induction n as [|n IH].
  - cbn [q_fact]. apply qleT'_refl.
  - apply (qleT'_trans 1 ((Z.of_nat (Datatypes.S n) # 1) * q_fact n)
            (q_fact (Datatypes.S n))).
    + apply Qle_to_QleT'.
      apply (Qmult_le_compat_nonneg 1
               (Z.of_nat (Datatypes.S n) # 1) 1 (q_fact n)).
      * split.
        -- exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
        -- exact (QleT'_to_Qle _ _ (lw0_q_of_nat_ge_one n)).
      * split.
        -- exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
        -- exact (QleT'_to_Qle _ _ IH).
    + apply qeq_leT'. apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ (q_fact_succ n)). ring.
Qed.

Lemma leibsep_binom_le_qfact : forall n k : nat, QleT' (bpa_binom n k) (q_fact n).
Proof.
  induction n as [|n IH]; intros k.
  - destruct k as [|k'].
    + cbn [bpa_binom q_fact]. apply qleT'_refl.
    + cbn [bpa_binom q_fact]. reflexivity.
  - destruct k as [|k'].
    + apply (qleT'_trans 1 ((Z.of_nat (Datatypes.S n) # 1) * q_fact n)
              (q_fact (Datatypes.S n))).
      * apply Qle_to_QleT'.
        apply (Qmult_le_compat_nonneg 1
                 (Z.of_nat (Datatypes.S n) # 1) 1 (q_fact n)).
        -- split.
           ++ exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
           ++ exact (QleT'_to_Qle _ _ (lw0_q_of_nat_ge_one n)).
        -- split.
           ++ exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
           ++ exact (QleT'_to_Qle _ _ (leibsep_qfact_ge_one n)).
      * apply qeq_leT'. apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ (q_fact_succ n)). ring.
    + cbn [bpa_binom].
      destruct n as [|m].
      * (* n=0：binom 0 k' + binom 0 1 ≤ 1 *)
        destruct k' as [|k''].
        -- cbn [bpa_binom]. cbn [q_fact]. reflexivity.
        -- cbn [bpa_binom]. cbn [q_fact]. reflexivity.
      * (* n = S m >= 1: the coefficient chain q + q <= (S n)#1 * q *)
        apply (qleT'_trans
                (bpa_binom (Datatypes.S m) k'
                 + bpa_binom (Datatypes.S m) (Datatypes.S k'))
                (q_fact (Datatypes.S m) + q_fact (Datatypes.S m))
                (q_fact (Datatypes.S (Datatypes.S m)))).
        -- apply qleT'_plus_compat;
           [apply (IH k') | apply (IH (Datatypes.S k'))].
        -- apply (qleT'_trans
                  (q_fact (Datatypes.S m) + q_fact (Datatypes.S m))
                  ((Z.of_nat 2 # 1) * q_fact (Datatypes.S m))
                  (q_fact (Datatypes.S (Datatypes.S m)))).
           ++ apply qeq_leT'. apply qeq_imp_qeqT. ring.
           ++ apply (qleT'_trans
                     ((Z.of_nat 2 # 1) * q_fact (Datatypes.S m))
                     (q_fact (Datatypes.S m) * (Z.of_nat 2 # 1))
                     ((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                       * q_fact (Datatypes.S m))).
              ** apply qeq_leT'. apply qeq_imp_qeqT. ring.
              ** apply (qleT'_trans
                        (q_fact (Datatypes.S m) * (Z.of_nat 2 # 1))
                        (q_fact (Datatypes.S m)
                          * (Z.of_nat (Datatypes.S (Datatypes.S m)) # 1))
                        ((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                          * q_fact (Datatypes.S m))).
                 --- apply Qle_to_QleT'.
                     apply (lw0_q_mult_le_l (q_fact (Datatypes.S m))).
                     ++++ apply Qlt_le_weak. exact (QltT_to_Qlt _ _ (q_fact_pos _)).
                     ++++ exact (QleT'_to_Qle _ _
                              (lw0_q_of_nat_le_mono 2
                                 (Datatypes.S (Datatypes.S m)) ltac:(lia))).
                 --- apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* ---------- mu1: absolute value of plus/minus-one powers equals one ---------- *)
Lemma leibsep_qabs_pow_neg1 : forall i : nat, Qabs (q_pow (-1)%Q i) == 1%Q.
Proof.
  induction i as [|i IH].
  - reflexivity.
  - cbn [q_pow]. rewrite Qabs_Qmult.
    rewrite IH. reflexivity.
Qed.

(* ---------- μ1b：|x^k| == |x|^k ---------- *)
Lemma leibsep_qabs_pow : forall (x : Q) (k : nat),
  Qabs (q_pow x k) == q_pow (Qabs x) k.
Proof.
  intros x k. induction k as [|k IH].
  - reflexivity.
  - cbn [q_pow]. rewrite Qabs_Qmult, IH. reflexivity.
Qed.

(* ---------- mu2: qsum zero tail extension (difference induction form) ---------- *)
Lemma leibsep_qsum_ext0 : forall (g : nat -> Q) (m d : nat),
  (forall j : nat, (m < j)%nat -> (j <= m + d)%nat -> g j == 0%Q) ->
  lw0_qsum g (m + d) == lw0_qsum g m.
Proof.
  intros g m d. induction d as [|d IH].
  - intros H. rewrite Nat.add_0_r. reflexivity.
  - intros H.
    replace (m + Datatypes.S d)%nat with (Datatypes.S (m + d))%nat by lia.
    cbn [lw0_qsum].
    rewrite (IH (fun j Hj1 Hj2 =>
              H j Hj1 (Nat.le_trans j (m + d) (m + Datatypes.S d)
                         Hj2 ltac:(lia)))).
    rewrite (H (Datatypes.S (m + d)) ltac:(lia) ltac:(lia)).
    ring.
Qed.

(* ---------- mu3: qsum multi-step monotonicity over nonnegative terms ---------- *)
Lemma leibsep_qsum_mono_len_multi : forall (g : nat -> Q) (m m' : nat),
  (forall j : nat, QleT' 0 (g j)) ->
  (m <= m')%nat ->
  QleT' (lw0_qsum g m) (lw0_qsum g m').
Proof.
  intros g m m' Hg Hmm.
  induction m' as [|m'' IH].
  - assert (Heq : m = 0%nat) by lia. subst m.
    apply qleT'_refl.
  - destruct (Nat.eq_dec m (Datatypes.S m'')) as [Heq | Hne].
    + subst m. apply qleT'_refl.
    + assert (Hlt : (m <= m'')%nat) by lia.
      specialize (IH Hlt).
      apply (qleT'_trans (lw0_qsum g m) (lw0_qsum g m'')
              (lw0_qsum g (Datatypes.S m''))).
      * exact IH.
      * cbn [lw0_qsum].
        apply (qleT'_trans (lw0_qsum g m'') (lw0_qsum g m'' + 0)
                (lw0_qsum g m'' + g (Datatypes.S m''))).
        -- apply qeq_leT'. apply qeq_imp_qeqT. ring.
        -- apply qleT'_plus_compat; [apply qleT'_refl | apply Hg].
Qed.

(* ---------- mu4: exponent monotonicity of powers with the same base (1 <= B) ---------- *)
Lemma leibsep_q_pow_exp_mono : forall (B : Q) (k m : nat),
  QleT' 1 B -> (k <= m)%nat -> QleT' (q_pow B k) (q_pow B m).
Proof.
  intros B k m HB Hkm.
  induction m as [|m IH].
  - assert (Heq : k = 0%nat) by lia. subst k.
    apply qleT'_refl.
  - destruct (Nat.eq_dec k (Datatypes.S m)) as [Heq | Hne].
    + subst k. apply qleT'_refl.
    + assert (Hlt : (k <= m)%nat) by lia.
      specialize (IH Hlt).
      cbn [q_pow].
      apply (qleT'_trans (q_pow B k) (1 * q_pow B m)
              (B * q_pow B m)).
      * apply (qleT'_trans (q_pow B k) (q_pow B m) (1 * q_pow B m)).
        -- exact IH.
        -- apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * apply Qle_to_QleT'.
        apply (Qmult_le_compat_nonneg 1 B (q_pow B m) (q_pow B m)).
        -- split.
           ++ apply Qlt_le_weak. apply QltT_to_Qlt.
              exact (lw0_q_of_nat_lt0T_S 0%nat).
           ++ exact (QleT'_to_Qle _ _ HB).
        -- split.
           ++ apply QleT'_to_Qle. apply q_pow_nonneg.
              apply Qle_to_QleT'.
              apply (Qle_trans 0 1 B).
              ** exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
              ** exact (QleT'_to_Qle _ _ HB).
           ++ apply Qle_refl.
Qed.

(* ---------- mu8: q positivity and nonnegative products ---------- *)
Lemma leibsep_qpow_mul_nonneg : forall (x : Q) (k : nat) (y : Q),
  QleT' 0 x -> QleT' 0 y -> QleT' 0 (q_pow x k * y).
Proof.
  intros x k y Hx Hy.
  apply Qle_to_QleT'.
  apply Qmult_le_0_compat.
  * apply QleT'_to_Qle. apply q_pow_nonneg. exact Hx.
  * exact (QleT'_to_Qle _ _ Hy).
Qed.

(* ---------- gate=false dual-form micro piece (dual form; Qlt_le_dec conflict method) ---------- *)
Lemma leibsep_gate_open_false : forall (q : Q) (N : nat) (c0 : Q),
  leibsep_gate_open q N c0 = false ->
  QleT' (Qabs ((lw0m_xL N - q)%Q)) (lw0m_e N + 2 * c0)%Q.
Proof.
  intros q N c0 H. unfold leibsep_gate_open in H.
  destruct (lw0m_e N + 2 * c0 ?= Qabs ((lw0m_xL N - q)%Q))%Q eqn:Hcmp.
  - (* Eq：e+2c0 == |x| ⟹ |x| ≤ e+2c0 *)
    apply Qle_to_QleT'.
    rewrite <- (proj2 (Qeq_alt (lw0m_e N + 2 * c0)%Q
                         (Qabs ((lw0m_xL N - q)%Q))) Hcmp).
    apply Qle_refl.
  - (* Lt: the contradiction arm of the gate-true branch *)
    discriminate H.
  - (* Gt：|x| < e+2c0 ⟹ ≤ *)
    apply Qle_to_QleT'.
    apply Qlt_le_weak.
    exact (proj2 (Qgt_alt (lw0m_e N + 2 * c0)%Q
                    (Qabs ((lw0m_xL N - q)%Q))) Hcmp).
Qed.

(* ---------- mu7: division product elimination (two instances of the K2 HE0 template) ---------- *)
Lemma leibsep_div_mul_cancel : forall (x : Q) (k : nat),
  (~ q_fact k == 0%Q) ->
  (q_pow x k / q_fact k * q_fact k)%Q == q_pow x k.
Proof.
  intros x k Hnz.
  unfold Qdiv.
  rewrite (Qmult_comm (q_pow x k * / q_fact k) (q_fact k)).
  rewrite Qmult_assoc.
  rewrite (Qmult_comm (q_fact k) (q_pow x k)).
  rewrite <- Qmult_assoc.
  rewrite (Qmult_inv_r (q_fact k) Hnz).
  ring.
Qed.

Lemma leibsep_div_mul : forall x y : Q,
  (~ y == 0%Q) -> (x / y * y)%Q == x.
Proof.
  intros x y H.
  unfold Qdiv.
  rewrite (Qmult_comm (x * / y) y).
  rewrite Qmult_assoc.
  rewrite (Qmult_comm y x).
  rewrite <- Qmult_assoc.
  rewrite (Qmult_inv_r y H).
  ring.
Qed.

(* ---------- mu7b: absolute-value product elimination ---------- *)
Lemma leibsep_qabs_div_mul : forall x y : Q,
  (~ y == 0%Q) -> Qabs (x / y) * Qabs y == Qabs x.
Proof.
  intros x y H.
  rewrite <- Qabs_Qmult.
  rewrite (leibsep_div_mul x y H).
  reflexivity.
Qed.

(* ---------- mu9: product-form congruence (rewrite engine on the Qeq face) ---------- *)
Lemma leibsep_qmult_wd_l : forall (f a b : Q), a == b -> f * a == f * b.
Proof.
  intros f a b H. rewrite H. reflexivity.
Qed.

(* ---------- mu6: coef_niven bound piece (the coefficient core of mission 1; all apply/transitivity form) ---------- *)
Lemma leibsep_coef_niven_le : forall (q b : Q) (Bq : Q) (n j : nat),
  (1 <= n)%nat ->
  QleT' (Qabs q) Bq ->
  QleT' 1 Bq ->
  QleT' (Qabs (lw0_coef j (lw0_niven_f q b n)))
        (q_pow (Qabs b) n * q_pow Bq (2 * n))%Q.
Proof.
  intros q b Bq n j Hn Hq HBq.
  assert (H0 : QleT' 0 Bq).
  { apply (qleT'_trans 0 1 Bq).
    - apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
      exact (lw0_q_of_nat_lt0T_S 0%nat).
    - exact HBq. }
  assert (Hnz : ~ q_fact n == 0%Q).
  { intro Hc. apply (Qlt_not_eq 0 (q_fact n) (QltT_to_Qlt _ _ (q_fact_pos n))). symmetry. exact Hc. }
  assert (Hfold : Qabs (q_pow b n / q_fact n) * q_fact n == Qabs (q_pow b n)).
  { transitivity (Qabs (q_pow b n / q_fact n) * Qabs (q_fact n)).
    - apply leibsep_qmult_wd_l.
      symmetry. apply Qabs_pos. apply Qlt_le_weak. exact (QltT_to_Qlt _ _ (q_fact_pos n)).
    - apply (leibsep_qabs_div_mul (q_pow b n) (q_fact n) Hnz). }
  destruct (le_gt_dec n j) as [Hnj | Hjn].
  - (* n <= j: main branch *)
    assert (Habs : Qabs (lw0_coef j (lw0_niven_f q b n)) ==
                   Qabs ((q_pow b n / q_fact n)
                          * (bpa_binom n (j - n) * q_pow (-1)%Q (j - n)
                              * q_pow q (n - (j - n))))).
    { unfold lw0_niven_f.
      rewrite (lw0_coef_scalar j (q_pow b n / q_fact n)
                 (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow q n))),
              (lw0_mul_comm (lw0_pi_mono n) (lw0_pi_qminus_pow q n) j),
              (lw0_coef_mul_congr (lw0_pi_qminus_pow q n) (lw0_pi_mono n)
                 (lw0_mono n) (lw0_pi_mono_z_bridge n) j),
              (lw0_mul_comm (lw0_pi_qminus_pow q n) (lw0_mono n) j),
              (lw0_coef_mul_congr (lw0_mono n) (lw0_pi_qminus_pow q n)
                 (lw0_qminus_pow q n) (lw0_pi_qminus_z_bridge q n) j),
              (lw0_coef_mul_mono_ge n j (lw0_qminus_pow q n) Hnj),
              (lw0_coef_qminus_pow n q (j - n)).
      reflexivity. }
    apply (qleT'_trans
            (Qabs (lw0_coef j (lw0_niven_f q b n)))
            (Qabs ((q_pow b n / q_fact n)
                    * (bpa_binom n (j - n) * q_pow (-1)%Q (j - n)
                        * q_pow q (n - (j - n)))))
            (q_pow (Qabs b) n * q_pow Bq (2 * n))).
    { apply (qeq_leT' _ _ (qeq_imp_qeqT _ _ Habs)). }
    { apply Qle_to_QleT'.
      rewrite (Qabs_Qmult (q_pow b n / q_fact n)
                 ((bpa_binom n (j - n) * q_pow (-1)%Q (j - n))
                   * q_pow q (n - (j - n)))),
              (Qabs_Qmult (bpa_binom n (j - n) * q_pow (-1)%Q (j - n))
                 (q_pow q (n - (j - n)))),
              (Qabs_Qmult (bpa_binom n (j - n)) (q_pow (-1)%Q (j - n))),
              (leibsep_qabs_pow_neg1 (j - n)), Qmult_1_r,
              (leibsep_qabs_pow q (n - (j - n))),
              (Qabs_pos (bpa_binom n (j - n))
                 (QleT'_to_Qle _ _ (leibsep_binom_nonneg n (j - n)))).
      (* Qle-face bound loosening: |a|*(binom*|q|^k) <= |b|^n*Bq^{2n}; the middle term takes the rewritten actual form
         q_pow (Qabs q) (n-(j-n)) (not the old draft form Qabs (q_pow q k)) *)
      apply (Qle_trans
              _
              (q_pow (Qabs b) n * q_pow Bq (n - (j - n)))
              (q_pow (Qabs b) n * q_pow Bq (2 * n))).
      { apply (Qle_trans
                _
                (Qabs (q_pow b n / q_fact n)
                  * (q_fact n * q_pow (Qabs q) (n - (j - n))))
                (q_pow (Qabs b) n * q_pow Bq (n - (j - n)))).
        { apply (lw0_q_mult_le_l (Qabs (q_pow b n / q_fact n))).
          - apply Qabs_nonneg.
          - apply (Qle_trans
                    (bpa_binom n (j - n) * q_pow (Qabs q) (n - (j - n)))
                    (q_pow (Qabs q) (n - (j - n)) * bpa_binom n (j - n))
                    (q_fact n * q_pow (Qabs q) (n - (j - n)))).
            + apply leibsep_qeq_le. ring.
            + apply (Qle_trans
                      (q_pow (Qabs q) (n - (j - n)) * bpa_binom n (j - n))
                      (q_pow (Qabs q) (n - (j - n)) * q_fact n)
                      (q_fact n * q_pow (Qabs q) (n - (j - n)))).
              * apply (lw0_q_mult_le_l (q_pow (Qabs q) (n - (j - n)))).
                -- apply QleT'_to_Qle. apply q_pow_nonneg. apply Qle_to_QleT'. apply Qabs_nonneg.
                -- exact (QleT'_to_Qle _ _ (leibsep_binom_le_qfact n (j - n))).
              * apply leibsep_qeq_le. ring. }
        { apply (Qle_trans
                  (Qabs (q_pow b n / q_fact n)
                    * (q_fact n * q_pow (Qabs q) (n - (j - n))))
                  ((Qabs (q_pow b n / q_fact n) * q_fact n)
                    * q_pow (Qabs q) (n - (j - n)))
                  (q_pow (Qabs b) n * q_pow Bq (n - (j - n)))).
          { apply leibsep_qeq_le. ring. }
          { rewrite Hfold.
            rewrite (leibsep_qabs_pow b n).
            apply (lw0_q_mult_le_l (q_pow (Qabs b) n)).
            - apply QleT'_to_Qle. apply q_pow_nonneg. apply Qle_to_QleT'. apply Qabs_nonneg.
            - apply QleT'_to_Qle. apply q_pow_mono.
              + apply Qle_to_QleT'. apply Qabs_nonneg.
              + exact Hq. } } }
      { apply (lw0_q_mult_le_l (q_pow (Qabs b) n)).
        - apply QleT'_to_Qle. apply q_pow_nonneg. apply Qle_to_QleT'. apply Qabs_nonneg.
        - exact (QleT'_to_Qle _ _
                   (leibsep_q_pow_exp_mono Bq (n - (j - n)) (2 * n) HBq
                      ltac:(lia))). } }
  - (* j < n: zero-coefficient branch *)
    assert (Hz : lw0_coef j (lw0_niven_f q b n) == 0%Q).
    { unfold lw0_niven_f.
      rewrite (lw0_coef_scalar j (q_pow b n / q_fact n)
                 (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow q n))),
              (lw0_mul_comm (lw0_pi_mono n) (lw0_pi_qminus_pow q n) j),
              (lw0_coef_mul_congr (lw0_pi_qminus_pow q n) (lw0_pi_mono n)
                 (lw0_mono n) (lw0_pi_mono_z_bridge n) j),
              (lw0_mul_comm (lw0_pi_qminus_pow q n) (lw0_mono n) j),
              (lw0_coef_mul_congr (lw0_mono n) (lw0_pi_qminus_pow q n)
                 (lw0_qminus_pow q n) (lw0_pi_qminus_z_bridge q n) j),
              (lw0_coef_mul_mono_lt n j (lw0_qminus_pow q n) Hjn).
      ring. }
    assert (Haz : Qabs 0%Q == 0%Q) by reflexivity.
    apply (qleT'_trans
            (Qabs (lw0_coef j (lw0_niven_f q b n))) (Qabs 0%Q)
            (q_pow (Qabs b) n * q_pow Bq (2 * n))).
    { apply (qeq_leT' _ _). apply qeq_imp_qeqT. apply Qabs_wd. exact Hz. }
    { apply (qleT'_trans (Qabs 0%Q) 0%Q
              (q_pow (Qabs b) n * q_pow Bq (2 * n))).
      - apply (qeq_leT' _ _ (qeq_imp_qeqT _ _ Haz)).
      - apply leibsep_qpow_mul_nonneg.
        + apply Qle_to_QleT'. apply Qabs_nonneg.
        + apply q_pow_nonneg. exact H0. }
Qed.

Print Assumptions leibsep_coef_niven_le.


(* ---------- Half-quantity micro family: one-step compression / power iteration / half-quantity conclusion face ---------- *)

(* Cross-multiplication transfer: multiply both sides by the positive denominator, then cancel (cancellation via the direct lemma; product identities all by the outer ring) *)
Lemma leibsep_w0n_xfer : forall A B C D : Q,
  Qlt 0 C -> Qlt 0 D ->
  QleT' (A * D) (B * C) ->
  QleT' (A * / C) (B * / D).
Proof.
  intros A B C D HC HD H.
  assert (Hpos : QltT 0 (C * D)).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - exact HC.
    - exact HD. }
  assert (Hbr1 : ((A * / C) * (C * D))%Q == A * D).
  { transitivity ((A * (C * / C)) * D)%Q.
    - ring.
    - rewrite (Qmult_inv_r C (lw0_pitS_qne0_of_pos C (Qlt_to_QltT 0 C HC))). ring. }
  assert (Hbr3 : ((B * / D) * (C * D))%Q == B * C).
  { transitivity ((B * (D * / D)) * C)%Q.
    - ring.
    - rewrite (Qmult_inv_r D (lw0_pitS_qne0_of_pos D (Qlt_to_QltT 0 D HD))). ring. }
  apply (lw0_pitS_qmult_reg_r (A * / C) (B * / D) (C * D) Hpos).
  apply Qle_to_QleT'.
  apply (Qle_trans ((A * / C) * (C * D))%Q (A * D)%Q ((B * / D) * (C * D))%Q).
  - apply leibsep_qeq_le. exact Hbr1.
  - apply (Qle_trans (A * D)%Q (B * C)%Q ((B * / D) * (C * D))%Q).
    + exact (QleT'_to_Qle _ _ H).
    + apply leibsep_qeq_le. exact (Qeq_sym _ _ Hbr3).
Qed.

Lemma leibsep_w0n_step : forall (b q : Q) (d n : nat),
  QltT 0 b -> QleT' 0 q -> QleT' q (10 / 3)%Q -> QleT' b (lw0_q_of_nat d) ->
  (20 * d <= n)%nat ->
  QleT' (q_fact (Datatypes.S n) * lw0_Wb b q (Datatypes.S n) 0)%Q
        ((1 # 5) * (q_fact n * lw0_Wb b q n 0))%Q.
Proof.
  intros b q d n Hb Hq0 Hq103 Hbd Hn.
  unfold lw0_Wb.
  replace (2 * Datatypes.S n + 2 * 0 + 2)%nat
    with (Datatypes.S (Datatypes.S (2 * n + 2)))%nat by lia.
  replace (Datatypes.S n + 2 * 0 + 1)%nat
    with (Datatypes.S (Datatypes.S n))%nat by lia.
  replace (2 * n + 2 * 0 + 2)%nat with (2 * n + 2)%nat by lia.
  replace (n + 2 * 0 + 1)%nat with (Datatypes.S n)%nat by lia.
  replace (2 * 0 + 1)%nat with 1%nat by lia.
  assert (E1009 : ((10 / 3) * (10 / 3))%Q == (100 # 9)%Q) by reflexivity.
  assert (En2 : (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)
                == lw0_q_of_nat (Datatypes.S (Datatypes.S n))) by reflexivity.
  assert (Ed : (Z.of_nat d # 1) == lw0_q_of_nat d) by reflexivity.
  assert (En4 : (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                == lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * n + 2)))) by reflexivity.
  assert (En3 : (Z.of_nat (Datatypes.S (2 * n + 2)) # 1)
                == lw0_q_of_nat (Datatypes.S (2 * n + 2))) by reflexivity.
  assert (Enat : (9 * Datatypes.S (Datatypes.S (2 * n + 2)) * Datatypes.S (2 * n + 2)
                   = 18 * (2 * n + 3) * Datatypes.S (Datatypes.S n))%nat) by ring.
  assert (Hqp2 : QleT' (q * q) (100 # 9)).
  { apply (qleT'_trans (q * q) (q_pow q 2) (100 # 9)).
    - apply (qeq_leT' (q * q) (q_pow q 2)). apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ q 1)), (qeqT_imp_qeq _ _ (q_pow_succ q 0)). cbn [q_pow]. ring.
    - apply (qleT'_trans (q_pow q 2) (q_pow (10 / 3) 2) (100 # 9)).
      + apply q_pow_mono.
        * exact Hq0.
        * exact Hq103.
      + apply (qeq_leT' (q_pow (10 / 3) 2) (100 # 9)). apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (q_pow_succ (10 / 3) 1)), (qeqT_imp_qeq _ _ (q_pow_succ (10 / 3) 0)). cbn [q_pow].
        transitivity ((10 / 3) * (10 / 3))%Q.
        * ring.
        * exact E1009. }
  assert (HXY : QleT' (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))
                      ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9))).
  { apply (qleT'_trans
            (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))
            ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (q * q))
            ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply Qle_to_QleT'.
      apply (lw0_q_mult_le_l (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)).
      + apply (Qlt_le_weak 0). apply QltT_to_Qlt.
        exact (lw0_q_of_nat_lt0T_S (Datatypes.S n)).
      + exact (QleT'_to_Qle _ _ Hqp2). }
  assert (Hl1 : QleT' (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
                      ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))).
  { apply (qleT'_trans
            (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
            (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * b)
            ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (qleT'_trans
              (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * b)
              (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (Z.of_nat d # 1))
              ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))).
      + apply Qle_to_QleT'.
        apply (lw0_q_mult_le_l (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))).
        * apply Qmult_le_0_compat.
          -- apply Qmult_le_0_compat.
             ++ exact (QleT'_to_Qle _ _ Hq0).
             ++ exact (QleT'_to_Qle _ _ Hq0).
          -- apply (Qlt_le_weak 0). apply QltT_to_Qlt.
             exact (lw0_q_of_nat_lt0T_S (Datatypes.S n)).
        * exact (QleT'_to_Qle _ _ Hbd).
      + apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hl2 : QleT' ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
                      ((Z.of_nat d # 1)
                       * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)))).
  { apply Qle_to_QleT'.
    apply (lw0_q_mult_le_l (Z.of_nat d # 1)).
    - exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg d)).
    - exact (QleT'_to_Qle _ _ HXY). }
  assert (E500 : 500%Q == lw0_q_of_nat 500) by reflexivity.
  assert (Hbr500 : ((Z.of_nat d # 1)
                    * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)) * 45)%Q
                   == lw0_q_of_nat (500 * d * Datatypes.S (Datatypes.S n))).
  { rewrite En2, Ed.
    transitivity ((500%Q * lw0_q_of_nat d)
                  * lw0_q_of_nat (Datatypes.S (Datatypes.S n)))%Q.
    - ring.
    - rewrite E500.
      rewrite <- (lw0_pitS_qof_mul 500 d).
      rewrite <- (lw0_pitS_qof_mul (500 * d) (Datatypes.S (Datatypes.S n))).
      reflexivity. }
  assert (E9 : 9%Q == lw0_q_of_nat 9) by reflexivity.
  assert (Hbr45 : (((1 # 5) * ((Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                              * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))) * 45)%Q
                  == lw0_q_of_nat (9 * Datatypes.S (Datatypes.S (2 * n + 2))
                                   * Datatypes.S (2 * n + 2)))).
  { rewrite En4, En3.
    transitivity (9%Q * (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * n + 2)))
                         * lw0_q_of_nat (Datatypes.S (2 * n + 2))))%Q.
    - ring.
    - rewrite E9.
      rewrite <- (lw0_pitS_qof_mul (Datatypes.S (Datatypes.S (2 * n + 2)))
                   (Datatypes.S (2 * n + 2))).
      rewrite <- (lw0_pitS_qof_mul 9
                   (Datatypes.S (Datatypes.S (2 * n + 2)) * Datatypes.S (2 * n + 2))).
      replace (9 * (Datatypes.S (Datatypes.S (2 * n + 2)) * Datatypes.S (2 * n + 2)))%nat
        with (9 * Datatypes.S (Datatypes.S (2 * n + 2)) * Datatypes.S (2 * n + 2))%nat
        by ring.
      reflexivity. }
  assert (Hl3 : QleT' ((Z.of_nat d # 1)
                       * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)))
                      ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                                   * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))).
  { apply (lw0_pitS_qmult_reg_r
             ((Z.of_nat d # 1)
              * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)))
             ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                         * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))) 45%Q).
    - apply Qlt_to_QltT. unfold Qlt. reflexivity.
    - apply Qle_to_QleT'.
      apply (Qle_trans
              (((Z.of_nat d # 1)
                * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9))) * 45)%Q
              (lw0_q_of_nat (500 * d * Datatypes.S (Datatypes.S n)))
              (((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                             * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))) * 45)%Q).
      + apply leibsep_qeq_le. exact Hbr500.
      + apply (Qle_trans
                (lw0_q_of_nat (500 * d * Datatypes.S (Datatypes.S n)))
                (lw0_q_of_nat (9 * Datatypes.S (Datatypes.S (2 * n + 2))
                               * Datatypes.S (2 * n + 2)))
                (((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                             * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))) * 45)%Q).
        * assert (Hmono : QleT' (lw0_q_of_nat (500 * d * Datatypes.S (Datatypes.S n)))
                                (lw0_q_of_nat (9 * Datatypes.S (Datatypes.S (2 * n + 2))
                                               * Datatypes.S (2 * n + 2)))).
          { apply lw0_q_of_nat_le_mono.
            rewrite Enat.
            apply (Nat.le_trans _ (25 * n * Datatypes.S (Datatypes.S n)) _).
            -- apply Nat.mul_le_mono_r. lia.
            -- apply Nat.mul_le_mono_r. lia. }
          exact (QleT'_to_Qle _ _ Hmono).
        * apply leibsep_qeq_le. exact (Qeq_sym _ _ Hbr45). }
  assert (Hheart : QleT' (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
                         ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                                     * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))).
  { apply (qleT'_trans
            (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
            ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
            ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                        * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))).
    - exact Hl1.
    - apply (qleT'_trans
              ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
              ((Z.of_nat d # 1)
               * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)))
              ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                          * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))).
      + exact Hl2.
      + exact Hl3. }
  assert (HheartS : QleT'
    (q_fact (Datatypes.S n)
     * (q_fact (Datatypes.S n) * (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))))
    (q_fact (Datatypes.S n)
     * (q_fact (Datatypes.S n)
         * ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                       * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))))).
  { apply Qle_to_QleT'.
    apply (lw0_q_mult_le_l (q_fact (Datatypes.S n))).
    - apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
    - apply (lw0_q_mult_le_l (q_fact (Datatypes.S n))).
      + apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
      + exact (QleT'_to_Qle _ _ Hheart). }
  assert (Hcommon : Qle 0
    (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2)))))).
  { apply Qmult_le_0_compat.
    - apply QleT'_to_Qle. apply q_pow_nonneg. apply lw0_QltT_le. exact Hb.
    - apply Qmult_le_0_compat.
      + apply QleT'_to_Qle. apply q_pow_nonneg. exact Hq0.
      + apply Qmult_le_0_compat.
        * apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
        * apply Qmult_le_0_compat.
          -- apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
          -- apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos. }
  assert (HheartC : QleT'
    (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
     * (q_fact (Datatypes.S n)
         * (q_fact (Datatypes.S n)
             * (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))))))
    (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
     * (q_fact (Datatypes.S n)
         * (q_fact (Datatypes.S n)
             * ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                           * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))))))).
  { apply Qle_to_QleT'.
    apply (lw0_q_mult_le_l
            (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2)))))).
    - exact Hcommon.
    - exact (QleT'_to_Qle _ _ HheartS). }
  assert (Hprem : QleT'
    ((q_fact (Datatypes.S n)
      * ((b * q_pow b n)
         * (q * (q * q_pow q (2 * n + 2))
             * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n)))))
     * (q_fact n * q_fact 1 * q_fact (2 * n + 2)))
    ((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n))))
     * (q_fact (Datatypes.S n) * q_fact 1
               * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))).
  { apply (qleT'_trans
            ((q_fact (Datatypes.S n)
              * ((b * q_pow b n)
                 * (q * (q * q_pow q (2 * n + 2))
                     * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)
                        * q_fact (Datatypes.S n)))))
             * (q_fact n * q_fact 1 * q_fact (2 * n + 2)))
            (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
             * (q_fact (Datatypes.S n)
                 * (q_fact (Datatypes.S n)
                     * (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))))))
            ((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n))))
             * (q_fact (Datatypes.S n) * q_fact 1
                       * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (qleT'_trans
              (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
               * (q_fact (Datatypes.S n)
                   * (q_fact (Datatypes.S n)
                       * (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))))))
              (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
               * (q_fact (Datatypes.S n)
                   * (q_fact (Datatypes.S n)
                       * ((1 # 5) * ((Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                                     * (Z.of_nat (Datatypes.S (2 * n + 2)) # 1))))))
              ((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n))))
               * (q_fact (Datatypes.S n) * q_fact 1
                         * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))).
      + exact HheartC.
      + apply qeq_leT'. apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S (2 * n + 2)))), (qeqT_imp_qeq _ _ (q_fact_succ (2 * n + 2))).
        ring. }
  assert (Hdso : Qlt 0 (q_fact (Datatypes.S n) * q_fact 1
                         * q_fact (Datatypes.S (Datatypes.S (2 * n + 2))))).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat.
      + apply QltT_to_Qlt. apply q_fact_pos.
      + apply QltT_to_Qlt. apply q_fact_pos.
    - apply QltT_to_Qlt. apply q_fact_pos. }
  assert (Hdno : Qlt 0 (q_fact n * q_fact 1 * q_fact (2 * n + 2))).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat.
      + apply QltT_to_Qlt. apply q_fact_pos.
      + apply QltT_to_Qlt. apply q_fact_pos.
    - apply QltT_to_Qlt. apply q_fact_pos. }
  apply (qleT'_trans
          (q_fact (Datatypes.S n)
           * (q_pow b (Datatypes.S n)
              * q_pow q (Datatypes.S (Datatypes.S (2 * n + 2)))
              * q_fact (Datatypes.S (Datatypes.S n))
              / (q_fact (Datatypes.S n) * q_fact 1
                 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2))))))
          ((q_fact (Datatypes.S n)
            * ((b * q_pow b n)
               * (q * (q * q_pow q (2 * n + 2))
                   * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)
                      * q_fact (Datatypes.S n)))))
           / (q_fact (Datatypes.S n) * q_fact 1
              * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))
          ((1 # 5) * (q_fact n
                      * (q_pow b n * q_pow q (2 * n + 2) * q_fact (Datatypes.S n)
                         / (q_fact n * q_fact 1 * q_fact (2 * n + 2)))))).
  - apply qeq_leT'. apply qeq_imp_qeqT.
    unfold Qdiv.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ b n)), (qeqT_imp_qeq _ _ (q_pow_succ q (Datatypes.S (2 * n + 2)))),
            (qeqT_imp_qeq _ _ (q_pow_succ q (2 * n + 2))), (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S n))).
    ring.
  - apply (qleT'_trans
            ((q_fact (Datatypes.S n) * ((b * q_pow b n) * (q * (q * q_pow q (2 * n + 2)) * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n))))) / (q_fact (Datatypes.S n) * q_fact 1 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))
            ((q_fact (Datatypes.S n) * ((b * q_pow b n) * (q * (q * q_pow q (2 * n + 2)) * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n))))) * / (q_fact (Datatypes.S n) * q_fact 1 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))
            ((1 # 5) * (q_fact n * (q_pow b n * q_pow q (2 * n + 2) * q_fact (Datatypes.S n) / (q_fact n * q_fact 1 * q_fact (2 * n + 2)))))).
    + apply qeq_leT'. apply qeq_imp_qeqT.
      unfold Qdiv.
      ring.
    + apply (qleT'_trans
              ((q_fact (Datatypes.S n) * ((b * q_pow b n) * (q * (q * q_pow q (2 * n + 2)) * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n))))) * / (q_fact (Datatypes.S n) * q_fact 1 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))
              (((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n))))) * / (q_fact n * q_fact 1 * q_fact (2 * n + 2)))
              ((1 # 5) * (q_fact n * (q_pow b n * q_pow q (2 * n + 2) * q_fact (Datatypes.S n) / (q_fact n * q_fact 1 * q_fact (2 * n + 2)))))).
      * exact (leibsep_w0n_xfer
                 (q_fact (Datatypes.S n) * ((b * q_pow b n) * (q * (q * q_pow q (2 * n + 2)) * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n)))))
                 ((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n)))))
                 (q_fact (Datatypes.S n) * q_fact 1 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2))))
                 (q_fact n * q_fact 1 * q_fact (2 * n + 2))
                 Hdso Hdno Hprem).
      * apply qeq_leT'. apply qeq_imp_qeqT. unfold Qdiv. ring.
Qed.

Lemma leibsep_w0n_pow : forall (b q : Q) (d n j : nat),
  QltT 0 b -> QleT' 0 q -> QleT' q (10 / 3)%Q -> QleT' b (lw0_q_of_nat d) ->
  (20 * d <= n)%nat ->
  QleT' (q_fact (n + j) * lw0_Wb b q (n + j) 0)%Q
        (q_pow (1 # 5) j * (q_fact n * lw0_Wb b q n 0))%Q.
Proof.
  intros b q d n j Hb Hq0 Hq103 Hbd Hn.
  induction j as [| j IH].
  - replace (n + 0)%nat with n%nat by lia.
    apply (qeq_leT' (q_fact n * lw0_Wb b q n 0)
                    (q_pow (1 # 5) 0 * (q_fact n * lw0_Wb b q n 0))). apply qeq_imp_qeqT.
    cbn [q_pow]. ring.
  - replace (n + Datatypes.S j)%nat with (Datatypes.S (n + j))%nat by lia.
    apply (qleT'_trans
            (q_fact (Datatypes.S (n + j)) * lw0_Wb b q (Datatypes.S (n + j)) 0)
            ((1 # 5) * (q_fact (n + j) * lw0_Wb b q (n + j) 0))
            (q_pow (1 # 5) (Datatypes.S j) * (q_fact n * lw0_Wb b q n 0))).
    + apply (leibsep_w0n_step b q d (n + j) Hb Hq0 Hq103 Hbd ltac:(lia)).
    + apply (qleT'_trans
              ((1 # 5) * (q_fact (n + j) * lw0_Wb b q (n + j) 0))
              ((1 # 5) * (q_pow (1 # 5) j * (q_fact n * lw0_Wb b q n 0)))
              (q_pow (1 # 5) (Datatypes.S j) * (q_fact n * lw0_Wb b q n 0))).
      * apply Qle_to_QleT'.
        apply (lw0_q_mult_le_l (1 # 5)%Q).
        -- unfold Qle. cbn [Qnum Qden]. lia.
        -- exact (QleT'_to_Qle _ _ IH).
      * apply qeq_leT'. apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (q_pow_succ (1 # 5) j)). ring.
Qed.

Lemma leibsep_w0n_half : forall (b q : Q) (d k j : nat),
  QltT 0 b -> QleT' 0 q -> QleT' q (10 / 3)%Q -> QleT' b (lw0_q_of_nat d) ->
  (1 <= j)%nat ->
  QltT (q_fact (lw0_n_select (10 * d) k + j)
        * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)%Q (1 # 2)%Q.
Proof.
  intros b q d k j Hb Hq0 Hq103 Hbd Hj.
  assert (Hn0 : (20 * d <= lw0_n_select (10 * d) k)%nat).
  { unfold lw0_n_select. pose proof (Nat.le_max_r k (10 * d)). lia. }
  assert (Hlt1 : QltT (q_fact (lw0_n_select (10 * d) k)
                       * lw0_Wb b q (lw0_n_select (10 * d) k) 0) 1).
  { exact (lw0_pi_w0n_lt1 b q d k Hb Hq0 Hq103 Hbd). }
  assert (Hle1 : QleT' (q_fact (lw0_n_select (10 * d) k)
                        * lw0_Wb b q (lw0_n_select (10 * d) k) 0) 1).
  { apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hlt1. }
  assert (Hpow : QleT' (q_fact (lw0_n_select (10 * d) k + j)
                        * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)
                       (q_pow (1 # 5) j
                        * (q_fact (lw0_n_select (10 * d) k)
                           * lw0_Wb b q (lw0_n_select (10 * d) k) 0))).
  { exact (leibsep_w0n_pow b q d (lw0_n_select (10 * d) k) j Hb Hq0 Hq103 Hbd Hn0). }
  assert (Hscal : QleT' (q_pow (1 # 5) j
                         * (q_fact (lw0_n_select (10 * d) k)
                            * lw0_Wb b q (lw0_n_select (10 * d) k) 0))
                        (q_pow (1 # 5) j * 1%Q)).
  { apply Qle_to_QleT'.
    apply (lw0_q_mult_le_l (q_pow (1 # 5) j)).
    - apply QleT'_to_Qle. apply q_pow_nonneg. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
    - exact (QleT'_to_Qle _ _ Hle1). }
  assert (Htail : QleT' (q_pow (1 # 5) j) (1 # 5)).
  { destruct j as [| m].
    - exfalso. lia.
    - apply (qleT'_trans (q_pow (1 # 5) (Datatypes.S m))
                         ((1 # 5) * q_pow (1 # 5) m)
                         (1 # 5)%Q).
      + apply (qeq_leT' (q_pow (1 # 5) (Datatypes.S m))
                        ((1 # 5) * q_pow (1 # 5) m)). apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (q_pow_succ (1 # 5) m)). reflexivity.
      + apply (qleT'_trans ((1 # 5) * q_pow (1 # 5) m) ((1 # 5) * 1%Q) (1 # 5)%Q).
        * apply Qle_to_QleT'.
          apply (lw0_q_mult_le_l (1 # 5)%Q).
          -- unfold Qle. cbn [Qnum Qden]. lia.
          -- apply (Qle_trans (q_pow (1 # 5) m) (q_pow 1 m) 1).
             ++ apply QleT'_to_Qle. apply (q_pow_mono (1 # 5) 1 m).
                ** apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
                ** apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
             ++ rewrite (qeqT_imp_qeq _ _ (q_pow_one m)). apply Qle_refl.
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  apply (lw0_leT'_ltT_trans
          (q_fact (lw0_n_select (10 * d) k + j)
           * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)
          (q_pow (1 # 5) j) (1 # 2)).
  - apply (qleT'_trans
            (q_fact (lw0_n_select (10 * d) k + j)
             * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)
            (q_pow (1 # 5) j * 1%Q)
            (q_pow (1 # 5) j)).
    + apply (qleT'_trans
              (q_fact (lw0_n_select (10 * d) k + j)
               * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)
              (q_pow (1 # 5) j
               * (q_fact (lw0_n_select (10 * d) k)
                  * lw0_Wb b q (lw0_n_select (10 * d) k) 0))
              (q_pow (1 # 5) j * 1%Q)).
      * exact Hpow.
      * exact Hscal.
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
  - apply (lw0_leT'_ltT_trans (q_pow (1 # 5) j) (1 # 5) (1 # 2) Htail).
    apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
Qed.

Print Assumptions leibsep_w0n_step.
Print Assumptions leibsep_w0n_pow.
Print Assumptions leibsep_w0n_half.


(* ---------- Slice B, first half: slack tooth / closed-branch window bridge /
   shore landing (supplied by the S56 preprocessing recon sheet) ---------- *)

(* Brick A: non-strict upper bound plus a positive slack gives a strict window. *)
Lemma leibsep_leT'_add_ltT : forall x A s : Q,
  QleT' x A -> QltT 0 s -> QltT x (A + s)%Q.
Proof.
  intros x A s Hle Hs.
  apply Qlt_to_QltT.
  apply (Qle_lt_trans x A (A + s)%Q).
  - exact (QleT'_to_Qle x A Hle).
  - apply (leibsep_qlt_wd2 (0 + A)%Q (s + A)%Q A (A + s)%Q).
    + apply Qplus_0_l.
    + ring.
    + apply (Qplus_lt_l 0 s A).
      apply QltT_to_Qlt. exact Hs.
Qed.

(* Brick B: gate=false branch window relay (non-strict form + Brick A tooth
   onto the metric band of the window bridge). *)
Lemma leibsep_closedband_of_gate_false :
  forall (q : Q) (N : nat) (c0 s eps : Q),
    (1 <= N)%nat ->
    leibsep_gate_open q N c0 = false ->
    QltT 0 s -> QltT 0 eps ->
    sigT (fun N2 : nat => forall m : nat, NatLe N2 m ->
      QleT' (Qabs ((projT1 real_pi_geom m - q)%Q))
            ((lw0m_e N + 2 * c0 + s + lw0m_e N + eps)%Q)).
Proof.
  intros q N c0 s eps HN1 Hgate Hs Heps.
  pose proof (leibsep_gate_open_false q N c0 Hgate) as Hwin0.
  destruct (leibsep_metric_band_of_window q
             ((lw0m_e N + 2 * c0) + s)%Q N HN1
             (leibsep_leT'_add_ltT _ _ _ Hwin0 Hs) eps Heps) as [N2 HN2].
  exists N2. exact HN2.
Qed.

(* Brick C: shore upper leg (band + budget account W <= eps0 give q <= 10/3;
   abs splitting via abs-ge-self plus plus-compat, no inversion on QleT'). *)
Lemma leibsep_shore_upper :
  forall (q W eps0 : Q) (m0 : nat),
    QleT' (Qabs ((projT1 real_pi_geom m0 - q)%Q)) W ->
    Qle (projT1 real_pi_geom m0) ((10 / 3)%Q - eps0)%Q ->
    QleT' W eps0 ->
    QleT' q (10 / 3)%Q.
Proof.
  intros q W eps0 m0 Hband Hpi HW.
  pose proof (QleT'_to_Qle _ _ Hband) as Hband'.
  pose proof (QleT'_to_Qle _ _ HW) as HW'.
  assert (Hneg : (q - projT1 real_pi_geom m0)%Q
                 == (-(projT1 real_pi_geom m0 - q))%Q) by ring.
  assert (Habsopp : Qabs ((q - projT1 real_pi_geom m0)%Q)
                    == Qabs ((projT1 real_pi_geom m0 - q)%Q)).
  { rewrite Hneg. apply Qabs_opp. }
  assert (Hz : ((10 / 3)%Q - eps0 + eps0)%Q == (10 / 3)%Q) by ring.
  assert (Hsplit : q == (projT1 real_pi_geom m0
                         + (q - projT1 real_pi_geom m0))%Q) by ring.
  assert (Hst1 : (projT1 real_pi_geom m0 + (q - projT1 real_pi_geom m0))%Q
                 <= (projT1 real_pi_geom m0
                     + Qabs ((projT1 real_pi_geom m0 - q)%Q))%Q).
  { apply (Qplus_le_compat (projT1 real_pi_geom m0) (projT1 real_pi_geom m0)
             (q - projT1 real_pi_geom m0)%Q
             (Qabs ((projT1 real_pi_geom m0 - q)%Q))).
    - apply Qle_refl.
    - apply (Qle_trans (q - projT1 real_pi_geom m0)%Q
               (Qabs ((q - projT1 real_pi_geom m0)%Q))
               (Qabs ((projT1 real_pi_geom m0 - q)%Q))).
      + exact (QleT'_to_Qle _ _ (leibsep_abs_ge_self
                                  (q - projT1 real_pi_geom m0)%Q)).
      + rewrite Habsopp. apply Qle_refl. }
  assert (Hst2 : (projT1 real_pi_geom m0
                  + Qabs ((projT1 real_pi_geom m0 - q)%Q))%Q
                 <= (projT1 real_pi_geom m0 + W)%Q).
  { apply (Qplus_le_compat (projT1 real_pi_geom m0) (projT1 real_pi_geom m0)
             (Qabs ((projT1 real_pi_geom m0 - q)%Q)) W).
    - apply Qle_refl.
    - exact Hband'. }
  assert (Hfin : (projT1 real_pi_geom m0 + W)%Q <= (10 / 3)%Q).
  { apply (Qle_trans _ ((10 / 3)%Q - eps0 + eps0)%Q).
    - apply (Qplus_le_compat (projT1 real_pi_geom m0)
               ((10 / 3)%Q - eps0)%Q W eps0).
      + exact Hpi.
      + exact HW'.
    - rewrite Hz. apply Qle_refl. }
  apply Qle_to_QleT'.
  rewrite Hsplit.
  apply (Qle_trans _
          (projT1 real_pi_geom m0
           + Qabs ((projT1 real_pi_geom m0 - q)%Q))%Q).
  - exact Hst1.
  - apply (Qle_trans _ (projT1 real_pi_geom m0 + W)%Q).
    + exact Hst2.
    + exact Hfin.
Qed.

(* Brick D: real-const projection fold on the strict gap witness
   (real_lt witness form to the Q-level gap). *)
Lemma leibsep_shore_gap_of_wit :
  forall (eps0 : Q) (N0 : nat),
    (forall n : nat, NatLe N0 n ->
       QltT eps0 (projT1 (real_const (10 / 3)) n
                  - projT1 real_pi_geom n)%Q) ->
    forall m : nat, (N0 <= m)%nat ->
    QltT eps0 ((10 / 3)%Q - projT1 real_pi_geom m)%Q.
Proof.
  intros eps0 N0 H m Hm.
  pose proof (H m (NatLe_lift N0 m Hm)) as Hq.
  change (projT1 (real_const (10 / 3)) m) with (10 / 3)%Q in Hq.
  exact Hq.
Qed.

Print Assumptions leibsep_leT'_add_ltT.
Print Assumptions leibsep_closedband_of_gate_false.
Print Assumptions leibsep_shore_upper.
Print Assumptions leibsep_shore_gap_of_wit.

(* ---------- Slice B, second half: shore assembly (S56 preprocessing recon
   sheet steps 7-9): window budget / gap bridge / landing of both legs ---------- *)

(* Brick E: window budget — vanish leg e N < eps0/4 forces the closed-branch
   total width W below eps0 (multiplicative Qmake literals throughout). *)
Lemma leibsep_shore_W_le : forall eN eps0 : Q,
  QltT eN (eps0 * (1 # 4))%Q ->
  QleT' (eN + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8)) + eN + (eps0 * (1 # 8)))%Q eps0.
Proof.
  intros eN eps0 H4.
  pose proof (QltT_to_Qlt eN (eps0 * (1 # 4))%Q H4) as H4'.
  assert (H2e : Qlt (eN + eN)%Q (eps0 * (1 # 4) + eps0 * (1 # 4))%Q)
    by exact (Qplus_lt_compat eN (eps0 * (1 # 4))%Q eN (eps0 * (1 # 4))%Q H4' H4').
  assert (H2lt : Qlt (2 * eN)%Q (eps0 * (1 # 2))%Q).
  { apply (leibsep_qlt_wd2 (eN + eN)%Q (eps0 * (1 # 4) + eps0 * (1 # 4))%Q
             (2 * eN)%Q (eps0 * (1 # 2))%Q).
    - ring.
    - ring.
    - exact H2e. }
  assert (Hstep : Qlt (2 * eN + eps0 * (1 # 2))%Q (eps0 * (1 # 2) + eps0 * (1 # 2))%Q).
  { apply (Qplus_lt_le_compat (2 * eN)%Q (eps0 * (1 # 2))%Q
             (eps0 * (1 # 2))%Q (eps0 * (1 # 2))%Q H2lt).
    apply Qle_refl. }
  apply Qle_to_QleT'.
  apply (Qle_trans _ (2 * eN + eps0 * (1 # 2))%Q).
  - apply leibsep_qeq_le. ring.
  - apply (Qle_trans _ (eps0 * (1 # 2) + eps0 * (1 # 2))%Q).
    + apply Qlt_le_weak. exact Hstep.
    + apply leibsep_qeq_le. ring.
Qed.

(* Brick F: strict gap witness to the Q-level upper bound of the sequence point. *)
Lemma leibsep_shore_gap_upper : forall eps0 x y : Q,
  QltT eps0 (x - y)%Q -> Qle y (x - eps0)%Q.
Proof.
  intros eps0 x y H.
  pose proof (QltT_to_Qlt eps0 (x - y)%Q H) as Hq.
  assert (H1 : Qlt (eps0 + y)%Q ((x - y) + y)%Q)
    by exact (proj2 (Qplus_lt_l eps0 (x - y)%Q y) Hq).
  assert (H2 : Qlt (y + eps0)%Q x%Q).
  { apply (leibsep_qlt_wd2 (eps0 + y)%Q ((x - y) + y)%Q (y + eps0)%Q x%Q).
    - ring.
    - ring.
    - exact H1. }
  assert (H3 : Qlt (y + eps0)%Q ((x - eps0) + eps0)%Q).
  { apply (leibsep_qlt_wd2 (y + eps0)%Q x%Q (y + eps0)%Q ((x - eps0) + eps0)%Q).
    - apply Qeq_refl.
    - ring.
    - exact H2. }
  apply Qlt_le_weak.
  exact (proj1 (Qplus_lt_l y (x - eps0)%Q eps0) H3).
Qed.

(* Brick G: shore landing, upper leg — gap witness + vanish budget + closed
   gate-false window force q <= 10/3. *)
Lemma leibsep_shore_q_le_ten_thirds :
  forall (q eps0 : Q) (N0 Nv : nat),
    QltT 0 eps0 ->
    (forall n : nat, NatLe N0 n ->
       QltT eps0 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)%Q) ->
    (forall n : nat, (Nv <= n)%nat -> QltT (lw0m_e n) (eps0 * (1 # 4))%Q) ->
    leibsep_gate_open q (Nat.max Nv 1) (eps0 * (1 # 8))%Q = false ->
    QleT' q (10 / 3)%Q.
Proof.
  intros q eps0 N0 Nv Hpos Hgap Hvan Hgate.
  assert (HNw1 : (1 <= Nat.max Nv 1)%nat) by lia.
  assert (Hpos8 : QltT 0 (eps0 * (1 # 8))%Q).
  { apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat eps0 (1 # 8)%Q).
    - apply QltT_to_Qlt. exact Hpos.
    - compute. reflexivity. }
  destruct (leibsep_closedband_of_gate_false q (Nat.max Nv 1) (eps0 * (1 # 8))%Q
             (eps0 * (1 # 8))%Q (eps0 * (1 # 8))%Q HNw1 Hgate Hpos8 Hpos8) as [N2 HN2].
  pose proof (Hvan (Nat.max Nv 1) (Nat.le_max_l Nv 1)) as HvNw.
  pose proof (leibsep_shore_W_le (lw0m_e (Nat.max Nv 1)) eps0 HvNw) as HW.
  assert (Hm2 : (N2 <= Nat.max N2 (Nat.max N0 1))%nat) by lia.
  assert (Hm0 : (N0 <= Nat.max N2 (Nat.max N0 1))%nat) by lia.
  pose proof (HN2 (Nat.max N2 (Nat.max N0 1))
              (NatLe_lift N2 (Nat.max N2 (Nat.max N0 1)) Hm2)) as Hband.
  pose proof (leibsep_shore_gap_of_wit eps0 N0 Hgap
              (Nat.max N2 (Nat.max N0 1)) Hm0) as Hgapm.
  pose proof (leibsep_shore_gap_upper eps0 (10 / 3)%Q
              (projT1 real_pi_geom (Nat.max N2 (Nat.max N0 1))) Hgapm) as Hpi.
  exact (leibsep_shore_upper q _ eps0 (Nat.max N2 (Nat.max N0 1)) Hband Hpi HW).
Qed.

(* Brick H: shore landing, lower leg — the same budget plus the 3 < pi bound
   forces 0 < q (gap witness itself pins eps0 < 3). *)
Lemma leibsep_shore_q_pos :
  forall (q eps0 : Q) (N0 Nv : nat),
    QltT 0 eps0 ->
    (forall n : nat, NatLe N0 n ->
       QltT eps0 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)%Q) ->
    (forall n : nat, (Nv <= n)%nat -> QltT (lw0m_e n) (eps0 * (1 # 4))%Q) ->
    leibsep_gate_open q (Nat.max Nv 1) (eps0 * (1 # 8))%Q = false ->
    QltT 0 q.
Proof.
  intros q eps0 N0 Nv Hpos Hgap Hvan Hgate.
  destruct real_pi_geom_gt_three as [eps1 [Heps1 [N1 HN1]]].
  assert (HNw1 : (1 <= Nat.max Nv 1)%nat) by lia.
  assert (Hpos8 : QltT 0 (eps0 * (1 # 8))%Q).
  { apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat eps0 (1 # 8)%Q).
    - apply QltT_to_Qlt. exact Hpos.
    - compute. reflexivity. }
  destruct (leibsep_closedband_of_gate_false q (Nat.max Nv 1) (eps0 * (1 # 8))%Q
             (eps0 * (1 # 8))%Q (eps0 * (1 # 8))%Q HNw1 Hgate Hpos8 Hpos8) as [N2 HN2].
  pose proof (Hvan (Nat.max Nv 1) (Nat.le_max_l Nv 1)) as HvNw.
  pose proof (leibsep_shore_W_le (lw0m_e (Nat.max Nv 1)) eps0 HvNw) as HW.
  assert (Hm2 : (N2 <= Nat.max N2 (Nat.max (Nat.max N0 N1) 1))%nat) by lia.
  assert (Hm0 : (N0 <= Nat.max N2 (Nat.max (Nat.max N0 N1) 1))%nat) by lia.
  assert (Hm1 : (N1 <= Nat.max N2 (Nat.max (Nat.max N0 N1) 1))%nat) by lia.
  pose proof (HN2 (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              (NatLe_lift N2 (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) Hm2)) as Hband.
  pose proof (leibsep_shore_gap_of_wit eps0 N0 Hgap
              (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) Hm0) as Hgapm.
  pose proof (HN1 (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              (NatLe_lift N1 (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) Hm1)) as Hgt.
  change (projT1 (real_const 3) (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))
    with 3%Q in Hgt.
  pose proof (QltT_to_Qlt _ _ Hgapm) as Hgapq.
  pose proof (QltT_to_Qlt _ _ Hgt) as Hgtq.
  assert (Hgt3 : Qlt 3%Q (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
  { assert (Hgt2 : Qlt (3 + eps1)%Q
               (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
    { apply (leibsep_qlt_wd2 (eps1 + 3)%Q
               (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - 3%Q + 3%Q)%Q
               (3 + eps1)%Q
               (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
      - ring.
      - ring.
      - exact (proj2 (Qplus_lt_l eps1 _ 3%Q) Hgtq). }
    apply (Qlt_trans 3%Q (3 + eps1)%Q _).
    - apply (leibsep_qlt_wd2 (0 + 3)%Q (eps1 + 3)%Q 3%Q (3 + eps1)%Q).
      + ring.
      + ring.
      + exact (proj2 (Qplus_lt_l 0%Q eps1 3%Q) (QltT_to_Qlt _ _ Heps1)).
    - exact Hgt2. }
  assert (Hanti : Qlt ((10 / 3)%Q
                  - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q
                  ((10 / 3)%Q - 3%Q)%Q).
  { pose proof (Qopp_lt_compat 3%Q
        (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))) Hgt3) as Hopp.
    apply (leibsep_qlt_wd2 (Qopp (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))
                            + (10 / 3)%Q)%Q
               (Qopp 3%Q + (10 / 3)%Q)%Q
               ((10 / 3)%Q
                - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q
               ((10 / 3)%Q - 3%Q)%Q).
    - ring.
    - ring.
    - exact (proj2 (Qplus_lt_l _ _ (10 / 3)%Q) Hopp). }
  assert (Hep : Qlt eps0 ((10 / 3)%Q - 3%Q)%Q)
    by exact (Qlt_trans eps0 _ _ Hgapq Hanti).
  assert (Hnum : Qlt ((10 / 3)%Q - 3%Q)%Q 3%Q).
  { apply (leibsep_qlt_wd2 (1 # 3)%Q 3%Q ((10 / 3)%Q - 3%Q)%Q 3%Q).
    - field.
    - apply Qeq_refl.
    - compute. reflexivity. }
  assert (Hep3 : Qlt eps0 3%Q) by exact (Qlt_trans eps0 _ _ Hep Hnum).
  (* band lower side: 3 - eps0 <= pi m0 - W <= q *)
  assert (Hbandq : Qle (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q))
                       (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                        + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8)))%Q)
    by exact (QleT'_to_Qle _ _ Hband).
  assert (HWq : Qle (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                     + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8)))%Q eps0)
    by exact (QleT'_to_Qle _ _ HW).
  assert (T2abs : Qabs ((q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)
                  == Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)).
  { assert (Hneg : (q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q
                   == (-(projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q))%Q) by ring.
    rewrite Hneg. apply Qabs_opp. }
  assert (Hlow1 : QleT' (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                         + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q q).
  { assert (E1 : (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                  + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q
                 == (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                  + Qopp (Qabs ((q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)))%Q).
    { rewrite T2abs. reflexivity. }
    assert (E2 : (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                  + (q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)%Q
                 == q%Q) by ring.
    apply (qleT'_trans _ (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
            + Qopp (Qabs ((q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)))%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT. exact E1.
    - apply (qleT'_trans _ (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              + (q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)%Q).
      + apply qleT'_plus_compat.
        * apply qleT'_refl.
        * apply leibsep_abs_ge_opp.
      + apply qeq_leT'. apply qeq_imp_qeqT. exact E2. }
  assert (S4 : QleT' (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                    + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                     + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q
                (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q).
  { apply qleT'_plus_compat.
    - apply qleT'_refl.
    - apply lw0_opp_le_swap. exact Hband. }
  pose proof (QleT'_to_Qle _ _ S4) as S4q.
  pose proof (QleT'_to_Qle _ _ Hlow1) as Hlow1q.
  assert (S1 : Qle (3%Q + Qopp eps0)%Q
                (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                  + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q).
  { apply (Qplus_le_compat 3%Q
             (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
    - apply Qlt_le_weak. exact Hgt3.
    - apply (QleT'_to_Qle _ _ (lw0_opp_le_swap _ _ HW)). }
  assert (S2 : Qle (3%Q - eps0)%Q (3%Q + Qopp eps0)%Q)
    by (apply leibsep_qeq_le; ring).
  assert (S3 : Qle (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                 + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q
                (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q)
    by exact S4q.
  assert (Salt : Qle (3%Q - eps0)%Q q).
  { apply (Qle_trans _ (3%Q + Qopp eps0)%Q).
    - exact S2.
    - apply (Qle_trans _ (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
               + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q).
      + exact S1.
      + apply (Qle_trans _ (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q).
        * exact S3.
        * exact Hlow1q. }
  assert (Hpos03 : Qlt 0%Q (3%Q - eps0)%Q).
  { assert (Hlt1 : Qlt (eps0 + Qopp 3%Q)%Q (3%Q + Qopp 3%Q)%Q)
      by exact (proj2 (Qplus_lt_l eps0 3%Q (Qopp 3%Q)) Hep3).
    assert (Hlt2 : Qlt (eps0 - 3%Q)%Q 0%Q).
    { apply (leibsep_qlt_wd2 (eps0 + Qopp 3%Q)%Q (3%Q + Qopp 3%Q)%Q
               (eps0 - 3%Q)%Q 0%Q); [ring | ring | exact Hlt1]. }
    pose proof (Qopp_lt_compat (eps0 - 3%Q)%Q 0%Q Hlt2) as Hneg.
    apply (leibsep_qlt_wd2 (Qopp 0%Q)%Q (Qopp (eps0 - 3%Q)%Q) 0%Q (3%Q - eps0)%Q).
    - ring.
    - ring.
    - exact Hneg. }
  assert (Hf1 : Qlt (3%Q - eps0)%Q
                 (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                  + Qopp eps0)%Q).
  { apply (leibsep_qlt_wd2 (3%Q + Qopp eps0)%Q
             (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              + Qopp eps0)%Q
             (3%Q - eps0)%Q
             (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              + Qopp eps0)%Q).
    - ring.
    - apply Qeq_refl.
    - exact (proj2 (Qplus_lt_l 3%Q
                      (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))
                      (Qopp eps0)) Hgt3). }
  assert (Hf2 : Qle (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp eps0)%Q
                (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                  + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q).
  { apply (Qplus_le_compat (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q
             (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
    - apply Qle_refl.
    - exact (QleT'_to_Qle _ _ (lw0_opp_le_swap _ _ HW)). }
  apply Qlt_to_QltT.
  exact (Qlt_trans 0%Q (3%Q - eps0)%Q _ Hpos03
          (Qlt_le_trans _ _ _ Hf1
             (Qle_trans _ _ _ Hf2 (Qle_trans _ _ _ S4q Hlow1q)))).
Qed.

Print Assumptions leibsep_shore_W_le.
Print Assumptions leibsep_shore_gap_upper.
Print Assumptions leibsep_shore_q_le_ten_thirds.
Print Assumptions leibsep_shore_q_pos.

(* ---------- Ratio upper-bound lemma for the Hratio premise of the P slots ---------- *)

(* |q| <= q_of_nat d0 and j >= d0 => 2*|q|^2 <= (2j+1)(2j+2):
   the directly usable form of the P1/P2 slot Hratio premise (M := d0); the nat-side inequality goes through
   an explicit four-argument Nat.mul_le_mono chain (2d0^2 <= 2j^2 <= (2j)*j <= (2j+1)(2j+2),
   the linear branch closed by lia); no 1 <= d0 premise is needed. *)
Lemma leibsep_ratio_slot : forall (q : Q) (d0 : nat),
  QleT' (Qabs q) (lw0_q_of_nat d0) ->
  forall j : nat, (d0 <= j)%nat ->
  QleT' (2 * q_pow (Qabs q) 2)%Q
        (lw0_q_of_nat (Datatypes.S (2 * j))
         * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q.
Proof.
  intros q d0 Habs j Hj.
  assert (Htwo : QleT' 0 2%Q).
  { apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia. }
  assert (Hmono : QleT' (q_pow (Qabs q) 2) (q_pow (lw0_q_of_nat d0) 2)).
  { apply q_pow_mono.
    - apply Qle_to_QleT'. apply Qabs_nonneg.
    - exact Habs. }
  assert (Hsq2 : q_pow (lw0_q_of_nat d0) 2 == lw0_q_of_nat d0 * lw0_q_of_nat d0).
  { cbn [q_pow]. ring. }
  assert (Hstep1 : QleT' (2 * q_pow (Qabs q) 2) (2 * q_pow (lw0_q_of_nat d0) 2)).
  { apply qleT'_mult_compat_l; [exact Htwo | exact Hmono]. }
  assert (Hstep2 : (2 * q_pow (lw0_q_of_nat d0) 2)%Q
                   == lw0_q_of_nat (2 * (d0 * d0))%nat).
  { rewrite Hsq2. change (2%Q) with (lw0_q_of_nat 2).
    rewrite (lw0_pitS_qof_mul 2 (d0 * d0)).
    rewrite (lw0_pitS_qof_mul d0 d0).
    reflexivity. }
  assert (Hstep3 : QleT' (lw0_q_of_nat (2 * (d0 * d0))%nat)
                         (lw0_q_of_nat (Datatypes.S (2 * j)
                                        * Datatypes.S (Datatypes.S (2 * j)))%nat)).
  { apply lw0_q_of_nat_le_mono.
    apply Nat.le_trans with (m := ((2 * j) * j)%nat).
    - apply Nat.le_trans with (m := (2 * (j * j))%nat).
      + apply Nat.mul_le_mono_l. exact (Nat.mul_le_mono d0 j d0 j Hj Hj).
      + rewrite (Nat.mul_assoc 2 j j). apply Nat.le_refl.
    - apply (Nat.mul_le_mono (2 * j) (Datatypes.S (2 * j)) j
               (Datatypes.S (Datatypes.S (2 * j)))); lia. }
  apply (qleT'_trans _ (lw0_q_of_nat (2 * (d0 * d0))%nat) _).
  - apply (qleT'_trans _ (2 * q_pow (lw0_q_of_nat d0) 2)%Q _).
    + exact Hstep1.
    + apply qeq_leT'. apply qeq_imp_qeqT. exact Hstep2.
  - apply (qleT'_trans _ (lw0_q_of_nat (Datatypes.S (2 * j)
                                        * Datatypes.S (Datatypes.S (2 * j)))%nat) _).
    + exact Hstep3.
    + apply qeq_leT'. apply qeq_imp_qeqT. apply lw0_pitS_qof_mul.
Qed.

(* ---------- select lower-bound lemma ---------- *)

(* select unfolds to 22 + 2*max k b >= 22 => still >= 2 under any offset steps:
   the directly usable form of the K2 premise (2 <= n). *)
Lemma leibsep_nsel_bound : forall (b k j : nat),
  (2 <= lw0_n_select b k + j)%nat.
Proof.
  intros b k j. unfold lw0_n_select. lia.
Qed.


(* ---------- K2 assembly form (explicitly named premises, dual slots) ---------- *)

(* The false-branch assembly form of the beta squeeze contradiction engine: the two bounds of q (QltT 0 q and q <= 10/3)
   and the P1/P2 slot conclusions (s/t/M0) are external interface premises; the half-quantity bound Hup is composed from w0n_half
   (j >= 1, denominator pin-bound with b := q) and the correction-term budget (slot A);
   Hlow (slot B) is an explicitly named premise. Each slot is discharged segmentwise by its quantitative supply
   (slot A by the F-bound budget, slot B by the K1/G4b assembly). The statement face is literally aligned with
   the Hup/Hlow form of leibsep_beta_contra (lw0_F takes two arguments: the polynomial and the truncation order). *)
Lemma leibsep_false_branch_contra :
  forall (q : Q) (k j : nat) (s t : Q) (M0 : nat) (eps : Q),
  QltT 0 q ->
  QleT' q (10 / 3)%Q ->
  QltT 0 eps ->
  (1 <= j)%nat ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
  QleT' (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                             (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))
                           (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j)) q) * t
         + Qabs (qpoly_eval (qpoly_deriv
                  (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))
                  (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))) q) * s
         + eps)%Q
        (1 # 2)%Q ->
  QltT (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                            (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))
                          (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j)) q) * t
        + Qabs (qpoly_eval (qpoly_deriv
                 (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                   (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))
                 (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))) q) * s
        + eps)%Q
       (q_fact (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j)
        * (lw0_Wb (Zpos (Qden q) # 1)%Q q
             (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j) 0%nat
           - lw0_Wb (Zpos (Qden q) # 1)%Q q
             (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j) 1%nat))%Q ->
  Id false true.
Proof.
  intros q k j s t M0 eps Hq Hq103 Heps Hj Hs Ht HCA HCB.
  pose (b := (Zpos (Qden q) # 1)%Q).
  pose (n0 := (lw0_n_select (10 * lw0_pi_d0_of b) k + j)%nat).
  pose (C := (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b n0) n0) q) * t
             + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b n0) n0)) q) * s
             + eps)%Q).
  assert (Hbh : QltT 0 b) by apply lw0_pi_b_den_pos.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  assert (Hbabs : b == Qabs b).
  { symmetry. apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hbh. }
  assert (Hbd0 : QleT' b (lw0_q_of_nat (lw0_pi_d0_of b))).
  { apply (qleT'_trans _ (Qabs b) _).
    - apply qeq_leT'. apply qeq_imp_qeqT. exact Hbabs.
    - apply lw0_pi_d0_absorb. exact (qeq_ltT b (Qabs b) (qeq_imp_qeqT b (Qabs b) Hbabs) Hbh). }
  assert (Hn : (2 <= n0)%nat).
  { unfold n0. unfold lw0_n_select. lia. }
  assert (Hv : QltT (q_fact n0 * lw0_Wb b q n0 0)%Q (1 # 2)%Q).
  { exact (leibsep_w0n_half b q (lw0_pi_d0_of b) k j Hbh Hq0 Hq103 Hbd0 Hj). }
  assert (Hup : QltT (q_fact n0 * lw0_Wb b q n0 0 + C)%Q 1%Q).
  { apply Qlt_to_QltT.
    assert (Hvlt : Qlt (q_fact n0 * lw0_Wb b q n0 0)%Q (1 # 2)%Q)
      by (apply QltT_to_Qlt; exact Hv).
    assert (HvC : Qlt (q_fact n0 * lw0_Wb b q n0 0 + C)%Q ((1 # 2) + C)%Q).
    { exact (proj2 (Qplus_lt_l (q_fact n0 * lw0_Wb b q n0 0) (1 # 2)%Q C) Hvlt). }
    assert (HleC : Qle ((1 # 2) + C)%Q 1%Q).
    { apply QleT'_to_Qle.
      apply (qleT'_trans _ ((1 # 2) + (1 # 2))%Q _).
      - apply qleT'_plus_compat; [apply qleT'_refl | exact HCA].
      - apply qeq_leT'. apply qeq_imp_qeqT. ring. }
    exact (Qlt_le_trans _ _ _ HvC HleC). }
  exact (leibsep_beta_contra q n0 s t M0 eps Hbh Hq Hq103 Hn Hs Ht Heps Hup HCB).
Qed.

Print Assumptions leibsep_ratio_slot.
Print Assumptions leibsep_nsel_bound.
Print Assumptions leibsep_false_branch_contra.

(* two-positivity sum for Qlt (auxiliary bookkeeping lemma) *)
(* two-positives sum for Qlt (auxiliary bookkeeping lemma) *)
Lemma qlt0_plus : forall a b : Q, Qlt 0 a -> Qlt 0 b -> Qlt 0 (a + b)%Q.
Proof.
  intros a b Ha Hb.
  apply (Qlt_trans 0 b (a + b)%Q Hb).
  exact (leibsep_qlt_wd2 (0 + b)%Q (a + b)%Q b (a + b)%Q
           (Qplus_0_l b) (Qeq_refl (a + b)%Q)
           (proj2 (Qplus_lt_l 0 a b) Ha)).
Qed.

Lemma leibsep_q_kernel_gate_carrier :
  forall (q : Q) (eps0 : Q) (N0 Nv : nat) (s t : Q) (M0 : nat),
  QltT 0 eps0 ->
  (forall n : nat, NatLe N0 n ->
     QltT eps0 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)%Q) ->
  (forall n : nat, (Nv <= n)%nat -> QltT (lw0m_e n) (eps0 * (1 # 4))%Q) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
     QleT' (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))
                  ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat)) q) * t
          + Qabs (qpoly_eval (qpoly_deriv
                  (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))
                  ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))) q) * s
          + eps0 * (1 # 8))%Q (1 # 2)%Q ->
     QltT (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))
                  ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat)) q) * t
          + Qabs (qpoly_eval (qpoly_deriv
                  (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))
                  ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))) q) * s
          + eps0 * (1 # 8))%Q
         (q_fact ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat)
        * (lw0_Wb (Zpos (Qden q) # 1)%Q q ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat) 0%nat
         - lw0_Wb (Zpos (Qden q) # 1)%Q q ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat) 1%nat))%Q ->
  sigT (fun c : Q => And (QltT 0 c)
    (sigT (fun N : nat => forall m : nat, NatLe N m ->
      QltT c (Qabs ((lw0m_xL m - q)%Q))))).
Proof.
  intros q eps0 N0 Nv s t M0 Heps0 HN0 HNv Hs Ht HP1 HP2.
  assert (HN1 : (1 <= Nat.max Nv 1)%nat) by lia.
  assert (Hc8lt : Qlt 0 (eps0 * (1 # 8)))
    by (apply (Qmult_lt_0_compat eps0 (1 # 8));
        [ apply QltT_to_Qlt; exact Heps0 | vm_compute; reflexivity ]).
  assert (Hc8ltT : QltT 0 (eps0 * (1 # 8))%Q) by (apply Qlt_to_QltT; exact Hc8lt).
  assert (Hj01 : (1 <= 1)%nat) by lia.
  destruct (leibsep_gate_open q (Nat.max Nv 1) (eps0 * (1 # 8))%Q) eqn:Egate.
  - (* gate true: guarded kernel with witness c := 2*c0 *)
    assert (Hcpos : QltT 0 (2 * (eps0 * (1 # 8)))%Q).
    { apply Qlt_to_QltT.
      apply (Qmult_lt_0_compat 2 (eps0 * (1 # 8)));
        [ vm_compute; reflexivity | exact Hc8lt ]. }
    assert (Hguard : QltT (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8))%Q)
                          (Qabs ((lw0m_xL (Nat.max Nv 1) - q)%Q)))
      by (apply leibsep_gate_open_true; exact Egate).
    destruct (leibsep_q_kernel_guarded q (Nat.max Nv 1) (eps0 * (1 # 8))%Q HN1 Hguard)
      as [M HM].
    exists (2 * (eps0 * (1 # 8)))%Q. split.
    + exact Hcpos.
    + exists M. exact HM.
  - (* gate false: shore double-landing + P1/P2 slots + w0n_half + slot A/B *)
    assert (Hq103 : QleT' q (10 / 3)%Q)
      by exact (leibsep_shore_q_le_ten_thirds q eps0 N0 Nv Heps0 HN0 HNv Egate).
    assert (Hq : QltT 0 q)
      by exact (leibsep_shore_q_pos q eps0 N0 Nv Heps0 HN0 HNv Egate).
    assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
    pose (b := (Zpos (Qden q) # 1)%Q).
    pose (n0 := ((lw0_n_select (10 * lw0_pi_d0_of b) 0 + 1)%nat)).
    assert (Hbh : QltT 0 b) by apply lw0_pi_b_den_pos.
    assert (Hbabs : b == Qabs b).
    { symmetry. apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hbh. }
    assert (Hbd0 : QleT' b (lw0_q_of_nat (lw0_pi_d0_of b))).
    { apply (qleT'_trans b (Qabs b) (lw0_q_of_nat (lw0_pi_d0_of b))).
      - apply qeq_leT'. apply qeq_imp_qeqT. exact Hbabs.
      - apply lw0_pi_d0_absorb. exact (qeq_ltT b (Qabs b) (qeq_imp_qeqT b (Qabs b) Hbabs) Hbh). }
    assert (Hv : QltT (q_fact n0 * lw0_Wb b q n0 0)%Q (1 # 2)%Q)
      by exact (leibsep_w0n_half b q (lw0_pi_d0_of b) 0 1 Hbh Hq0 Hq103 Hbd0 Hj01).
    (* upper composite C: the endpoint caps s and t enter as premises *)
    pose (C := (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b n0) n0) q) * t
              + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b n0) n0)) q) * s
              + (eps0 * (1 # 8))%Q)%Q).
    assert (HCA : QleT' C (1 # 2)%Q)
      by exact HP1.
    assert (Hvlt : Qlt (q_fact n0 * lw0_Wb b q n0 0)%Q (1 # 2)%Q)
      by (apply QltT_to_Qlt; exact Hv).
    assert (HvC : Qlt (q_fact n0 * lw0_Wb b q n0 0 + C)%Q ((1 # 2) + C)%Q)
      by exact (proj2 (Qplus_lt_l (q_fact n0 * lw0_Wb b q n0 0) (1 # 2)%Q C) Hvlt).
    assert (HleC : Qle ((1 # 2) + C)%Q 1%Q).
    { apply QleT'_to_Qle.
      apply (qleT'_trans ((1 # 2) + C)%Q ((1 # 2) + (1 # 2))%Q 1%Q).
      - apply qleT'_plus_compat; [apply qleT'_refl | exact HCA].
      - apply qeq_leT'. apply qeq_imp_qeqT. ring. }
    assert (Hup : QltT (q_fact n0 * lw0_Wb b q n0 0 + C)%Q 1%Q)
      by (apply Qlt_to_QltT; exact (Qlt_le_trans _ _ _ HvC HleC)).
    assert (HCB : QltT C (q_fact n0 * (lw0_Wb b q n0 0%nat - lw0_Wb b q n0 1%nat))%Q)
      by exact HP2.
    assert (Hcontra : Id false true).
    { exact (leibsep_false_branch_contra q 0 1 s t M0
             (eps0 * (1 # 8))%Q Hq Hq103 Hc8ltT Hj01 Hs Ht HCA HCB). }
    discriminate Hcontra || inversion Hcontra.
Qed.


Print Assumptions qlt0_plus.
Print Assumptions leibsep_q_kernel_gate_carrier.

(* Tail-chain install: unconditional-form statements lifted verbatim from
   the frozen slots (case a-prime tail-chain style); the frozen comment
   shells above are preserved untouched. *)

From Stdlib Require Import Lqa.
Notation S973 := (1 + (121 # 18) + (73205 # 5364))%Q.

(* Adjacent-difference lower bound for the W band (ratio bound 25/27 form). *)
Lemma leibsep_Wb01_diff_lower : forall (b q : Q) (n : nat),
  QleT' 0 b -> QltT 0 q -> QleT' q (10 # 3) -> (2 <= n)%nat ->
  QleT' (lw0_Wb b q n 0 * (2 # 27))%Q
        (lw0_Wb b q n 0 - lw0_Wb b q n 1)%Q.
Proof.
  intros b q n Hb0 Hq Hq103 Hn.
  pose proof (lw0_Wb_ratio_bound b q n 0 Hb0 Hq Hq103 Hn) as Hratio.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  apply Qle_to_QleT'.
  assert (Heq : (lw0_Wb b q n 0 * (2 # 27))%Q ==
                (lw0_Wb b q n 0 - lw0_Wb b q n 0 * (25 # 27))%Q) by ring.
  rewrite Heq.
  apply QleT'_to_Qle in Hratio.
  lra.
Qed.

Lemma lw62_qdiv_den_id : forall x y z : Q,
  Qlt 0 y -> Qlt 0 z -> (x / y == x * z * (/ (y * z)))%Q.
Proof.
  intros x y z Hy Hz.
  assert (Hz0 : (~ z == 0)%Q)
    by (intro Hc; apply (Qlt_not_eq 0 z Hz); symmetry; exact Hc).
  unfold Qdiv.
  rewrite (Qinv_mult_distr y z), <- (Qmult_assoc x z (/ y * / z)),
          (Qmult_assoc z (/ y) (/ z)), (Qmult_comm z (/ y)),
          <- (Qmult_assoc (/ y) z (/ z)), (Qmult_inv_r z Hz0), Qmult_1_r.
  reflexivity.
Qed.

Lemma lw62_qdiv_le : forall a b c d : Q,
  Qlt 0 b -> Qlt 0 d -> Qle (a * d) (c * b) -> Qle (a / b) (c / d).
Proof.
  intros a b c d Hb Hd Hle.
  assert (Hbd : Qlt 0 (b * d)%Q) by (apply Qmult_lt_0_compat; assumption).
  assert (Hinv : Qle 0 (/ (b * d))%Q).
  { apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hbd. }
  assert (Hdb : Qlt 0 (d * b)%Q) by (apply Qmult_lt_0_compat; [exact Hd | exact Hb]).
  assert (Heq1 : (a / b)%Q == (a * d * (/ (b * d)))%Q)
    by (apply lw62_qdiv_den_id; assumption).
  assert (Heq2 : (c / d)%Q == (c * b * (/ (b * d)))%Q).
  { rewrite (Qmult_comm b d).
    apply lw62_qdiv_den_id; assumption. }
  rewrite Heq1. apply (Qle_trans _ (c * b * (/ (b * d)))%Q).
  - apply Qmult_le_compat_r; assumption.
  - rewrite Heq2. apply Qle_refl.
Qed.

Lemma lw62_qdiv_nonneg : forall a b : Q,
  QleT' 0 a -> Qlt 0 b -> QleT' 0 (a / b).
Proof.
  intros a b Ha Hb. apply Qle_to_QleT'. unfold Qdiv.
  apply (Qle_trans _ (0 * / b)%Q).
  - rewrite Qmult_0_l. apply Qle_refl.
  - apply Qmult_le_compat_r.
    + exact (QleT'_to_Qle _ _ Ha).
    + apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hb.
Qed.

Lemma lw95_mul0 : forall x y : Q,
  Qle 0 x -> Qle 0 y -> Qle 0 (x * y).
Proof.
  intros x y Hx Hy.
  apply (Qle_trans 0 (0 * y) (x * y)).
  - rewrite Qmult_0_l. apply Qle_refl.
  - apply Qmult_le_compat_r; assumption.
Qed.

Lemma lw95_mul_le_compat : forall w x y z : Q,
  Qle 0 w -> Qle w x -> Qle 0 y -> Qle y z -> Qle (w * y) (x * z).
Proof.
  intros w x y z Hw0 Hwx Hy0 Hyz.
  apply (Qle_trans (w * y) (x * y) (x * z)).
  - apply Qmult_le_compat_r; assumption.
  - rewrite (Qmult_comm x y), (Qmult_comm x z).
    apply Qmult_le_compat_r;
      [exact Hyz | exact (Qle_trans 0 w x Hw0 Hwx)].
Qed.

Section TailScale.
Variable q : Q.

Let tq : Q := Qabs q.
Definition tsl (m : nat) : Q :=
  (2 * (q_pow tq (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m)))%Q)%Q.
Definition tcl (m : nat) : Q :=
  (2 * (q_pow tq (2 * m) / q_fact (2 * m))%Q)%Q.

Lemma lw95_qpow_nonneg : forall (x : Q) (m : nat),
  Qle 0 x -> Qle 0 (q_pow x m).
Proof.
  intros x m Hx. induction m as [|m IHm].
  - change (q_pow x 0) with 1%Q. lra.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ _ _)). apply lw95_mul0; assumption.
Qed.

Lemma lw95_qfact_mono : forall (d i : nat), Qle (q_fact i) (q_fact (i + d)%nat).
Proof.
  induction d as [|d IHd]; intros i.
  - rewrite <- plus_n_O. apply Qle_refl.
  - rewrite <- (plus_n_Sm i d).
    apply (Qle_trans (q_fact i) (q_fact (i + d)%nat)
                     (q_fact (Datatypes.S (i + d)))).
    + apply IHd.
    + pose proof (qeqT_imp_qeq _ _ (q_fact_succ (i + d)%nat)) as Hs.
      rewrite Hs.
      apply (Qle_trans _ (1 * q_fact (i + d)) _).
      * rewrite Qmult_1_l. apply Qle_refl.
      * apply Qmult_le_compat_r.
        -- unfold Qle. simpl. lia.
        -- apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
Qed.

Lemma lw95_qfact_le : forall (a b : nat), (a <= b)%nat -> Qle (q_fact a) (q_fact b).
Proof.
  intros a b Hle.
  assert (Heq : (a + (b - a))%nat = b) by lia.
  rewrite <- Heq.
  apply lw95_qfact_mono.
Qed.

(* ---------- Common positivity facts ---------- *)

Lemma lw62_q30_pos : Qlt 0 (30 # 1)%Q.
Proof. compute. reflexivity. Qed.

Lemma lw62_qinv30_pos : Qlt 0 (1 # 30)%Q.
Proof. compute. reflexivity. Qed.

(* ---------- Square and absolute-value helpers ---------- *)

(* Integer squares are nonnegative (Z-level sign trichotomy). *)
Lemma lw62_zsquare_nonneg : forall n : Z, (0 <= n * n)%Z.
Proof.
  intros n.
  assert (Htri : (n = 0 \/ 0 < n \/ n < 0)%Z) by lia.
  destruct Htri as [H0 | Hrest].
  - rewrite H0. apply Z.le_refl.
  - destruct Hrest as [Hpos | Hneg].
    + apply Z.mul_nonneg_nonneg; apply Z.lt_le_incl; exact Hpos.
    + assert (Hnn : (0 <= - n)%Z) by lia.
      replace (n * n)%Z with ((- n) * (- n))%Z by ring.
      apply Z.mul_nonneg_nonneg; assumption.
Qed.

(* Nonnegativity of square factors: x*x is at least 0. *)
Lemma lw62_sq_nonneg : forall x : Q, Qle 0 (x * x).
Proof.
  intros [nx dx]. unfold Qle. simpl.
  rewrite Z.mul_1_r.
  apply lw62_zsquare_nonneg.
Qed.

(* Absolute value of powers: |x^k| = |x|^k. *)
Lemma lw62_qpow_abs : forall (B : Q) (k : nat),
  Qabs (q_pow B k) == q_pow (Qabs B) k.
Proof.
  intros B k. induction k as [|k IHk].
  - reflexivity.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ _ _)), (qeqT_imp_qeq _ _ (q_pow_succ _ _)), Qabs_Qmult, IHk. reflexivity.
Qed.

(* ---------- Nat embedding and power arithmetic helpers ---------- *)

Lemma lw62_qofnat_nonneg : forall k : nat, QleT' 0 (lw0_q_of_nat k).
Proof.
  induction k as [|k IHk].
  - apply qeq_leT'. apply qeq_imp_qeqT. reflexivity.
  - apply Qle_to_QleT'.
    pose proof (QleT'_to_Qle _ _ IHk).
    rewrite lw0_q_of_nat_succ.
    lra.
Qed.

(* Additive lower bound of the nat embedding: lw0_q_of_nat a is at most lw0_q_of_nat (a+b). *)
Lemma lw62_qofnat_ge_add : forall (a b : nat),
  QleT' (lw0_q_of_nat a) (lw0_q_of_nat (a + b)%nat).
Proof.
  intros a b. induction b as [|b IHb].
  - rewrite Nat.add_0_r. apply qleT'_refl.
  - replace (a + Datatypes.S b)%nat with (Datatypes.S (a + b)) by lia.
    apply Qle_to_QleT'.
    rewrite lw0_q_of_nat_succ.
    pose proof (QleT'_to_Qle _ _ IHb).
    lra.
Qed.

Lemma lw62_qofnat_mono : forall (a b : nat), (a <= b)%nat ->
  QleT' (lw0_q_of_nat a) (lw0_q_of_nat b).
Proof.
  intros a b Hle.
  replace b with (a + (b - a))%nat by lia.
  exact (lw62_qofnat_ge_add a (b - a)).
Qed.

Lemma lw62_qpow_even_nonneg : forall (x : Q) (j : nat),
  QleT' 0 (q_pow x (2 * j)%nat).
Proof.
  intros x j. induction j as [|j IHj].
  - apply Qle_to_QleT'. compute. intro Hc. discriminate Hc.
  - replace (2 * Datatypes.S j)%nat
      with (Datatypes.S (Datatypes.S (2 * j))) by lia.
    apply Qle_to_QleT'.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ _ _)), (qeqT_imp_qeq _ _ (q_pow_succ _ _)).
    rewrite (Qmult_assoc x x (q_pow x (2 * j))).
    apply lw95_mul0.
    + apply lw62_sq_nonneg.
    + apply QleT'_to_Qle. exact IHj.
Qed.

Lemma lw62_qpow_add : forall (x : Q) (n m : nat),
  q_pow x (n + m)%nat == q_pow x n * q_pow x m.
Proof.
  intros x n m. induction n as [|n IHn].
  - cbn [q_pow]. rewrite Nat.add_0_l, Qmult_1_l. reflexivity.
  - replace (Datatypes.S n + m)%nat with (Datatypes.S (n + m)) by lia.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ _ _)), (qeqT_imp_qeq _ _ (q_pow_succ _ _)), IHn. ring.
Qed.


Fixpoint lw62_rsum (r : Q) (n : nat) : Q :=
  match n with
  | 0%nat => 1%Q
  | Datatypes.S m => lw62_rsum r m + q_pow r (Datatypes.S m)
  end.

Lemma lw62_rsum_tele : forall (r : Q) (n : nat),
  (lw62_rsum r n * (1 - r))%Q == (1 - q_pow r (Datatypes.S n))%Q.
Proof.
  intros r n. induction n as [|n IHn].
  - cbn [lw62_rsum q_pow]. ring.
  - simpl lw62_rsum. rewrite Qmult_plus_distr_l. rewrite IHn.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ _ _)), (qeqT_imp_qeq _ _ (q_pow_succ _ _)), (qeqT_imp_qeq _ _ (q_pow_succ _ _)). ring.
Qed.

Lemma lw62_rsum_nonneg : forall (r : Q) (n : nat),
  Qle 0 r -> Qle 0 (lw62_rsum r n).
Proof.
  intros r n Hr. induction n as [|n IHn].
  - cbn [lw62_rsum]. lra.
  - simpl lw62_rsum. apply (Qle_trans _ (0 + 0)%Q).
    + rewrite Qplus_0_r. apply Qle_refl.
    + apply Qplus_le_compat.
      * exact IHn.
      * apply lw95_mul0.
        -- exact Hr.
        -- apply lw95_qpow_nonneg. exact Hr.
Qed.

(* Coefficient identity: 24*30^m does not exceed (2m+4)! (B free). *)
Lemma lw62_georatio : forall m : nat,
  QleT' ((24 # 1) * q_pow (30 # 1) m)%Q (q_fact (2 * m + 4)%nat).
Proof.
  induction m as [|m IHm].
  - apply Qle_to_QleT'. compute. intro Hc. discriminate Hc.
  - apply Qle_to_QleT'.
    replace (2 * Datatypes.S m + 4)%nat
      with (Datatypes.S (Datatypes.S (2 * m + 4))) by lia.
    rewrite (qeqT_imp_qeq _ _ (q_fact_succ _)), (qeqT_imp_qeq _ _ (q_fact_succ _)).
    apply (Qle_trans _ ((30 # 1) * ((24 # 1) * q_pow (30 # 1) m))%Q).
    + rewrite (qeqT_imp_qeq _ _ (q_pow_succ _ _)). apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    + apply (Qle_trans _ ((30 # 1) * q_fact (2 * m + 4))%Q).
      * rewrite (Qmult_comm (30 # 1) ((24 # 1) * q_pow (30 # 1) m)),
                (Qmult_comm (30 # 1) (q_fact (2 * m + 4))).
        apply Qmult_le_compat_r.
        -- apply QleT'_to_Qle. exact IHm.
        -- apply Qlt_le_weak. apply lw62_q30_pos.
      * rewrite Qmult_assoc.
        apply (lw95_mul_le_compat (30 # 1)
                 ((Z.of_nat (Datatypes.S (Datatypes.S (2 * m + 4))) # 1)
                  * (Z.of_nat (Datatypes.S (2 * m + 4)) # 1))
                 (q_fact (2 * m + 4)) (q_fact (2 * m + 4))).
        -- apply Qlt_le_weak. apply lw62_q30_pos.
        -- apply (Qle_trans _ ((6 # 1) * (5 # 1))%Q).
           ++ compute. intro Hc. discriminate Hc.
           ++ apply (lw95_mul_le_compat (6 # 1)
                       (Z.of_nat (Datatypes.S (Datatypes.S (2 * m + 4))) # 1)
                       (5 # 1)
                       (Z.of_nat (Datatypes.S (2 * m + 4)) # 1)).
              ** unfold Qle. cbn [Qnum Qden]. lia.
              ** unfold Qle. cbn [Qnum Qden]. lia.
              ** unfold Qle. cbn [Qnum Qden]. lia.
              ** unfold Qle. cbn [Qnum Qden]. lia.
        -- apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
        -- apply Qle_refl.
Qed.

(* Strict positivity closure of powers (positive base). *)
Lemma lw65_qpow_pos : forall (x : Q) (k : nat), Qlt 0 x -> Qlt 0 (q_pow x k).
Proof.
  intros x k Hx. induction k as [|k IHk].
  - change (q_pow x 0) with 1%Q. compute. reflexivity.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ _ _)). apply Qmult_lt_0_compat; assumption.
Qed.

(* Power splitting over products. *)
Lemma lw65_qpow_mul : forall (u v : Q) (k : nat),
  q_pow (u * v) k == (q_pow u k * q_pow v k)%Q.
Proof.
  intros u v k. induction k as [|k IHk].
  - reflexivity.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ _ _)), (qeqT_imp_qeq _ _ (q_pow_succ u k)), (qeqT_imp_qeq _ _ (q_pow_succ v k)), IHk. ring.
Qed.

(* Base-1 elimination for powers. *)
Lemma lw65_qpow_one : forall k : nat, q_pow (1 # 1)%Q k == (1 # 1)%Q.
Proof.
  intros k. induction k as [|k IHk].
  - reflexivity.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ (1 # 1)%Q k)), IHk. apply Qmult_1_l.
Qed.

(* Reciprocal cancellation of powers: x^k * (1/x)^k = 1 (x nonzero). *)
Lemma lw65_qpow_inv_pair : forall (x : Q) (k : nat),
  (~ x == 0)%Q -> q_pow x k * q_pow (/ x) k == 1%Q.
Proof.
  intros x k Hx0. induction k as [|k IHk].
  - reflexivity.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ x k)), (qeqT_imp_qeq _ _ (q_pow_succ (/ x) k)).
    rewrite <- (Qmult_assoc x (q_pow x k) (/ x * q_pow (/ x) k)).
    rewrite (Qmult_comm (q_pow x k) (/ x * q_pow (/ x) k)).
    rewrite <- (Qmult_assoc (/ x) (q_pow (/ x) k) (q_pow x k)).
    rewrite (Qmult_assoc x (/ x) (q_pow (/ x) k * q_pow x k)).
    rewrite (Qmult_inv_r x Hx0), Qmult_1_l.
    rewrite (Qmult_comm (q_pow (/ x) k) (q_pow x k)).
    exact IHk.
Qed.

(* Order introducer turning division into multiplication under a positive denominator: a/b <= c via the chain a <= c*b. *)
Lemma lw65_qdiv_le_prod : forall a b c : Q,
  Qlt 0 b -> Qle a (c * b) -> Qle (a / b) c.
Proof.
  intros a b c Hb Hle. unfold Qdiv.
  assert (Hz : (~ b == 0)%Q)
    by (intro Hc; apply (Qlt_not_eq 0 b Hb); symmetry; exact Hc).
  apply (Qle_trans _ ((c * b) * / b)%Q).
  - apply Qmult_le_compat_r.
    + exact Hle.
    + apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hb.
  - rewrite <- (Qmult_assoc c b (/ b)), (Qmult_inv_r b Hz), Qmult_1_r.
    apply Qle_refl.
Qed.

(* Termwise domination: B^(2n+6)/(2n+6)! does not exceed (B^4/24)*(B^2/30)^(n+1). *)
Lemma lw62_item_dom : forall (B : Q) (n : nat),
  Qle (q_pow B (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))
       / q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))%nat)%Q
      (B * B * B * B * (1 # 24)
       * q_pow (B * B * (1 # 30)) (Datatypes.S n))%Q.
Proof.
  intros B n.
  assert (Hgeo := lw62_georatio (Datatypes.S n)).
  assert (Hid : (2 * Datatypes.S n + 4)%nat
              = (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))%nat) by lia.
  rewrite Hid in Hgeo.
  assert (Ha : q_pow B (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))%nat
             == (B * B * B * B * q_pow B (2 * Datatypes.S n))%Q).
  { assert (H4 : q_pow B (2 * 2)%nat == (B * B * B * B)%Q).
    { replace (2 * 2)%nat with 4%nat by lia.
      cbn [q_pow]. ring. }
    replace (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))%nat
      with (2 * 2 + 2 * Datatypes.S n)%nat by lia.
    rewrite lw62_qpow_add, H4. reflexivity. }
  assert (HW : q_pow B (2 * Datatypes.S n)%nat
             == (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n))%Q).
  { replace (2 * Datatypes.S n)%nat
      with (Datatypes.S n + Datatypes.S n)%nat by lia.
    apply lw62_qpow_add. }
  assert (Hpsplit : q_pow (B * B * (1 # 30))%Q (Datatypes.S n)
                 == (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)
                     * q_pow (1 # 30)%Q (Datatypes.S n))%Q).
  { rewrite lw65_qpow_mul, (lw65_qpow_mul B B (Datatypes.S n)). reflexivity. }
  assert (Hne30 : (~ (30 # 1) == 0)%Q).
  { intro Hc. apply (Qlt_not_eq 0 (30 # 1) lw62_q30_pos). symmetry. exact Hc. }
  assert (Hp130 : q_pow (30 # 1)%Q (Datatypes.S n) * q_pow (1 # 30)%Q (Datatypes.S n)
                == 1%Q).
  { change (q_pow (1 # 30)%Q (Datatypes.S n))
      with (q_pow (/ (30 # 1))%Q (Datatypes.S n)).
    exact (lw65_qpow_inv_pair (30 # 1) (Datatypes.S n) Hne30). }
  assert (H24 : ((1 # 24) * (24 # 1))%Q == 1%Q) by reflexivity.
  assert (Hpair : ((24 # 1) * q_pow (30 # 1)%Q (Datatypes.S n)
                   * ((1 # 24) * q_pow (1 # 30)%Q (Datatypes.S n)))%Q == 1%Q).
  { rewrite <- (Qmult_assoc (24 # 1) (q_pow (30 # 1) (Datatypes.S n))
                  ((1 # 24) * q_pow (1 # 30) (Datatypes.S n))).
    rewrite (Qmult_assoc (q_pow (30 # 1) (Datatypes.S n)) (1 # 24)
                         (q_pow (1 # 30) (Datatypes.S n))).
    rewrite (Qmult_comm (q_pow (30 # 1) (Datatypes.S n)) (1 # 24)).
    rewrite <- (Qmult_assoc (1 # 24) (q_pow (30 # 1) (Datatypes.S n))
                            (q_pow (1 # 30) (Datatypes.S n))).
    rewrite (Qmult_assoc (24 # 1) (1 # 24)
                         (q_pow (30 # 1) (Datatypes.S n)
                          * q_pow (1 # 30) (Datatypes.S n))).
    rewrite H24, Hp130. apply Qmult_1_l. }
  assert (Htgt
    : (B * B * B * B * (1 # 24)
       * (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)
          * q_pow (1 # 30) (Datatypes.S n)))
      * q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))
      == (B * B * B * B)
         * ((1 # 24) * q_pow (1 # 30) (Datatypes.S n)
            * q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))
            * (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)))).
  { ring. }
  rewrite Ha, Hpsplit, HW.
  apply lw65_qdiv_le_prod.
  - apply QltT_to_Qlt. apply q_fact_pos.
  - rewrite Htgt.
    apply (lw95_mul_le_compat (B * B * B * B) (B * B * B * B)
             (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n))
             ((1 # 24) * q_pow (1 # 30) (Datatypes.S n)
              * q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))
              * (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)))).
    + apply (Qle_trans _ ((B * B) * (B * B))%Q).
      * apply lw95_mul0; [apply lw62_sq_nonneg | apply lw62_sq_nonneg].
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    + apply Qle_refl.
    + apply lw62_sq_nonneg.
    + apply (Qle_trans _ ((1 # 1)
                * (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)))%Q).
      * rewrite Qmult_1_l. apply Qle_refl.
      * apply Qmult_le_compat_r.
        -- apply (Qle_trans _ (((24 # 1) * q_pow (30 # 1) (Datatypes.S n))
                               * ((1 # 24) * q_pow (1 # 30) (Datatypes.S n)))%Q).
           ++ rewrite Hpair. apply Qle_refl.
           ++ rewrite (Qmult_comm ((1 # 24) * q_pow (1 # 30) (Datatypes.S n)
                                  ) (q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n))))).
              apply Qmult_le_compat_r.
              ** exact (QleT'_to_Qle _ _ Hgeo).
              ** apply lw95_mul0.
                 --- unfold Qle. cbn [Qnum Qden]. lia.
                 --- apply lw95_qpow_nonneg. unfold Qle. cbn [Qnum Qden]. lia.
        -- apply lw62_sq_nonneg.
Qed.

(* One-step unfolding (definitional), keeping the statement-face syntactic form stable. *)
Lemma lw62_abssum_S : forall (B : Q) (n : nat),
  leibsep_abssum B (Datatypes.S n)
  == leibsep_abssum B n
     + q_pow B (2 * Datatypes.S n) / q_fact (2 * Datatypes.S n)%nat.
Proof. intros B n. reflexivity. Qed.

(* Nonnegativity of the sum (even-power terms are nonnegative). *)
Lemma lw62_abssum_nonneg : forall (B : Q) (n : nat),
  Qle 0 (leibsep_abssum B n).
Proof.
  intros B n. induction n as [|n IHn].
  - compute. intro Hc. discriminate Hc.
  - rewrite (lw62_abssum_S B n).
    pose proof (QleT'_to_Qle _ _ (lw62_qdiv_nonneg
                    (q_pow B (2 * Datatypes.S n)) (q_fact (2 * Datatypes.S n))
                    (lw62_qpow_even_nonneg B (Datatypes.S n))
                    (QltT_to_Qlt _ _ (q_fact_pos (2 * Datatypes.S n))))) as Hterm.
    lra.
Qed.

(* Adjacent monotonicity: the term added to the sum is nonnegative. *)
Lemma lw62_abssum_step_mono : forall (B : Q) (k : nat),
  QleT' (leibsep_abssum B k) (leibsep_abssum B (Datatypes.S k)).
Proof.
  intros B k. apply Qle_to_QleT'.
  rewrite (lw62_abssum_S B k).
  pose proof (QleT'_to_Qle _ _ (lw62_qdiv_nonneg
                  (q_pow B (2 * Datatypes.S k)) (q_fact (2 * Datatypes.S k))
                  (lw62_qpow_even_nonneg B (Datatypes.S k))
                  (QltT_to_Qlt _ _ (q_fact_pos (2 * Datatypes.S k))))) as Hterm.
  lra.
Qed.

(* Index monotonicity: a smaller start does not decrease the sum. *)
Lemma lw62_abssum_mono : forall (B : Q) (n m : nat),
  (n <= m)%nat -> QleT' (leibsep_abssum B n) (leibsep_abssum B m).
Proof.
  intros B n m Hle. induction m as [|m IHm].
  - assert (Hn : n = 0%nat) by lia. subst n. apply qleT'_refl.
  - destruct (Nat.eq_dec n (Datatypes.S m)) as [Heq|Hne].
    + rewrite Heq. apply qleT'_refl.
    + assert (Hnm : (n <= m)%nat) by lia.
      apply (qleT'_trans _ (leibsep_abssum B m)).
      * exact (IHm Hnm).
      * apply lw62_abssum_step_mono.
Qed.

(* Shift induction: abssum B (n+2) does not exceed 1 + B^2/2 + (B^4/24) times the geometric partial sum. *)
Lemma lw62_abssum_shift : forall (B : Q) (n : nat),
  QleT' (leibsep_abssum B (Datatypes.S (Datatypes.S n)))
        ((1 + B * B * (1 # 2)
          + B * B * B * B * (1 # 24)
            * lw62_rsum (B * B * (1 # 30)) n)%Q).
Proof.
  intros B n. induction n as [|n IHn].
  - assert (HL : leibsep_abssum B (Datatypes.S (Datatypes.S 0))%nat
               == (1 + B * B * (1 # 2) + B * B * B * B * (1 # 24))%Q).
    { cbn [leibsep_abssum q_pow q_fact]. unfold Qdiv. cbn. ring. }
    apply Qle_to_QleT'.
    rewrite HL.
    change (lw62_rsum (B * B * (1 # 30)) 0) with 1%Q.
    lra.
  - apply Qle_to_QleT'.
    rewrite (lw62_abssum_S B (Datatypes.S (Datatypes.S n))).
    apply (Qle_trans
             _ ((1 + B * B * (1 # 2)
                 + B * B * B * B * (1 # 24)
                   * lw62_rsum (B * B * (1 # 30)) n
                 + (B * B * B * B * (1 # 24)
                    * q_pow (B * B * (1 # 30)) (Datatypes.S n)))%Q)).
    + apply Qplus_le_compat.
      * exact (QleT'_to_Qle _ _ IHn).
      * exact (lw62_item_dom B n).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. cbn [lw62_rsum]. ring.
Qed.

(* ---------- Constant envelope (geometric-domination exit piece) ---------- *)

Lemma lw62_abssum_env : forall (B : Q) (n : nat),
  QleT' (Qabs B) ((11 # 3)%Q) ->
  QleT' (leibsep_abssum B n) ((1 + (121 # 18) + (73205 # 5364))%Q).
Proof.
  intros B n HB.
  apply (qleT'_trans _ (leibsep_abssum B (Datatypes.S (Datatypes.S n)))).
  - apply lw62_abssum_mono. lia.
  - apply (qleT'_trans _ ((1 + B * B * (1 # 2)
            + B * B * B * B * (1 # 24)
              * lw62_rsum (B * B * (1 # 30)) n)%Q)).
    + apply lw62_abssum_shift.
    + apply Qle_to_QleT'.
      assert (HB2 : Qle (B * B) ((121 # 9))%Q).
      { apply (Qle_trans _ (Qabs B * Qabs B)%Q).
        - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. rewrite <- Qabs_Qmult.
          symmetry. apply Qabs_pos. apply lw62_sq_nonneg.
        - apply (lw95_mul_le_compat (Qabs B) (11 # 3) (Qabs B) (11 # 3));
            [apply Qabs_nonneg | exact (QleT'_to_Qle _ _ HB)
            | apply Qabs_nonneg | exact (QleT'_to_Qle _ _ HB)]. }
      assert (HB4 : Qle (B * B * B * B) ((14641 # 81))%Q).
      { apply (Qle_trans _ ((121 # 9) * (121 # 9))%Q).
        - apply (Qle_trans _ ((B * B) * (B * B))%Q).
          + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
          + apply (lw95_mul_le_compat (B * B) (121 # 9) (B * B) (121 # 9));
              [apply lw62_sq_nonneg | exact HB2 | apply lw62_sq_nonneg | exact HB2].
        - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
      assert (Hr149 : Qle (lw62_rsum (B * B * (1 # 30)) n) ((270 # 149))%Q).
      { assert (Hte : Qle (lw62_rsum (B * B * (1 # 30)) n
                           * (1 - B * B * (1 # 30)))%Q 1%Q).
        { rewrite (lw62_rsum_tele (B * B * (1 # 30)) n).
          assert (Hp : Qle 0 (q_pow (B * B * (1 # 30)) (Datatypes.S n))).
          { apply lw95_qpow_nonneg. apply lw95_mul0;
              [apply lw62_sq_nonneg | apply Qlt_le_weak; apply lw62_qinv30_pos]. }
          lra. }
        assert (H1m : Qle ((149 # 270)) (1 - B * B * (1 # 30))%Q).
        { assert (Hb30 : Qle (B * B * (1 # 30)) ((121 # 270))%Q).
          { apply (Qle_trans _ ((121 # 9) * (1 # 30))%Q).
            - apply (lw95_mul_le_compat (B * B) (121 # 9) (1 # 30) (1 # 30));
                [apply lw62_sq_nonneg | exact HB2
                | apply Qlt_le_weak; apply lw62_qinv30_pos | apply Qle_refl].
            - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
          lra. }
        assert (Hrs : Qle (lw62_rsum (B * B * (1 # 30)) n * (149 # 270))%Q 1%Q).
        { apply (Qle_trans _ (lw62_rsum (B * B * (1 # 30)) n
                                * (1 - B * B * (1 # 30)))%Q).
          - rewrite (Qmult_comm (lw62_rsum (B * B * (1 # 30)) n) (149 # 270)),
                    (Qmult_comm (lw62_rsum (B * B * (1 # 30)) n)
                                (1 - B * B * (1 # 30))).
            apply Qmult_le_compat_r.
            + exact H1m.
            + apply lw62_rsum_nonneg. apply lw95_mul0;
                [apply lw62_sq_nonneg | apply Qlt_le_weak; apply lw62_qinv30_pos].
          - exact Hte. }
        lra. }
      assert (H2 : Qle (B * B * (1 # 2)) ((121 # 18))%Q).
      { apply (Qle_trans _ ((121 # 9) * (1 # 2))%Q).
        - apply (lw95_mul_le_compat (B * B) (121 # 9) (1 # 2) (1 # 2));
            [apply lw62_sq_nonneg | exact HB2 | apply Qlt_le_weak; compute; reflexivity
            | apply Qle_refl].
        - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
      assert (H4r : Qle (B * B * B * B * (1 # 24)
                         * lw62_rsum (B * B * (1 # 30)) n) ((73205 # 5364))%Q).
      { apply (Qle_trans _ ((14641 # 81) * (1 # 24) * (270 # 149))%Q).
        - apply (lw95_mul_le_compat
                   (B * B * B * B * (1 # 24))
                   ((14641 # 81) * (1 # 24))
                   (lw62_rsum (B * B * (1 # 30)) n) (270 # 149)).
          + apply lw95_mul0.
            * apply (Qle_trans _ ((B * B) * (B * B))%Q).
              -- apply lw95_mul0; [apply lw62_sq_nonneg | apply lw62_sq_nonneg].
              -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
            * apply Qlt_le_weak; compute; reflexivity.
          + apply (lw95_mul_le_compat (B * B * B * B) (14641 # 81) (1 # 24) (1 # 24)).
            * apply (Qle_trans _ ((B * B) * (B * B))%Q).
              -- apply lw62_sq_nonneg.
              -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
            * exact HB4.
            * apply Qlt_le_weak; compute; reflexivity.
            * apply Qle_refl.
          + apply lw62_rsum_nonneg. apply lw95_mul0;
              [apply lw62_sq_nonneg | apply Qlt_le_weak; apply lw62_qinv30_pos].
          + exact Hr149.
        - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring. }
      apply Qplus_le_compat.
      * apply Qplus_le_compat.
        -- apply Qle_refl.
        -- exact H2.
      * exact H4r.
Qed.

(* ---------- Cosine face ---------- *)

(* Termwise domination: odd-power terms of B are dominated by the same-power terms of |B| (sign free). *)
Lemma lw62_cos_term_dom : forall (B : Q) (m : nat),
  Qle (q_pow B (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m))%nat)%Q
      (q_pow (Qabs B) (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m))%nat)%Q.
Proof.
  intros B m. unfold Qdiv.
  apply Qmult_le_compat_r.
  - apply QleT'_to_Qle.
    apply (qleT'_trans _ (Qabs (q_pow B (Datatypes.S (2 * m))))).
    + apply leibsep_abs_ge_self.
    + apply qeq_leT'. apply qeq_imp_qeqT. apply lw62_qpow_abs.
  - apply Qlt_le_weak. apply Qinv_lt_0_compat. apply QltT_to_Qlt. apply q_fact_pos.
Qed.

(* Sign-free domination of the cosine sum: the cos sum B n does not exceed the cos sum |B| n. *)
Lemma lw62_abssum_cos_dom : forall (B : Q) (n : nat),
  Qle (leibsep_abssum_cos B n) (leibsep_abssum_cos (Qabs B) n).
Proof.
  intros B n. induction n as [|n IHn].
  - simpl leibsep_abssum_cos. apply Qle_refl.
  - simpl leibsep_abssum_cos.
    apply Qplus_le_compat.
    + exact IHn.
    + apply lw62_cos_term_dom.
Qed.

(* Cosine-face termwise domination: abssum_cos B n does not exceed B*abssum B n (B nonnegative).
   Same-position pairing strengthens the claim (current sum + next odd-power term <= B*abssum) as the induction bridge. *)
Lemma lw62_abssum_cos_le : forall (B : Q) (n : nat),
  Qle 0 B -> Qle (leibsep_abssum_cos B n) (B * leibsep_abssum B n)%Q.
Proof.
  intros B n HB.
  assert (Haux : forall m : nat,
    Qle (leibsep_abssum_cos B m
         + q_pow B (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m))%nat)%Q
        (B * leibsep_abssum B m)%Q).
  { intro m. induction m as [|m IHm].
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. cbn [leibsep_abssum_cos leibsep_abssum q_pow q_fact].
      unfold Qdiv. cbn. ring.
    - simpl leibsep_abssum_cos.
      apply (Qle_trans _ ((B * leibsep_abssum B m
                           + q_pow B (Datatypes.S (2 * Datatypes.S m))
                             / q_fact (2 * Datatypes.S m)%nat))%Q).
      + apply Qplus_le_compat.
        * exact IHm.
        * apply (lw62_qdiv_le (q_pow B (Datatypes.S (2 * Datatypes.S m)))
                              (q_fact (Datatypes.S (2 * Datatypes.S m)))
                              (q_pow B (Datatypes.S (2 * Datatypes.S m)))
                              (q_fact (2 * Datatypes.S m))).
          -- apply QltT_to_Qlt. apply q_fact_pos.
          -- apply QltT_to_Qlt. apply q_fact_pos.
          -- rewrite (Qmult_comm (q_pow B (Datatypes.S (2 * Datatypes.S m)))
                                 (q_fact (2 * Datatypes.S m))),
                     (Qmult_comm (q_pow B (Datatypes.S (2 * Datatypes.S m)))
                                 (q_fact (Datatypes.S (2 * Datatypes.S m)))).
             apply Qmult_le_compat_r.
             ++ apply lw95_qfact_le. lia.
             ++ apply lw95_qpow_nonneg. exact HB.
      + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. rewrite (lw62_abssum_S B m).
        rewrite (qeqT_imp_qeq _ _ (q_pow_succ _ _)). unfold Qdiv. ring. }
  apply (Qle_trans _ (leibsep_abssum_cos B n
                      + q_pow B (Datatypes.S (2 * n)) / q_fact (Datatypes.S (2 * n))%nat)%Q).
  - apply (Qle_trans _ (leibsep_abssum_cos B n + 0)%Q).
    + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. rewrite Qplus_0_r. reflexivity.
    + apply Qplus_le_compat; [apply Qle_refl |].
      apply (QleT'_to_Qle 0 (q_pow B (Datatypes.S (2 * n))
                             / q_fact (Datatypes.S (2 * n))%nat)%Q).
      apply lw62_qdiv_nonneg.
      * apply Qle_to_QleT'. apply lw95_qpow_nonneg. exact HB.
      * apply QltT_to_Qlt. apply q_fact_pos.
  - apply Haux.
Qed.

Lemma lw62_abssum_cos_env : forall (B : Q) (n : nat),
  QleT' (Qabs B) ((11 # 3)%Q) ->
  QleT' (leibsep_abssum_cos B n)
        ((11 # 3) * (1 + (121 # 18) + (73205 # 5364)))%Q.
Proof.
  intros B n HB.
  apply (qleT'_trans _ (leibsep_abssum_cos (Qabs B) n)).
  - apply Qle_to_QleT'. apply lw62_abssum_cos_dom.
  - apply Qle_to_QleT'.
    apply (Qle_trans _ (Qabs B * leibsep_abssum (Qabs B) n)%Q).
    + apply lw62_abssum_cos_le. apply Qabs_nonneg.
    + apply (lw95_mul_le_compat (Qabs B) (11 # 3)
               (leibsep_abssum (Qabs B) n)
               (1 + (121 # 18) + (73205 # 5364))).
      * apply Qabs_nonneg.
      * exact (QleT'_to_Qle _ _ HB).
      * apply lw62_abssum_nonneg.
      * assert (Henv : QleT' (leibsep_abssum (Qabs B) n)
                         (1 + (121 # 18) + (73205 # 5364))).
        { apply (lw62_abssum_env (Qabs B) n).
          apply (qleT'_trans _ (Qabs B)).
          - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_pos, Qabs_nonneg.
          - exact HB. }
        exact (QleT'_to_Qle _ _ Henv).
Qed.


Lemma lw1131_abssum_cos_nonneg : forall (B : Q) (n : nat),
  Qle 0 B -> Qle 0 (leibsep_abssum_cos B n).
Proof.
  intros B n HB. induction n as [| n IHn].
  - simpl. apply Qle_refl.
  - simpl leibsep_abssum_cos.
    apply (Qle_trans 0 (leibsep_abssum_cos B n)
             (leibsep_abssum_cos B n
              + B * q_pow B (n + (n + 0))
                / ((Z.pos (PosDef.Pos.of_succ_nat (n + (n + 0))) # 1)
                   * q_fact (n + (n + 0))))%Q); [exact IHn |].
    apply (Qle_trans (leibsep_abssum_cos B n)
             (leibsep_abssum_cos B n + 0)%Q
             (leibsep_abssum_cos B n
              + B * q_pow B (n + (n + 0))
                / ((Z.pos (PosDef.Pos.of_succ_nat (n + (n + 0))) # 1)
                   * q_fact (n + (n + 0))))%Q).
    * rewrite Qplus_0_r. apply Qle_refl.
    * apply (Qplus_le_compat (leibsep_abssum_cos B n) (leibsep_abssum_cos B n) 0
               (B * q_pow B (n + (n + 0))
                / ((Z.pos (PosDef.Pos.of_succ_nat (n + (n + 0))) # 1)
                   * q_fact (n + (n + 0))))%Q).
      -- apply Qle_refl.
      -- apply QleT'_to_Qle.
         apply (lw62_qdiv_nonneg _ ((Z.pos (PosDef.Pos.of_succ_nat (n + (n + 0))) # 1)
                                    * q_fact (n + (n + 0)))%Q).
         { apply Qle_to_QleT'. apply Qmult_le_0_compat.
           - exact HB.
           - apply lw95_qpow_nonneg. exact HB. }
         { apply Qmult_lt_0_compat.
           - pose proof (Pos2Z.is_pos (PosDef.Pos.of_succ_nat (n + (n + 0)))) as Hpp.
             unfold Qlt. cbn [Qnum Qden]. lia.
           - apply QltT_to_Qlt. apply q_fact_pos. }
Qed.

Lemma sin_slot_eps0 : forall (eps0 : Q) (N2 Nt : nat) (dtail : Q),
  QltT 0 eps0 -> QltT 0 dtail ->
  (forall m : nat, (N2 <= m)%nat ->
     QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) eps0) ->
  QleT' (Qabs q + eps0) ((11 # 3)%Q) ->
  (forall j : nat, (Nat.max N2 (Nat.max Nt 4) <= j)%nat ->
     QleT' (2 * q_pow tq 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q) ->
  (forall m : nat, (Nt <= m)%nat -> QleT' (tsl m) dtail) ->
  sigT (fun M2 : nat => forall m : nat, (M2 <= m)%nat ->
    QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q))
          ((eps0 * S973 + dtail + dtail)%Q)).
Proof.
  intros eps0 N2 Nt dtail Heps0 Hdt Hband HB113 HR Htail.
  destruct (pi_geom_sin_pi_zero dtail Hdt) as [N1 HN1].
  exists (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1).
  assert (HmM : (Nat.max N2 (Nat.max Nt 4)
                 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat) by apply Nat.le_max_l.
  assert (HmN1 : (N1 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat) by apply Nat.le_max_r.
  assert (HmN2 : (N2 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat).
  { apply (Nat.le_trans N2 (Nat.max N2 (Nat.max Nt 4))
             (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1));
      [apply Nat.le_max_l | exact HmM]. }
  assert (HmNt : (Nt <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat).
  { apply (Nat.le_trans Nt (Nat.max Nt 4)
             (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)).
    - apply Nat.le_max_l.
    - apply (Nat.le_trans (Nat.max Nt 4)
              (Nat.max N2 (Nat.max Nt 4))
              (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)).
      + apply Nat.le_max_r.
      + exact HmM. }
  pose proof (Hband (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) HmN2) as Hbx2.
  intros m Hm.
  assert (HB0 : QleT' 0 (Qabs q + eps0)%Q).
  { apply (qleT'_trans 0%Q ((0 + 0)%Q) ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply Qle_to_QleT'. apply Qabs_nonneg.
      + apply lw0_QltT_le. exact Heps0. }
  assert (Hpos2 : Qlt 0 (Qabs q + eps0)%Q).
  { apply (Qlt_le_trans 0 eps0 (Qabs q + eps0)%Q).
    - exact (QltT_to_Qlt 0 eps0 Heps0).
    - apply (Qle_trans eps0 ((0 + eps0)%Q) (Qabs q + eps0)%Q).
      + rewrite Qplus_0_l. apply Qle_refl.
      + apply Qplus_le_compat; [apply Qabs_nonneg | apply Qle_refl]. }
  assert (Habsabs : Qabs (Qabs q + eps0) == (Qabs q + eps0)%Q)
    by (apply Qabs_pos; apply Qlt_le_weak; exact Hpos2).
  assert (HBq : QleT' (Qabs q) (Qabs q + eps0)%Q).
  { apply (qleT'_trans (Qabs q) ((Qabs q + 0)%Q) ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply qleT'_refl.
      + apply lw0_QltT_le. exact Heps0. }
  assert (HBx : QleT' (Qabs (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                      (Qabs q + eps0)%Q).
  { apply (qleT'_trans (Qabs (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                       (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q + q)%Q))
                       ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. ring.
    - apply (qleT'_trans
              (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q + q)%Q))
              ((Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q)
                + Qabs q)%Q)
              ((Qabs q + eps0)%Q)).
      + apply Qle_to_QleT'. apply Qabs_triangle.
      + apply (qleT'_trans
                ((Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q)
                  + Qabs q)%Q)
                ((eps0 + Qabs q)%Q)
                ((Qabs q + eps0)%Q)).
        * apply qleT'_plus_compat; [exact Hbx2 | apply qleT'_refl].
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hr2 : forall j : nat,
            (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 <= j)%nat ->
            QleT' (2 * q_pow tq 2)
                  (lw0_q_of_nat (Datatypes.S (2 * j))
                   * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q).
  { intros j Hj. apply HR. exact (Nat.le_trans _ _ _ HmM Hj). }
  assert (Hex : sigT (fun D : nat =>
              m = (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 + D)%nat)).
  { exists (m - Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat.
    rewrite Nat.add_comm. symmetry. apply Nat.sub_add. exact Hm. }
  destruct Hex as [D HD]. subst m.
  apply (qleT'_trans
          (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 + D)) q))
          (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)) q)
           + 2 * (q_pow tq (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                  / q_fact (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
          ((eps0 * S973 + dtail + dtail)%Q)).
  - exact (leibsep_sin_qp_tail_stable q (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) D Hr2).
  - apply (qleT'_trans
            (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)) q)
             + 2 * (q_pow tq (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                    / q_fact (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
            (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
             * leibsep_abssum (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
             + dtail
             + 2 * (q_pow tq (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                    / q_fact (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
            ((eps0 * S973 + dtail + dtail)%Q)).
    + apply qleT'_plus_compat.
      * apply (qleT'_trans
                (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)) q))
                (Qabs ((sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                        - sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                          (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                 + Qabs (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                           (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))))
                ((Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
                 * leibsep_abssum (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                 + dtail)%Q)).
             ** apply (qleT'_trans
                       (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)) q))
                       (Qabs ((sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                               - sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                              + sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                       ((Qabs ((sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                               - sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                         + Qabs (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                   (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))))%Q)).
                -- apply qeq_leT'. apply qeq_imp_qeqT.
                   apply Qabs_wd.
                   rewrite (lw0_sin_qp_eval (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q). ring.
                -- apply Qle_to_QleT'.
                   exact (Qabs_triangle
                           (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                            - sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                              (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                           (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                              (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))).
             ** apply Qle_to_QleT'.
                apply Qplus_le_compat.
                -- exact (QleT'_to_Qle _ _
                            (leibsep_sin_partial_lipschitz q
                               (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                               (Qabs q + eps0)%Q (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                               HB0 HBq HBx)).
                -- apply Qlt_le_weak.
                   apply (leibsep_qlt_wd2
                           (Qabs (projT1 (cauchy_real_sin real_pi_geom)
                                    (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                  - projT1 real_zero (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                           dtail
                           (Qabs (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                    (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))))
                           dtail).
                   ++ apply Qabs_wd. rewrite (qeqT_imp_qeq _ _ (real_sin_proj _ _)).
                      cbn [projT1 real_zero]. ring.
                   ++ apply Qeq_refl.
                   ++ apply QltT_to_Qlt.
                      exact (HN1 (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (NatLe_lift _ _ HmN1)).
      * apply qleT'_refl.
    + apply qleT'_plus_compat.
      * apply (qleT'_trans
                ((Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
                  * leibsep_abssum (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                  + dtail)%Q)
                (eps0 * S973 + dtail)%Q).
        -- apply qleT'_plus_compat.
           ++ apply Qle_to_QleT'.
              apply (lw95_mul_le_compat
                       (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q))
                       eps0
                       (leibsep_abssum (Qabs q + eps0)
                          (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                       S973).
              ** apply Qabs_nonneg.
              ** apply QleT'_to_Qle.
                 apply (qleT'_trans
                         (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q))
                         (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q))
                         eps0).
                 *** apply qeq_leT'. apply qeq_imp_qeqT.
                     rewrite <- (Qabs_opp (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q).
                     apply Qabs_wd. ring.
                 *** exact Hbx2.
              ** apply lw62_abssum_nonneg.
              ** apply QleT'_to_Qle. apply lw62_abssum_env.
                 apply (qleT'_trans (Qabs (Qabs q + eps0)) (Qabs q + eps0) ((11 # 3)%Q)).
                 *** apply qeq_leT'. apply qeq_imp_qeqT. exact Habsabs.
                 *** exact HB113.
           ++ apply qleT'_refl.
        -- apply qleT'_refl.
      * apply (Htail (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) HmNt).
Qed.

Lemma cos_slot_eps0 : forall (eps0 : Q) (N2 Nt : nat) (dtail : Q),
  QltT 0 eps0 -> QltT 0 dtail ->
  (forall m : nat, (N2 <= m)%nat ->
     QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) eps0) ->
  QleT' (Qabs q + eps0) ((11 # 3)%Q) ->
  (forall j : nat, (Nat.max N2 (Nat.max Nt 4) <= j)%nat ->
     QleT' (2 * q_pow tq 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q) ->
  (forall m : nat, (Nt <= m)%nat -> QleT' (tcl m) dtail) ->
  sigT (fun M2 : nat => forall m : nat, (M2 <= m)%nat ->
    QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))
          ((eps0 * ((11 # 3)%Q * S973) + dtail + dtail)%Q)).
Proof.
  intros eps0 N2 Nt dtail Heps0 Hdt Hband HB113 HR Htail.
  destruct (pi_geom_cos_pi_neg_one dtail Hdt) as [N1 HN1].
  exists (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1).
  assert (HmM : (Nat.max N2 (Nat.max Nt 4)
                 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat) by apply Nat.le_max_l.
  assert (HmN1 : (N1 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat) by apply Nat.le_max_r.
  assert (HmN2 : (N2 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat).
  { apply (Nat.le_trans N2 (Nat.max N2 (Nat.max Nt 4))
             (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1));
      [apply Nat.le_max_l | exact HmM]. }
  assert (HmNt : (Nt <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat).
  { apply (Nat.le_trans Nt (Nat.max Nt 4)
             (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)).
    - apply Nat.le_max_l.
    - apply (Nat.le_trans (Nat.max Nt 4)
              (Nat.max N2 (Nat.max Nt 4))
              (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)).
      + apply Nat.le_max_r.
      + exact HmM. }
  pose proof (Hband (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) HmN2) as Hbx2.
  intros m Hm.
  assert (HB0 : QleT' 0 (Qabs q + eps0)%Q).
  { apply (qleT'_trans 0%Q ((0 + 0)%Q) ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply Qle_to_QleT'. apply Qabs_nonneg.
      + apply lw0_QltT_le. exact Heps0. }
  assert (Hpos2 : Qlt 0 (Qabs q + eps0)%Q).
  { apply (Qlt_le_trans 0 eps0 (Qabs q + eps0)%Q).
    - exact (QltT_to_Qlt 0 eps0 Heps0).
    - apply (Qle_trans eps0 ((0 + eps0)%Q) (Qabs q + eps0)%Q).
      + rewrite Qplus_0_l. apply Qle_refl.
      + apply Qplus_le_compat; [apply Qabs_nonneg | apply Qle_refl]. }
  assert (Habsabs : Qabs (Qabs q + eps0) == (Qabs q + eps0)%Q)
    by (apply Qabs_pos; apply Qlt_le_weak; exact Hpos2).
  assert (HBq : QleT' (Qabs q) (Qabs q + eps0)%Q).
  { apply (qleT'_trans (Qabs q) ((Qabs q + 0)%Q) ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply qleT'_refl.
      + apply lw0_QltT_le. exact Heps0. }
  assert (HBx : QleT' (Qabs (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                      (Qabs q + eps0)%Q).
  { apply (qleT'_trans (Qabs (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                       (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q + q)%Q))
                       ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. ring.
    - apply (qleT'_trans
              (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q + q)%Q))
              ((Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q)
                + Qabs q)%Q)
              ((Qabs q + eps0)%Q)).
      + apply Qle_to_QleT'. apply Qabs_triangle.
      + apply (qleT'_trans
                ((Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q)
                  + Qabs q)%Q)
                ((eps0 + Qabs q)%Q)
                ((Qabs q + eps0)%Q)).
        * apply qleT'_plus_compat; [exact Hbx2 | apply qleT'_refl].
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hr2 : forall j : nat,
            (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 <= j)%nat ->
            QleT' (2 * q_pow tq 2)
                  (lw0_q_of_nat (Datatypes.S (2 * j))
                   * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q).
  { intros j Hj. apply HR. exact (Nat.le_trans _ _ _ HmM Hj). }
  assert (Hex : sigT (fun D : nat =>
              m = (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 + D)%nat)).
  { exists (m - Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat.
    rewrite Nat.add_comm. symmetry. apply Nat.sub_add. exact Hm. }
  destruct Hex as [D HD]. subst m.
  apply (qleT'_trans
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 + D))) q + (1 # 1)%Q))
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))) q + (1 # 1)%Q)
           + 2 * (q_pow tq (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                  / q_fact (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
          ((eps0 * ((11 # 3)%Q * S973) + dtail + dtail)%Q)).
  - exact (leibsep_cos_qp_deriv_tail_stable q (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) D Hr2).
  - apply (qleT'_trans
            (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))) q + (1 # 1)%Q)
             + 2 * (q_pow tq (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                    / q_fact (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
            (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
             * leibsep_abssum_cos (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
             + dtail
             + 2 * (q_pow tq (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                    / q_fact (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
            ((eps0 * ((11 # 3)%Q * S973) + dtail + dtail)%Q)).
    + apply qleT'_plus_compat.
      * apply (qleT'_trans
                (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))) q + (1 # 1)%Q))
                (Qabs ((cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                        - cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                          (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                 + Qabs (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                           (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                         + (1 # 1)%Q))
                ((Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
                 * leibsep_abssum_cos (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                 + dtail)%Q)).
             ** apply (qleT'_trans
                       (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))) q + (1 # 1)%Q))
                       (Qabs ((cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                               - cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                              + (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                   (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                                 + (1 # 1)%Q))%Q)
                       ((Qabs ((cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                               - cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                         + Qabs (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                   (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                                 + (1 # 1)%Q))%Q)).
                -- apply qeq_leT'. apply qeq_imp_qeqT.
                   apply Qabs_wd.
                   rewrite (lw0_sin_qp_deriv_eval (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q). ring.
                -- apply Qle_to_QleT'.
                   exact (Qabs_triangle
                           (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                            - cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                              (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                           (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                              (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                            + (1 # 1)%Q)).
             ** apply Qle_to_QleT'.
                apply Qplus_le_compat.
                -- exact (QleT'_to_Qle _ _
                            (leibsep_cos_partial_lipschitz q
                               (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                               (Qabs q + eps0)%Q (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                               HB0 HBq HBx)).
                -- apply Qlt_le_weak.
                   apply (leibsep_qlt_wd2
                           (Qabs (projT1 (cauchy_real_cos real_pi_geom)
                                    (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                  - projT1 (real_const (-1)%Q) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                           dtail
                           (Qabs (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                    (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                                  + (1 # 1)%Q))
                           dtail).
                   ++ apply Qabs_wd. rewrite (qeqT_imp_qeq _ _ (real_cos_proj _ _)). rewrite (qeqT_imp_qeq _ _ (real_const_proj _ _)). ring.
                   ++ apply Qeq_refl.
                   ++ apply QltT_to_Qlt.
                      exact (HN1 (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (NatLe_lift _ _ HmN1)).
      * apply qleT'_refl.
    + apply qleT'_plus_compat.
      * apply (qleT'_trans
                ((Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
                  * leibsep_abssum_cos (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                  + dtail)%Q)
                (eps0 * ((11 # 3)%Q * S973) + dtail)%Q).
        -- apply qleT'_plus_compat.
           ++ apply Qle_to_QleT'.
              apply (lw95_mul_le_compat
                       (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q))
                       eps0
                       (leibsep_abssum_cos (Qabs q + eps0)
                          (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                       ((11 # 3)%Q * S973)).
              ** apply Qabs_nonneg.
              ** apply QleT'_to_Qle.
                 apply (qleT'_trans
                         (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q))
                         (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q))
                         eps0).
                 *** apply qeq_leT'. apply qeq_imp_qeqT.
                     rewrite <- (Qabs_opp (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q).
                     apply Qabs_wd. ring.
                 *** exact Hbx2.
              ** apply lw1131_abssum_cos_nonneg.
                 exact (QleT'_to_Qle _ _ HB0).
              ** apply QleT'_to_Qle. apply lw62_abssum_cos_env.
                 apply (qleT'_trans (Qabs (Qabs q + eps0)) (Qabs q + eps0) ((11 # 3)%Q)).
                 *** apply qeq_leT'. apply qeq_imp_qeqT. exact Habsabs.
                 *** exact HB113.
           ++ apply qleT'_refl.
        -- apply qleT'_refl.
      * apply (Htail (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) HmNt).
Qed.


Lemma caps_scaled : forall (eps0 : Q) (N0 Nv : nat),
  QltT 0 eps0 ->
  QleT' eps0 ((1 # 3)%Q) ->
  (forall n : nat, NatLe N0 n ->
     QltT eps0 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)%Q) ->
  (forall n : nat, (Nv <= n)%nat -> QltT (lw0m_e n) (eps0 * (1 # 4))%Q) ->
  leibsep_gate_open q (Nat.max Nv 1) (eps0 * (1 # 8))%Q = false ->
  sigT (fun s : Q => sigT (fun t : Q => sigT (fun M0 : nat =>
    And (forall m : nat, (M0 <= m)%nat ->
           QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s)
        (And (forall m : nat, (M0 <= m)%nat ->
               QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t)
        (And (QleT' 0 s)
             (And (QleT' 0 t)
                  (And (QleT' s (eps0 * (S973 + (1 # 4))%Q)%Q)
                       (QleT' t (eps0 * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q)))))))).
Proof.
  intros eps0 N0 Nv Heps0 HE13 HN0 HNv Hgate.
  assert (HNw1 : (1 <= Nat.max Nv 1)%nat) by lia.
  assert (Hc8ltT : QltT 0 (eps0 * (1 # 8))%Q).
  { apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat eps0 (1 # 8)%Q).
    - apply QltT_to_Qlt. exact Heps0.
    - compute. reflexivity. }
  assert (Htq0 : QleT' 0 tq).
  { apply Qle_to_QleT'. apply Qabs_nonneg. }
  assert (Hc113 : QleT' (Qabs q) ((11 # 3)%Q)).
  { apply (qleT'_trans (Qabs q) (Qabs q + eps0) ((11 # 3)%Q)).
    - apply (qleT'_trans (Qabs q) (Qabs q + 0)%Q (Qabs q + eps0)%Q).
      + apply (qeq_leT' (Qabs q) (Qabs q + 0)%Q). apply qeq_imp_qeqT. ring.
      + apply qleT'_plus_compat; [apply qleT'_refl | apply lw0_QltT_le; exact Heps0].
    - pose proof (leibsep_shore_q_le_ten_thirds q eps0 N0 Nv Heps0 HN0 HNv Hgate) as Hq103.
      pose proof (leibsep_shore_q_pos q eps0 N0 Nv Heps0 HN0 HNv Hgate) as Hq.
      assert (Hqa : (Qabs q)%Q == q).
      { apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hq. }
      assert (HB113 : QleT' (Qabs q + eps0) ((11 # 3)%Q)).
      { apply (qleT'_trans (Qabs q + eps0) (q + eps0) ((11 # 3)%Q)).
        - apply (qleT'_plus_compat (Qabs q) q eps0 eps0).
          + apply (qeq_leT' (Qabs q) q). apply qeq_imp_qeqT. exact Hqa.
          + apply qleT'_refl.
        - apply (qleT'_trans (q + eps0) ((10 # 3)%Q + (1 # 3)%Q) ((11 # 3)%Q)).
          + apply qleT'_plus_compat; [exact Hq103 | exact HE13].
          + apply qeq_leT'. apply qeq_imp_qeqT. ring. }
      exact HB113. }
  destruct (leibsep_closedband_of_gate_false q (Nat.max Nv 1)
             (eps0 * (1 # 8))%Q (eps0 * (1 # 8))%Q (eps0 * (1 # 8))%Q
             HNw1 Hgate Hc8ltT Hc8ltT) as [N2 HN2].
  pose proof (leibsep_shore_W_le (lw0m_e (Nat.max Nv 1)) eps0
              (HNv (Nat.max Nv 1) (Nat.le_max_l Nv 1))) as HWle.
  assert (HbandE : forall m : nat, (N2 <= m)%nat ->
            QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) eps0).
  { intros m Hm.
    exact (qleT'_trans _ _ _ (HN2 m (NatLe_lift N2 m Hm)) HWle). }
  pose proof (leibsep_shore_q_le_ten_thirds q eps0 N0 Nv Heps0 HN0 HNv Hgate) as Hq103.
  pose proof (leibsep_shore_q_pos q eps0 N0 Nv Heps0 HN0 HNv Hgate) as Hq.
  assert (HB113 : QleT' (Qabs q + eps0) ((11 # 3)%Q)).
  { assert (Hqa : (Qabs q)%Q == q).
    { apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hq. }
    apply (qleT'_trans (Qabs q + eps0) (q + eps0) ((11 # 3)%Q)).
    - apply (qleT'_plus_compat (Qabs q) q eps0 eps0).
      + apply (qeq_leT' (Qabs q) q). apply qeq_imp_qeqT. exact Hqa.
      + apply qleT'_refl.
    - apply (qleT'_trans (q + eps0) ((10 # 3)%Q + (1 # 3)%Q) ((11 # 3)%Q)).
      + apply qleT'_plus_compat; [exact Hq103 | exact HE13].
      + apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hab4 : QleT' (Qabs q) (lw0_q_of_nat 4)).
  { assert (Habsq : Qabs q == q).
    { apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hq. }
    apply (qleT'_trans (Qabs q) q (lw0_q_of_nat 4)).
    - apply qeq_leT'. apply qeq_imp_qeqT. exact Habsq.
    - apply (qleT'_trans q (10 / 3)%Q (lw0_q_of_nat 4)).
      + exact Hq103.
      + change (lw0_q_of_nat 4) with (4 # 1)%Q.
        apply Qle_to_QleT'. compute. discriminate. }
  assert (Heps16 : QltT 0 (eps0 * (1 # 16))%Q).
  { apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat eps0 (1 # 16)%Q).
    - apply QltT_to_Qlt. exact Heps0.
    - compute. reflexivity. }
  destruct (lw0_pitB_conv_t_vanish tq (eps0 * (1 # 16))%Q Htq0 Heps16) as [Msin [Hbnd Hvan]].
  assert (HtaillS : forall m : nat, (Msin <= m)%nat -> QleT' (tsl m) (eps0 * (1 # 8))%Q).
  { intros m Hm. specialize (Hvan m Hm). unfold tsl.
    apply Qle_to_QleT'.
    apply (leibsep_qle_wd2 (2 * (q_pow tq (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m)))%Q)
                           (2 * (eps0 * (1 # 16))%Q)%Q
                           (2 * (q_pow tq (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m)))%Q)
                           (eps0 * (1 # 8))%Q).
    - apply Qeq_refl.
    - ring.
    - rewrite (Qmult_comm 2 (q_pow tq (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m)))%Q).
      rewrite (Qmult_comm 2 (eps0 * (1 # 16))%Q).
      apply Qmult_le_compat_r.
      + apply Qlt_le_weak. apply QltT_to_Qlt. exact Hvan.
      + unfold Qle. cbn [Qnum Qden]. lia. }
  assert (HtaillC : forall m : nat, (Datatypes.S Msin <= m)%nat ->
            QleT' (tcl m) (eps0 * (1 # 8))%Q).
  { intros m Hm. destruct m as [| j]. { exfalso. lia. }
    assert (Hj : (Msin <= j)%nat) by lia.
    specialize (Hvan j Hj).
    unfold tcl.
    replace (2 * Datatypes.S j)%nat
      with (Datatypes.S (Datatypes.S (2 * j)))%nat by lia.
    assert (E1 : (q_pow tq (Datatypes.S (Datatypes.S (2 * j)))
                  / q_fact (Datatypes.S (Datatypes.S (2 * j))))%Q
                 == ((q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))
                     * (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)))%Q).
    { rewrite (qeqT_imp_qeq _ _ (q_pow_succ tq (Datatypes.S (2 * j)))).
      rewrite (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S (2 * j)))).
      unfold Qdiv.
      rewrite Qinv_mult_distr.
      ring.
      all: try (apply Qlt_not_eq; apply QltT_to_Qlt; apply q_fact_pos). }
    assert (HpowN : forall n : nat, Qle 0 (q_pow tq n)).
    { intro n. induction n as [| n IHn].
      - cbn [q_pow]. unfold Qle. cbn [Qnum Qden]. lia.
      - rewrite (qeqT_imp_qeq _ _ (q_pow_succ tq n)). apply Qmult_le_0_compat.
        + exact (QleT'_to_Qle _ _ Htq0).
        + exact IHn. }
    assert (Hd1 : Qle (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)) (1 # 1)%Q).
    { apply (lw62_qdiv_le tq (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1) (1 # 1) (1 # 1)).
      - unfold Qlt. cbn [Qnum Qden]. lia.
      - unfold Qlt. cbn [Qnum Qden]. lia.
      - rewrite Qmult_1_r, Qmult_1_l.
        apply (Qle_trans _ (lw0_q_of_nat (Datatypes.S Msin))).
        + exact (QleT'_to_Qle _ _ Hbnd).
        + unfold lw0_q_of_nat, Qle. cbn [Qnum Qden]. lia. }
    assert (HXd : Qle 0 (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))).
    { apply QleT'_to_Qle.
      apply (lw62_qdiv_nonneg (q_pow tq (Datatypes.S (2 * j))) (q_fact (Datatypes.S (2 * j)))).
      - apply Qle_to_QleT'. apply HpowN.
      - apply QltT_to_Qlt. apply q_fact_pos. }
    assert (HX1 : Qle ((tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1))
                       * (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j))))%Q
                      (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))%Q).
    { apply (Qle_trans _ ((1 # 1)%Q
                           * (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))%Q)%Q).
      - apply Qmult_le_compat_r.
        + exact Hd1.
        + exact HXd.
      - rewrite Qmult_1_l. apply Qle_refl. }
    apply Qle_to_QleT'.
    rewrite E1.
    apply Qlt_le_weak.
    assert (Heq8 : (eps0 * (1 # 8))%Q == (eps0 * (1 # 16))%Q * (2 # 1)) by ring.
    rewrite Heq8.
    rewrite (Qmult_comm (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))
                        (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1))).
    rewrite (Qmult_comm 2 (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)
                           * (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j))))%Q).
    apply (Qmult_lt_compat_r (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)
                              * (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j))))%Q
                             (eps0 * (1 # 16))%Q (2 # 1)).
    - vm_compute. reflexivity.
    - apply (Qle_lt_trans _ (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))%Q).
      + exact HX1.
      + exact (QltT_to_Qlt _ _ Hvan). }
  assert (HRr : forall j : nat, (Nat.max N2 (Nat.max (Datatypes.S Msin) 4) <= j)%nat ->
            QleT' (2 * q_pow tq 2)
                  (lw0_q_of_nat (Datatypes.S (2 * j))
                   * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q).
  { intros j Hj. apply (leibsep_ratio_slot q 4 Hab4 j).
    exact (Nat.le_trans 4 (Nat.max (Datatypes.S Msin) 4) j
             (Nat.le_max_r (Datatypes.S Msin) 4)
             (Nat.le_trans (Nat.max (Datatypes.S Msin) 4)
                           (Nat.max N2 (Nat.max (Datatypes.S Msin) 4)) j
                           (Nat.le_max_r N2 (Nat.max (Datatypes.S Msin) 4)) Hj)). }
  destruct (sin_slot_eps0 eps0 N2 (Datatypes.S Msin) (eps0 * (1 # 8))%Q
              Heps0 Hc8ltT HbandE HB113 HRr
              (fun m Hm => HtaillS m
                 (Nat.le_trans Msin (Datatypes.S Msin) m
                    (Nat.le_succ_diag_r Msin) Hm))) as [M2s HM2s].
  destruct (cos_slot_eps0 eps0 N2 (Datatypes.S Msin) (eps0 * (1 # 8))%Q
              Heps0 Hc8ltT HbandE HB113 HRr HtaillC) as [M2c HM2c].
  exists (eps0 * (S973 + (1 # 4))%Q)%Q.
  exists (eps0 * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q.
  exists (Nat.max M2s M2c).
  split.
  - intros m Hm.
    apply (qleT'_trans _ (eps0 * S973 + eps0 * (1 # 8) + eps0 * (1 # 8))%Q).
    + exact (HM2s m
               (Nat.le_trans M2s (Nat.max M2s M2c) m (Nat.le_max_l M2s M2c) Hm)).
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
  - split.
    + intros m Hm.
      apply (qleT'_trans _
               (eps0 * ((11 # 3)%Q * S973) + eps0 * (1 # 8) + eps0 * (1 # 8))%Q).
      * exact (HM2c m
                 (Nat.le_trans M2c (Nat.max M2s M2c) m (Nat.le_max_r M2s M2c) Hm)).
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
    + split.
      * apply Qle_to_QleT'.
        apply (Qmult_le_0_compat eps0 (S973 + (1 # 4))%Q).
        -- apply Qlt_le_weak. apply QltT_to_Qlt. exact Heps0.
        -- lra.
      * split.
        -- apply Qle_to_QleT'.
           apply (Qmult_le_0_compat eps0 ((11 # 3)%Q * S973 + (1 # 4))%Q).
           ++ apply Qlt_le_weak. apply QltT_to_Qlt. exact Heps0.
           ++ lra.
        -- split.
           ++ apply qleT'_refl.
           ++ apply qleT'_refl.
Qed.

(* ---------- Piece 6: composite-quantity scaling closure (literal structural replica of the 960 piece 1) ---------- *)

Lemma lw1131_C_le_eps0K : forall (eps0 s t BF BFd : Q) (n : nat),
  QleT' 0 s -> QleT' 0 t ->
  QleT' (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)) BF ->
  QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)) BFd ->
  QleT' s (eps0 * (S973 + (1 # 4))%Q)%Q ->
  QleT' t (eps0 * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q ->
  QleT' (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t
         + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s
         + eps0 * (1 # 8))%Q
        (eps0 * (BF * ((11 # 3)%Q * S973 + (1 # 4)) + BFd * (S973 + (1 # 4)) + (1 # 8)))%Q.
Proof.
  intros eps0 s t BF BFd n Hs0 Ht0 HF HFd Hscap Htcap.
  apply Qle_to_QleT'.
  assert (HBF0 : Qle 0 BF).
  { apply (Qle_trans 0 (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)) BF).
    - apply Qabs_nonneg.
    - exact (QleT'_to_Qle _ _ HF). }
  assert (Hterm1 : Qle (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t)
                       (BF * (eps0 * ((11 # 3)%Q * S973 + (1 # 4)))%Q)).
  { apply (Qle_trans _ (BF * t%Q)).
    - apply (lw95_mul_le_compat
               (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)) BF t t).
      + apply Qabs_nonneg.
      + exact (QleT'_to_Qle _ _ HF).
      + exact (QleT'_to_Qle _ _ Ht0).
      + apply Qle_refl.
    - apply (lw95_mul_le_compat BF BF t (eps0 * ((11 # 3)%Q * S973 + (1 # 4)))%Q).
      + exact HBF0.
      + apply Qle_refl.
      + exact (QleT'_to_Qle _ _ Ht0).
      + exact (QleT'_to_Qle _ _ Htcap). }
  assert (HBFD0 : Qle 0 BFd).
  { apply (Qle_trans 0 (Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)) BFd).
    - apply Qabs_nonneg.
    - exact (QleT'_to_Qle _ _ HFd). }
  assert (Hterm2 : Qle (Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s)
                       (BFd * (eps0 * (S973 + (1 # 4)))%Q)).
  { apply (Qle_trans _ (BFd * s%Q)).
    - apply (lw95_mul_le_compat
               (Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)) BFd s s).
      + apply Qabs_nonneg.
      + exact (QleT'_to_Qle _ _ HFd).
      + exact (QleT'_to_Qle _ _ Hs0).
      + apply Qle_refl.
    - apply (lw95_mul_le_compat BFd BFd s (eps0 * (S973 + (1 # 4)))%Q).
      + exact HBFD0.
      + apply Qle_refl.
      + exact (QleT'_to_Qle _ _ Hs0).
      + exact (QleT'_to_Qle _ _ Hscap). }
  assert (Hring : (BF * (eps0 * ((11 # 3)%Q * S973 + (1 # 4)))%Q
                   + BFd * (eps0 * (S973 + (1 # 4)))%Q + eps0 * (1 # 8))%Q
                  == (eps0 * (BF * ((11 # 3)%Q * S973 + (1 # 4))
                              + BFd * (S973 + (1 # 4)) + (1 # 8)))%Q) by ring.
  apply (Qle_trans _ (BF * (eps0 * ((11 # 3)%Q * S973 + (1 # 4)))%Q
                      + BFd * (eps0 * (S973 + (1 # 4)))%Q + eps0 * (1 # 8))%Q).
  - apply Qplus_le_compat.
    + apply Qplus_le_compat; [exact Hterm1 | exact Hterm2].
    + apply Qle_refl.
  - rewrite Hring. apply Qle_refl.
Qed.
End TailScale.


(* ============================================================ *)
(* Final-form section: unconditional q-kernel and the pi flag      *)
(* theorem (statement faces lifted verbatim from the frozen slots).*)
(* ============================================================ *)

Lemma lw1190_div_mul_cancel : forall a b : Q, ~ b == 0 -> (a / b) * b == a.
Proof.
  intros a b Hb. unfold Qdiv. field. exact Hb.
Qed.

Lemma lw1190_qmin_glb_le : forall a b c : Q, Qle c a -> Qle c b -> Qle c (Qmin a b).
Proof.
  intros a b c H1 H2.
  destruct (Q.min_spec a b) as [[_ Heq] | [_ Heq]]; rewrite Heq.
  - exact H1.
  - exact H2.
Qed.

Theorem leibsep_q_kernel :
  forall q : Q,
    sigT (fun c : Q => And (QltT 0 c)
      (sigT (fun N : nat => forall m : nat, NatLe N m ->
        QltT c (Qabs ((lw0m_xL m - q)%Q))))).
Proof.
  intros q.
  destruct real_pi_geom_lt_ten_thirds as [eg [Hegp [N0g HN0g]]].
  destruct real_pi_leibniz_lt_ten_thirds as [el [Help [N0l HN0l]]].
  destruct real_pi_leibniz_gt_three as [e3 [He3p [N3 HN3]]].
  pose proof (QltT_to_Qlt 0 eg Hegp) as Hegp'.
  pose proof (QltT_to_Qlt 0 el Help) as Help'.
  pose proof (QltT_to_Qlt 0 e3 He3p) as He3p'.
  set (b0 := (Z.pos (Qden q) # 1)%Q).
  set (n_sel := (lw0_n_select (10 * lw0_pi_d0_of b0) 0 + 1)%nat).
  set (BF := Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0 n_sel) n_sel) q)).
  set (BFd := Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0 n_sel) n_sel)) q)).
  set (K := (BF * ((11 # 3)%Q * S973 + (1 # 4)) + BFd * (S973 + (1 # 4)) + (1 # 8))%Q).
  assert (Hb0 : QltT 0 b0).
  { apply Qlt_to_QltT. unfold b0, Qlt. cbn. reflexivity. }
  assert (HBF0 : Qle 0 BF) by (apply Qabs_nonneg).
  assert (HBFd0 : Qle 0 BFd) by (apply Qabs_nonneg).
  assert (Hns2 : (2 <= n_sel)%nat) by (unfold n_sel, lw0_n_select; lia).
  assert (HK1 : Qle (1 # 8) K).
  { unfold K. assert (Hc1 : Qle 0 ((11 # 3)%Q * S973 + (1 # 4))%Q).
    { assert (Hp : Qlt 0 ((11 # 3)%Q * S973 + (1 # 4))%Q)
        by (unfold S973; vm_compute; reflexivity).
      apply Qlt_le_weak. exact Hp. }
    assert (Hc2 : Qle 0 (S973 + (1 # 4))%Q).
    { assert (Hp : Qlt 0 (S973 + (1 # 4))%Q) by (unfold S973; vm_compute; reflexivity).
      apply Qlt_le_weak. exact Hp. }
    unfold S973.
    assert (Hp1 : Qle 0 (BF * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q).
    { apply Qmult_le_0_compat; assumption. }
    assert (Hp2 : Qle 0 (BFd * (S973 + (1 # 4))%Q)%Q).
    { apply Qmult_le_0_compat; [exact HBFd0 | exact Hc2]. }
    apply (Qle_trans (1 # 8)
             ((1 # 8)%Q + (BF * ((11 # 3)%Q * S973 + (1 # 4))
                           + BFd * (S973 + (1 # 4)))%Q)%Q K).
    - apply QleT'_to_Qle.
      apply (qleT'_plus_nonneg_rT (1 # 8)%Q
               (BF * ((11 # 3)%Q * S973 + (1 # 4)) + BFd * (S973 + (1 # 4)))%Q).
      apply Qle_to_QleT'.
      apply (Qplus_le_compat 0%Q (BF * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q 0%Q
               (BFd * (S973 + (1 # 4))%Q)%Q).
      + exact Hp1.
      + exact Hp2.
    - unfold K. apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (HKpos : Qlt 0 K).
  { apply (Qlt_le_trans 0 (1 # 8) K).
    - vm_compute. reflexivity.
    - exact HK1. }
  assert (HK0 : Qle 0 K) by (apply Qlt_le_weak; exact HKpos).
  assert (Hinv : Qle 0 ((1 # 2)%Q / K)).
  { apply Qlt_le_weak. apply (Qmult_lt_0_compat (1 # 2) (/ K)).
    - vm_compute. reflexivity.
    - apply Qinv_lt_0_compat. exact HKpos. }
  pose (eps1 := Qmin eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K)))).
  assert (Hep1lt : Qlt 0 eps1).
  { apply (Q.min_glb_lt _ _ 0); [exact Hegp' |].
    apply (Q.min_glb_lt _ _ 0); [exact Help' |].
    apply (Q.min_glb_lt _ _ 0).
    - vm_compute. reflexivity.
    - apply (Qmult_lt_0_compat (1 # 2) (/ K)).
      + vm_compute. reflexivity.
      + apply Qinv_lt_0_compat. exact HKpos. }
  assert (Hep1eg : Qle eps1 eg).
  { apply (Q.min_glb_l eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) eps1).
    apply Qle_refl. }
  assert (Hep1el : Qle eps1 el).
  { apply (Qle_trans _ (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) _).
    - apply (Q.min_glb_r eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) eps1).
      apply Qle_refl.
    - apply (Q.min_glb_l el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))
                    (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K)))).
      apply Qle_refl. }
  assert (Hep1e3 : Qle eps1 (1 # 3)%Q).
  { apply (Qle_trans _ (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) _).
    - apply (Q.min_glb_r eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) eps1).
      apply Qle_refl.
    - apply (Qle_trans _ (Qmin (1 # 3)%Q ((1 # 2)%Q / K)) _).
      + apply (Q.min_glb_r el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))
                      (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K)))).
        apply Qle_refl.
      + apply (Q.min_glb_l (1 # 3)%Q ((1 # 2)%Q / K)
                    (Qmin (1 # 3)%Q ((1 # 2)%Q / K))).
        apply Qle_refl. }
  assert (Hep1inv : Qle eps1 ((1 # 2)%Q / K)).
  { apply (Qle_trans _ (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) _).
    - apply (Q.min_glb_r eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) eps1).
      apply Qle_refl.
    - apply (Qle_trans _ (Qmin (1 # 3)%Q ((1 # 2)%Q / K)) _).
      + apply (Q.min_glb_r el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))
                      (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K)))).
        apply Qle_refl.
      + apply (Q.min_glb_r (1 # 3)%Q ((1 # 2)%Q / K)
                    (Qmin (1 # 3)%Q ((1 # 2)%Q / K))).
        apply Qle_refl. }
  assert (Hep1q4 : QltT 0 (eps1 * (1 # 4))%Q) by (apply Qlt_to_QltT; lra).
  destruct (lw0m_vanish_pi (eps1 * (1 # 4))%Q Hep1q4) as [Nv1 HNv1].
  set (N1 := Nat.max 1 (Nat.max Nv1 (Nat.max N3 N0l))).
  assert (HN1b : (Nat.max N3 N0l <= N1)%nat)
    by (apply (Nat.le_trans (Nat.max N3 N0l) (Nat.max Nv1 (Nat.max N3 N0l)) N1);
        [apply Nat.le_max_r | apply Nat.le_max_r]).
  assert (HNN3 : (N3 <= N1)%nat)
    by (apply (Nat.le_trans N3 (Nat.max N3 N0l) N1); [apply Nat.le_max_l | exact HN1b]).
  assert (HNN0l : (N0l <= N1)%nat)
    by (apply (Nat.le_trans N0l (Nat.max N3 N0l) N1); [apply Nat.le_max_r | exact HN1b]).
  assert (HNv1N : QltT (lw0m_e N1) (eps1 * (1 # 4))%Q).
  { apply (HNv1 N1). apply (Nat.max_lub_l Nv1 (Nat.max N3 N0l)). apply Nat.le_max_r. }
  pose proof (QltT_to_Qlt _ _ HNv1N) as HNv1N'.
  assert (HN1 : (1 <= N1)%nat) by apply Nat.le_max_l.
  destruct (leibsep_gate_open q N1 (eps1 * (1 # 8))%Q) eqn:E1.
  - (* gate true: guarded kernel direct (1131 assembly true leg, verbatim) *)
    assert (Hc0 : QltT 0 (2 * (eps1 * (1 # 8)))%Q) by (apply Qlt_to_QltT; lra).
    assert (Hguard : QltT (lw0m_e N1 + 2 * (eps1 * (1 # 8))%Q)
                          (Qabs ((lw0m_xL N1 - q)%Q)))
      by (apply leibsep_gate_open_true; exact E1).
    destruct (leibsep_q_kernel_guarded q N1 (eps1 * (1 # 8))%Q HN1 Hguard) as [M HM].
    exists (2 * (eps1 * (1 # 8)))%Q. split; [exact Hc0 |].
    exists M. exact HM.
  - (* gate false: band location, Wb shrink, second gate split, carrier *)
    assert (Hwin : QleT' (Qabs ((lw0m_xL N1 - q)%Q))
                         (lw0m_e N1 + 2 * (eps1 * (1 # 8))%Q))
      by (apply leibsep_gate_open_false; exact E1).
    pose proof (QleT'_to_Qle _ _ Hwin) as Hwin'.
    assert (Hx3 : QltT e3 ((lw0m_xL N1 - 3)%Q)).
    { pose proof (HN3 N1 (NatLe_lift _ _ HNN3)) as H0. exact H0. }
    pose proof (QltT_to_Qlt _ _ Hx3) as Hx3'.
    assert (HxL : QltT el ((10 # 3)%Q - lw0m_xL N1)%Q).
    { pose proof (HN0l N1 (NatLe_lift _ _ HNN0l)) as H0. exact H0. }
    pose proof (QltT_to_Qlt _ _ HxL) as HxL'.
    pose proof (leibsep_qabs_le_two (lw0m_xL N1 - q)
                  (lw0m_e N1 + 2 * (eps1 * (1 # 8)))%Q Hwin') as Htwo.
    destruct Htwo as [Hshore1T Hshore2T].
    pose proof (QleT'_to_Qle _ _ Hshore1T) as Hshore1.
    pose proof (QleT'_to_Qle _ _ Hshore2T) as Hshore2.
    assert (Hq0 : Qlt 0 q) by lra.
    assert (HQ103 : Qle q (10 # 3)%Q) by lra.
    assert (HQ0t : QltT 0 q) by (apply Qlt_to_QltT; exact Hq0).
    assert (HQ103T : QleT' q (10 # 3)%Q) by (apply Qle_to_QleT'; exact HQ103).
    pose proof (leibsep_Wb01_diff_lower b0 q n_sel (lw0_QltT_le b0 Hb0) HQ0t HQ103T Hns2) as HWbd.
    assert (HWb0 : QltT 0 (lw0_Wb b0 q n_sel 0)) by (apply lw0_Wb_pos; assumption).
    pose proof (QltT_to_Qlt _ _ HWb0) as HWb0'.
    pose (WING := (q_fact n_sel * (lw0_Wb b0 q n_sel 0 * (2 # 27))%Q)%Q).
    assert (HX : Qlt 0 WING).
    { unfold WING. apply Qmult_lt_0_compat.
      - apply QltT_to_Qlt. apply q_fact_pos.
      - apply Qmult_lt_0_compat.
        + exact HWb0'.
        + vm_compute. reflexivity. }
    assert (Hinv2 : Qlt 0 (WING / (2 * K)%Q)).
    { apply (Qmult_lt_0_compat WING (/ (2 * K)%Q)).
      - exact HX.
      - apply Qinv_lt_0_compat. apply (Qlt_le_trans 0 (1 # 8) (2 * K)).
        + vm_compute. reflexivity.
        + lra. }
    pose (eps2 := Qmin eps1 (WING / (2 * K)%Q)).
    assert (Hep2lt : Qlt 0 eps2).
    { apply (Q.min_glb_lt _ _ 0); [exact Hep1lt | exact Hinv2]. }
  assert (Hep2le1 : Qle eps2 eps1).
  { apply (Q.min_glb_l eps1 (WING / (2 * K)%Q) eps2). apply Qle_refl. }
  assert (Hep2leW : Qle eps2 (WING / (2 * K)%Q)).
  { apply (Q.min_glb_r eps1 (WING / (2 * K)%Q) eps2). apply Qle_refl. }
    assert (Hep2e3 : QleT' eps2 (1 # 3)%Q).
    { apply Qle_to_QleT'. apply (Qle_trans eps2 eps1 (1 # 3)); [exact Hep2le1 | exact Hep1e3]. }
    assert (HEp2 : QltT 0 eps2) by (apply Qlt_to_QltT; exact Hep2lt).
    assert (HN0g2 : forall n : nat, NatLe N0g n ->
               QltT eps2 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)).
    { intros n Hn. apply Qlt_to_QltT. apply (Qle_lt_trans eps2 eg _).
      - apply (Qle_trans eps2 eps1 eg Hep2le1 Hep1eg).
      - apply QltT_to_Qlt. exact (HN0g n Hn). }
    assert (Hep2q4 : QltT 0 (eps2 * (1 # 4))%Q) by (apply Qlt_to_QltT; lra).
    destruct (lw0m_vanish_pi (eps2 * (1 # 4))%Q Hep2q4) as [Nv2 HNv2].
    set (N2 := Nat.max Nv2 1).
    assert (HN21 : (1 <= N2)%nat) by apply Nat.le_max_r.
    destruct (leibsep_gate_open q N2 (eps2 * (1 # 8))%Q) eqn:E2.
    + (* second gate true: same true leg at the shrunk eps2 *)
      assert (Hc0 : QltT 0 (2 * (eps2 * (1 # 8)))%Q) by (apply Qlt_to_QltT; lra).
      assert (Hguard : QltT (lw0m_e N2 + 2 * (eps2 * (1 # 8))%Q)
                            (Qabs ((lw0m_xL N2 - q)%Q)))
        by (apply leibsep_gate_open_true; exact E2).
      destruct (leibsep_q_kernel_guarded q N2 (eps2 * (1 # 8))%Q HN21 Hguard) as [M HM].
      exists (2 * (eps2 * (1 # 8)))%Q. split; [exact Hc0 |].
      exists M. exact HM.
    + (* second gate false: caps chain then the carrier black box *)
      destruct (caps_scaled q eps2 N0g Nv2 HEp2 Hep2e3 HN0g2 HNv2 E2)
        as [s [t [M0 [Hs [Ht [Hs0 [Ht0 [Hscap Htcap]]]]]]]].
      assert (HCle : QleT'
               (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0 n_sel) n_sel) q) * t
                + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0 n_sel) n_sel)) q) * s
                + eps2 * (1 # 8))%Q
               (eps2 * (BF * ((11 # 3)%Q * S973 + (1 # 4))
                         + BFd * (S973 + (1 # 4)) + (1 # 8)))%Q)
        by exact (lw1131_C_le_eps0K q eps2 s t BF BFd n_sel Hs0 Ht0
                    (qleT'_refl BF) (qleT'_refl BFd) Hscap Htcap).
      assert (Hcan : ((1 # 2)%Q / K) * K == (1 # 2)%Q)
        by (apply lw1190_div_mul_cancel; intro Hz; apply (Qlt_not_eq 0 K HKpos);
            apply Qeq_sym; exact Hz).
      assert (HK1' : QleT' (eps2 * K) (1 # 2)%Q).
      { apply Qle_to_QleT'.
        pose proof (lw95_mul_le_compat eps2 ((1 # 2)%Q / K) K K
                      (Qlt_le_weak 0 eps2 Hep2lt)
                      (Qle_trans eps2 eps1 ((1 # 2)%Q / K) Hep2le1 Hep1inv)
                      HK0 (Qle_refl K)) as Hmul.
        rewrite <- Hcan. exact Hmul. }
      assert (HtwoK : Qlt 0 (2 * K)%Q) by lra.
      assert (Hcan2 : (WING / (2 * K)%Q) * K == WING * (1 # 2)%Q)
        by (unfold Qdiv; field; intro Hz; apply (Qlt_not_eq 0 K HKpos);
            apply Qeq_sym; exact Hz).
      assert (HWle : Qle WING (q_fact n_sel * (lw0_Wb b0 q n_sel 0 - lw0_Wb b0 q n_sel 1))).
      { pose proof (QleT'_to_Qle _ _ HWbd) as HWbd'.
        unfold WING.
        rewrite (Qmult_comm (q_fact n_sel)).
        rewrite (Qmult_comm (q_fact n_sel)).
        apply (Qmult_le_compat_r (lw0_Wb b0 q n_sel 0 * (2 # 27))%Q _ (q_fact n_sel)).
        - exact HWbd'.
        - apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos. }
      assert (HP2 : QltT
               (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0 n_sel) n_sel) q) * t
                + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0 n_sel) n_sel)) q) * s
                + eps2 * (1 # 8))%Q
               (q_fact n_sel * (lw0_Wb b0 q n_sel 0 - lw0_Wb b0 q n_sel 1))).
      { apply Qlt_to_QltT. apply (Qle_lt_trans _ (eps2 * K) _).
        - exact (QleT'_to_Qle _ _ HCle).
        - pose proof (lw95_mul_le_compat eps2 (WING / (2 * K)%Q) K K
                        (Qlt_le_weak 0 eps2 Hep2lt) Hep2leW HK0 (Qle_refl K)) as Hmul2.
          rewrite Hcan2 in Hmul2.
          assert (Hhalf : Qlt (WING * (1 # 2))%Q WING) by lra.
          apply (Qlt_le_trans _ WING _).
          + apply (Qle_lt_trans _ (WING * (1 # 2))%Q _).
            * exact Hmul2.
            * exact Hhalf.
          + exact HWle. }
      assert (HP1 : QleT'
               (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0 n_sel) n_sel) q) * t
                + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0 n_sel) n_sel)) q) * s
                + eps2 * (1 # 8))%Q
               (1 # 2)%Q).
      { apply (qleT'_trans _ (eps2 * K)%Q).
        - exact HCle.
        - exact HK1'. }
      exact (leibsep_q_kernel_gate_carrier q eps2 N0g Nv2 s t M0 HEp2 HN0g2 HNv2 Hs Ht HP1 HP2).
Qed.

Theorem leibsep_pi_rational_unconditional :
  forall a b : Q,
    QltT 0 (Qabs b) ->
    sigT (fun c : Q => And (QltT 0 c)
            (real_lt (real_const c)
               (real_metric real_pi_geom (real_const (a / b))))).
Proof.
  intros a b Hb.
  destruct (leibsep_q_kernel (a / b)%Q) as [c [Hc0 [N HN]]].
  pose proof (QltT_to_Qlt _ _ Hc0) as Hc0'.
  assert (Hc8 : QltT 0 (c * (1 # 8))%Q) by (apply Qlt_to_QltT; lra).
  destruct (lw0m_vanish_pi (c * (1 # 8))%Q Hc8) as [N0 HN0].
  set (N1 := Nat.max N (Nat.max N0 1)).
  assert (HN01 : (1 <= N1)%nat)
    by (apply (Nat.le_trans 1 (Nat.max N0 1) N1); [apply Nat.le_max_r | apply Nat.le_max_r]).
  assert (HN0N1 : QltT (lw0m_e N1) (c * (1 # 8))%Q).
  { apply (HN0 N1). apply (Nat.max_lub_l N0 1). apply Nat.le_max_r. }
  pose proof (QltT_to_Qlt _ _ HN0N1) as HN0N1'.
  pose proof (QltT_to_Qlt _ _ (HN N1 (NatLe_lift _ _ (Nat.le_max_l N (Nat.max N0 1))))) as HkN1.
  apply (leibsep_pi_sep_alpha_guarded a b N1 (c * (1 # 4))%Q Hb HN01).
  + apply Qlt_to_QltT. lra.
  + apply Qlt_to_QltT. lra.
Qed.

Print Assumptions leibsep_q_kernel.
Print Assumptions leibsep_pi_rational_unconditional.

