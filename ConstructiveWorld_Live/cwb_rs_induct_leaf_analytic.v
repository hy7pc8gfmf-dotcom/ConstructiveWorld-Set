(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith PeanoNat ZArith Lia Lqa.

Require Import cwb_rs_induct_close.

(* ==================== the source constants ==================== *)

(* The source constant c0 of RosserSchoenfeldPrime_tables.lean line 14
   and the source recurrence slope of PsiRecurrence.lean line 34. *)
Definition rsil_c0 : Q := Qmake 103883 100000.
Definition rsil_slope1021 : Q := Qmake 1021 1000.

(* The exact margin of the numeric closure: the difference between c0
   and the slope pair sum 1021 / 1000 + c0 / 60.  Its positivity turns
   the numeric statement below into the strict reading of the roster name. *)
Definition rsil_margin : Q := Qmake 3097 6000000.

(* ==================== the carrier bridges ==================== *)

(* The nat order carrier zzNatLeT reads as the nat order, and the nat
   order reads back into the carrier. *)
Lemma rsil_zzNatLeT_imp_le : forall a b : nat, zzNatLeT a b -> (a <= b)%nat.
Proof.
  intros a b H.
  exact (proj1 (Nat.leb_le a b) (rsi_id_eq_true _ H)).
  (* GRADE: C *)
Qed.

Lemma rsil_zzNatLeT_of_le : forall a b : nat, (a <= b)%nat -> zzNatLeT a b.
Proof.
  intros a b H.
  exact (rsi_boolT_of (Nat.leb a b) (proj2 (Nat.leb_le a b) H)).
  (* GRADE: C *)
Qed.

(* ==================== the rational image bridges ==================== *)

(* The rational image rsi_QofN is monotone in its point; the order
   reading is carried by rsiQleT. *)
Lemma rsil_QofN_mono : forall a b : nat, (a <= b)%nat ->
  rsiQleT (rsi_QofN a) (rsi_QofN b).
Proof.
  intros a b H. apply rsi_le_imp_qleT.
  unfold rsi_QofN, Qle, Qnum, Qden. cbn.
  rewrite !Z.mul_1_r. apply Nat2Z.inj_le. exact H.
  (* GRADE: T *)
Qed.

(* Sixty times the rational image equals the image of the sixty fold.
   The equality is carried by the boolean decision: Qeq_bool decides
   the rational equality and the identity bank pins it at true.  The
   sixty fold is injected through Nat2Z.inj_mul before any
   reduction, so the point atom Z.of_nat (60 * j) never unfolds into a
   numeral fold of additions. *)
Lemma rsil_QofN_scale60 : forall j : nat,
  zzBoolT (Qeq_bool (60 * rsi_QofN j) (rsi_QofN (60 * j))).
Proof.
  intros j. unfold zzBoolT. apply rsi_boolT_of. apply Qeq_eq_bool.
  unfold rsi_QofN. cbn [rsi_QofN].
  rewrite Nat2Z.inj_mul. cbn [Z.of_nat Qmult Pos.mul].
  reflexivity.
  (* GRADE: T *)
Qed.

(* Sixty times the image of the sixtieth stays under the image of the
   point: the sixtyfold point equals the sixtyfold sixtieth plus the
   remainder, and the remainder stays below sixty. *)
Lemma rsil_scale_60 : forall k : nat,
  rsiQleT (60 * rsi_QofN (k / 60)) (rsi_QofN k).
Proof.
  intros k. apply rsi_le_imp_qleT.
  apply (Qle_trans _ (rsi_QofN (60 * (k / 60))%nat)).
  - apply rsi_qeq_imp_le.
    exact (Qeq_bool_eq _ _
             (rsi_id_eq_true _ (rsil_QofN_scale60 (k / 60)%nat))).
  - pose proof (Nat.div_mod_eq k 60) as Hd.
    pose proof (Nat.mod_upper_bound k 60 ltac:(lia)) as Hm.
    apply rsi_qleT_imp_le. apply rsil_QofN_mono. lia.
  (* GRADE: T *)
Qed.

(* ==================== the descent statement ==================== *)

(* The source descent step floor_div_sixty_lt of FiniteBridge.lean line
   30, read at the nat point grain: the sixtieth of a point from two on
   is a strictly smaller point. *)
Theorem descent_floor_div_sixty :
  forall n : nat, zzNatLeT 2 n -> zzNatLeT (S (n / 60)) n.
Proof.
  intros n Hn.
  pose proof (rsil_zzNatLeT_imp_le 2 n Hn) as Htwo.
  pose proof (Nat.div_mod_eq n 60) as Hd.
  pose proof (Nat.mod_upper_bound n 60 ltac:(lia)) as Hm.
  assert (Hle : (S (n / 60) <= n)%nat) by lia.
  exact (rsil_zzNatLeT_of_le (S (n / 60)) n Hle).
  (* GRADE: T *)
Qed.

(* ==================== the numeric closure statement ==================== *)

(* The numeric content of the source closing step at Proof.lean line 30:
   the slope pair sum stays strictly below the source constant c0.  The
   statement carries the certified rational enclosure with the exact positive
   margin, and the order decision is kernel-checked on the exact
   rationals under the bytecode machine. *)
Theorem numeric_closure_1_021_plus_c0_over_60_lt_c0 :
  rsiQleT ((rsil_slope1021 + rsil_c0 / 60 + rsil_margin)%Q) rsil_c0.
Proof. apply rsi_qleT_of. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== the certified constant relations ==================== *)

(* The constant relations of the composition below, each a certified
   rational enclosure closed by vm_compute under the bytecode machine.
   The folded constant 103883 / 6000000 equals c0 / 60 exactly, so the
   composition never touches a division. *)
Lemma rsil_sum_le_cert :
  rsiQleT ((Qmake 1021 1000 + Qmake 103883 6000000)%Q) rsil_c0.
Proof. apply rsi_qleT_of. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma rsil_c0_le_60K_cert :
  rsiQleT (rsil_c0) ((60 * Qmake 103883 6000000)%Q).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== the order composition bridges ==================== *)

(* The descent share: sixty times the descent point image dominating the
   point image bounds the descent share of c0 by the point share of the
   folded constant.  The order reading is carried by rsiQleT. *)
Lemma rsil_share_le :
  forall y x : Q, (60 * y <= x)%Q -> (0 <= y)%Q ->
  rsiQleT (y * rsil_c0) (x * Qmake 103883 6000000).
Proof.
  intros y x Hsc Hy. apply rsi_le_imp_qleT.
  pose proof (rsi_qleT_imp_le _ _ rsil_c0_le_60K_cert) as Hub.
  assert (Hk0 : (0 <= Qmake 103883 6000000)%Q).
  { unfold Qle, Qnum, Qden. cbn. lia. }
  assert (H1 : (y * rsil_c0 <= y * (60 * Qmake 103883 6000000))%Q).
  { rewrite (Qmult_comm y rsil_c0),
      (Qmult_comm y (60 * Qmake 103883 6000000)).
    apply (Qmult_le_compat_r rsil_c0 (60 * Qmake 103883 6000000) y Hub Hy). }
  assert (E1 : (y * (60 * Qmake 103883 6000000)
                == (60 * y) * Qmake 103883 6000000)%Q).
  { rewrite (Qmult_assoc y 60 (Qmake 103883 6000000)), (Qmult_comm y 60).
    reflexivity. }
  rewrite E1 in H1.
  assert (H2 : ((60 * y) * Qmake 103883 6000000
                <= x * Qmake 103883 6000000)%Q).
  { apply (Qmult_le_compat_r (60 * y) x (Qmake 103883 6000000) Hsc Hk0). }
  apply (Qle_trans _ ((60 * y) * Qmake 103883 6000000)).
  - exact H1.
  - exact H2.
  (* GRADE: T *)
Qed.

(* The composition: the window step and the descent share fold into the
   scaled slope pair sum, and the certified sum bound carries it under
   the scaled c0. *)
Lemma rsil_assemble :
  forall pn p60 x y : Q,
  (pn <= x * Qmake 1021 1000 + p60)%Q ->
  (p60 <= y * rsil_c0)%Q ->
  (y * rsil_c0 <= x * Qmake 103883 6000000)%Q ->
  ((Qmake 1021 1000 + Qmake 103883 6000000) * x <= rsil_c0 * x)%Q ->
  rsiQleT pn (x * rsil_c0).
Proof.
  intros pn p60 x y H1 H2 H3 H4. apply rsi_le_imp_qleT.
  apply (Qle_trans _ (x * Qmake 1021 1000 + p60)).
  - exact H1.
  - apply (Qle_trans _ (x * Qmake 1021 1000 + x * Qmake 103883 6000000)).
    + apply (rsi_Qplus_le_compat (x * Qmake 1021 1000)
               (x * Qmake 1021 1000) p60 (x * Qmake 103883 6000000)
               (Qle_refl _)
               (Qle_trans p60 (y * rsil_c0)
                  (x * Qmake 103883 6000000) H2 H3)).
    + apply (Qle_trans _ (x * (Qmake 1021 1000 + Qmake 103883 6000000))).
      * rewrite (Qmult_comm x (Qmake 1021 1000 + Qmake 103883 6000000)).
        rewrite (Qmult_plus_distr_l (Qmake 1021 1000)
                   (Qmake 103883 6000000) x).
        rewrite (Qmult_comm (Qmake 1021 1000) x).
        rewrite (Qmult_comm (Qmake 103883 6000000) x).
        apply Qle_refl.
      * rewrite (Qmult_comm x (Qmake 1021 1000 + Qmake 103883 6000000)).
        rewrite (Qmult_comm x rsil_c0).
        exact H4.
  (* GRADE: T *)
Qed.

(* ==================== the strong induction statement ==================== *)

(* The induction runs on a natural number measure: the measure of the
   point bounds the point, and the measure of the descent point is
   smaller along the descent, so the induction premise covers the
   descent point.  The order chain composes the certified constant
   relations with explicit rational order lemmas, so no arithmetic
   solver rides the composition. *)
Lemma rsil_ladder_measure :
  forall (base : forall m : nat, zzNatLeT 1 m -> zzNatLeT m 500000 ->
                 rsiQleT (rsi_psi_ub m) ((rsi_QofN m * rsil_c0)%Q))
         (step : forall n : nat, zzNatLeT 500000 n ->
                 rsiQleT (rsi_psi_ub n)
                    ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q))
         (measure : nat),
  forall n : nat, zzNatLeT n measure -> zzNatLeT 1 n ->
  rsiQleT (rsi_psi_ub n) ((rsi_QofN n * rsil_c0)%Q).
Proof.
  intros base step measure.
  induction measure as [| m IH]; intros n Hm Hone.
  - pose proof (rsil_zzNatLeT_imp_le n 0%nat Hm) as Hm0.
    pose proof (rsil_zzNatLeT_imp_le 1 n Hone) as Hn1. lia.
  - destruct (Nat.leb n 500000) eqn:E.
    + exact (base n Hone
               (rsil_zzNatLeT_of_le n 500000 (proj1 (Nat.leb_le n 500000) E))).
    + pose proof (proj1 (Nat.leb_gt n 500000) E) as Hnbig.
      pose proof (Nat.lt_le_incl _ _ Hnbig) as Hge500.
      pose proof (proj1 (Nat.leb_le 2 500000) eq_refl) as H2k.
      pose proof (proj1 (Nat.leb_le 60 500000) eq_refl) as H60k.
      assert (Hz2 : zzNatLeT 2 n)
        by exact (rsil_zzNatLeT_of_le 2 n
                    (Nat.le_trans 2 500000 n H2k Hge500)).
      pose proof (rsil_zzNatLeT_imp_le 2 n Hz2) as Hge2.
      pose proof (rsil_zzNatLeT_imp_le _ _
        (descent_floor_div_sixty n Hz2)) as Hless.
      pose proof (Nat.div_mod_eq n 60) as Hd.
      pose proof (Nat.mod_upper_bound n 60 ltac:(lia)) as Hmod.
      pose proof (rsil_zzNatLeT_imp_le n (S m) Hm) as Hnm.
      assert (Hd1 : (1 <= n / 60)%nat) by lia.
      assert (Hdm : (n / 60 <= m)%nat) by lia.
      specialize (IH (n / 60)%nat (rsil_zzNatLeT_of_le _ _ Hdm)
                     (rsil_zzNatLeT_of_le 1 _ Hd1)).
      pose proof (step n (rsil_zzNatLeT_of_le 500000 n Hge500)) as Hst.
      pose proof (rsi_qleT_imp_le _ _ (rsil_scale_60 n)) as Hsc.
      pose proof (rsi_QofN_pos (n / 60)%nat) as Hypos.
      pose proof (rsi_QofN_pos n) as Hxpos.
      pose proof (rsi_qleT_imp_le _ _
        (rsil_share_le (rsi_QofN (n / 60)) (rsi_QofN n)
           Hsc Hypos)) as Hshare.
      assert (Hsum : ((Qmake 1021 1000 + Qmake 103883 6000000)
                      * rsi_QofN n <= rsil_c0 * rsi_QofN n)%Q).
      { apply (Qmult_le_compat_r (Qmake 1021 1000 + Qmake 103883 6000000)
                 rsil_c0 (rsi_QofN n)
                 (rsi_qleT_imp_le _ _ rsil_sum_le_cert) Hxpos). }
      pose proof (rsi_qleT_imp_le _ _ IH) as Hih.
      pose proof (rsi_qleT_imp_le _ _ Hst) as Hstp.
      exact (rsil_assemble (rsi_psi_ub n) (rsi_psi_ub (n / 60))
               (rsi_QofN n) (rsi_QofN (n / 60)) Hstp Hih Hshare Hsum).
  (* GRADE: T *)
Qed.

(* The strong induction statement, the source induction block of
   Proof.lean line 18: the window bound and the step bound compose into
   the slope c0 bound at every nat point from one on. *)
Theorem strong_induction_ladder_floor_y :
  forall (base : forall m : nat, zzNatLeT 1 m -> zzNatLeT m 500000 ->
                 rsiQleT (rsi_psi_ub m) ((rsi_QofN m * rsil_c0)%Q))
         (step : forall n : nat, zzNatLeT 500000 n ->
                 rsiQleT (rsi_psi_ub n)
                    ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q)),
  forall n : nat, zzNatLeT 1 n ->
  rsiQleT (rsi_psi_ub n) ((rsi_QofN n * rsil_c0)%Q).
Proof.
  intros base step n Hone.
  exact (rsil_ladder_measure base step n n
           (rsil_zzNatLeT_of_le n n (Nat.le_refl n)) Hone).
  (* GRADE: C *)
Qed.

(* The zero assumption account of the delivered theorems. *)
Print Assumptions strong_induction_ladder_floor_y.
Print Assumptions descent_floor_div_sixty.
Print Assumptions numeric_closure_1_021_plus_c0_over_60_lt_c0.
