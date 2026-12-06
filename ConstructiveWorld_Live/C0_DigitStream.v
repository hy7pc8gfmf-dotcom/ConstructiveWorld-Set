(* ========================================================================= *)
(* Mission:        Constructive zero-LPO non-b-adic witness, O(1) precision  *)
(*                 bound, deterministic base-b digit stream, word-orbit      *)
(*                 equivalence, and irrationality-measure adapter (C0).      *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia) and C0_SetOrderQ.              *)
(* References:     ConstructiveWorld-Set architecture specification (V-C0-1).*)
(* Constructivity: Zero axioms, zero Prop declarations or fields, zero       *)
(*                 Obj.magic patterns, all definitions and proofs Defined.   *)
(* Build:          coqc C0_DigitStream.v                                     *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia.
Require Import C0_SetOrderQ.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Fast Internal Tactic Helpers (Zero Lqa/lra, Zero Context Bloat)        *)
(* ------------------------------------------------------------------------- *)

Ltac hyp_Qlt H P :=
  match type of H with
  | QltS ?x ?y =>
      assert (P : x < y) by (
        let Hb := fresh "Hb" in
        assert (Hb : negb (Qle_bool y x) = true) by (destruct H; reflexivity);
        destruct (Qle_bool y x) eqn:Eqtmp; [discriminate Hb |];
        destruct (Qlt_le_dec x y) as [Hlt | Hle]; [exact Hlt |];
        apply Qle_bool_iff in Hle; rewrite Hle in Eqtmp; discriminate Eqtmp)
  end.

Ltac hyp_Nle H P :=
  match type of H with
  | NleS ?x ?y =>
      assert (P : (x <= y)%N) by (apply N.leb_le; destruct H; reflexivity)
  end.

Ltac hyp_Nlt H P :=
  match type of H with
  | NltS ?x ?y =>
      assert (P : (x < y)%N) by (apply N.ltb_lt; destruct H; reflexivity)
  end.

Ltac goal_QleS_from H :=
  unfold QleS;
  match goal with
  | |- BoolEq (Qle_bool ?x ?y) true =>
      destruct (Qle_bool x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Qle_bool_iff in H; rewrite H in Eqg; discriminate Eqg]
  end.

Ltac goal_QltS_from H :=
  unfold QltS;
  match goal with
  | |- BoolEq (negb (Qle_bool ?y ?x)) true =>
      destruct (Qle_bool y x) eqn:Eqg;
      [exfalso; apply Qle_bool_iff in Eqg; exact (Qlt_not_le _ _ H Eqg)
      | exact (booleq_refl true)]
  end.

Ltac goal_QeqS_from H :=
  unfold QeqS;
  match goal with
  | |- BoolEq (Qeq_bool ?x ?y) true =>
      destruct (Qeq_bool x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Qeq_bool_iff in H; rewrite H in Eqg; discriminate Eqg]
  end.

Ltac goal_ZeqS_from H :=
  unfold ZeqS;
  match goal with
  | |- BoolEq (Z.eqb ?x ?y) true =>
      destruct (Z.eqb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Z.eqb_eq in H; rewrite H in Eqg; discriminate Eqg]
  end.

Ltac goal_NeqS_from H :=
  unfold NeqS;
  match goal with
  | |- BoolEq (N.eqb ?x ?y) true =>
      destruct (N.eqb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply N.eqb_eq in H; rewrite H in Eqg; discriminate Eqg]
  end.

Ltac goal_NltS_from H :=
  unfold NltS;
  match goal with
  | |- BoolEq (N.ltb ?x ?y) true =>
      destruct (N.ltb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply N.ltb_lt in H; rewrite H in Eqg; discriminate Eqg]
  end.

Ltac q_drop_add_half Pdp Plo res :=
  match type of Plo with
  | ?a + (1 # 2) * ?d < ?b =>
      assert (res : a < b) by (
        let Hh := fresh "Hh" in
        assert (Hh : 0 < (1 # 2) * d) by (
          rewrite <- (Qmult_0_l d);
          apply Qmult_lt_compat_r; [exact Pdp | unfold Qlt; simpl; lia]);
        eapply Qlt_trans; [| exact Plo];
        rewrite <- (Qplus_0_r a) at 1;
        apply Qplus_lt_r; exact Hh)
  end.

Ltac q_drop_sub_half Pdp Phi res :=
  match type of Phi with
  | ?a < ?b - (1 # 2) * ?d =>
      assert (res : a < b) by (
        let Hh := fresh "Hh" in
        assert (Hh : 0 < (1 # 2) * d) by (
          rewrite <- (Qmult_0_l d);
          apply Qmult_lt_compat_r; [exact Pdp | unfold Qlt; simpl; lia]);
        eapply Qlt_trans; [exact Phi |];
        unfold Qminus;
        rewrite <- (Qplus_0_r b) at 2;
        apply Qplus_lt_r;
        change 0 with (- 0);
        apply Qopp_lt_compat; exact Hh)
  end.

(* ------------------------------------------------------------------------- *)
(* 2. Set-Level Power and Dyadic Bridge Lemmas                               *)
(* ------------------------------------------------------------------------- *)

Lemma Qpow_N_inject_Z : forall (z : Z) (n : N),
  QeqS (Qpow_N (inject_Z z) n) (inject_Z (z ^ Z.of_N n)%Z).
Proof.
  intros z n.
  assert (H : Qpow_N (inject_Z z) n == inject_Z (z ^ Z.of_N n)%Z).
  { destruct n as [| p]; [unfold Qpow_N; simpl; reflexivity |].
    change (Qpower_positive (z # 1) p == inject_Z (z ^ Z.pos p)%Z).
    rewrite Qpower_decomp_positive.
    unfold Qeq, inject_Z. simpl.
    rewrite Pos2Z.inj_pow. rewrite Z.pow_1_l by lia.
    reflexivity. }
  goal_QeqS_from H.
Defined.

Lemma Qpow_N_add : forall (q : Q) (n m : N),
  QeqS (Qpow_N q (n + m)%N) (Qpow_N q n * Qpow_N q m).
Proof.
  intros q n m.
  assert (H : Qpow_N q (n + m)%N == Qpow_N q n * Qpow_N q m).
  { destruct n as [| pn]; [unfold Qpow_N; simpl; symmetry; apply Qmult_1_l |].
    destruct m as [| pm]; [rewrite N.add_0_r; unfold Qpow_N; simpl; symmetry; apply Qmult_1_r |].
    change (Qpower_positive q (pn + pm)%positive ==
            Qpower_positive q pn * Qpower_positive q pm).
    apply Qpower_plus_positive. }
  goal_QeqS_from H.
Defined.

Lemma Qpow_N_succ : forall (q : Q) (n : N),
  QeqS (Qpow_N q (N.succ n)) (Qpow_N q n * q).
Proof.
  intros q n.
  assert (H : Qpow_N q (N.succ n) == Qpow_N q n * q).
  { destruct n as [| p]; [unfold Qpow_N; simpl; symmetry; apply Qmult_1_l |].
    change (Qpower_positive q (Pos.succ p) == Qpower_positive q p * q).
    rewrite <- Pos.add_1_r, Qpower_plus_positive.
    reflexivity. }
  goal_QeqS_from H.
Defined.

Lemma qpow2_neg_succ : forall k : N,
  QeqS ((2 # 1) * qpow2_neg (N.succ k)) (qpow2_neg k).
Proof.
  intro k.
  assert (H : (2 # 1) * qpow2_neg (N.succ k) == qpow2_neg k).
  { unfold qpow2_neg, Qeq, Qmult. simpl.
    assert (Hs : Z.pos (Pos.shiftl 1%positive (N.succ k)) =
                 (2 * Z.pos (Pos.shiftl 1%positive k))%Z).
    { destruct k as [| p]; [reflexivity |].
      change (Z.pos (Pos.iter xO 1%positive (Pos.succ p)) =
              (2 * Z.pos (Pos.iter xO 1%positive p))%Z).
      rewrite Pos.iter_succ, Pos2Z.inj_xO. lia. }
    rewrite Hs. lia. }
  goal_QeqS_from H.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Non-b-adic Witness and O(1) Precision Function                         *)
(* ------------------------------------------------------------------------- *)

Record NonBadicWitness (b : N) (x : QReal) : Set := mkNonBadicWitness {
  nbw_base_ge2 : NleS 2%N b;
  nbw_gap      : N -> Q;
  nbw_gap_pos  : forall n : N, QltS 0 (nbw_gap n);
  nbw_sep      : forall (n : N) (m : Z) (k : N),
    QleS (nbw_gap n)
         (Qabs (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k - inject_Z m)
          + Qpow_N (inject_Z (Z.of_N b)) n * qpow2_neg k)
}.

Definition nbw_prec (b n : N) (delta : Q) : N :=
  (n * N.size b + N.pos (Pos.size (Qden delta)) + 2)%N.

Lemma inj_frac_lt_quarter : forall (A dn : Z) (ddp p : positive),
  (A * Z.pos ddp * 4 < dn * Z.pos p)%Z ->
  inject_Z A * (1 # p) < (1 # 4) * (dn # ddp).
Proof.
  intros A dn ddp p H.
  assert (HL : (Qnum (inject_Z A * (1 # p)) * QDen ((1 # 4) * (dn # ddp)) =
                A * Z.pos ddp * 4)%Z).
  { unfold Qmult, inject_Z. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul. lia. }
  assert (HR : (Qnum ((1 # 4) * (dn # ddp)) * QDen (inject_Z A * (1 # p)) =
                dn * Z.pos p)%Z).
  { unfold Qmult, inject_Z. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul. lia. }
  unfold Qlt.
  rewrite HL, HR.
  exact H.
Defined.

Theorem nbw_prec_bound :
  forall (b n : N) (delta : Q), NleS 2%N b -> QltS 0 delta ->
    QltS (Qpow_N (inject_Z (Z.of_N b)) n * qpow2_neg (nbw_prec b n delta))
         ((1 # 4) * delta).
Proof.
  intros b n delta Hb Hdelta.
  hyp_Nle Hb Pb.
  hyp_Qlt Hdelta Pdelta.
  assert (Hpow_eq : Qpow_N (inject_Z (Z.of_N b)) n == inject_Z (Z.of_N b ^ Z.of_N n)%Z).
  { apply Qeq_bool_iff. destruct (Qpow_N_inject_Z (Z.of_N b) n). reflexivity. }
  assert (Hshift : forall k : N, Z.pos (Pos.shiftl 1%positive k) = (2 ^ Z.of_N k)%Z).
  { intros [| p]; [reflexivity |].
    unfold Pos.shiftl, Z.of_N.
    induction p using Pos.peano_ind.
    - reflexivity.
    - rewrite Pos.iter_succ, Pos2Z.inj_xO, IHp, Pos2Z.inj_succ.
      rewrite Z.pow_succ_r by lia.
      lia. }
  assert (Hgoal : Qpow_N (inject_Z (Z.of_N b)) n * qpow2_neg (nbw_prec b n delta) < (1 # 4) * delta).
  { rewrite Hpow_eq.
    destruct delta as [dn dd].
    assert (Hdn : (0 < dn)%Z) by (unfold Qlt in Pdelta; simpl in Pdelta; lia).
    assert (Hdd0 : (0 < Z.pos dd)%Z) by apply Pos2Z.is_pos.
    assert (Hb_sz : (Z.of_N b < 2 ^ Z.of_N (N.size b))%Z).
    { pose proof (N.size_gt b) as Hgt.
      apply N2Z.inj_lt in Hgt. rewrite N2Z.inj_pow in Hgt. exact Hgt. }
    assert (Hsz1 : (1 < 2 ^ Z.of_N (N.size b))%Z) by lia.
    assert (Hdd_sz : (Z.pos dd < 2 ^ Z.pos (Pos.size dd))%Z).
    { pose proof (Pos.size_gt dd) as Hgt.
      apply Pos.ltb_lt in Hgt.
      rewrite Pos2Z.inj_ltb in Hgt.
      apply Z.ltb_lt in Hgt.
      rewrite Pos2Z.inj_pow in Hgt.
      exact Hgt. }
    set (A := (Z.of_N b ^ Z.of_N n)%Z).
    set (P := (2 ^ (Z.of_N n * Z.of_N (N.size b)))%Z).
    set (Q := (2 ^ Z.pos (Pos.size dd))%Z).
    assert (HA : (A <= P)%Z).
    { unfold A, P.
      rewrite Z.mul_comm. rewrite Z.pow_mul_r by lia.
      apply Z.pow_le_mono_l. lia. }
    assert (HP0 : (0 < P)%Z).
    { unfold P.
      assert (Hbase : (2 ^ 0 <= 2 ^ (Z.of_N n * Z.of_N (N.size b)))%Z).
      { apply Z.pow_le_mono_r; [lia | apply Z.mul_nonneg_nonneg; lia]. }
      change (2 ^ 0)%Z with 1%Z in Hbase.
      lia. }
    assert (HQ0 : (0 < Q)%Z) by lia.
    assert (HX0 : (0 <= Z.of_N n * Z.of_N (N.size b))%Z)
      by (apply Z.mul_nonneg_nonneg; lia).
    assert (Hpn : Z.pos (Pos.shiftl 1%positive (nbw_prec b n (dn # dd))) = (P * Q * 4)%Z).
    { unfold P, Q, nbw_prec.
      change (Qden (dn # dd)) with dd.
      assert (Hexp : Z.of_N (n * N.size b + N.pos (Pos.size dd) + 2)%N =
                     (Z.of_N n * Z.of_N (N.size b) + Z.pos (Pos.size dd) + 2)%Z).
      { rewrite !N2Z.inj_add, N2Z.inj_mul. simpl. lia. }
      rewrite Hshift, Hexp.
      rewrite !Z.pow_add_r by lia.
      change (2 ^ 2)%Z with 4%Z.
      lia. }
    assert (Hkey : (A * Z.pos dd * 4 <
                    dn * Z.pos (Pos.shiftl 1%positive (nbw_prec b n (dn # dd))))%Z).
    { rewrite Hpn.
      assert (H1 : (A * Z.pos dd * 4 <= P * Z.pos dd * 4)%Z).
      { apply Z.mul_le_mono_nonneg_r; [lia |].
        apply Z.mul_le_mono_nonneg_r; [lia | exact HA]. }
      assert (Hqdd : (1 <= Q - Z.pos dd)%Z) by lia.
      assert (Hpm : (1 * (Q - Z.pos dd) <= P * (Q - Z.pos dd))%Z)
        by (apply Z.mul_le_mono_nonneg_r; [lia | lia]).
      rewrite Z.mul_1_l in Hpm.
      assert (Hgap : (4 <= P * (Q - Z.pos dd) * 4)%Z).
      { assert (Hm1 : (1 <= P * (Q - Z.pos dd))%Z)
          by (eapply Z.le_trans; [exact Hqdd | exact Hpm]).
        assert (H4 : (1 * 4 <= P * (Q - Z.pos dd) * 4)%Z).
        { apply Z.mul_le_mono_nonneg_r; [lia | lia]. }
        change (1 * 4)%Z with 4%Z in H4.
        exact H4. }
      assert (Hsum : (P * Q * 4 = P * Z.pos dd * 4 + P * (Q - Z.pos dd) * 4)%Z) by ring.
      assert (H3 : (P * Q * 4 <= dn * P * Q * 4)%Z).
      { assert (H3b : (1 * P <= dn * P)%Z)
          by (apply Z.mul_le_mono_nonneg_r; lia).
        rewrite Z.mul_1_l in H3b.
        apply Z.mul_le_mono_nonneg_r; [lia |].
        apply Z.mul_le_mono_nonneg_r; [lia | exact H3b]. }
      lia. }
    unfold qpow2_neg.
    apply (inj_frac_lt_quarter _ dn dd).
    exact Hkey. }
  goal_QltS_from Hgoal.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. Zero-LPO Deterministic Scaled Floor, Digit Stream, and Words           *)
(* ------------------------------------------------------------------------- *)

Definition scaled_floor (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N) : Z :=
  Qfloor (Qpow_N (inject_Z (Z.of_N b)) n
          * qr_approx x (nbw_prec b n (nbw_gap b x W n))).

Definition digit_at (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N) : N :=
  Z.to_N (scaled_floor b x W (N.succ n) - Z.of_N b * scaled_floor b x W n)%Z.

Definition DigitStream (b : N) (x : QReal) (W : NonBadicWitness b x) : N -> N :=
  digit_at b x W.

Definition word_at (b : N) (x : QReal) (W : NonBadicWitness b x) (n L : N) : N :=
  Z.to_N (scaled_floor b x W (n + L)%N
          - Z.of_N (N.pow b L) * scaled_floor b x W n)%Z.

(* ------------------------------------------------------------------------- *)
(* 5. Margin Stability, Interval Invariant, Digit Range, and Uniqueness      *)
(* ------------------------------------------------------------------------- *)

Lemma scaled_floor_margin :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n k : N),
    NleS (nbw_prec b n (nbw_gap b x W n)) k ->
    prod
      (QltS (inject_Z (scaled_floor b x W n) + (1 # 2) * nbw_gap b x W n)
            (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k))
      (QltS (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k)
            (inject_Z (scaled_floor b x W n + 1) - (1 # 2) * nbw_gap b x W n)).
Proof.
  intros b x W n k Hk.
  set (delta := nbw_gap b x W n).
  set (k0 := nbw_prec b n delta).
  set (B := Qpow_N (inject_Z (Z.of_N b)) n).
  set (a0 := B * qr_approx x k0).
  set (ak := B * qr_approx x k).
  set (m := Qfloor a0).
  pose proof (nbw_base_ge2 b x W) as Hb.
  pose proof (nbw_gap_pos b x W n) as Hdelta_pos.
  hyp_Nle Hb Pb.
  hyp_Qlt Hdelta_pos Pdelta.
  assert (HB_pos : 0 < B).
  { unfold B. apply Qpower_0_lt. unfold Qlt, inject_Z. simpl. lia. }
  assert (HB_nn : 0 <= B) by (apply Qlt_le_weak; exact HB_pos).
  assert (Hprec : B * qpow2_neg k0 < (1 # 4) * delta).
  { pose proof (nbw_prec_bound b n delta Hb Hdelta_pos) as Hpb.
    hyp_Qlt Hpb Ppb. exact Ppb. }
  assert (Hcauchy : Qabs (qr_approx x k0 - qr_approx x k) <= qpow2_neg k0).
  { pose proof (qr_cauchy x k0 k Hk) as Hc.
    apply Qle_bool_iff. destruct Hc. reflexivity. }
  assert (Hdiff : Qabs (ak - a0) < (1 # 4) * delta).
  { assert (Hfac : Qabs (ak - a0) == B * Qabs (qr_approx x k0 - qr_approx x k)).
    { unfold ak, a0.
      assert (Heq : B * qr_approx x k - B * qr_approx x k0 ==
                    B * -(qr_approx x k0 - qr_approx x k)).
      { generalize B (qr_approx x k) (qr_approx x k0). clear. intros u v w. ring. }
      rewrite Heq, Qabs_Qmult, Qabs_opp, (Qabs_pos B HB_nn).
      reflexivity. }
    rewrite Hfac.
    assert (Hm : B * Qabs (qr_approx x k0 - qr_approx x k) <= B * qpow2_neg k0).
    { rewrite (Qmult_comm B (Qabs _)), (Qmult_comm B (qpow2_neg k0)).
      apply Qmult_le_compat_r; [exact Hcauchy | exact HB_nn]. }
    exact (Qle_lt_trans _ _ _ Hm Hprec). }
  destruct (proj1 (Qabs_Qlt_condition _ _) Hdiff) as [Hd1 Hd2].
  assert (Hfl_lo : inject_Z m <= a0) by (unfold m; apply Qfloor_le).
  assert (Hfl_hi : a0 < inject_Z (m + 1)) by (unfold m; apply Qlt_floor).
  assert (Hsep_lo : delta <= Qabs (a0 - inject_Z m) + B * qpow2_neg k0).
  { pose proof (nbw_sep b x W n m k0) as Hs.
    apply Qle_bool_iff. destruct Hs. reflexivity. }
  assert (Hsep_hi : delta <= Qabs (a0 - inject_Z (m + 1)) + B * qpow2_neg k0).
  { pose proof (nbw_sep b x W n (m + 1)%Z k0) as Hs.
    apply Qle_bool_iff. destruct Hs. reflexivity. }
  assert (Hpos_lo : 0 <= a0 - inject_Z m).
  { exact (proj1 (Qle_minus_iff (inject_Z m) a0) Hfl_lo). }
  assert (Hneg_hi : a0 - inject_Z (m + 1) <= 0).
  { apply (proj2 (Qle_minus_iff (a0 - inject_Z (m + 1)) 0)).
    assert (He : (0 + -(a0 - inject_Z (m + 1)))%Q ==
                 (inject_Z (m + 1) + -a0)%Q) by ring.
    rewrite He.
    exact (proj1 (Qle_minus_iff a0 (inject_Z (m + 1)))
                 (Qlt_le_weak a0 (inject_Z (m + 1)) Hfl_hi)). }
  rewrite (Qabs_pos _ Hpos_lo) in Hsep_lo.
  rewrite (Qabs_neg _ Hneg_hi) in Hsep_hi.
  assert (Hlo : inject_Z m + (1 # 2) * delta < ak).
  { assert (H1 : delta < (a0 - inject_Z m) + (1 # 4) * delta).
    { eapply Qle_lt_trans; [exact Hsep_lo | apply Qplus_lt_r; exact Hprec]. }
    assert (H2 : delta + -((1 # 4) * delta) < ((a0 - inject_Z m) + (1 # 4) * delta) + (ak - a0))
      by (exact (Qplus_lt_compat _ _ _ _ H1 Hd1)).
    assert (H3 : (delta + -((1 # 4) * delta)) + (inject_Z m - (1 # 4) * delta) <
                 (((a0 - inject_Z m) + (1 # 4) * delta) + (ak - a0)) + (inject_Z m - (1 # 4) * delta))
      by (apply Qplus_lt_l; exact H2).
    assert (HL : (delta + -((1 # 4) * delta)) + (inject_Z m - (1 # 4) * delta) ==
                 inject_Z m + (1 # 2) * delta)
      by (generalize delta (inject_Z m); clear; intros u v; ring).
    assert (HR : (((a0 - inject_Z m) + (1 # 4) * delta) + (ak - a0)) + (inject_Z m - (1 # 4) * delta) ==
                 ak)
      by (generalize a0 ak delta (inject_Z m); clear; intros u v w z; ring).
    rewrite HL, HR in H3. exact H3. }
  assert (Hhi : ak < inject_Z (m + 1) - (1 # 2) * delta).
  { assert (H1 : delta < -(a0 - inject_Z (m + 1)) + (1 # 4) * delta).
    { eapply Qle_lt_trans; [exact Hsep_hi | apply Qplus_lt_r; exact Hprec]. }
    assert (Hd2' : -((1 # 4) * delta) < -(ak - a0)) by (apply Qopp_lt_compat; exact Hd2).
    assert (H2 : delta + -((1 # 4) * delta) < (-(a0 - inject_Z (m + 1)) + (1 # 4) * delta) + -(ak - a0))
      by (exact (Qplus_lt_compat _ _ _ _ H1 Hd2')).
    assert (H3 : (delta + -((1 # 4) * delta)) + (ak - (3 # 4) * delta) <
                 ((-(a0 - inject_Z (m + 1)) + (1 # 4) * delta) + -(ak - a0)) + (ak - (3 # 4) * delta))
      by (apply Qplus_lt_l; exact H2).
    assert (HL : (delta + -((1 # 4) * delta)) + (ak - (3 # 4) * delta) == ak)
      by (generalize delta ak; clear; intros u v; ring).
    assert (HR : ((-(a0 - inject_Z (m + 1)) + (1 # 4) * delta) + -(ak - a0)) + (ak - (3 # 4) * delta) ==
                 inject_Z (m + 1) - (1 # 2) * delta)
      by (generalize a0 ak delta (inject_Z (m + 1)); clear; intros u v w z; ring).
    rewrite HL, HR in H3. exact H3. }
  split; unfold scaled_floor; fold delta k0 B a0 m ak;
    [goal_QltS_from Hlo | goal_QltS_from Hhi].
Defined.

Theorem scaled_floor_stable :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n k : N),
    NleS (nbw_prec b n (nbw_gap b x W n)) k ->
    ZeqS (Qfloor (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k))
         (scaled_floor b x W n).
Proof.
  intros b x W n k Hk.
  destruct (scaled_floor_margin b x W n k Hk) as [Hlo Hhi].
  hyp_Qlt Hlo Plo.
  hyp_Qlt Hhi Phi.
  pose proof (nbw_gap_pos b x W n) as Hdp.
  hyp_Qlt Hdp Pdp.
  set (ak := Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k) in *.
  set (m := scaled_floor b x W n) in *.
  q_drop_add_half Pdp Plo Plo'.
  q_drop_sub_half Pdp Phi Phi'.
  pose proof (Qfloor_le ak) as Hfl1.
  pose proof (Qlt_floor ak) as Hfl2.
  assert (H1 : inject_Z m < inject_Z (Qfloor ak + 1)) by (exact (Qlt_trans _ _ _ Plo' Hfl2)).
  assert (H2 : inject_Z (Qfloor ak) < inject_Z (m + 1)) by (exact (Qle_lt_trans _ _ _ Hfl1 Phi')).
  assert (Heq : Qfloor ak = m).
  { unfold Qlt in H1, H2. cbn [Qnum Qden inject_Z] in H1, H2. lia. }
  goal_ZeqS_from Heq.
Defined.

Theorem digit_stream_interval_invariant :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n k : N),
    NleS (nbw_prec b n (nbw_gap b x W n)) k ->
    prod
      (QltS (inject_Z (scaled_floor b x W n) / Qpow_N (inject_Z (Z.of_N b)) n)
            (qr_approx x k))
      (QltS (qr_approx x k)
            (inject_Z (scaled_floor b x W n + 1) / Qpow_N (inject_Z (Z.of_N b)) n)).
Proof.
  intros b x W n k Hk.
  destruct (scaled_floor_margin b x W n k Hk) as [Hlo Hhi].
  hyp_Qlt Hlo Plo.
  hyp_Qlt Hhi Phi.
  pose proof (nbw_gap_pos b x W n) as Hdp.
  hyp_Qlt Hdp Pdp.
  pose proof (nbw_base_ge2 b x W) as Hb.
  hyp_Nle Hb Pb.
  set (B := Qpow_N (inject_Z (Z.of_N b)) n) in *.
  assert (HB_pos : 0 < B).
  { unfold B. apply Qpower_0_lt. unfold Qlt, inject_Z. simpl. lia. }
  q_drop_add_half Pdp Plo Plo'.
  q_drop_sub_half Pdp Phi Phi'.
  assert (H1 : inject_Z (scaled_floor b x W n) / B < qr_approx x k).
  { apply Qlt_shift_div_r; [exact HB_pos |].
    rewrite Qmult_comm. exact Plo'. }
  assert (H2 : qr_approx x k < inject_Z (scaled_floor b x W n + 1) / B).
  { apply Qlt_shift_div_l; [exact HB_pos |].
    rewrite Qmult_comm. exact Phi'. }
  split; [goal_QltS_from H1 | goal_QltS_from H2].
Defined.

Theorem digit_at_range :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N),
    NltS (digit_at b x W n) b.
Proof.
  intros b x W n.
  pose proof (nbw_base_ge2 b x W) as Hb.
  hyp_Nle Hb Pb.
  set (k0 := nbw_prec b n (nbw_gap b x W n)).
  set (k1 := nbw_prec b (N.succ n) (nbw_gap b x W (N.succ n))).
  set (k := N.max k0 k1).
  assert (Hk0 : NleS k0 k).
  { unfold NleS. destruct (N.leb k0 k) eqn:E; [exact (booleq_refl true) |].
    exfalso. assert (H : (k0 <= k)%N) by (unfold k; apply N.le_max_l).
    apply N.leb_le in H. rewrite H in E. discriminate E. }
  assert (Hk1 : NleS k1 k).
  { unfold NleS. destruct (N.leb k1 k) eqn:E; [exact (booleq_refl true) |].
    exfalso. assert (H : (k1 <= k)%N) by (unfold k; apply N.le_max_r).
    apply N.leb_le in H. rewrite H in E. discriminate E. }
  destruct (scaled_floor_margin b x W n k Hk0) as [Hlo0 Hhi0].
  destruct (scaled_floor_margin b x W (N.succ n) k Hk1) as [Hlo1 Hhi1].
  hyp_Qlt Hlo0 Plo0. hyp_Qlt Hhi0 Phi0.
  hyp_Qlt Hlo1 Plo1. hyp_Qlt Hhi1 Phi1.
  pose proof (nbw_gap_pos b x W n) as Hdp0. hyp_Qlt Hdp0 Pdp0.
  pose proof (nbw_gap_pos b x W (N.succ n)) as Hdp1. hyp_Qlt Hdp1 Pdp1.
  q_drop_add_half Pdp0 Plo0 Plo0'.
  q_drop_sub_half Pdp0 Phi0 Phi0'.
  q_drop_add_half Pdp1 Plo1 Plo1'.
  q_drop_sub_half Pdp1 Phi1 Phi1'.
  assert (Hsucc : Qpow_N (inject_Z (Z.of_N b)) (N.succ n) ==
                  Qpow_N (inject_Z (Z.of_N b)) n * inject_Z (Z.of_N b)).
  { apply Qeq_bool_iff. destruct (Qpow_N_succ (inject_Z (Z.of_N b)) n). reflexivity. }
  set (m0 := scaled_floor b x W n) in *.
  set (m1 := scaled_floor b x W (N.succ n)) in *.
  set (a0 := Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k) in *.
  assert (Ha1 : Qpow_N (inject_Z (Z.of_N b)) (N.succ n) * qr_approx x k ==
                inject_Z (Z.of_N b) * a0).
  { unfold a0. rewrite Hsucc.
    generalize (Qpow_N (inject_Z (Z.of_N b)) n) (inject_Z (Z.of_N b)) (qr_approx x k).
    clear. intros u v w. ring. }
  rewrite Ha1 in Plo1', Phi1'.
  assert (Hb_qpos : 0 < inject_Z (Z.of_N b)) by (unfold Qlt, inject_Z; simpl; lia).
  assert (Hbm0_lt : inject_Z (Z.of_N b * m0) < inject_Z (Z.of_N b) * a0).
  { rewrite inject_Z_mult.
    rewrite (Qmult_comm (inject_Z (Z.of_N b)) (inject_Z m0)),
            (Qmult_comm (inject_Z (Z.of_N b)) a0).
    apply Qmult_lt_compat_r; [exact Hb_qpos | exact Plo0']. }
  assert (Ha0_lt : inject_Z (Z.of_N b) * a0 < inject_Z (Z.of_N b * (m0 + 1))).
  { rewrite inject_Z_mult.
    rewrite (Qmult_comm (inject_Z (Z.of_N b)) a0),
            (Qmult_comm (inject_Z (Z.of_N b)) (inject_Z (m0 + 1))).
    apply Qmult_lt_compat_r; [exact Hb_qpos | exact Phi0']. }
  assert (Hint1 : inject_Z (Z.of_N b * m0) < inject_Z (m1 + 1))
    by (exact (Qlt_trans _ _ _ Hbm0_lt Phi1')).
  assert (Hint2 : inject_Z m1 < inject_Z (Z.of_N b * (m0 + 1)))
    by (exact (Qlt_trans _ _ _ Plo1' Ha0_lt)).
  assert (Hlt_nat : (Z.to_N (m1 - Z.of_N b * m0) < b)%N).
  { clear - Hint1 Hint2 Pb.
    unfold Qlt, inject_Z in Hint1, Hint2. simpl in Hint1, Hint2.
    assert (Hmul_distr : (Z.of_N b * (m0 + 1) = Z.of_N b * m0 + Z.of_N b)%Z) by ring.
    lia. }
  unfold digit_at. fold m0 m1.
  goal_NltS_from Hlt_nat.
Defined.

Lemma scaled_floor_unique :
  forall (b : N) (x y : QReal)
         (Wx : NonBadicWitness b x) (Wy : NonBadicWitness b y),
    QReal_eq x y ->
    forall n : N, ZeqS (scaled_floor b x Wx n) (scaled_floor b y Wy n).
Proof.
  intros b x y Wx Wy Hxy n.
  set (dx := nbw_gap b x Wx n).
  set (dy := nbw_gap b y Wy n).
  set (kx := nbw_prec b n dx).
  set (ky := nbw_prec b n dy).
  set (k := N.max (N.succ kx) ky).
  pose proof (nbw_base_ge2 b x Wx) as Hb. hyp_Nle Hb Pb.
  pose proof (nbw_gap_pos b x Wx n) as Hdx. hyp_Qlt Hdx Pdx.
  assert (Hkx_le : NleS kx k).
  { unfold NleS. destruct (N.leb kx k) eqn:E; [exact (booleq_refl true) |].
    exfalso. assert (H : (kx <= k)%N) by (unfold k; lia).
    apply N.leb_le in H. rewrite H in E. discriminate E. }
  assert (Hskx_le : NleS (N.succ kx) k).
  { unfold NleS. destruct (N.leb (N.succ kx) k) eqn:E; [exact (booleq_refl true) |].
    exfalso. assert (H : (N.succ kx <= k)%N) by (unfold k; apply N.le_max_l).
    apply N.leb_le in H. rewrite H in E. discriminate E. }
  assert (Hky_le : NleS ky k).
  { unfold NleS. destruct (N.leb ky k) eqn:E; [exact (booleq_refl true) |].
    exfalso. assert (H : (ky <= k)%N) by (unfold k; apply N.le_max_r).
    apply N.leb_le in H. rewrite H in E. discriminate E. }
  destruct (scaled_floor_margin b x Wx n k Hkx_le) as [Hlo Hhi].
  hyp_Qlt Hlo Plo. hyp_Qlt Hhi Phi.
  pose proof (scaled_floor_stable b y Wy n k Hky_le) as Hstab_y.
  assert (Py_fl : Qfloor (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx y k) =
                  scaled_floor b y Wy n)
    by (apply Z.eqb_eq; destruct Hstab_y; reflexivity).
  set (B := Qpow_N (inject_Z (Z.of_N b)) n) in *.
  assert (HB_pos : 0 < B).
  { unfold B. apply Qpower_0_lt. unfold Qlt, inject_Z. simpl. lia. }
  assert (HB_nn : 0 <= B) by (apply Qlt_le_weak; exact HB_pos).
  assert (Hprec : B * qpow2_neg kx < (1 # 4) * dx).
  { pose proof (nbw_prec_bound b n dx Hb Hdx) as Hpb. hyp_Qlt Hpb Ppb. exact Ppb. }
  assert (Hanti : qpow2_neg k <= qpow2_neg (N.succ kx)).
  { pose proof (qpow2_neg_anti (N.succ kx) k Hskx_le) as Ha.
    apply Qle_bool_iff. destruct Ha. reflexivity. }
  assert (H2p : (2 # 1) * qpow2_neg (N.succ kx) == qpow2_neg kx).
  { apply Qeq_bool_iff. destruct (qpow2_neg_succ kx). reflexivity. }
  assert (Hxy_k : Qabs (qr_approx x k - qr_approx y k) <= (2 # 1) * qpow2_neg k).
  { pose proof (Hxy k) as Hk. apply Qle_bool_iff. destruct Hk. reflexivity. }
  assert (H2k : (2 # 1) * qpow2_neg k <= qpow2_neg kx).
  { rewrite <- H2p.
    rewrite (Qmult_comm (2 # 1) (qpow2_neg k)), (Qmult_comm (2 # 1) (qpow2_neg (N.succ kx))).
    apply Qmult_le_compat_r; [exact Hanti | unfold Qle; simpl; lia]. }
  assert (Hxy_kx : Qabs (qr_approx x k - qr_approx y k) <= qpow2_neg kx)
    by (exact (Qle_trans _ _ _ Hxy_k H2k)).
  assert (Hxy_B : Qabs (B * qr_approx x k - B * qr_approx y k) < (1 # 4) * dx).
  { assert (Hfac : Qabs (B * qr_approx x k - B * qr_approx y k) ==
                   B * Qabs (qr_approx x k - qr_approx y k)).
    { assert (Heq : B * qr_approx x k - B * qr_approx y k ==
                    B * (qr_approx x k - qr_approx y k))
        by (generalize B (qr_approx x k) (qr_approx y k); clear; intros u v w; ring).
      rewrite Heq, Qabs_Qmult, (Qabs_pos B HB_nn). reflexivity. }
    rewrite Hfac.
    assert (H1 : B * Qabs (qr_approx x k - qr_approx y k) <= B * qpow2_neg kx).
    { rewrite (Qmult_comm B (Qabs _)), (Qmult_comm B (qpow2_neg kx)).
      apply Qmult_le_compat_r; [exact Hxy_kx | exact HB_nn]. }
    exact (Qle_lt_trans _ _ _ H1 Hprec). }
  destruct (proj1 (Qabs_Qlt_condition _ _) Hxy_B) as [Hxy1 Hxy2].
  assert (Hqdx : 0 < (1 # 4) * dx).
  { rewrite <- (Qmult_0_l dx). apply Qmult_lt_compat_r; [exact Pdx | unfold Qlt; simpl; lia]. }
  set (ax := B * qr_approx x k) in *.
  set (ay := B * qr_approx y k) in *.
  set (mx := scaled_floor b x Wx n) in *.
  assert (Hy_lo : inject_Z mx < ay).
  { assert (Hopp : -((1 # 4) * dx) < -(ax - ay)) by (apply Qopp_lt_compat; exact Hxy2).
    assert (H1 : (inject_Z mx + (1 # 2) * dx) + -((1 # 4) * dx) < ax + -(ax - ay))
      by (exact (Qplus_lt_compat _ _ _ _ Plo Hopp)).
    assert (HL : (inject_Z mx + (1 # 2) * dx) + -((1 # 4) * dx) == inject_Z mx + (1 # 4) * dx)
      by (generalize (inject_Z mx) dx; clear; intros u v; ring).
    assert (HR : ax + -(ax - ay) == ay)
      by (generalize ax ay; clear; intros u v; ring).
    rewrite HL, HR in H1.
    eapply Qlt_trans; [| exact H1].
    rewrite <- (Qplus_0_r (inject_Z mx)) at 1. apply Qplus_lt_r. exact Hqdx. }
  assert (Hy_hi : ay < inject_Z (mx + 1)).
  { assert (H1 : ax + -((1 # 4) * dx) < (inject_Z (mx + 1) - (1 # 2) * dx) + (ax - ay))
      by (exact (Qplus_lt_compat _ _ _ _ Phi Hxy1)).
    assert (H2 : (ax + -((1 # 4) * dx)) + (ay - ax + (1 # 4) * dx) <
                 ((inject_Z (mx + 1) - (1 # 2) * dx) + (ax - ay)) + (ay - ax + (1 # 4) * dx))
      by (apply Qplus_lt_l; exact H1).
    assert (HL : (ax + -((1 # 4) * dx)) + (ay - ax + (1 # 4) * dx) == ay)
      by (generalize ax ay dx; clear; intros u v w; ring).
    assert (HR : ((inject_Z (mx + 1) - (1 # 2) * dx) + (ax - ay)) + (ay - ax + (1 # 4) * dx) ==
                 inject_Z (mx + 1) - (1 # 4) * dx)
      by (generalize ax ay dx (inject_Z (mx + 1)); clear; intros u v w z; ring).
    rewrite HL, HR in H2.
    eapply Qlt_trans; [exact H2 |].
    unfold Qminus. rewrite <- (Qplus_0_r (inject_Z (mx + 1))) at 2.
    apply Qplus_lt_r. change 0 with (- 0). apply Qopp_lt_compat. exact Hqdx. }
  pose proof (Qfloor_le ay) as Hfl1.
  pose proof (Qlt_floor ay) as Hfl2.
  assert (Hint1 : inject_Z mx < inject_Z (Qfloor ay + 1))
    by (exact (Qlt_trans _ _ _ Hy_lo Hfl2)).
  assert (Hint2 : inject_Z (Qfloor ay) < inject_Z (mx + 1))
    by (exact (Qle_lt_trans _ _ _ Hfl1 Hy_hi)).
  assert (Heq : mx = scaled_floor b y Wy n).
  { clear - Hint1 Hint2 Py_fl.
    rewrite <- Py_fl.
    change (mx = Qfloor ay).
    unfold Qlt in Hint1, Hint2. cbn [Qnum Qden inject_Z] in Hint1, Hint2. lia. }
  goal_ZeqS_from Heq.
Defined.

Theorem digit_stream_unique :
  forall (b : N) (x y : QReal)
         (Wx : NonBadicWitness b x) (Wy : NonBadicWitness b y),
    QReal_eq x y ->
    forall n : N, NeqS (digit_at b x Wx n) (digit_at b y Wy n).
Proof.
  intros b x y Wx Wy Hxy n.
  pose proof (scaled_floor_unique b x y Wx Wy Hxy n) as H0.
  pose proof (scaled_floor_unique b x y Wx Wy Hxy (N.succ n)) as H1.
  assert (E0 : scaled_floor b x Wx n = scaled_floor b y Wy n)
    by (apply Z.eqb_eq; destruct H0; reflexivity).
  assert (E1 : scaled_floor b x Wx (N.succ n) = scaled_floor b y Wy (N.succ n))
    by (apply Z.eqb_eq; destruct H1; reflexivity).
  assert (Heq : digit_at b x Wx n = digit_at b y Wy n).
  { unfold digit_at. rewrite E0, E1. reflexivity. }
  goal_NeqS_from Heq.
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. Word-at vs Orbit Interval Equivalence                                  *)
(* ------------------------------------------------------------------------- *)

Theorem word_at_iff_orbit_interval :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n L w k : N),
    NleS 1%N L -> NltS w (N.pow b L) ->
    NleS (N.max (nbw_prec b n (nbw_gap b x W n))
                (nbw_prec b (n + L)%N (nbw_gap b x W (n + L)%N))) k ->
    let fn := (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k
               - inject_Z (scaled_floor b x W n))%Q in
    let lo := (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)%Q in
    let hi := (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)%Q in
    BoolEq (N.eqb (word_at b x W n L) w)
           (andb (Qle_bool lo fn) (negb (Qle_bool hi fn))).
Proof.
  intros b x W n L w k HL Hw Hk fn lo hi.
  hyp_Nle HL PL. hyp_Nlt Hw Pw. hyp_Nle Hk Pk.
  pose proof (nbw_base_ge2 b x W) as Hb. hyp_Nle Hb Pb.
  assert (Hk0 : NleS (nbw_prec b n (nbw_gap b x W n)) k).
  { unfold NleS.
    destruct (N.leb (nbw_prec b n (nbw_gap b x W n)) k) eqn:E;
      [exact (booleq_refl true) |].
    exfalso. assert (H : (nbw_prec b n (nbw_gap b x W n) <= k)%N) by lia.
    apply N.leb_le in H. rewrite H in E. discriminate E. }
  assert (Hk1 : NleS (nbw_prec b (n + L)%N (nbw_gap b x W (n + L)%N)) k).
  { unfold NleS.
    destruct (N.leb (nbw_prec b (n + L)%N (nbw_gap b x W (n + L)%N)) k) eqn:E;
      [exact (booleq_refl true) |].
    exfalso. assert (H : (nbw_prec b (n + L)%N (nbw_gap b x W (n + L)%N) <= k)%N) by lia.
    apply N.leb_le in H. rewrite H in E. discriminate E. }
  destruct (scaled_floor_margin b x W n k Hk0) as [Hlo0 Hhi0].
  destruct (scaled_floor_margin b x W (n + L)%N k Hk1) as [Hlo1 Hhi1].
  hyp_Qlt Hlo0 Plo0. hyp_Qlt Hhi0 Phi0.
  hyp_Qlt Hlo1 Plo1. hyp_Qlt Hhi1 Phi1.
  pose proof (nbw_gap_pos b x W n) as Hdp0. hyp_Qlt Hdp0 Pdp0.
  pose proof (nbw_gap_pos b x W (n + L)%N) as Hdp1. hyp_Qlt Hdp1 Pdp1.
  q_drop_add_half Pdp0 Plo0 Plo0'.
  q_drop_add_half Pdp1 Plo1 Plo1'.
  q_drop_sub_half Pdp1 Phi1 Phi1'.
  set (BL := Qpow_N (inject_Z (Z.of_N b)) L) in *.
  assert (HBL_pos : 0 < BL).
  { unfold BL. apply Qpower_0_lt. unfold Qlt, inject_Z. simpl. lia. }
  assert (HBL_nn : 0 <= BL) by (apply Qlt_le_weak; exact HBL_pos).
  assert (HBL_nz : ~ BL == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBL_pos).
  assert (HBL_Z : BL == inject_Z (Z.of_N (N.pow b L))).
  { unfold BL.
    assert (Heq : Qpow_N (inject_Z (Z.of_N b)) L == inject_Z (Z.of_N b ^ Z.of_N L)%Z).
    { apply Qeq_bool_iff. destruct (Qpow_N_inject_Z (Z.of_N b) L). reflexivity. }
    rewrite Heq, N2Z.inj_pow. reflexivity. }
  assert (Hadd : Qpow_N (inject_Z (Z.of_N b)) (n + L)%N ==
                 Qpow_N (inject_Z (Z.of_N b)) n * BL).
  { apply Qeq_bool_iff. destruct (Qpow_N_add (inject_Z (Z.of_N b)) n L). reflexivity. }
  set (m0 := scaled_floor b x W n) in *.
  set (m1 := scaled_floor b x W (n + L)%N) in *.
  assert (Hfn_scale : BL * fn ==
                      Qpow_N (inject_Z (Z.of_N b)) (n + L)%N * qr_approx x k
                      - inject_Z (Z.of_N (N.pow b L) * m0)).
  { unfold fn. rewrite Hadd, inject_Z_mult, <- HBL_Z.
    generalize BL (Qpow_N (inject_Z (Z.of_N b)) n) (qr_approx x k) (inject_Z m0).
    clear. intros u v t s. ring. }
  assert (Hfn_pos : 0 < fn)
    by (unfold fn;
        apply (proj1 (Qlt_minus_iff (inject_Z m0)
                        (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k)));
        exact Plo0').
  assert (HBL_fn_pos : 0 < BL * fn).
  { rewrite <- (Qmult_0_l fn). apply Qmult_lt_compat_r; [exact Hfn_pos | exact HBL_pos]. }
  assert (Hdiff_nonneg : (0 <= m1 - Z.of_N (N.pow b L) * m0)%Z).
  { assert (Hshifted : 0 < Qpow_N (inject_Z (Z.of_N b)) (n + L)%N * qr_approx x k
                               - inject_Z (Z.of_N (N.pow b L) * m0)).
    { rewrite <- Hfn_scale. exact HBL_fn_pos. }
    assert (Hsub : inject_Z (Z.of_N (N.pow b L) * m0) <
                   Qpow_N (inject_Z (Z.of_N b)) (n + L)%N * qr_approx x k).
    { apply Qlt_minus_iff. exact Hshifted. }
    assert (H1 : inject_Z (Z.of_N (N.pow b L) * m0) < inject_Z (m1 + 1))
      by (exact (Qlt_trans _ _ _ Hsub Phi1')).
    clear - H1. unfold Qlt in H1. cbn [Qnum Qden inject_Z] in H1. lia. }
  set (Wval := word_at b x W n L) in *.
  assert (HWval_Z : Z.of_N Wval = (m1 - Z.of_N (N.pow b L) * m0)%Z).
  { unfold Wval, word_at. fold m0 m1. apply Z2N.id. exact Hdiff_nonneg. }
  assert (HW_lo : inject_Z (Z.of_N Wval) < BL * fn).
  { rewrite HWval_Z, Hfn_scale.
    assert (Heq : inject_Z (m1 - Z.of_N (N.pow b L) * m0) ==
                  inject_Z m1 + - inject_Z (Z.of_N (N.pow b L) * m0)).
    { unfold Z.sub. rewrite inject_Z_plus, inject_Z_opp. reflexivity. }
    rewrite Heq. unfold Qminus. apply Qplus_lt_l. exact Plo1'. }
  assert (HW_hi : BL * fn < inject_Z (Z.of_N Wval + 1)).
  { rewrite HWval_Z, Hfn_scale.
    assert (Heq : inject_Z (m1 - Z.of_N (N.pow b L) * m0 + 1) ==
                  inject_Z (m1 + 1) + - inject_Z (Z.of_N (N.pow b L) * m0)).
    { replace (m1 - Z.of_N (N.pow b L) * m0 + 1)%Z
        with (m1 + 1 + - (Z.of_N (N.pow b L) * m0))%Z by (clear; lia).
      rewrite inject_Z_plus, inject_Z_opp. reflexivity. }
    rewrite Heq. unfold Qminus. apply Qplus_lt_l. exact Phi1'. }
  assert (Hlo_iff : lo <= fn <-> inject_Z (Z.of_N w) <= BL * fn).
  { unfold lo. split; intro H.
    - assert (Hm : (inject_Z (Z.of_N w) / BL) * BL <= fn * BL)
        by (apply Qmult_le_compat_r; [exact H | exact HBL_nn]).
      rewrite (Qmult_comm (inject_Z (Z.of_N w) / BL) BL) in Hm.
      rewrite (Qmult_div_r (inject_Z (Z.of_N w)) BL HBL_nz) in Hm.
      rewrite (Qmult_comm fn BL) in Hm. exact Hm.
    - apply Qle_shift_div_r; [exact HBL_pos |]. rewrite Qmult_comm. exact H. }
  assert (Hhi_iff : fn < hi <-> BL * fn < inject_Z (Z.of_N (N.succ w))).
  { unfold hi. split; intro H.
    - assert (Hm : fn * BL < (inject_Z (Z.of_N (N.succ w)) / BL) * BL)
        by (apply Qmult_lt_compat_r; [exact HBL_pos | exact H]).
      rewrite (Qmult_comm (inject_Z (Z.of_N (N.succ w)) / BL) BL) in Hm.
      rewrite (Qmult_div_r (inject_Z (Z.of_N (N.succ w))) BL HBL_nz) in Hm.
      rewrite (Qmult_comm fn BL) in Hm. exact Hm.
    - apply Qlt_shift_div_l; [exact HBL_pos |]. rewrite Qmult_comm. exact H. }
  destruct (N.eqb Wval w) eqn:Eb1;
  destruct (Qle_bool lo fn) eqn:Eb2;
  destruct (Qle_bool hi fn) eqn:Eb3; simpl.
  - exfalso. apply N.eqb_eq in Eb1. subst w.
    apply Qle_bool_iff in Eb3.
    assert (Hlt_hi : fn < hi).
    { apply Hhi_iff. rewrite N2Z.inj_succ. unfold Z.succ. exact HW_hi. }
    exact (Qlt_not_le _ _ Hlt_hi Eb3).
  - exact (booleq_refl true).
  - exfalso. apply N.eqb_eq in Eb1. subst w.
    assert (Hle_lo : lo <= fn) by (apply Hlo_iff; apply Qlt_le_weak; exact HW_lo).
    apply Qle_bool_iff in Hle_lo. rewrite Hle_lo in Eb2. discriminate Eb2.
  - exfalso. apply N.eqb_eq in Eb1. subst w.
    assert (Hle_lo : lo <= fn) by (apply Hlo_iff; apply Qlt_le_weak; exact HW_lo).
    apply Qle_bool_iff in Hle_lo. rewrite Hle_lo in Eb2. discriminate Eb2.
  - exact (booleq_refl false).
  - exfalso.
    apply Qle_bool_iff in Eb2. apply Hlo_iff in Eb2.
    assert (Hlt_hi : fn < hi).
    { destruct (Qlt_le_dec fn hi) as [Hlt | Hle]; [exact Hlt |].
      apply Qle_bool_iff in Hle. rewrite Hle in Eb3. discriminate Eb3. }
    apply Hhi_iff in Hlt_hi.
    rewrite N2Z.inj_succ in Hlt_hi. unfold Z.succ in Hlt_hi.
    assert (H1 : inject_Z (Z.of_N w) < inject_Z (Z.of_N Wval + 1))
      by (exact (Qle_lt_trans _ _ _ Eb2 HW_hi)).
    assert (H2 : inject_Z (Z.of_N Wval) < inject_Z (Z.of_N w + 1))
      by (exact (Qlt_trans _ _ _ HW_lo Hlt_hi)).
    assert (Heq : Wval = w).
    { unfold Qlt in H1, H2. cbn [Qnum Qden inject_Z] in H1, H2. lia. }
    apply N.eqb_eq in Heq. rewrite Heq in Eb1. discriminate Eb1.
  - exact (booleq_refl false).
  - exact (booleq_refl false).
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Irrationality-Measure to Non-b-adic Witness Adapter                    *)
(* ------------------------------------------------------------------------- *)

Record IrratMeasureWitness (x : QReal) : Set := mkIrratMeasureWitness {
  imw_alpha   : N;
  imw_tau     : N;
  imw_tau_pos : NleS 1%N imw_tau;
  imw_c0      : Q;
  imw_c0_pos  : QltS 0 imw_c0;
  imw_bound   : forall (q : positive) (p : Z) (k : N),
    QleS (Qpow_N imw_c0 imw_tau)
         (Qpow_N (Qabs (inject_Z (Z.pos q) * qr_approx x k - inject_Z p)
                  + inject_Z (Z.pos q) * qpow2_neg k) imw_tau
          * Qpow_N (inject_Z (Z.pos q)) imw_alpha)
}.

Definition irrat_measure_to_nonbadic
  (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x)
  : NonBadicWitness b x.
Proof.
  set (alpha := imw_alpha x IM).
  set (tau := imw_tau x IM).
  set (c0 := imw_c0 x IM).
  set (E := ((alpha + tau - 1) / tau)%N).
  refine (mkNonBadicWitness b x Hb
    (fun n => c0 / Qpow_N (inject_Z (Z.of_N b)) (E * n)%N) _ _).
  - intro n.
    pose proof (imw_c0_pos x IM) as Hc0. hyp_Qlt Hc0 Pc0.
    hyp_Nle Hb Pb.
    assert (Hden_pos : 0 < Qpow_N (inject_Z (Z.of_N b)) (E * n)%N).
    { apply Qpower_0_lt. unfold Qlt, inject_Z. simpl. lia. }
    assert (Hpos : 0 < c0 / Qpow_N (inject_Z (Z.of_N b)) (E * n)%N).
    { apply Qlt_shift_div_l; [exact Hden_pos | rewrite Qmult_0_l; exact Pc0]. }
    goal_QltS_from Hpos.
  - intros n m k.
    hyp_Nle Hb Pb.
    pose proof (imw_tau_pos x IM) as Htau. hyp_Nle Htau Ptau.
    pose proof (imw_c0_pos x IM) as Hc0. hyp_Qlt Hc0 Pc0.
    set (Bn := Qpow_N (inject_Z (Z.of_N b)) n).
    set (BEn := Qpow_N (inject_Z (Z.of_N b)) (E * n)%N).
    set (S := Qabs (Bn * qr_approx x k - inject_Z m) + Bn * qpow2_neg k).
    assert (HBn_pos : 0 < Bn) by (unfold Bn; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
    assert (HBEn_pos : 0 < BEn) by (unfold BEn; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
    assert (HBEn_nn : 0 <= BEn) by (apply Qlt_le_weak; exact HBEn_pos).
    assert (HBEn_nz : ~ BEn == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBEn_pos).
    assert (HS_nonneg : 0 <= S).
    { unfold S.
      assert (H1 : 0 <= Qabs (Bn * qr_approx x k - inject_Z m)) by apply Qabs_nonneg.
      pose proof (qpow2_neg_pos k) as Hq2. hyp_Qlt Hq2 Pq2.
      assert (H2 : 0 < Bn * qpow2_neg k).
      { rewrite <- (Qmult_0_l (qpow2_neg k)). apply Qmult_lt_compat_r; [exact Pq2 | exact HBn_pos]. }
      rewrite <- (Qplus_0_l 0). apply Qplus_le_compat; [exact H1 | apply Qlt_le_weak; exact H2]. }
    assert (Hgoal : c0 / BEn <= S).
    { destruct (Qlt_le_dec S (c0 / BEn)) as [Hlt | Hle]; [| exact Hle].
      exfalso.
      assert (HSB_lt : S * BEn < c0).
      { assert (Hm : S * BEn < (c0 / BEn) * BEn)
          by (apply Qmult_lt_compat_r; [exact HBEn_pos | exact Hlt]).
        rewrite (Qmult_comm (c0 / BEn) BEn) in Hm.
        rewrite (Qmult_div_r c0 BEn HBEn_nz) in Hm. exact Hm. }
      assert (HSB_nonneg : 0 <= S * BEn).
      { rewrite <- (Qmult_0_l BEn). apply Qmult_le_compat_r; [exact HS_nonneg | exact HBEn_nn]. }
      destruct (N.pow b n) as [| q] eqn:Eqbn.
      { assert (Hbn_pos : (0 < Z.of_N (N.pow b n))%Z).
        { rewrite N2Z.inj_pow. apply Z.pow_pos_nonneg; lia. }
        rewrite Eqbn in Hbn_pos. simpl in Hbn_pos. lia. }
      assert (Hq_eq : inject_Z (Z.pos q) == Bn).
      { unfold Bn.
        assert (H1 : Qpow_N (inject_Z (Z.of_N b)) n == inject_Z (Z.of_N b ^ Z.of_N n)%Z).
        { apply Qeq_bool_iff. destruct (Qpow_N_inject_Z (Z.of_N b) n). reflexivity. }
        rewrite H1, <- N2Z.inj_pow, Eqbn. reflexivity. }
      assert (Himw : Qpow_N c0 tau <= Qpow_N S tau * Qpow_N (inject_Z (Z.pos q)) alpha).
      { pose proof (imw_bound x IM q m k) as Him.
        assert (Pim : Qpow_N c0 tau <=
                      Qpow_N (Qabs (inject_Z (Z.pos q) * qr_approx x k - inject_Z m)
                              + inject_Z (Z.pos q) * qpow2_neg k) tau
                      * Qpow_N (inject_Z (Z.pos q)) alpha)
          by (apply Qle_bool_iff; destruct Him; reflexivity).
        assert (HS_eq : Qabs (inject_Z (Z.pos q) * qr_approx x k - inject_Z m)
                        + inject_Z (Z.pos q) * qpow2_neg k == S).
        { unfold S. rewrite Hq_eq. reflexivity. }
        unfold Qpow_N in *. rewrite HS_eq in Pim. exact Pim. }
      assert (Halpha_le : (alpha <= E * tau)%N).
      { unfold E.
        pose proof (N.div_mod (alpha + tau - 1)%N tau ltac:(clear - Ptau; lia)) as Hdm.
        pose proof (N.mod_lt (alpha + tau - 1)%N tau ltac:(clear - Ptau; lia)) as Hml.
        rewrite N.mul_comm in Hdm. clear - Hdm Hml Ptau. lia. }
      assert (Hq_alpha_le : Qpow_N (inject_Z (Z.pos q)) alpha <= Qpow_N BEn tau).
      { assert (H1 : Qpow_N (inject_Z (Z.pos q)) alpha == inject_Z (Z.pos q ^ Z.of_N alpha)%Z).
        { apply Qeq_bool_iff. destruct (Qpow_N_inject_Z (Z.pos q) alpha). reflexivity. }
        assert (H2 : Qpow_N BEn tau == inject_Z ((Z.of_N b ^ Z.of_N (E * n)%N) ^ Z.of_N tau)%Z).
        { unfold BEn.
          assert (Ha : Qpow_N (inject_Z (Z.of_N b)) (E * n)%N == inject_Z (Z.of_N b ^ Z.of_N (E * n)%N)%Z).
          { apply Qeq_bool_iff. destruct (Qpow_N_inject_Z (Z.of_N b) (E * n)%N). reflexivity. }
          unfold Qpow_N at 1. rewrite Ha.
          apply Qeq_bool_iff. destruct (Qpow_N_inject_Z (Z.of_N b ^ Z.of_N (E * n)%N)%Z tau). reflexivity. }
        rewrite H1, H2.
        unfold Qle, inject_Z. simpl.
        rewrite !Z.mul_1_r.
        assert (Hqz : Z.pos q = (Z.of_N b ^ Z.of_N n)%Z).
        { change (Z.pos q) with (Z.of_N (N.pos q)). rewrite <- Eqbn, N2Z.inj_pow. reflexivity. }
        rewrite Hqz. rewrite <- !Z.pow_mul_r by (clear; lia).
        apply Z.pow_le_mono_r; [clear - Pb; lia |].
        rewrite N2Z.inj_mul.
        assert (HleZ : (Z.of_N alpha <= Z.of_N E * Z.of_N tau)%Z)
          by (rewrite <- N2Z.inj_mul; clear - Halpha_le; lia).
        assert (Hmul_eq : (Z.of_N E * Z.of_N n * Z.of_N tau = Z.of_N n * (Z.of_N E * Z.of_N tau))%Z)
          by (generalize (Z.of_N E) (Z.of_N n) (Z.of_N tau); clear; intros u v w; ring).
        rewrite Hmul_eq.
        apply Z.mul_le_mono_nonneg_l; [clear; lia | exact HleZ]. }
      assert (Htau_nz : tau <> 0%N) by (clear - Ptau; lia).
      assert (Hcomb : Qpow_N c0 tau <= Qpow_N (S * BEn) tau).
      { assert (Hmul_pow : Qpow_N (S * BEn) tau == Qpow_N S tau * Qpow_N BEn tau).
        { destruct tau as [| tp]; [reflexivity |].
          change (Qpower_positive (S * BEn) tp == Qpower_positive S tp * Qpower_positive BEn tp).
          apply Qmult_power_positive. }
        rewrite Hmul_pow.
        eapply Qle_trans; [exact Himw |].
        rewrite (Qmult_comm (Qpow_N S tau) (Qpow_N (inject_Z (Z.pos q)) alpha)),
                (Qmult_comm (Qpow_N S tau) (Qpow_N BEn tau)).
        apply Qmult_le_compat_r; [exact Hq_alpha_le |].
        apply Qpower_0_le. exact HS_nonneg. }
      assert (Hstrict : Qpow_N (S * BEn) tau < Qpow_N c0 tau).
      { destruct tau as [| tp]; [exfalso; apply Htau_nz; reflexivity |].
        change (Qpower_positive (S * BEn) tp < Qpower_positive c0 tp).
        assert (Hposstep : forall p : positive, Qpower_positive (S * BEn) p < Qpower_positive c0 p).
        { intro p. induction p using Pos.peano_ind.
          - simpl. exact HSB_lt.
          - rewrite <- Pos.add_1_r, !Qpower_plus_positive.
            change (Qpower_positive (S * BEn) 1) with (S * BEn).
            change (Qpower_positive c0 1) with c0.
            assert (Hstep1 : Qpower_positive (S * BEn) p * (S * BEn) <=
                             Qpower_positive (S * BEn) p * c0).
            { rewrite (Qmult_comm (Qpower_positive (S * BEn) p) (S * BEn)),
                      (Qmult_comm (Qpower_positive (S * BEn) p) c0).
              apply Qmult_le_compat_r;
                [apply Qlt_le_weak; exact HSB_lt | apply Qpower_pos_positive; exact HSB_nonneg]. }
            assert (Hstep2 : Qpower_positive (S * BEn) p * c0 <
                             Qpower_positive c0 p * c0).
            { apply Qmult_lt_compat_r; [exact Pc0 | exact IHp]. }
            exact (Qle_lt_trans _ _ _ Hstep1 Hstep2). }
        exact (Hposstep tp). }
      exact (Qlt_not_le _ _ Hstrict Hcomb). }
    apply Qle_bool_iff in Hgoal.
    change (BoolEq (Qle_bool (c0 / BEn) S) true).
    rewrite Hgoal.
    exact (booleq_refl true).
Defined.
