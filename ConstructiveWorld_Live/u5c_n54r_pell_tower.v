(* ========================================================================= *)
(* Module   : u5c_n54r_pell_tower                                           *)
(* Mission.  Pell negative-branch convergent tower of the sqrt(2) Newton    *)
(*   spectrum, both spectral ends closed at the loglog tier: the convergent *)
(*   family pt: (p,q) -> (3p+4q, 2p+3q) from (1,1) with exact gap           *)
(*   p^2+1 = 2q^2; the double tower 2^(2^n) <= wden(n) <= 2^(2^(n+1)-2)     *)
(*   and delta(n) == 2^(2^n)/wden(n)^2 so delta(n) <= 2^(-2^n); the window  *)
(*   core (a convergent inside the error window forbids a strict win); the  *)
(*   lower canon 7^(2^n) <= b gives no UWin(n,b); the upper canon           *)
(*   UWin(b, log2(log2 b)+3) from 6b^2 <= 2^(2^m).                          *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*   SumInvFactEscape, UpReqBanachNormOpp, UpReqIrrationalCriterion,        *)
(*   UpReqSqrt3Irrational, u5c_dm_escape_window, u5c_n54_ot_spectrum,       *)
(*   u5c_sqrt2_closed_measure, u5c_sqrt5_closed_measure; Stdlib QArith/     *)
(*   Qabs/ZArith/Znumtheory/Arith/PeanoNat/Bool/Lia/Setoid/Morphisms/Qfield.*)
(* References. UpReqSqrt3Irrational (ir2_x/ir2_delta/ir2_e, Q order lemmas);*)
(*   u5c_dm_escape_window (dmew_Qinv_1p); u5c_n54_ot_spectrum (n54_uwin,    *)
(*   n54_win_at, n54_wtrack/wnum/wden, n54_x_eq_wnum, n54_pos_le_Z);        *)
(*   NsepBudgetVerify.v (landing form: header and tail audit style).        *)
(* Constructivity. Statement faces are Set-carried: Q order rides QltT/     *)
(*   QleT'/QeqT, nat order rides NatLe, integer/nat equality rides Id over  *)
(*   Z.eqb/Nat.eqb/Z.leb, negative faces ride Empty_set; zero Prop          *)
(*   statements, zero Prop premise slots.  Every named face closes          *)
(*   transparent (Defined); no Qed anywhere, so no pure Prop bridge needs   *)
(*   declaring: constructive Prop reasoning (Z gap algebra by lia/nia, nat  *)
(*   tower induction, Qeq chains) stays in proof bodies; vm_compute is      *)
(*   confined to the pin n54r_pell_smoke; zero axioms/admits/classical.     *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                   *)
(*   u5c_n54r_pell_tower.v                                                  *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import SumInvFactEscape.
Require Import UpReqBanachNormOpp.
Require Import UpReqIrrationalCriterion.
Require Import UpReqSqrt3Irrational.
Require Import u5c_dm_escape_window.
Require Import u5c_sqrt2_closed_measure.
Require Import u5c_sqrt5_closed_measure.
Require Import u5c_n54_ot_spectrum.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  ZArith.Znumtheory
  Arith.Arith Arith.PeanoNat Bool.Bool.
From Stdlib Require Import Lia Setoid Morphisms Qfield.

(* ============================================================ *)
(* S-: reconciliation bridges (Set carriers over boolean        *)
(* reflections)                                                 *)
(* ============================================================ *)

(* boolean identity lift: a boolean equality proof becomes the Set Id face *)
Definition n54r_id_of_eq (b : bool) (H : b = true) : Id b true.
Proof. rewrite <- H. apply id_refl. Defined.

(* Z.pos p reconciled with Z.of_nat (Pos.to_nat p) *)
Lemma n54r_zpos_eq : forall p : positive,
  Id (Z.eqb (Z.pos p) (Z.of_nat (Pos.to_nat p))) true.
Proof.
  induction p as [p IH|p IH|].
  - apply n54r_id_of_eq. apply (proj2 (Z.eqb_eq _ _)).
    replace (Pos.to_nat (xI p)) with (2 * Pos.to_nat p + 1)%nat
      by (rewrite Pos2Nat.inj_xI; lia).
    rewrite Nat2Z.inj_add, Nat2Z.inj_mul.
    change (Z.pos (xI p)) with (Z.pos (xO p) + 1)%Z.
    rewrite ir2_zpos_xo.
    pose proof (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ IH)) as IHp.
    rewrite IHp. reflexivity.
  - apply n54r_id_of_eq. apply (proj2 (Z.eqb_eq _ _)).
    replace (Pos.to_nat (xO p)) with (2 * Pos.to_nat p)%nat
      by (rewrite Pos2Nat.inj_xO; lia).
    rewrite Nat2Z.inj_mul, ir2_zpos_xo.
    pose proof (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ IH)) as IHp.
    rewrite IHp. reflexivity.
  - apply n54r_id_of_eq. apply (proj2 (Z.eqb_eq _ _)). reflexivity.
Defined.

(* Z-layer 2-powers reconciled with nat 2-powers *)
Lemma n54r_zpow_nat : forall n : nat,
  Id (Z.eqb (2 ^ (Z.of_nat n))%Z (Z.of_nat (2 ^ n))) true.
Proof.
  intro n. apply n54r_id_of_eq. apply (proj2 (Z.eqb_eq _ _)).
  induction n as [|n IH].
  - reflexivity.
  - rewrite Nat.pow_succ_r'.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite IH, Nat2Z.inj_mul. reflexivity.
Defined.

(* Qinv of a positive-over-one fraction, in QeqT carrier form *)
Lemma n54r_inv1p : forall c : positive, QeqT (Qinv ((Z.pos c) # 1)) (1 # c)%Q.
Proof. exact dmew_Qinv_1p. Defined.

(* right-multiplication cancellation: 0 < m and u*m <= v*m give u <= v *)
Lemma n54r_qle_cancel_r : forall u v m : Q,
  QltT 0 m -> QleT' (u * m) (v * m) -> QleT' u v.
Proof.
  intros u v m Hm H.
  pose proof (QltT_to_Qlt _ _ Hm) as Hmp.
  pose proof (QleT'_to_Qle _ _ H) as Hp.
  destruct (Qlt_le_dec u v) as [Hlt|Hle].
  - apply Qle_to_QleT'. apply Qlt_le_weak. exact Hlt.
  - destruct (Qlt_le_dec v u) as [Hlt2|Hle2].
    + exfalso. apply (Qlt_not_le (v * m) (u * m)).
      * apply (Qmult_lt_compat_r v u m Hmp Hlt2).
      * exact Hp.
    + apply Qle_to_QleT'. exact Hle2.
Defined.

(* ============================================================ *)
(* S0: the Pell negative-branch convergent family               *)
(* ============================================================ *)

Fixpoint n54r_pt (k : nat) : positive * positive :=
  match k with
  | O => (1%positive, 1%positive)
  | Datatypes.S j =>
      let '(p, q) := n54r_pt j in
      ((3 * p + 4 * q)%positive, (2 * p + 3 * q)%positive)
  end.

Definition n54r_pnum (k : nat) : positive := fst (n54r_pt k).
Definition n54r_pden (k : nat) : positive := snd (n54r_pt k).

(* exact integer gap (Pell identity): p^2 + 1 = 2q^2 *)
Lemma n54r_pt_sq : forall k : nat,
  Id (Z.eqb (Z.pos (n54r_pnum k) * Z.pos (n54r_pnum k) + 1)
            (2 * (Z.pos (n54r_pden k) * Z.pos (n54r_pden k)))) true.
Proof.
  assert (Hmain : forall k : nat,
    (Z.pos (fst (n54r_pt k)) * Z.pos (fst (n54r_pt k)) + 1
     = 2 * (Z.pos (snd (n54r_pt k)) * Z.pos (snd (n54r_pt k))))%Z).
  { induction k as [|k IH].
    - cbn [n54r_pt fst snd]. cbn. lia.
    - destruct (n54r_pt k) as [c d] eqn:E.
      cbn [n54r_pt]. rewrite E. cbn [fst snd] in IH |- *.
      rewrite !Pos2Z.inj_add, !Pos2Z.inj_mul.
      nia. }
  intro k.
  apply n54r_id_of_eq. apply (proj2 (Z.eqb_eq _ _)). apply Hmain.
Defined.

(* p >= q on the positive part *)
Lemma n54r_pt_pgeq : forall k : nat,
  NatLe (Pos.to_nat (n54r_pden k)) (Pos.to_nat (n54r_pnum k)).
Proof.
  assert (Hmain : forall k : nat,
    (snd (n54r_pt k) <= fst (n54r_pt k))%positive).
  { induction k as [|k IH].
    - cbn [n54r_pt fst snd]. apply Pos.le_refl.
    - destruct (n54r_pt k) as [c d] eqn:E.
      cbn [n54r_pt]. rewrite E. cbn [fst snd] in IH |- *.
      apply (proj2 (Pos2Nat.inj_le _ _)).
      pose proof (proj1 (Pos2Nat.inj_le _ _) IH) as Hnat.
      rewrite !Pos2Nat.inj_add, !Pos2Nat.inj_mul.
      cbn [Pos.to_nat]. lia. }
  intro k. apply NatLe_lift.
  apply (proj1 (Pos2Nat.inj_le _ _)). apply Hmain.
Defined.

(* denominator single-exponential tower: 5^k <= q_k *)
Lemma n54r_pt_qgrow : forall k : nat,
  NatLe (5 ^ k) (Pos.to_nat (n54r_pden k)).
Proof.
  intro k. apply NatLe_lift.
  induction k as [|k IH].
  - cbn [n54r_pden n54r_pt fst snd]. cbn. lia.
  - destruct (n54r_pt k) as [c d] eqn:E.
    unfold n54r_pden in IH |- *.
    cbn [n54r_pt]. rewrite E. rewrite E in IH.
    cbn [snd] in IH |- *.
    pose proof (n54r_pt_pgeq k) as Hpg.
    assert (Hpgp : (n54r_pden k <= n54r_pnum k)%positive)
      by (apply (proj2 (Pos2Nat.inj_le _ _)); exact (NatLe_drop _ _ Hpg)).
    unfold n54r_pden, n54r_pnum in Hpgp.
    rewrite E in Hpgp.
    cbn [snd fst] in Hpgp.
    rewrite Nat.pow_succ_r'.
    apply (proj2 (Nat2Z.inj_le _ _)).
    rewrite Nat2Z.inj_mul.
    assert (Hzp : forall w : positive, (Z.pos w = Z.of_nat (Pos.to_nat w))%Z)
      by (intro w; exact (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_zpos_eq w)))).
    rewrite <- !Hzp.
    rewrite !Pos2Z.inj_add, !Pos2Z.inj_mul.
    pose proof (n54_pos_le_Z _ _ Hpgp) as Hz.
    pose proof (proj1 (Nat2Z.inj_le _ _) IH) as IHZ.
    rewrite <- Hzp in IHZ.
    lia.
Defined.

(* denominator upper tower: q_k <= 7^k (from p <= 2q and q_{k+1} = 2p+3q) *)
Lemma n54r_pt_qub : forall k : nat,
  NatLe (Pos.to_nat (n54r_pden k)) (7 ^ k).
Proof.
  assert (H2q : forall k : nat,
    (Pos.to_nat (n54r_pnum k) <= 2 * Pos.to_nat (n54r_pden k))%nat).
  { intro k.
    pose proof (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_pt_sq k))) as Hsq.
    pose proof (Pos2Z.is_pos (n54r_pden k)) as Hq0.
    nia. }
  assert (Hmain : forall k : nat,
    (Pos.to_nat (n54r_pden k) <= 7 ^ k)%nat).
  { induction k as [|k IH].
    - cbn [n54r_pden n54r_pt fst snd]. cbn. lia.
    - destruct (n54r_pt k) as [c d] eqn:E.
      unfold n54r_pden in IH |- *.
      cbn [n54r_pt]. rewrite E. rewrite E in IH.
      cbn [snd] in IH |- *.
      pose proof (H2q k) as H2.
      unfold n54r_pnum, n54r_pden in H2.
      rewrite E in H2. cbn [fst snd] in H2.
      rewrite Nat.pow_succ_r'.
      apply (proj2 (Nat2Z.inj_le _ _)).
      rewrite Nat2Z.inj_mul.
      assert (Hzp : forall w : positive, (Z.pos w = Z.of_nat (Pos.to_nat w))%Z)
        by (intro w; exact (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_zpos_eq w)))).
      rewrite <- !Hzp.
      rewrite !Pos2Z.inj_add, !Pos2Z.inj_mul.
      pose proof (proj1 (Nat2Z.inj_le _ _) IH) as IHZ.
      rewrite <- !Hzp in IHZ.
      replace (Z.of_nat 7) with 7%Z in IHZ |- * by reflexivity.
      pose proof (proj1 (Nat2Z.inj_le _ _) H2) as H2Z.
      rewrite !Nat2Z.inj_mul in H2Z.
      rewrite <- !Hzp in H2Z.
      replace (Z.of_nat 2) with 2%Z in H2Z by reflexivity.
      lia. }
  intro k. apply NatLe_lift. apply Hmain.
Defined.

(* numeric witness (recomputation law): pt(3) = 239/169 *)
Lemma n54r_pell_smoke :
  QeqT ((Z.pos (n54r_pnum 3)) # (n54r_pden 3))%Q (239 # 169)%Q.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* S1: the wtrack double tower and the exact delta tower        *)
(* ============================================================ *)

(* power split (nat layer, exponent bookkeeping closed by lia) *)
Lemma n54r_pow2split : forall j : nat,
  Id (Nat.eqb (2 ^ (2 ^ (Datatypes.S j))) (2 ^ (2 ^ j) * 2 ^ (2 ^ j))) true.
Proof.
  intro j. apply n54r_id_of_eq. apply (proj2 (Nat.eqb_eq _ _)).
  rewrite Nat.pow_succ_r'. rewrite <- Nat.pow_add_r. f_equal. lia.
Defined.

Lemma n54r_pow4split : forall j : nat, NatLe 1 j ->
  Id (Nat.eqb (2 ^ (2 ^ (Datatypes.S (Datatypes.S j)) - 2))
              (4 * (2 ^ (2 ^ (Datatypes.S j) - 2)
                    * 2 ^ (2 ^ (Datatypes.S j) - 2)))) true.
Proof.
  intros j Hj.
  apply n54r_id_of_eq. apply (proj2 (Nat.eqb_eq _ _)).
  assert (Hj2 : (2 <= 2 ^ (Datatypes.S j))%nat).
  { rewrite Nat.pow_succ_r'.
    pose proof (Nat.pow_le_mono_r 2%nat 0%nat j (ltac:(lia)) (Nat.le_0_l j)) as H1.
    replace (2 ^ 0)%nat with 1%nat in H1 by reflexivity.
    lia. }
  replace (2 ^ (Datatypes.S (Datatypes.S j)) - 2)%nat
    with (2 * (2 ^ (Datatypes.S j) - 2) + 2)%nat
    by (replace (2 ^ (Datatypes.S (Datatypes.S j)))%nat
          with (2 * 2 ^ (Datatypes.S j))%nat
          by reflexivity;
        lia).
  replace (2 * (2 ^ (Datatypes.S j) - 2) + 2)%nat
    with ((2 ^ (Datatypes.S j) - 2) + ((2 ^ (Datatypes.S j) - 2) + 2))%nat
    by lia.
  rewrite Nat.pow_add_r.
  rewrite Nat.pow_add_r.
  replace (2 ^ 2)%nat with 4%nat by reflexivity.
  ring.
Defined.

(* wnum^2 - 2*wden^2 = 2^(2^n) (the d invariant, squared stepwise) *)
Lemma n54r_wsq : forall n : nat,
  Id (Z.eqb (Z.pos (n54_wnum n) * Z.pos (n54_wnum n)
             - 2 * (Z.pos (n54_wden n) * Z.pos (n54_wden n)))
            (Z.of_nat (2 ^ (2 ^ n)))) true.
Proof.
  intro n. apply n54r_id_of_eq. apply (proj2 (Z.eqb_eq _ _)).
  induction n as [|n IH].
  - cbn. lia.
  - destruct (n54_wtrack n) as [c d] eqn:E.
    unfold n54_wnum, n54_wden in IH |- *.
    cbn [n54_wtrack]. rewrite E. rewrite E in IH.
    cbn [fst snd] in IH |- *.
    replace (2 ^ (2 ^ (Datatypes.S n)))%nat
      with ((2 ^ (2 ^ n)) * (2 ^ (2 ^ n)))%nat
      by (symmetry;
          exact (proj1 (Nat.eqb_eq _ _)
                   (id_eq_SI _ _ _ (n54r_pow2split n)))).
    rewrite Nat2Z.inj_mul.
    repeat (rewrite ?Pos2Z.inj_mul; rewrite ?Pos2Z.inj_add).
    assert (Hsq : ((Z.pos c * Z.pos c - 2 * (Z.pos d * Z.pos d))
                   * (Z.pos c * Z.pos c - 2 * (Z.pos d * Z.pos d))
                   = Z.of_nat (2 ^ 2 ^ n) * Z.of_nat (2 ^ 2 ^ n))%Z)
      by nia.
    nia.
Defined.

(* wden <= wnum on the positive part (step gap (a-b)^2 + b^2 >= 0) *)
Lemma n54r_wge : forall n : nat,
  NatLe (Pos.to_nat (n54_wden n)) (Pos.to_nat (n54_wnum n)).
Proof.
  assert (Hmain : forall n : nat,
    (snd (n54_wtrack n) <= fst (n54_wtrack n))%positive).
  { induction n as [|n IH].
    - cbn [n54_wtrack fst snd]. apply (proj2 (Pos2Nat.inj_le _ _)). cbn. lia.
    - destruct (n54_wtrack n) as [c d] eqn:E.
      unfold n54_wden, n54_wnum.
      cbn [n54_wtrack]. rewrite E. cbn [fst snd] in IH |- *.
      apply (proj2 (Pos2Nat.inj_le _ _)).
      pose proof (proj1 (Pos2Nat.inj_le _ _) IH) as Hnat.
      rewrite !Pos2Nat.inj_add, !Pos2Nat.inj_mul.
      cbn [Pos.to_nat]. nia. }
  intro n. apply NatLe_lift.
  apply (proj1 (Pos2Nat.inj_le _ _)). apply Hmain.
Defined.

(* wden >= 2^(2^n) for n >= 1 (b_{n+1} = 2 a_n b_n >= 2 b_n^2) *)
Lemma n54r_wden_lb : forall n : nat, NatLe 1 n ->
  NatLe (2 ^ (2 ^ n)) (Pos.to_nat (n54_wden n)).
Proof.
  assert (Hmain : forall n : nat,
    (2 ^ (2 ^ (Datatypes.S n)) <= Pos.to_nat (n54_wden (Datatypes.S n)))%nat).
  { induction n as [|n IH].
    - cbn [n54_wden n54_wtrack fst snd]. cbn. lia.
    - destruct (n54_wtrack n) as [c d] eqn:E.
      unfold n54_wden in IH |- *.
      cbn [n54_wtrack] in IH |- *. rewrite E in IH |- *.
      cbn [fst snd] in IH |- *.
      pose proof (n54r_wge (Datatypes.S n)) as Hge.
      assert (Hgep : (n54_wden (Datatypes.S n) <= n54_wnum (Datatypes.S n))%positive)
        by (apply (proj2 (Pos2Nat.inj_le _ _)); exact (NatLe_drop _ _ Hge)).
      unfold n54_wden, n54_wnum in Hgep.
      cbn [n54_wtrack] in Hgep.
      rewrite E in Hgep.
      cbn [snd fst] in Hgep.
      pose proof (proj1 (Pos2Nat.inj_le _ _) Hgep) as HgeN.
      rewrite !Pos2Nat.inj_mul, !Pos2Nat.inj_add in HgeN |- *.
      cbn [Pos.to_nat] in HgeN.
      replace (2 ^ (2 ^ (Datatypes.S (Datatypes.S n))))%nat
        with ((2 ^ (2 ^ (Datatypes.S n))) * (2 ^ (2 ^ (Datatypes.S n))))%nat
        by (symmetry;
            exact (proj1 (Nat.eqb_eq _ _)
                     (id_eq_SI _ _ _ (n54r_pow2split (Datatypes.S n))))).
      nia. }
  intros n Hn. destruct n as [|n'].
  - pose proof (NatLe_drop _ _ Hn). lia.
  - apply NatLe_lift. apply (Hmain n').
Defined.

(* wnum <= 2 wden for n >= 1 (the Z-layer form of x <= 3/2) *)
Lemma n54r_wle2Z : forall n : nat, NatLe 1 n ->
  Id (Z.leb (2 * Z.pos (n54_wnum n)) (3 * Z.pos (n54_wden n))) true.
Proof.
  intros n Hn.
  pose proof (ir2_x_ub n (NatLe_drop _ _ Hn)) as Hub.
  setoid_rewrite (n54_x_eq_wnum n) in Hub.
  unfold Qle in Hub. cbn [Qnum Qden] in Hub.
  apply n54r_id_of_eq. apply (proj2 (Z.leb_le _ _)). lia.
Defined.

(* wden <= 2^(2^(n+1)-2) for all n (b_{n+1} = 2 a_n b_n <= 4 b_n^2) *)
Lemma n54r_wden_ub : forall n : nat,
  NatLe (Pos.to_nat (n54_wden n)) (2 ^ (2 ^ (Datatypes.S n) - 2)).
Proof.
  assert (Hle2 : forall n : nat,
    (Pos.to_nat (n54_wnum n) <= 2 * Pos.to_nat (n54_wden n))%nat).
  { intros n. destruct n as [|n'].
    { cbn [n54_wnum n54_wden n54_wtrack fst snd]. cbn. lia. }
    pose proof (n54r_wle2Z (Datatypes.S n')
                  (NatLe_lift 1 (Datatypes.S n') (ltac:(lia)))) as Hz.
    pose proof (proj1 (Z.leb_le _ _) (id_eq_SI _ _ _ Hz)) as Hzp.
    lia. }
  assert (Hmain : forall n : nat,
    (Pos.to_nat (n54_wden n) <= 2 ^ (2 ^ (Datatypes.S n) - 2))%nat).
  { induction n as [|n IH].
    - cbn [n54_wden n54_wtrack fst snd]. cbn. lia.
    - destruct n as [|n'].
      { replace (2 ^ (2 ^ (Datatypes.S (Datatypes.S 0)) - 2))%nat
          with 4%nat by reflexivity.
        unfold n54_wden. cbn. lia. }
      destruct (n54_wtrack n') as [c d] eqn:E.
      unfold n54_wden in IH |- *.
      cbn [n54_wtrack] in IH |- *. rewrite E in IH |- *.
      cbn [fst snd] in IH |- *.
      pose proof (Hle2 (Datatypes.S n')) as H2.
      unfold n54_wnum, n54_wden in H2.
      cbn [n54_wtrack] in H2.
      rewrite E in H2. cbn [fst snd] in H2.
      pose proof (n54r_wge (Datatypes.S n')) as Hge.
      assert (Hgep : (n54_wden (Datatypes.S n') <= n54_wnum (Datatypes.S n'))%positive)
        by (apply (proj2 (Pos2Nat.inj_le _ _)); exact (NatLe_drop _ _ Hge)).
      unfold n54_wden, n54_wnum in Hgep.
      cbn [n54_wtrack] in Hgep.
      rewrite E in Hgep.
      cbn [snd fst] in Hgep.
      pose proof (proj1 (Pos2Nat.inj_le _ _) Hgep) as HgeN.
      pose proof H2 as H2N.
      pose proof IH as IHN.
      rewrite !Pos2Nat.inj_mul, !Pos2Nat.inj_add in HgeN, H2N |- *.
      rewrite !Pos2Nat.inj_mul in IHN.
      cbn [Pos.to_nat] in HgeN, H2N, IHN.
      replace (2 ^ (2 ^ (Datatypes.S (Datatypes.S (Datatypes.S n'))) - 2))%nat
        with (4 * ((2 ^ (2 ^ (Datatypes.S (Datatypes.S n')) - 2))
                    * (2 ^ (2 ^ (Datatypes.S (Datatypes.S n')) - 2))))%nat
        by (symmetry;
            exact (proj1 (Nat.eqb_eq _ _)
                     (id_eq_SI _ _ _
                       (n54r_pow4split (Datatypes.S n')
                         (NatLe_lift 1 (Datatypes.S n') (ltac:(lia))))))).
      nia. }
  intro n. apply NatLe_lift. apply Hmain.
Defined.

(* exact delta tower: delta(n) == 2^(2^n)/wden(n)^2 *)
Lemma n54r_delta_eq : forall n : nat,
  QeqT (ir2_delta n)
       ((Z.of_nat (2 ^ (2 ^ n))) # (n54_wden n * n54_wden n)%positive)%Q.
Proof.
  intro n. apply qeq_imp_qeqT. unfold ir2_delta.
  setoid_rewrite (n54_x_eq_wnum n).
  assert (Hxx : (((Z.pos (n54_wnum n)) # (n54_wden n))%Q
                 * ((Z.pos (n54_wnum n)) # (n54_wden n))%Q
                 == ((Z.pos (n54_wnum n) * Z.pos (n54_wnum n))
                     # (n54_wden n * n54_wden n)%positive)%Q)).
  { unfold Qmult. reflexivity. }
  rewrite Hxx.
  pose proof (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_wsq n))) as Hwsq.
  rewrite <- Hwsq.
  unfold Qminus, Qeq. cbn [Qminus Qplus Qopp Qnum Qden].
  rewrite !Pos2Z.inj_mul.
  ring.
Defined.

(* delta double-exponential upper bound: delta(n) <= 2^(-2^n) for n >= 1 *)
Lemma n54r_delta_upper : forall n : nat, NatLe 1 n ->
  QleT' (ir2_delta n) (Qinv ((Z.of_nat (2 ^ (2 ^ n))) # 1)).
Proof.
  intros n Hn. apply Qle_to_QleT'.
  pose proof (qeqT_imp_qeq _ _ (n54r_delta_eq n)) as Hde.
  rewrite Hde.
  pose proof (NatLe_drop _ _ (n54r_wden_lb n Hn)) as Hlb.
  assert (H1 : (Z.of_nat 1 <= Z.of_nat (2 ^ (2 ^ n)))%Z).
  { apply (proj1 (Nat2Z.inj_le _ _)).
    pose proof (Nat.pow_le_mono_r 2%nat 0%nat (2 ^ n)%nat (ltac:(lia))
                  (Nat.le_0_l _)) as HP.
    replace (2 ^ 0)%nat with 1%nat in HP by reflexivity.
    exact HP. }
  apply (proj1 (Nat2Z.inj_le _ _)) in Hlb.
  assert (Hzp : forall w : positive, (Z.pos w = Z.of_nat (Pos.to_nat w))%Z)
    by (intro w; exact (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_zpos_eq w)))).
  rewrite <- !Hzp in Hlb.
  apply (ir2_le_inv ((Z.of_nat (2 ^ (2 ^ n))) # 1)
           ((Z.of_nat (2 ^ (2 ^ n))) # (n54_wden n * n54_wden n)%positive)).
  { unfold Qlt. cbn [Qnum Qden]. lia. }
  { unfold Qle, Qmult. cbn [Qnum Qden Qinv].
    rewrite !Pos2Z.inj_mul.
    nia. }
Defined.

(* ============================================================ *)
(* S2: window core -- a convergent inside the error window      *)
(* forbids a strict win                                         *)
(* ============================================================ *)

Lemma n54r_pell_win_core : forall (p q : positive) (n : nat),
  QleT' ((Z.pos q # 1)%Q) ((Z.pos p # 1)%Q) ->
  Id (Z.eqb (Z.pos p * Z.pos p + 1) (2 * (Z.pos q * Z.pos q))) true ->
  QleT' ((Z.pos p # q)%Q) (ir2_x n) ->
  QleT' ((5 # 1)%Q) (ir2_delta n * ((Z.pos (q * q)%positive) # 1)%Q) ->
  QleT' (Qabs (((Z.pos p # q)%Q - ir2_x n)%Q)) (ir2_e n).
Proof.
  intros p q n Hp1 Hsq1 Hle1 H51.
  assert (Hp : (Z.pos q <= Z.pos p)%Z).
  { pose proof (QleT'_to_Qle _ _ Hp1) as Hz.
    unfold Qle in Hz. cbn [Qnum Qden] in Hz. lia. }
  pose proof (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ Hsq1)) as Hsq.
  pose proof (QleT'_to_Qle _ _ Hle1) as Hle.
  pose proof (QleT'_to_Qle _ _ H51) as H5.
  pose proof (ir2_x_pos n) as Hxp.
  pose proof (ir2_delta_ge0 n) as Hd0.
  pose proof (ir2_x_lb n) as Hx57.
  apply Qle_to_QleT'.
  assert (Hqle : forall u v : Q, u == v -> Qle u v).
  { intros u v Huv. rewrite Huv. apply Qle_refl. }
  assert (Hpq0 : Qle 0 ((Z.pos p # q)%Q)).
  { apply Qlt_le_weak. unfold Qlt. cbn [Qnum Qden]. lia. }
  assert (Hpp : ((Z.pos p # q)%Q * (Z.pos p # q)%Q
                 == ((Z.pos p * Z.pos p) # (q * q)%positive)%Q)).
  { unfold Qmult, Qeq. cbn [Qnum Qden]. ring. }
  assert (Hs1 : Qlt ((Z.pos p # q)%Q * (Z.pos p # q)%Q) 2%Q).
  { rewrite Hpp. unfold Qlt, Qmult. cbn [Qnum Qden].
    rewrite Pos2Z.inj_mul. lia. }
  pose proof (ir2_sq_ge2 n) as Hx2.
  assert (Hqx : Qlt ((Z.pos p # q)%Q) (ir2_x n)).
  { apply (ir2_lt_of_sq (ir2_x n) (Z.pos p # q)%Q);
      [apply Qlt_le_weak; exact Hxp | exact Hpq0 |].
    apply (Qlt_le_trans _ 2%Q _); [exact Hs1 | exact Hx2]. }
  rewrite (Qabs_Qminus ((Z.pos p # q)%Q) (ir2_x n)).
  rewrite (ir2_abs_sub (ir2_x n) (Z.pos p # q)%Q)
    by (apply Qlt_le_weak; exact Hqx).
  unfold ir2_e.
  (* 5/q^2 <= delta *)
  assert (H5' : Qle (((5 # 1)%Q) * Qinv ((Z.pos (q * q)%positive) # 1))
                    (ir2_delta n)).
  { pose proof H5 as H5u.
    unfold Qle, Qmult, Qinv in H5u |- *.
    cbn [Qmult Qnum Qden Qinv] in H5u |- *.
    rewrite !Pos2Z.inj_mul in H5u |- *.
    nia. }
  (* 2/q^2 <= (2/5) delta *)
  assert (H25 : Qle (((2 # 1)%Q) * Qinv ((Z.pos (q * q)%positive) # 1))
                    (((2 # 5)%Q) * ir2_delta n)).
  { apply (Qle_trans _ (((2 # 5)%Q) * (((5 # 1)%Q)
                          * Qinv ((Z.pos (q * q)%positive) # 1)))%Q).
    { assert (Heq25 : (((2 # 5)%Q) * ((5 # 1)%Q)
                        * Qinv ((Z.pos (q * q)%positive) # 1)
                       == ((2 # 1)%Q) * Qinv ((Z.pos (q * q)%positive) # 1))%Q)
        by ring.
      rewrite Heq25. apply Qle_refl. }
    { apply (ir2_mult_le_compat_l _ _ (2 # 5)%Q);
        [exact H5' | unfold Qle; cbn [Qnum Qden]; lia]. } }
  (* half-width chain: 1 <= p/q and 7/5 <= x give delta + 1/q^2 <= *)
  (* (delta/2) * (p/q + x)                                        *)
  assert (Hle2 : Qle 1%Q ((Z.pos p # q)%Q)).
  { unfold Qle. cbn [Qnum Qden]. lia. }
  assert (Hd12 : Qle 0%Q (((1 # 2)%Q) * ir2_delta n)%Q).
  { apply (Qle_trans 0%Q (((1 # 2)%Q) * 0%Q)%Q).
    { apply Hqle. ring. }
    { apply (ir2_mult_le_compat_l 0%Q (ir2_delta n) (1 # 2)%Q);
        [exact Hd0 | unfold Qle; cbn [Qnum Qden]; lia]. } }
  assert (Hq5 : Qle ((1 # (q * q)%positive)%Q) (((1 # 5)%Q) * ir2_delta n)).
  { pose proof H5' as H55.
    unfold Qle, Qmult, Qinv in H55 |- *.
    cbn [Qmult Qnum Qden Qinv] in H55 |- *.
    rewrite !Pos2Z.inj_mul in H55 |- *.
    nia. }
  assert (Hhalf : Qle (ir2_delta n + (1 # (q * q)%positive)%Q)
                      ((((1 # 2)%Q) * ir2_delta n)
                       * ((Z.pos p # q)%Q + ir2_x n)%Q)%Q).
  { apply (Qle_trans _ (ir2_delta n + ((1 # 5)%Q) * ir2_delta n)%Q).
    { apply Qplus_le_compat; [apply Qle_refl | exact Hq5]. }
    { apply (Qle_trans _ ((6 # 5)%Q * ir2_delta n)%Q).
      { apply Hqle. ring. }
      { apply (Qle_trans _ ((((1 # 2)%Q) * ir2_delta n) * ((12 # 5)%Q))%Q).
        { apply Hqle. ring. }
        { apply (ir2_mult_le_compat_l ((12 # 5)%Q)
                    ((Z.pos p # q)%Q + ir2_x n)%Q
                    (((1 # 2)%Q) * ir2_delta n)%Q).
          { apply (Qle_trans _ (1%Q + (7 # 5)%Q)%Q).
            { apply Hqle. ring. }
            { apply Qplus_le_compat; [exact Hle2 | exact Hx57]. } }
          { exact Hd12. } } } } }
  assert (HM2p : Qlt 0 (((Z.pos p # q)%Q + ir2_x n)%Q)).
  { apply ir2_qpos_add; [unfold Qlt; cbn [Qnum Qden]; lia | exact Hxp]. }
  assert (Hsqd : ((ir2_x n - (Z.pos p # q)%Q)
                  * ((Z.pos p # q)%Q + ir2_x n))%Q
                 == (ir2_delta n + (1 # (q * q)%positive)%Q)%Q).
  { assert (H2q2 : ((2%Q - (Z.pos p # q)%Q * (Z.pos p # q)%Q)
                    == (1 # (q * q)%positive)%Q)).
    { rewrite Hpp. unfold Qeq, Qminus, Qplus, Qopp, Qmult. cbn [Qnum Qden].
      rewrite !Pos2Z.inj_mul. nia. }
    rewrite <- H2q2. unfold ir2_delta. ring. }
  assert (Hcancel : forall u v m : Q, Qlt 0 m -> Qle (u * m) (v * m) -> Qle u v).
  { intros u v m Hm Hmv.
    exact (QleT'_to_Qle _ _
             (n54r_qle_cancel_r u v m (Qlt_to_QltT _ _ Hm)
                (Qle_to_QleT' _ _ Hmv))). }
  apply (Hcancel _ _ ((Z.pos p # q)%Q + ir2_x n)%Q HM2p).
  rewrite Hsqd. exact Hhalf.
Defined.

(* ============================================================ *)
(* S3: spectral lower bound (Pell witness) and the lower canon  *)
(* ============================================================ *)

Theorem n54r_uwin_pell_lower : forall (k n : nat) (b : positive),
  NatLe (Pos.to_nat (n54r_pden k)) (Pos.to_nat b) ->
  QleT' ((5 # 1)%Q)
        (ir2_delta n * ((Z.pos (n54r_pden k * n54r_pden k)%positive) # 1)%Q) ->
  n54_uwin b n -> Empty_set.
Proof.
  intros k n b Hden H5 Hu.
  assert (Hzp : forall w : positive, (Z.pos w = Z.of_nat (Pos.to_nat w))%Z)
    by (intro w; exact (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_zpos_eq w)))).
  assert (HdenZ : (Z.pos (n54r_pden k) <= Z.pos b)%Z).
  { pose proof (NatLe_drop _ _ Hden) as Hd.
    pose proof (proj1 (Nat2Z.inj_le _ _) Hd) as Hdz.
    rewrite <- !Hzp in Hdz. exact Hdz. }
  assert (Hpg : (n54r_pden k <= n54r_pnum k)%positive).
  { apply (proj2 (Pos2Nat.inj_le _ _)).
    apply (NatLe_drop _ _). apply n54r_pt_pgeq. }
  pose proof (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_pt_sq k))) as Hsq.
  pose proof (n54_pos_le_Z _ _ Hpg) as HpZ.
  assert (Hpq1 : QleT' ((Z.pos (n54r_pden k) # 1)%Q)
                       ((Z.pos (n54r_pnum k) # 1)%Q)).
  { apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia. }
  assert (Hpq0 : Qle 0 ((Z.pos (n54r_pnum k) # n54r_pden k)%Q)).
  { apply Qlt_le_weak. unfold Qlt. cbn [Qnum Qden]. lia. }
  assert (Hpp : ((Z.pos (n54r_pnum k) # n54r_pden k)%Q
                 * (Z.pos (n54r_pnum k) # n54r_pden k)%Q
                 == ((Z.pos (n54r_pnum k) * Z.pos (n54r_pnum k))
                     # (n54r_pden k * n54r_pden k)%positive)%Q)).
  { unfold Qmult, Qeq. cbn [Qnum Qden]. ring. }
  assert (Hs1 : Qlt ((Z.pos (n54r_pnum k) # n54r_pden k)%Q
                     * (Z.pos (n54r_pnum k) # n54r_pden k)%Q) 2%Q).
  { rewrite Hpp. unfold Qlt, Qmult. cbn [Qnum Qden].
    rewrite Pos2Z.inj_mul. lia. }
  pose proof (ir2_sq_ge2 n) as Hx2.
  assert (Hqx : Qlt ((Z.pos (n54r_pnum k) # n54r_pden k)%Q) (ir2_x n)).
  { apply (ir2_lt_of_sq (ir2_x n) (Z.pos (n54r_pnum k) # n54r_pden k)%Q);
      [apply Qlt_le_weak; apply (ir2_x_pos n) | exact Hpq0 |].
    apply (Qlt_le_trans _ 2%Q _); [exact Hs1 | exact Hx2]. }
  pose proof (Hu (Z.pos (n54r_pnum k)) (n54r_pden k) HdenZ) as Hw.
  apply QltT_to_Qlt in Hw.
  pose proof (n54r_pell_win_core (n54r_pnum k) (n54r_pden k) n Hpq1
                (n54r_pt_sq k)
                (Qle_to_QleT' _ _ (Qlt_le_weak _ _ Hqx)) H5) as Hcore.
  exact (False_rect Empty_set (Qlt_not_le _ _ Hw (QleT'_to_Qle _ _ Hcore))).
Defined.

(* nat auxiliary: 5*W^2 <= 2^(2^n)*Q5^2 from W <= 2^(2^(n+1)-2) and *)
(* 5^(2^n) <= Q5                                                    *)
Lemma n54r_aux5 : forall (n W Q5 : nat),
  NatLe W (2 ^ (2 ^ (Datatypes.S n) - 2)) ->
  NatLe (5 ^ (2 ^ n)) Q5 ->
  NatLe (5 * W * W) (2 ^ (2 ^ n) * Q5 * Q5).
Proof.
  assert (Hpow4 : forall e : nat, (5 * 2 ^ e <= 2 ^ (e + 4))%nat).
  { induction e as [|e IH].
    - cbn. lia.
    - rewrite Nat.pow_succ_r'.
      replace (Datatypes.S e + 4)%nat with (Datatypes.S (e + 4))%nat by lia.
      rewrite Nat.pow_succ_r'. lia. }
  intros n W Q5 HWl HQl. apply NatLe_lift.
  pose proof (NatLe_drop _ _ HWl) as HW.
  pose proof (NatLe_drop _ _ HQl) as HQ.
  assert (HW2 : (W * W <= 2 ^ (2 * (2 ^ (Datatypes.S n) - 2)))%nat).
  { replace (2 * (2 ^ (Datatypes.S n) - 2))%nat
      with ((2 ^ (Datatypes.S n) - 2) + (2 ^ (Datatypes.S n) - 2))%nat
      by lia.
    rewrite Nat.pow_add_r.
    nia. }
  assert (HE4 : (2 * (2 ^ (Datatypes.S n) - 2)
                 = 2 ^ (Datatypes.S (Datatypes.S n)) - 4)%nat).
  { rewrite !Nat.pow_succ_r'. lia. }
  rewrite HE4 in HW2.
  pose proof (Hpow4 (2 ^ (Datatypes.S (Datatypes.S n)) - 4)%nat) as HP4.
  assert (HP40 : (4 <= 2 ^ (Datatypes.S (Datatypes.S n)))%nat).
  { rewrite !Nat.pow_succ_r'.
    assert (HP : (0 < 2 ^ n)%nat).
    { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
    lia. }
  replace (2 ^ (Datatypes.S (Datatypes.S n)) - 4 + 4)%nat
    with (2 ^ (Datatypes.S (Datatypes.S n)))%nat in HP4 by lia.
  assert (HP1 : forall j : nat, (4 ^ j <= 5 ^ j)%nat).
  { induction j as [|j IHj].
    - cbn. lia.
    - rewrite !Nat.pow_succ_r'. lia. }
  pose proof (HP1 (2 ^ n)%nat) as HP1'.
  assert (HP2 : (4 ^ (2 ^ n) = 2 ^ (2 * 2 ^ n))%nat).
  { replace 4%nat with (2 * 2)%nat by reflexivity.
    rewrite Nat.pow_mul_l.
    rewrite <- Nat.pow_add_r.
    replace (2 ^ n + 2 ^ n)%nat with (2 * 2 ^ n)%nat by lia.
    reflexivity. }
  rewrite HP2 in HP1'.
  assert (HQ1 : (1 <= Q5)%nat).
  { assert (H51 : (1 <= 2 ^ n)%nat).
    { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
    assert (H52 : (5 ^ 1 <= 5 ^ (2 ^ n))%nat)
      by (apply Nat.pow_le_mono_r; lia).
    replace (5 ^ 1)%nat with 5%nat in H52 by reflexivity.
    lia. }
  assert (Hfin : (5 * W * W <= 2 ^ (2 ^ (Datatypes.S (Datatypes.S n))))%nat)
    by nia.
  assert (HXq : (2 ^ (2 ^ Datatypes.S n) <= Q5)%nat).
  { replace (2 ^ (Datatypes.S n))%nat with (2 * 2 ^ n)%nat
      by (rewrite Nat.pow_succ_r'; reflexivity).
    exact (Nat.le_trans _ _ _ HP1' HQ). }
  assert (HQsq : (2 ^ (2 ^ Datatypes.S (Datatypes.S n))
                  = 2 ^ (2 ^ Datatypes.S n)
                    * 2 ^ (2 ^ Datatypes.S n))%nat).
  { replace (2 ^ (Datatypes.S (Datatypes.S n)))%nat
      with ((2 ^ (Datatypes.S n)) + (2 ^ (Datatypes.S n)))%nat
      by (rewrite !Nat.pow_succ_r'; lia).
    rewrite Nat.pow_add_r. reflexivity. }
  assert (Hfin2 : (5 * W * W
                   <= 2 ^ (2 ^ Datatypes.S n) * 2 ^ (2 ^ Datatypes.S n))%nat).
  { rewrite <- HQsq. exact Hfin. }
  assert (Hfin3 : (2 ^ (2 ^ Datatypes.S n) * 2 ^ (2 ^ Datatypes.S n)
                   <= Q5 * Q5)%nat) by nia.
  assert (Hstep : (5 * W * W <= Q5 * Q5)%nat)
    by (apply (Nat.le_trans _ _ _ Hfin2 Hfin3)).
  assert (HP0 : (1 <= 2 ^ (2 ^ n))%nat)
    by (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia).
  assert (Hfin4 : (5 * W * W <= 2 ^ (2 ^ n) * Q5 * Q5)%nat) by nia.
  exact Hfin4.
Defined.

(* lower canon: 7^(2^n) <= b implies no UWin(n,b); the base 7 is forced *)
(* by the denominator upper tower q_k <= 7^k                            *)
Corollary n54r_uwin_loglog_lower : forall (n : nat) (b : positive),
  NatLe (7 ^ (2 ^ n)) (Pos.to_nat b) -> n54_uwin b n -> Empty_set.
Proof.
  intros n b Hb Hu.
  apply (n54r_uwin_pell_lower (2 ^ n) n b).
  - apply NatLe_lift.
    pose proof (NatLe_drop _ _ (n54r_pt_qub (2 ^ n))) as Hg.
    pose proof (NatLe_drop _ _ Hb) as Hbp.
    lia.
  - apply Qle_to_QleT'.
    assert (Heq : (ir2_delta n
                    * ((Z.pos (n54r_pden (2 ^ n) * n54r_pden (2 ^ n))%positive) # 1)%Q
                   == ((Z.of_nat (2 ^ (2 ^ n))
                        * Z.pos (n54r_pden (2 ^ n) * n54r_pden (2 ^ n))%positive)
                       # (n54_wden n * n54_wden n)%positive)%Q)).
    { pose proof (qeqT_imp_qeq _ _ (n54r_delta_eq n)) as Hde.
      rewrite Hde.
      unfold Qmult, Qeq. cbn [Qnum Qden].
      rewrite !Pos2Z.inj_mul. ring. }
    rewrite Heq. unfold Qle. cbn [Qnum Qden].
    pose proof (n54r_aux5 n (Pos.to_nat (n54_wden n))
                 (Pos.to_nat (n54r_pden (2 ^ n)))
                 (n54r_wden_ub n) (n54r_pt_qgrow (2 ^ n))) as Haux.
    pose proof (NatLe_drop _ _ Haux) as Hauxn.
    apply (proj1 (Nat2Z.inj_le _ _)) in Hauxn.
    rewrite !Nat2Z.inj_mul in Hauxn.
    assert (Hzp : forall w : positive, (Z.pos w = Z.of_nat (Pos.to_nat w))%Z)
      by (intro w; exact (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_zpos_eq w)))).
    rewrite <- !Hzp in Hauxn.
    replace (Z.of_nat 5) with 5%Z in Hauxn by reflexivity.
    rewrite !Pos2Z.inj_mul.
    nia.
  - exact Hu.
Defined.

(* ============================================================ *)
(* S4: exact-equality exclusion core (integer gcd/Bezout route) *)
(* ============================================================ *)

Lemma n54r_qeqx_excl : forall (m : nat) (a : Z) (b' : positive),
  NatLe 1 m ->
  QeqT ((a # b')%Q) (ir2_x m) ->
  NatLe (3 * Pos.to_nat b' * Pos.to_nat b' + 1) (2 ^ (2 ^ m)) ->
  Empty_set.
Proof.
  intros m a b' Hm1 Hqq1 Hm3.
  assert (Hfalse : False).
  { pose proof (NatLe_drop _ _ Hm1) as Hm.
    pose proof (qeqT_imp_qeq _ _ Hqq1) as Hqq.
    assert (Hp : (3 * Pos.to_nat b' * Pos.to_nat b' < 2 ^ (2 ^ m))%nat)
      by (pose proof (NatLe_drop _ _ Hm3); lia).
    pose proof (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_wsq m))) as Hwsq.
    pose proof (NatLe_drop _ _ (n54r_wden_lb m Hm1)) as Hlb.
    setoid_rewrite (n54_x_eq_wnum m) in Hqq.
    assert (Hcross : (a * Z.pos (n54_wden m)
                      = Z.pos (n54_wnum m) * Z.pos b')%Z).
    { unfold Qeq in Hqq. cbn [Qnum Qden] in Hqq. exact Hqq. }
    pose proof (proj1 (Nat2Z.inj_le _ _) Hlb) as HEw.
    assert (Hzp : forall w : positive, (Z.pos w = Z.of_nat (Pos.to_nat w))%Z)
      by (intro w; exact (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_zpos_eq w)))).
    rewrite <- Hzp in HEw.
    (* g := gcd(wnum,wden); Zgcd_is_gcd gives wnum = k1*g and wden = k2*g *)
    remember (Z.gcd (Z.pos (n54_wnum m)) (Z.pos (n54_wden m))) as g eqn:Hgdef.
    pose proof (Zgcd_is_gcd (Z.pos (n54_wnum m)) (Z.pos (n54_wden m))) as Hgc.
    rewrite <- Hgdef in Hgc.
    destruct Hgc as [HdP HdW Hgd].
    destruct HdP as [k1 Hk1].
    destruct HdW as [k2 Hk2].
    assert (Hk1r : (k1 * g = Z.pos (n54_wnum m))%Z) by (rewrite Hk1; ring).
    assert (Hk2r : (k2 * g = Z.pos (n54_wden m))%Z) by (rewrite Hk2; ring).
    assert (Hgpos : (0 < g)%Z).
    { pose proof (Z.gcd_nonneg (Z.pos (n54_wnum m)) (Z.pos (n54_wden m))) as Hgnn.
      rewrite <- Hgdef in Hgnn.
      destruct (Z.lt_trichotomy 0 g) as [Hlt | [Heq | Hgt]].
      - exact Hlt.
      - exfalso. rewrite <- Heq in Hk2.
        pose proof (Pos2Z.is_pos (n54_wden m)) as HWp.
        rewrite Hk2 in HWp. lia.
      - exfalso. lia. }
    assert (Hk2pos : (0 < k2)%Z).
    { pose proof (Pos2Z.is_pos (n54_wden m)) as HWp.
      rewrite Hk2 in HWp. nia. }
    assert (Hk1pos : (0 < k1)%Z).
    { pose proof (Pos2Z.is_pos (n54_wnum m)) as HWP.
      rewrite Hk1 in HWP. nia. }
    assert (Hg2 : (1 <= g * g)%Z) by nia.
    assert (HE1 : (Z.of_nat 1 <= Z.of_nat (2 ^ (2 ^ m)))%Z).
    { apply (proj1 (Nat2Z.inj_le _ _)).
      pose proof (Nat.pow_le_mono_r 2%nat 0%nat (2 ^ m)%nat
                    (ltac:(lia)) (Nat.le_0_l _)) as HP.
      replace (2 ^ 0)%nat with 1%nat in HP by reflexivity.
      exact HP. }
    assert (HT1 : (Z.of_nat 1 <= Z.of_nat (2 ^ (2 ^ (Nat.pred m))))%Z).
    { apply (proj1 (Nat2Z.inj_le _ _)).
      pose proof (Nat.pow_le_mono_r 2%nat 0%nat (2 ^ (Nat.pred m))%nat
                    (ltac:(lia)) (Nat.le_0_l _)) as HPb.
      replace (2 ^ 0)%nat with 1%nat in HPb by reflexivity.
      exact HPb. }
    (* the reduced pair is coprime: gcd(k1,k2) = 1 *)
    assert (Hg1 : (Z.gcd k1 k2 = 1)%Z).
    { pose proof (Z.gcd_mul_mono_l k1 k2 g) as Hgm.
      rewrite (Z.mul_comm g k1), (Z.mul_comm g k2) in Hgm.
      rewrite Hk1r, Hk2r, <- Hgdef in Hgm.
      rewrite (Z.abs_eq g) in Hgm by lia.
      destruct (Z.lt_trichotomy (Z.gcd k1 k2) 1) as [Hlt | [Heq | Hgt]].
      - exfalso. nia.
      - exact Heq.
      - exfalso. nia. }
    (* cross reduction: a*k2 = k1*b' *)
    assert (Hc2 : (a * k2 = k1 * Z.pos b')%Z).
    { rewrite Hk1, Hk2 in Hcross. nia. }
    (* T := 2^(2^(m-1)); E = 2^(2^m) = T*T *)
    assert (HEZ : (Z.of_nat (2 ^ (2 ^ m))
                   = Z.of_nat (2 ^ (2 ^ (Nat.pred m)))
                     * Z.of_nat (2 ^ (2 ^ (Nat.pred m))))%Z).
    { assert (Hms : m = Datatypes.S (Nat.pred m)) by lia.
      rewrite Hms at 1.
      pose proof (proj1 (Nat.eqb_eq _ _)
                   (id_eq_SI _ _ _ (n54r_pow2split (Nat.pred m)))) as Hps.
      rewrite Hps, Nat2Z.inj_mul. reflexivity. }
    rewrite HEZ in HEw, Hwsq.
    assert (Hdd : (g * g
                   <= Z.of_nat (2 ^ (2 ^ (Nat.pred m)))
                      * Z.of_nat (2 ^ (2 ^ (Nat.pred m))))%Z).
    { destruct (Z.le_gt_cases 1 (k1 * k1 - 2 * (k2 * k2))) as [Hge | Hlt].
      - nia.
      - exfalso. nia. }
    assert (HgT : (g <= Z.of_nat (2 ^ (2 ^ (Nat.pred m))))%Z).
    { destruct (Z.le_gt_cases g (Z.of_nat (2 ^ (2 ^ (Nat.pred m)))))
        as [Hle | Hgt].
      - exact Hle.
      - exfalso. nia. }
    assert (HTk2 : (Z.of_nat (2 ^ (2 ^ (Nat.pred m))) <= k2)%Z).
    { destruct (Z.le_gt_cases (Z.of_nat (2 ^ (2 ^ (Nat.pred m)))) k2)
        as [Hle | Hgt].
      - exact Hle.
      - exfalso. nia. }
    (* b' = k2*s by Bezout coprime cancellation: b' >= k2 >= T gives *)
    (* b'^2 >= T^2 = E, contradicting 3b'^2 < E                      *)
    pose proof (Z.gcd_bezout k1 k2 1 Hg1) as Hbzx.
    destruct Hbzx as [u [v Hbz]].
    assert (Hbt : (Z.pos b' = k2 * (u * a + v * Z.pos b'))%Z).
    { rewrite <- (Z.mul_1_r (Z.pos b')) at 1.
      rewrite <- Hbz at 1.
      replace ((Z.pos b') * (u * k1 + v * k2))%Z
        with (u * (k1 * Z.pos b') + v * k2 * Z.pos b')%Z by ring.
      rewrite <- Hc2. ring. }
    pose proof (proj1 (Nat2Z.inj_lt _ _) Hp) as Hpz.
    rewrite !Nat2Z.inj_mul in Hpz.
    rewrite <- !Hzp in Hpz.
    replace (Z.of_nat 3) with 3%Z in Hpz by reflexivity.
    pose proof (Pos2Z.is_pos b') as Hbp.
    destruct (Z.le_gt_cases k2 (Z.pos b')) as [Hle | Hgt].
    - exfalso.
      assert (Hfin2 : (Z.of_nat (2 ^ (2 ^ (Nat.pred m)))
                       * Z.of_nat (2 ^ (2 ^ (Nat.pred m)))
                       <= Z.pos b' * Z.pos b')%Z) by nia.
      nia.
    - exfalso.
      destruct (Z.le_gt_cases 1 (u * a + v * Z.pos b')) as [Hs1 | Hs0].
      + assert (Hk2b : (k2 <= Z.pos b')%Z).
        { pose proof (Z.mul_le_mono_nonneg_l 1%Z (u * a + v * Z.pos b')%Z k2
                        (ltac:(lia)) Hs1) as HH.
          rewrite <- Hbt in HH.
          rewrite Z.mul_1_r in HH.
          exact HH. }
        lia.
      + nia. }
  exact (False_rect Empty_set Hfalse).
Defined.

(* ============================================================ *)
(* S5: tightened upper canon (upper half of the two-end close)  *)
(* ============================================================ *)

(* tower upper: 6b^2 <= 2^(2^m) implies UWin(b,m) for m >= 1 *)
Theorem n54r_uwin_tower_upper : forall (m : nat) (b : positive),
  NatLe 1 m ->
  NatLe (6 * Pos.to_nat b * Pos.to_nat b) (2 ^ (2 ^ m)) ->
  n54_uwin b m.
Proof.
  intros m b Hm H6 a b' Hble.
  apply (n54_win_at a b' m (NatLe_drop _ _ Hm)).
  apply Qle_to_QleT'.
  pose proof (NatLe_drop _ _ H6) as H6n.
  assert (Hinv0 : Qle (Qinv ((Z.of_nat (2 ^ (2 ^ m))%nat) # 1))
                      (Qinv ((6 * (Z.pos b' * Z.pos b')) # 1))).
  { apply (ir2_inv_le ((6 * (Z.pos b' * Z.pos b')) # 1)
              ((Z.of_nat (2 ^ (2 ^ m))%nat) # 1)).
    { unfold Qlt. cbn [Qnum Qden]. nia. }
    { unfold Qle. cbn [Qnum Qden].
      pose proof (proj1 (Nat2Z.inj_le _ _) H6n) as H6Z.
      rewrite !Nat2Z.inj_mul in H6Z.
      assert (Hzp : forall w : positive, (Z.pos w = Z.of_nat (Pos.to_nat w))%Z)
        by (intro w; exact (proj1 (Z.eqb_eq _ _) (id_eq_SI _ _ _ (n54r_zpos_eq w)))).
      rewrite <- !Hzp in H6Z.
      replace (Z.of_nat 6) with 6%Z in H6Z by reflexivity.
      nia. } }
  assert (He : Qle (ir2_e m)
                 (((1 # 2)%Q) * Qinv ((Z.of_nat (2 ^ (2 ^ m))%nat) # 1))).
  { unfold ir2_e.
    apply (ir2_mult_le_compat_l (ir2_delta m)
             (Qinv ((Z.of_nat (2 ^ (2 ^ m))%nat) # 1)) (1 # 2)%Q).
    { exact (QleT'_to_Qle _ _ (n54r_delta_upper m Hm)). }
    { unfold Qle. cbn [Qnum Qden]. lia. } }
  apply (Qle_trans (ir2_e m)
           (((1 # 2)%Q) * Qinv ((Z.of_nat (2 ^ (2 ^ m))%nat) # 1))).
  { exact He. }
  apply (Qle_trans _ (((1 # 2)%Q) * Qinv ((6 * (Z.pos b' * Z.pos b')) # 1))).
  { apply (ir2_mult_le_compat_l _ _ ((1 # 2)%Q)).
    { exact Hinv0. }
    { unfold Qle. cbn [Qnum Qden]. lia. } }
  pose proof (qeqT_imp_qeq _ _ (n54r_inv1p (6 * (b' * b')%positive))) as Hinv1.
  rewrite <- (Pos2Z.inj_mul b' b'), <- (Pos2Z.inj_mul 6 (b' * b')).
  rewrite Hinv1.
  unfold Qle, Qmult. cbn [Qnum Qden].
  rewrite !Pos2Z.inj_mul.
  nia.
Defined.

(* exponent bookkeeping: 6B^2 <= 2^(2^(log2(log2 B)+3)) *)
Lemma n54r_loglog_exp : forall B : nat,
  NatLe 1 B ->
  NatLe (6 * B * B) (2 ^ (2 ^ (Nat.log2 (Nat.log2 B) + 3))).
Proof.
  intros B HB. apply NatLe_lift.
  pose proof (NatLe_drop _ _ HB) as HBp.
  pose proof (Nat.log2_spec B HBp) as Hspec.
  destruct (Nat.log2 B) as [|L] eqn:HL.
  - (* log2 B = 0: B = 1 and 6 <= 256 = 2^(2^(0+3)) *)
    cbn [Nat.log2 Nat.pow] in Hspec.
    replace (2 ^ (2 ^ (Nat.log2 0 + 3)))%nat with 256%nat by reflexivity.
    replace B with 1%nat by lia.
    cbn. lia.
  - (* log2 B = S L >= 1: split L = 0 (B in {2,3}, direct) and L >= 1 *)
    destruct L as [|L2].
    + (* log2 B = 1: B in {2,3}; 6B^2 <= 54 <= 256 *)
      cbn [Nat.pow] in Hspec.
      replace (2 ^ (2 ^ (Nat.log2 1 + 3)))%nat with 256%nat by reflexivity.
      assert (HB54 : (6 * B * B <= 54)%nat)
        by (destruct B as [|[|B2]]; nia).
      lia.
    + (* log2 B >= 2: B >= 4; CB := 2^(L2+5); 6B^2 <= CB*CB and      *)
      (* (L2+5)+(L2+5) <= 2^(K+3) for K := log2(L2+2)                *)
      pose proof (Nat.log2_spec (Datatypes.S (Datatypes.S L2))%nat
                    (ltac:(lia))) as Hkspec.
      set (K := Nat.log2 (Datatypes.S (Datatypes.S L2))) in *.
      replace (Datatypes.S (Datatypes.S (Datatypes.S L2)))%nat
        with (L2 + 3)%nat in Hspec by lia.
      replace (Datatypes.S (Datatypes.S L2))%nat with (L2 + 2)%nat in Hspec
        by lia.
      set (CB := (2 ^ (L2 + 5))%nat) in *.
      assert (HBC : (4 * B <= CB)%nat).
      { unfold CB.
        assert (H34 : (2 ^ (L2 + 3) * 4 = 2 ^ (L2 + 5))%nat).
        { replace (L2 + 5)%nat with ((L2 + 3) + 2)%nat by lia.
          rewrite (Nat.pow_add_r 2%nat (L2 + 3) 2).
          replace (2 ^ 2)%nat with 4%nat by reflexivity.
          reflexivity. }
        pose proof (proj2 Hspec) as HB2.
        nia. }
      assert (HBS : (6 * B * B <= CB * CB)%nat) by nia.
      assert (HCP : (CB * CB = 2 ^ ((L2 + 5) + (L2 + 5)))%nat).
      { unfold CB.
        rewrite <- (Nat.pow_add_r 2%nat (L2 + 5) (L2 + 5)).
        reflexivity. }
      rewrite HCP in HBS.
      assert (HKK : (2 ^ (K + 3) = 8 * 2 ^ K)%nat).
      { replace (K + 3)%nat with (Datatypes.S (Datatypes.S (Datatypes.S K)))%nat
          by lia.
        rewrite !Nat.pow_succ_r'. lia. }
      assert (HEX : ((L2 + 5) + (L2 + 5) <= 2 ^ (K + 3))%nat).
      { rewrite HKK.
        pose proof (proj2 Hkspec) as Hkhi.
        rewrite Nat.pow_succ_r' in Hkhi.
        assert (HP0 : (1 <= 2 ^ K)%nat)
          by (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia).
        lia. }
      assert (HF : (2 ^ ((L2 + 5) + (L2 + 5)) <= 2 ^ (2 ^ (K + 3)))%nat)
        by (apply Nat.pow_le_mono_r; [lia | exact HEX]).
      exact (Nat.le_trans _ _ _ HBS HF).
Defined.

(* upper canon instance: UWin(b, log2(log2 b) + 3) *)
Corollary n54r_uwin_loglog_upper : forall b : positive,
  n54_uwin b (Nat.log2 (Nat.log2 (Pos.to_nat b)) + 3)%nat.
Proof.
  intro b.
  apply (n54r_uwin_tower_upper
           (Nat.log2 (Nat.log2 (Pos.to_nat b)) + 3)%nat b).
  { apply NatLe_lift. lia. }
  { pose proof (Pos2Nat.is_pos b) as HB.
    exact (n54r_loglog_exp (Pos.to_nat b)
             (NatLe_lift 1 (Pos.to_nat b) HB)). }
Defined.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per named face       *)
(* ============================================================ *)

Print Assumptions n54r_id_of_eq.
Print Assumptions n54r_zpos_eq.
Print Assumptions n54r_zpow_nat.
Print Assumptions n54r_inv1p.
Print Assumptions n54r_qle_cancel_r.
Print Assumptions n54r_pt.
Print Assumptions n54r_pnum.
Print Assumptions n54r_pden.
Print Assumptions n54r_pt_sq.
Print Assumptions n54r_pt_pgeq.
Print Assumptions n54r_pt_qgrow.
Print Assumptions n54r_pt_qub.
Print Assumptions n54r_pell_smoke.
Print Assumptions n54r_pow2split.
Print Assumptions n54r_pow4split.
Print Assumptions n54r_wsq.
Print Assumptions n54r_wge.
Print Assumptions n54r_wden_lb.
Print Assumptions n54r_wle2Z.
Print Assumptions n54r_wden_ub.
Print Assumptions n54r_delta_eq.
Print Assumptions n54r_delta_upper.
Print Assumptions n54r_pell_win_core.
Print Assumptions n54r_uwin_pell_lower.
Print Assumptions n54r_aux5.
Print Assumptions n54r_uwin_loglog_lower.
Print Assumptions n54r_qeqx_excl.
Print Assumptions n54r_uwin_tower_upper.
Print Assumptions n54r_loglog_exp.
Print Assumptions n54r_uwin_loglog_upper.
