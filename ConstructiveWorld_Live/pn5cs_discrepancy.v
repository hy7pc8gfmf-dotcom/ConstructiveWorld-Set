(* ========================================================================= *)
(* Leaf:           pn5cs_discrepancy.v  -- layer 2 of 5 of the certified     *)
(* discrepancy statistics engine (leaf decomposition of                      *)
(* pn5_certified_stats.v, monolith kept read-only).                          *)
(* Mission.        Star discrepancy definition layer: deviation and fold definitions  *)
(*                 (devBlock devGrid qmax2 devMaxAux starDev gridMaxAux fullDev), fold  *)
(*                 faces (bound/nonneg/entry for both max families), and the Q interval  *)
(*                 algebra: unit and 1-16^(-L) bounds, generic num/den remainder lemma  *)
(*                 qfreq_shift_gen, K-cutoff remainder faces of digit/block/grid  *)
(*                 frequencies, shift faces devBlock_shift devGrid_shift starDev_remainder  *)
(*                 fullDev_remainder.                                        *)
(*                 Deps: pn5cs_base (one-way). Monolith lines 646-671, 758-877, 879-1326.  *)
(* Dependencies.   C0_SetOrderQ, C0_DigitStream, C0_EquidistNormal,          *)
(*                 pn5cs_base (one-way); Stdlib Bool PeanoNat NArith         *)
(*                 ZArith QArith Qabs Qminmax Lia Lqa List.                  *)
(* Constructivity. Every audited statement is expected to print verdict     *)
(*                 Closed under the global context.                         *)
(* Source:         Verbatim transfer; monolith line ranges are               *)
(* recorded in the Mission and Dependencies lines above.                     *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(* -q -Q <sandbox root> "" pn5cs_discrepancy.v                               *)
(* Status:         Monolith never compiled; this leaf's first gate           *)
(* records rc and the first error verbatim; proof bodies are                 *)
(* not edited (original errors are recorded, not repaired).                  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa List.
Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal.

Open Scope Q_scope.

Ltac qcross :=
  unfold Qle, Qlt, Qeq, Qnum, Qden, Qplus, Qminus, Qopp, Qmult, Qabs, inject_Z; simpl.
Ltac qcrossh H :=
  unfold Qle, Qlt, Qeq, Qnum, Qden, Qplus, Qminus, Qopp, Qmult, Qabs, inject_Z in H; simpl in H.
Require Import pn5cs_base.


Definition devBlock (dAt : nat -> nat) (K L w : nat) : Q :=
  Qabs (freqBlock dAt K L w - q16inv L).

Definition devGrid (dAt : nat -> nat) (K L j : nat) : Q :=
  Qabs (Qmake (Z.of_nat (cntLtWin dAt K L j)) (Pos.of_nat K)
        - Qmake (Z.of_nat j) (pospow16 L)).

Definition qmax2 (a b : Q) : Q := if Qle_bool a b then b else a.

Fixpoint devMaxAux (dAt : nat -> nat) (K L m w : nat) : Q :=
  match m with
  | O => 0
  | S m' => qmax2 (devBlock dAt K L w) (devMaxAux dAt K L m' (S w))
  end.

Definition starDev (dAt : nat -> nat) (K L : nat) : Q :=
  devMaxAux dAt K L (npow16 L) 0%nat.

Fixpoint gridMaxAux (dAt : nat -> nat) (K L m j : nat) : Q :=
  match m with
  | O => 0
  | S m' => qmax2 (devGrid dAt K L j) (gridMaxAux dAt K L m' (S j))
  end.

Definition fullDev (dAt : nat -> nat) (K L : nat) : Q :=
  gridMaxAux dAt K L (S (npow16 L)) 0%nat.

Lemma qmax2_ub : forall a b B : Q, QleS a B -> QleS b B -> QleS (qmax2 a b) B.
Proof.
  intros a b B Ha Hb. unfold qmax2.
  destruct (Qle_bool a b) eqn:E.
  - exact Hb.
  - exact Ha.
Defined.

Lemma qmax2_lb_l : forall a b : Q, QleS 0 a -> QleS 0 (qmax2 a b).
Proof.
  intros a b Ha. unfold qmax2.
  destruct (Qle_bool a b) eqn:E.
  - apply qleS_intro.
    assert (Hab : (a <= b)%Q) by (apply Qle_bool_iff; exact E).
    pose proof (qleS_elim 0 a Ha) as Pa. lra.
  - exact Ha.
Defined.

Lemma devMaxAux_bound : forall (dAt : nat -> nat) (K L m w : nat) (B : Q),
  QleS 0 B ->
  (forall i : nat, (i < m)%nat -> QleS (devBlock dAt K L (w + i)) B) ->
  QleS (devMaxAux dAt K L m w) B.
Proof.
  intros dAt K L m. induction m as [|m IH]; intros w B HB Hm.
  - exact HB.
  - simpl devMaxAux. apply qmax2_ub.
    + replace (devBlock dAt K L w) with (devBlock dAt K L (w + 0)) by (f_equal; lia).
      apply Hm. apply Nat.lt_0_succ.
    + apply IH.
      * exact HB.
      * intros i Hi. replace (S w + i)%nat with (w + S i)%nat by lia.
        apply Hm. lia.
Defined.

Lemma devMaxAux_nonneg : forall (dAt : nat -> nat) (K L m w : nat),
  QleS 0 (devMaxAux dAt K L m w).
Proof.
  intros dAt K L m. induction m as [|m IH]; intro w.
  - apply qleS_intro. qcross. lia.
  - simpl devMaxAux. apply qmax2_lb_l.
    + apply Qabs_nonneg_S.
Defined.

Lemma qmax2_ge_r : forall a b : Q, QleS b (qmax2 a b).
Proof.
  intros a b. unfold qmax2.
  destruct (Qle_bool a b) eqn:E.
  - exact (QleS_refl b).
  - apply qleS_intro.
    assert (Hn : ~ (a <= b)%Q).
    { intro Hc. apply Qle_bool_iff in Hc. rewrite Hc in E. discriminate E. }
    destruct (Qlt_le_dec a b) as [Hlt | Hle].
    + exfalso. apply Hn. exact (Qlt_le_weak _ _ Hlt).
    + exact Hle.
Defined.

Lemma qmax2_ge_l : forall a b : Q, QleS a (qmax2 a b).
Proof.
  intros a b. unfold qmax2.
  destruct (Qle_bool a b) eqn:E.
  - apply qleS_intro.
    assert (Hab : (a <= b)%Q) by (apply Qle_bool_iff; exact E).
    exact Hab.
  - exact (QleS_refl a).
Defined.

Lemma devMaxAux_entry_le : forall (dAt : nat -> nat) (K L m w i : nat),
  (i < m)%nat -> QleS (devBlock dAt K L (w + i)) (devMaxAux dAt K L m w).
Proof.
  intros dAt K L m. induction m as [|m IH]; intros w i Hi.
  - exfalso. inversion Hi.
  - simpl devMaxAux. destruct i as [|i'].
    + replace (w + 0)%nat with w by lia.
      apply qmax2_ge_l.
    + replace (w + S i')%nat with (S w + i')%nat by lia.
      apply Nat.succ_lt_mono in Hi.
      apply QleS_trans with (devMaxAux dAt K L m (S w)).
      * apply IH. exact Hi.
      * apply qmax2_ge_r.
Defined.

Lemma gridMaxAux_bound : forall (dAt : nat -> nat) (K L m j : nat) (B : Q),
  QleS 0 B ->
  (forall i : nat, (i < m)%nat -> QleS (devGrid dAt K L (j + i)) B) ->
  QleS (gridMaxAux dAt K L m j) B.
Proof.
  intros dAt K L m. induction m as [|m IH]; intros j B HB Hm.
  - exact HB.
  - simpl gridMaxAux. apply qmax2_ub.
    + replace (devGrid dAt K L j) with (devGrid dAt K L (j + 0)) by (f_equal; lia).
      apply Hm. apply Nat.lt_0_succ.
    + apply IH.
      * exact HB.
      * intros i Hi. replace (S j + i)%nat with (j + S i)%nat by lia.
        apply Hm. lia.
Defined.

Lemma gridMaxAux_nonneg : forall (dAt : nat -> nat) (K L m j : nat),
  QleS 0 (gridMaxAux dAt K L m j).
Proof.
  intros dAt K L m. induction m as [|m IH]; intro j.
  - apply qleS_intro. qcross. lia.
  - simpl gridMaxAux. apply qmax2_lb_l.
    + apply Qabs_nonneg_S.
Defined.

Lemma gridMaxAux_entry_le : forall (dAt : nat -> nat) (K L m j i : nat),
  (i < m)%nat -> QleS (devGrid dAt K L (j + i)) (gridMaxAux dAt K L m j).
Proof.
  intros dAt K L m. induction m as [|m IH]; intros j i Hi.
  - exfalso. inversion Hi.
  - simpl gridMaxAux. destruct i as [|i'].
    + replace (j + 0)%nat with j by lia.
      apply qmax2_ge_l.
    + replace (j + S i')%nat with (S j + i')%nat by lia.
      apply Nat.succ_lt_mono in Hi.
      apply QleS_trans with (gridMaxAux dAt K L m (S j)).
      * apply IH. exact Hi.
      * apply qmax2_ge_r.
Defined.

(* -- *)
(* Section F.  Q interval algebra for frequencies and remainders     *)
(* -- *)

Lemma freqDigit_bounds : forall (dAt : nat -> nat) (K d : nat),
  (0 < K)%nat ->
  prod (QleS 0 (freqDigit dAt K d)) (QleS (freqDigit dAt K d) 1).
Proof.
  intros dAt K d HK.
  assert (Hle : NatLeS (countDigit dAt K d) K) by apply countDigit_le.
  pose proof (natleS_le _ _ Hle) as Pc.
  assert (HZk : Z.pos (Pos.of_nat K) = Z.of_nat K) by (apply zpos_of_posOf_nat; exact HK).
  assert (HZc : (Z.of_nat (countDigit dAt K d) <= Z.of_nat K)%Z) by (apply Nat2Z.inj_le; exact Pc).
  split; apply qleS_intro; qcross; lia.
Defined.

Lemma freqBlock_bounds : forall (dAt : nat -> nat) (K L w : nat),
  (0 < K)%nat ->
  prod (QleS 0 (freqBlock dAt K L w)) (QleS (freqBlock dAt K L w) 1).
Proof.
  intros dAt K L w HK.
  assert (Hle : NatLeS (countBlock dAt K L w) K) by apply countBlock_le.
  pose proof (natleS_le _ _ Hle) as Pc.
  assert (HZk : Z.pos (Pos.of_nat K) = Z.of_nat K) by (apply zpos_of_posOf_nat; exact HK).
  assert (HZc : (Z.of_nat (countBlock dAt K L w) <= Z.of_nat K)%Z) by (apply Nat2Z.inj_le; exact Pc).
  split; apply qleS_intro; qcross; lia.
Defined.

Lemma qabs_leS_intro : forall x B : Q, (- B <= x <= B)%Q -> QleS (Qabs x) B.
Proof.
  intros x B H. apply qleS_intro.
  apply (proj2 (Qabs_Qle_condition x B)). exact H.
Defined.

Lemma devBlock_bound : forall (dAt : nat -> nat) (K L w : nat),
  (0 < K)%nat -> (0 < L)%nat -> QleS (devBlock dAt K L w) (1 - q16inv L).
Proof.
  intros dAt K L w HK HL.
  apply qabs_leS_intro.
  pose proof (snd (freqBlock_bounds dAt K L w HK)) as Hfb1.
  pose proof (fst (freqBlock_bounds dAt K L w HK)) as Hfb0.
  pose proof (q16inv_le_half L HL) as Hu2.
  pose proof (QltS_leS 0 (q16inv L) (q16inv_pos L)) as Hu0.
  pose proof (qleS_elim _ _ Hfb1) as Pb1.
  pose proof (qleS_elim _ _ Hfb0) as Pb0.
  pose proof (qleS_elim _ _ Hu2) as Pu2.
  pose proof (qleS_elim _ _ (QltS_leS 0 (q16inv L) (q16inv_pos L))) as Pu0.
  lra.
Defined.

Lemma devGrid_bound1 : forall (dAt : nat -> nat) (K L j : nat),
  (0 < K)%nat -> (j <= npow16 L)%nat -> QleS (devGrid dAt K L j) 1.
Proof.
  intros dAt K L j HK Hj.
  apply qabs_leS_intro.
  assert (Hle : NatLeS (cntLtWin dAt K L j) K) by apply cntLtWin_le.
  pose proof (natleS_le _ _ Hle) as Pc.
  assert (HZk : Z.pos (Pos.of_nat K) = Z.of_nat K) by (apply zpos_of_posOf_nat; exact HK).
  assert (HZc : (Z.of_nat (cntLtWin dAt K L j) <= Z.of_nat K)%Z) by (apply Nat2Z.inj_le; exact Pc).
  assert (HD : Z.pos (pospow16 L) = zpow16 L) by (apply pospow16_to_Z).
  assert (HJ : (Z.of_nat j <= Z.of_nat (npow16 L))%Z) by (apply Nat2Z.inj_le; exact Hj).
  assert (HN : Z.of_nat (npow16 L) = zpow16 L) by (apply npow16_to_Z).
  assert (HK1 : (0 < Zpos (Pos.of_nat K))%Z).
  { rewrite HZk. lia. }
  assert (HP1 : (0 < Zpos (pospow16 L))%Z) by (apply Pos2Z.is_pos).
  assert (HD3 : (Zpos (Pos.mul (Pos.of_nat K) (pospow16 L))
                = Zpos (Pos.of_nat K) * Zpos (pospow16 L))%Z) by (apply Pos2Z.inj_mul).
  assert (Hsc0 : (0 <= Z.of_nat (cntLtWin dAt K L j) * Zpos (pospow16 L))%Z)
    by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hsc1 : (Z.of_nat (cntLtWin dAt K L j) * Zpos (pospow16 L)
                  <= Zpos (Pos.of_nat K) * Zpos (pospow16 L))%Z)
    by (apply (proj1 (Z.mul_le_mono_pos_r _ _ _ HP1)); lia).
  assert (Hsc2 : (Z.of_nat j * Zpos (Pos.of_nat K)
                  <= Zpos (pospow16 L) * Zpos (Pos.of_nat K))%Z).
  { apply (proj1 (Z.mul_le_mono_pos_r _ _ _ HK1)).
    assert (Hrev : zpow16 L = Z.pos (pospow16 L)) by (symmetry; exact HD).
    lia. }
  split; qcross; lia.
Defined.

Lemma starDev_bound : forall (dAt : nat -> nat) (K L : nat),
  (0 < K)%nat -> (0 < L)%nat -> QleS (starDev dAt K L) (1 - q16inv L).
Proof.
  intros dAt K L HK HL.
  apply devMaxAux_bound.
  - apply qleS_intro.
    pose proof (q16inv_le_half L HL) as Hu2.
    pose proof (QltS_leS 0 (q16inv L) (q16inv_pos L)) as Hu0.
    pose proof (qleS_elim _ _ Hu2) as Pu2.
    pose proof (qleS_elim _ _ Hu0) as Pu0.
    lra.
  - intros i Hi. apply devBlock_bound; assumption.
Defined.

Lemma starDev_nonneg : forall (dAt : nat -> nat) (K L : nat), QleS 0 (starDev dAt K L).
Proof.
  intros dAt K L. apply devMaxAux_nonneg.
Defined.

Lemma fullDev_bound : forall (dAt : nat -> nat) (K L : nat),
  (0 < K)%nat -> QleS (fullDev dAt K L) 1.
Proof.
  intros dAt K L HK.
  apply gridMaxAux_bound.
  - apply qleS_intro. qcross. lia.
  - intros i Hi.
    assert (Hij : (i <= npow16 L)%nat) by lia.
    apply devGrid_bound1; [exact HK | exact Hij].
Defined.

Lemma fullDev_nonneg : forall (dAt : nat -> nat) (K L : nat), QleS 0 (fullDev dAt K L).
Proof.
  intros dAt K L. apply gridMaxAux_nonneg.
Defined.

(* generic Q remainder algebra: frequencies as explicit num/den pairs *)
Lemma qfreq_shift_gen : forall (c1 c2 K1 K2 : Z) (p1 p2 : positive),
  (0 < K1)%Z -> (0 < K2)%Z -> (K1 <= K2)%Z ->
  (0 <= c1 <= K1)%Z -> (0 <= c2)%Z -> (c1 <= c2)%Z -> (c2 <= c1 + (K2 - K1))%Z ->
  Z.pos p1 = K1 -> Z.pos p2 = K2 ->
  QleS (Qabs (Qmake c2 p2 - Qmake c1 p1))
       (Qmake ((K2 - K1) * (K1 + 1)) (Pos.mul p1 p2)).
Proof.
  intros c1 c2 K1 K2 p1 p2 HK1 HK2 HKle Hc1 Hc20 Hc12 Hc2 Hq1 Hq2.
  apply qabs_leS_intro.
  pose proof (zpos_pos p1) as HP1.
  pose proof (zpos_pos p2) as HP2.
  assert (Hpp : (Z.pos p1 <= Z.pos p2)%Z) by lia.
  assert (Hdx : (Z.pos p2 - Z.pos p1 = K2 - K1)%Z) by lia.
  pose proof (Pos2Z.inj_mul p1 p2) as PE1.
  pose proof (Pos2Z.inj_mul p2 p1) as PE2.
  (* core Z inequality: -Bn <= raw <= Bn where Bn = (K2-K1)*(K1+1) *)
  assert (HrawU : (c2 * Z.pos p1 - c1 * Z.pos p2 <= (K2 - K1) * (K1 + 1))%Z).
  { assert (Hraw : (c2 * Z.pos p1 - c1 * Z.pos p2
                    = (c2 - c1) * Z.pos p1 - c1 * (Z.pos p2 - Z.pos p1))%Z) by ring.
    assert (Hterm : (0 <= c1 * (Z.pos p2 - Z.pos p1))%Z)
      by (apply Z.mul_nonneg_nonneg; lia).
    assert (M1 : ((c2 - c1) * Z.pos p1 <= (K2 - K1) * Z.pos p1)%Z)
      by (apply zmul_le_mono_r0; lia).
    assert (M2 : ((K2 - K1) * Z.pos p1 <= (K2 - K1) * (Z.pos p1 + 1))%Z)
      by (apply zmul_le_mono_l0; lia).
    assert (M3 : ((K2 - K1) * (Z.pos p1 + 1) = (K2 - K1) * (K1 + 1))%Z) by lia.
    lia. }
  assert (HrawL : (- ((K2 - K1) * (K1 + 1)) <= c2 * Z.pos p1 - c1 * Z.pos p2)%Z).
  { assert (Hraw : (c2 * Z.pos p1 - c1 * Z.pos p2
                    = (c2 - c1) * Z.pos p1 - c1 * (Z.pos p2 - Z.pos p1))%Z) by ring.
    assert (Hdel : (0 <= (c2 - c1) * Z.pos p1)%Z)
      by (apply Z.mul_nonneg_nonneg; lia).
    assert (L1 : (c1 * (Z.pos p2 - Z.pos p1) <= K1 * (Z.pos p2 - Z.pos p1))%Z)
      by (apply zmul_le_mono_r0; lia).
    assert (L2 : (K1 * (Z.pos p2 - Z.pos p1) <= (K1 + 1) * (Z.pos p2 - Z.pos p1))%Z)
      by (apply zmul_le_mono_r0; lia).
    assert (L3 : ((K1 + 1) * (Z.pos p2 - Z.pos p1) = (K2 - K1) * (K1 + 1))%Z) by lia.
    lia. }
  (* multiply by the positive product of denominators *)
  assert (HP12 : (0 < Z.pos p1 * Z.pos p2)%Z).
  { assert (Hnn : (0 <= Z.pos p1 * Z.pos p2)%Z) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  assert (Hmu : ((c2 * Z.pos p1 - c1 * Z.pos p2) * (Z.pos p1 * Z.pos p2)
                 <= ((K2 - K1) * (K1 + 1)) * (Z.pos p1 * Z.pos p2))%Z)
    by (apply (proj1 (Z.mul_le_mono_pos_r _ _ _ HP12)); exact HrawU).
  assert (Hml : (Z.opp ((K2 - K1) * (K1 + 1)) * (Z.pos p1 * Z.pos p2)
                 <= (c2 * Z.pos p1 - c1 * Z.pos p2) * (Z.pos p1 * Z.pos p2))%Z)
    by (apply (proj1 (Z.mul_le_mono_pos_r _ _ _ HP12)); exact HrawL).
  split; qcross; rewrite ?PE1, ?PE2; lia.
Defined.

Lemma qleS_eq_right : forall x y z : Q, QeqS x y -> QleS z x -> QleS z y.
Proof.
  intros x y z Hxy Hzx.
  pose proof (qeqS_eq _ _ Hxy) as Exy.
  pose proof (qleS_elim _ _ Hzx) as Pzx.
  apply qleS_intro. exact (qle_transfer x y z Exy Pzx).
Defined.

Lemma freqDigit_remainder : forall (dAt : nat -> nat) (K1 K2 d : nat),
  (0 < K1)%nat -> (K1 <= K2)%nat ->
  QleS (Qabs (freqDigit dAt K2 d - freqDigit dAt K1 d)) (remBound K1 K2).
Proof.
  intros dAt K1 K2 d HK1 HK.
  pose proof (countDigit_mono dAt K1 K2 d HK) as Hmono.
  pose proof (countDigit_shift dAt K1 K2 d HK) as Hshift.
  pose proof (natleS_le _ _ (countDigit_le dAt K1 d)) as Hle1.
  assert (HZ1 : Z.pos (Pos.of_nat K1) = Z.of_nat K1) by (apply zpos_of_posOf_nat; exact HK1).
  assert (HZ2 : Z.pos (Pos.of_nat K2) = Z.of_nat K2).
  { apply zpos_of_posOf_nat. lia. }
  assert (Hzsub : (Z.of_nat (K2 - K1) = Z.of_nat K2 - Z.of_nat K1)%Z) by lia.
  assert (Hk1z : (0 < Z.of_nat K1)%Z) by lia.
  assert (Hk2z : (0 < Z.of_nat K2)%Z) by lia.
  assert (Hkle : (Z.of_nat K1 <= Z.of_nat K2)%Z) by lia.
  assert (Hc1z : (0 <= Z.of_nat (countDigit dAt K1 d) <= Z.of_nat K1)%Z).
  { split; [apply Nat2Z.is_nonneg | apply Nat2Z.inj_le; exact Hle1]. }
  assert (Hc2z0 : (0 <= Z.of_nat (countDigit dAt K2 d))%Z) by apply Nat2Z.is_nonneg.
  assert (Hc12z : (Z.of_nat (countDigit dAt K1 d) <= Z.of_nat (countDigit dAt K2 d))%Z)
    by (apply Nat2Z.inj_le; exact (natleS_le _ _ Hmono)).
  assert (Hc2z : (Z.of_nat (countDigit dAt K2 d)
                  <= Z.of_nat (countDigit dAt K1 d) + (Z.of_nat K2 - Z.of_nat K1))%Z).
  { pose proof (natleS_le _ _ Hshift) as Ps. lia. }
  assert (Hraw := qfreq_shift_gen
                (Z.of_nat (countDigit dAt K1 d)) (Z.of_nat (countDigit dAt K2 d))
                (Z.of_nat K1) (Z.of_nat K2) (Pos.of_nat K1) (Pos.of_nat K2)
                Hk1z Hk2z Hkle Hc1z Hc2z0 Hc12z Hc2z HZ1 HZ2).
  assert (Heq : QeqS
    (Qmake ((Z.of_nat K2 - Z.of_nat K1) * (Z.of_nat K1 + 1)) (Pos.mul (Pos.of_nat K1) (Pos.of_nat K2)))
    (remBound K1 K2)).
  { apply qeqS_intro. qcross. rewrite Hzsub. lia. }
  apply (qleS_eq_right
    (Qmake ((Z.of_nat K2 - Z.of_nat K1) * (Z.of_nat K1 + 1)) (Pos.mul (Pos.of_nat K1) (Pos.of_nat K2)))
    (remBound K1 K2)).
  - exact Heq.
  - exact Hraw.
Defined.

Lemma freqBlock_remainder : forall (dAt : nat -> nat) (K1 K2 L w : nat),
  (0 < K1)%nat -> (K1 <= K2)%nat ->
  QleS (Qabs (freqBlock dAt K2 L w - freqBlock dAt K1 L w)) (remBound K1 K2).
Proof.
  intros dAt K1 K2 L w HK1 HK.
  pose proof (countBlock_mono dAt K1 K2 L w HK) as Hmono.
  pose proof (countBlock_shift dAt K1 K2 L w HK) as Hshift.
  pose proof (natleS_le _ _ (countBlock_le dAt K1 L w)) as Hle1.
  assert (HZ1 : Z.pos (Pos.of_nat K1) = Z.of_nat K1) by (apply zpos_of_posOf_nat; exact HK1).
  assert (HZ2 : Z.pos (Pos.of_nat K2) = Z.of_nat K2).
  { apply zpos_of_posOf_nat. lia. }
  assert (Hzsub : (Z.of_nat (K2 - K1) = Z.of_nat K2 - Z.of_nat K1)%Z) by lia.
  assert (Hk1z : (0 < Z.of_nat K1)%Z) by lia.
  assert (Hk2z : (0 < Z.of_nat K2)%Z) by lia.
  assert (Hkle : (Z.of_nat K1 <= Z.of_nat K2)%Z) by lia.
  assert (Hc1z : (0 <= Z.of_nat (countBlock dAt K1 L w) <= Z.of_nat K1)%Z).
  { split; [apply Nat2Z.is_nonneg | apply Nat2Z.inj_le; exact Hle1]. }
  assert (Hc2z0 : (0 <= Z.of_nat (countBlock dAt K2 L w))%Z) by apply Nat2Z.is_nonneg.
  assert (Hc12z : (Z.of_nat (countBlock dAt K1 L w) <= Z.of_nat (countBlock dAt K2 L w))%Z)
    by (apply Nat2Z.inj_le; exact (natleS_le _ _ Hmono)).
  assert (Hc2z : (Z.of_nat (countBlock dAt K2 L w)
                  <= Z.of_nat (countBlock dAt K1 L w) + (Z.of_nat K2 - Z.of_nat K1))%Z).
  { pose proof (natleS_le _ _ Hshift) as Ps. lia. }
  assert (Hraw := qfreq_shift_gen
                (Z.of_nat (countBlock dAt K1 L w)) (Z.of_nat (countBlock dAt K2 L w))
                (Z.of_nat K1) (Z.of_nat K2) (Pos.of_nat K1) (Pos.of_nat K2)
                Hk1z Hk2z Hkle Hc1z Hc2z0 Hc12z Hc2z HZ1 HZ2).
  assert (Heq : QeqS
    (Qmake ((Z.of_nat K2 - Z.of_nat K1) * (Z.of_nat K1 + 1)) (Pos.mul (Pos.of_nat K1) (Pos.of_nat K2)))
    (remBound K1 K2)).
  { apply qeqS_intro. qcross. rewrite Hzsub. lia. }
  apply (qleS_eq_right
    (Qmake ((Z.of_nat K2 - Z.of_nat K1) * (Z.of_nat K1 + 1)) (Pos.mul (Pos.of_nat K1) (Pos.of_nat K2)))
    (remBound K1 K2)).
  - exact Heq.
  - exact Hraw.
Defined.

Lemma freqGrid_remainder : forall (dAt : nat -> nat) (K1 K2 L j : nat),
  (0 < K1)%nat -> (K1 <= K2)%nat ->
  QleS (Qabs (Qmake (Z.of_nat (cntLtWin dAt K2 L j)) (Pos.of_nat K2)
              - Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1)))
       (remBound K1 K2).
Proof.
  intros dAt K1 K2 L j HK1 HK.
  pose proof (cntLtWin_mono dAt K1 K2 L j HK) as Hmono.
  pose proof (cntLtWin_shift dAt K1 K2 L j HK) as Hshift.
  pose proof (natleS_le _ _ (cntLtWin_le dAt K1 L j)) as Hle1.
  assert (HZ1 : Z.pos (Pos.of_nat K1) = Z.of_nat K1) by (apply zpos_of_posOf_nat; exact HK1).
  assert (HZ2 : Z.pos (Pos.of_nat K2) = Z.of_nat K2).
  { apply zpos_of_posOf_nat. lia. }
  assert (Hzsub : (Z.of_nat (K2 - K1) = Z.of_nat K2 - Z.of_nat K1)%Z) by lia.
  assert (Hk1z : (0 < Z.of_nat K1)%Z) by lia.
  assert (Hk2z : (0 < Z.of_nat K2)%Z) by lia.
  assert (Hkle : (Z.of_nat K1 <= Z.of_nat K2)%Z) by lia.
  assert (Hc1z : (0 <= Z.of_nat (cntLtWin dAt K1 L j) <= Z.of_nat K1)%Z).
  { split; [apply Nat2Z.is_nonneg | apply Nat2Z.inj_le; exact Hle1]. }
  assert (Hc2z0 : (0 <= Z.of_nat (cntLtWin dAt K2 L j))%Z) by apply Nat2Z.is_nonneg.
  assert (Hc12z : (Z.of_nat (cntLtWin dAt K1 L j) <= Z.of_nat (cntLtWin dAt K2 L j))%Z)
    by (apply Nat2Z.inj_le; exact (natleS_le _ _ Hmono)).
  assert (Hc2z : (Z.of_nat (cntLtWin dAt K2 L j)
                  <= Z.of_nat (cntLtWin dAt K1 L j) + (Z.of_nat K2 - Z.of_nat K1))%Z).
  { pose proof (natleS_le _ _ Hshift) as Ps. lia. }
  pose proof (qfreq_shift_gen
                (Z.of_nat (cntLtWin dAt K1 L j)) (Z.of_nat (cntLtWin dAt K2 L j))
                (Z.of_nat K1) (Z.of_nat K2) (Pos.of_nat K1) (Pos.of_nat K2)
                Hk1z Hk2z Hkle Hc1z Hc2z0 Hc12z Hc2z HZ1 HZ2) as Hraw.
  assert (Heqb : QeqS ((Z.of_nat K2 - Z.of_nat K1) * (Z.of_nat K1 + 1) # Pos.of_nat K1 * Pos.of_nat K2)
                       (remBound K1 K2))
    by (apply qeqS_intro; qcross; lia).
  pose proof (qeqS_eq _ _ Heqb) as HeqP.
  pose proof (qleS_elim _ _ Hraw) as HrawP.
  exact (qleS_intro _ _ (qle_transfer
    ((Z.of_nat K2 - Z.of_nat K1) * (Z.of_nat K1 + 1) # Pos.of_nat K1 * Pos.of_nat K2)
    (remBound K1 K2)
    (Qabs (Qmake (Z.of_nat (cntLtWin dAt K2 L j)) (Pos.of_nat K2) - Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1)))
    HeqP HrawP)).
Defined.

Lemma qminus_split : forall a b u : Q, QeqS (a - u) ((a - b) + (b - u)).
Proof.
  intros a b u. apply qeqS_intro. lra.
Defined.

Lemma qabs_respect : forall x y : Q, QeqS x y -> QeqS (Qabs x) (Qabs y).
Proof.
  intros x y H.
  pose proof (qeqS_eq _ _ H) as Exy.
  pose proof (Qle_Qabs x) as Hxx.
  pose proof (Qle_Qabs y) as Hyy.
  pose proof (qabs_ge_opp_l x) as Hmx.
  pose proof (qabs_ge_opp_l y) as Hmy.
  assert (H1 : QleS (Qabs x) (Qabs y)).
  { apply qleS_intro.
    apply (proj2 (Qabs_Qle_condition x (Qabs y))). split.
    - exact (qle_transfer y x (- Qabs y) (Qeq_sym _ _ Exy) Hmy).
    - exact (qle_transfer_l y x (Qabs y) (Qeq_sym _ _ Exy) Hyy). }
  assert (H2 : QleS (Qabs y) (Qabs x)).
  { apply qleS_intro.
    apply (proj2 (Qabs_Qle_condition y (Qabs x))). split.
    - exact (qle_transfer x y (- Qabs x) Exy Hmx).
    - exact (qle_transfer_l x y (Qabs x) Exy Hxx). }
  exact (QleS_antisym _ _ H1 H2).
Defined.

Lemma devBlock_shift : forall (dAt : nat -> nat) (K1 K2 L w : nat),
  (0 < K1)%nat -> (K1 <= K2)%nat -> (0 < L)%nat ->
  QleS (devBlock dAt K2 L w) (remBound K1 K2 + devBlock dAt K1 L w).
Proof.
  intros dAt K1 K2 L w HK1 HK HL.
  pose proof (devBlock_bound dAt K1 L w HK1 HL) as Hb1.
  pose proof (freqBlock_remainder dAt K1 K2 L w HK1 HK) as Hfr.
  assert (Hqe := qminus_split (freqBlock dAt K2 L w) (freqBlock dAt K1 L w) (q16inv L)).
  pose proof (qabs_respect _ _ Hqe) as HabsEq.
  pose proof (Qabs_triangle_S (freqBlock dAt K2 L w - freqBlock dAt K1 L w)
                              (freqBlock dAt K1 L w - q16inv L)) as Htri.
  pose proof (QeqS_sym _ _ HabsEq) as HabsEqS.
  pose proof (qleS_eq_left
    (Qabs (freqBlock dAt K2 L w - freqBlock dAt K1 L w
           + (freqBlock dAt K1 L w - q16inv L)))
    (devBlock dAt K2 L w)
    (Qabs (freqBlock dAt K2 L w - freqBlock dAt K1 L w)
     + Qabs (freqBlock dAt K1 L w - q16inv L))
    HabsEqS Htri) as Hstep.
  pose proof (QleS_plus_compat
    (Qabs (freqBlock dAt K2 L w - freqBlock dAt K1 L w)) (remBound K1 K2)
    (devBlock dAt K1 L w) (devBlock dAt K1 L w)
    Hfr (QleS_refl (devBlock dAt K1 L w))) as Hsum.
  apply QleS_trans with
    (y := Qabs (freqBlock dAt K2 L w - freqBlock dAt K1 L w)
          + devBlock dAt K1 L w).
  - exact Hstep.
  - exact Hsum.
Defined.

Lemma devGrid_shift : forall (dAt : nat -> nat) (K1 K2 L j : nat),
  (0 < K1)%nat -> (K1 <= K2)%nat -> (j <= npow16 L)%nat ->
  QleS (devGrid dAt K2 L j) (remBound K1 K2 + devGrid dAt K1 L j).
Proof.
  intros dAt K1 K2 L j HK1 HK Hj.
  pose proof (devGrid_bound1 dAt K1 L j HK1 Hj) as Hb1.
  pose proof (freqGrid_remainder dAt K1 K2 L j HK1 HK) as Hfr.
  assert (Hqe := qminus_split
    (Qmake (Z.of_nat (cntLtWin dAt K2 L j)) (Pos.of_nat K2))
    (Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1))
    (Qmake (Z.of_nat j) (pospow16 L))).
  pose proof (qabs_respect _ _ Hqe) as HabsEq.
  pose proof (Qabs_triangle_S
    (Qmake (Z.of_nat (cntLtWin dAt K2 L j)) (Pos.of_nat K2)
     - Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1))
    (Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1)
     - Qmake (Z.of_nat j) (pospow16 L))) as Htri.
  pose proof (QeqS_sym _ _ HabsEq) as HabsEqS.
  pose proof (qleS_eq_left
    (Qabs (Qmake (Z.of_nat (cntLtWin dAt K2 L j)) (Pos.of_nat K2)
           - Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1)
           + (Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1)
              - Qmake (Z.of_nat j) (pospow16 L))))
    (devGrid dAt K2 L j)
    (Qabs (Qmake (Z.of_nat (cntLtWin dAt K2 L j)) (Pos.of_nat K2)
           - Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1))
     + Qabs (Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1)
             - Qmake (Z.of_nat j) (pospow16 L)))
    HabsEqS Htri) as Hstep.
  pose proof (QleS_plus_compat
    (Qabs (Qmake (Z.of_nat (cntLtWin dAt K2 L j)) (Pos.of_nat K2)
           - Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1)))
    (remBound K1 K2)
    (devGrid dAt K1 L j) (devGrid dAt K1 L j)
    Hfr (QleS_refl (devGrid dAt K1 L j))) as Hsum.
  apply QleS_trans with
    (y := Qabs (Qmake (Z.of_nat (cntLtWin dAt K2 L j)) (Pos.of_nat K2)
                - Qmake (Z.of_nat (cntLtWin dAt K1 L j)) (Pos.of_nat K1))
          + devGrid dAt K1 L j).
  - exact Hstep.
  - exact Hsum.
Defined.

Lemma starDev_remainder : forall (dAt : nat -> nat) (K1 K2 L : nat),
  (0 < K1)%nat -> (K1 <= K2)%nat -> (0 < L)%nat ->
  QleS (starDev dAt K2 L) (remBound K1 K2 + starDev dAt K1 L).
Proof.
  intros dAt K1 K2 L HK1 HK HL.
  apply devMaxAux_bound.
  - apply qleS_intro.
    assert (Hrb : QleS 0 (remBound K1 K2)).
    { apply qleS_intro. qcross.
      assert (Hnn : (0 <= Z.of_nat (K2 - K1) * (Z.of_nat K1 + 1))%Z)
        by (apply Z.mul_nonneg_nonneg; lia).
      rewrite Z.mul_1_r. exact Hnn. }
    pose proof (starDev_nonneg dAt K1 L) as Hn1.
    pose proof (qleS_elim _ _ Hrb) as HrbP.
    pose proof (qleS_elim _ _ Hn1) as Hn1P.
    lra.
  - intros i Hi.
    pose proof (devBlock_shift dAt K1 K2 L (0 + i) HK1 HK HL) as Hs1.
    rewrite Nat.add_0_l in Hs1.
    pose proof (devMaxAux_entry_le dAt K1 L (npow16 L) 0%nat i Hi) as Hen.
    replace (0 + i)%nat with i in Hen by lia.
    rewrite Nat.add_0_l.
    apply QleS_trans with (y := remBound K1 K2 + devBlock dAt K1 L i).
    * exact Hs1.
    * apply QleS_plus_compat.
      + exact (QleS_refl (remBound K1 K2)).
      + exact Hen.
Defined.

Lemma fullDev_remainder : forall (dAt : nat -> nat) (K1 K2 L : nat),
  (0 < K1)%nat -> (K1 <= K2)%nat ->
  QleS (fullDev dAt K2 L) (remBound K1 K2 + fullDev dAt K1 L).
Proof.
  intros dAt K1 K2 L HK1 HK.
  apply gridMaxAux_bound.
  - apply qleS_intro.
    assert (Hrb : QleS 0 (remBound K1 K2)).
    { apply qleS_intro. qcross.
      assert (Hnn : (0 <= Z.of_nat (K2 - K1) * (Z.of_nat K1 + 1))%Z)
        by (apply Z.mul_nonneg_nonneg; lia).
      rewrite Z.mul_1_r. exact Hnn. }
    pose proof (fullDev_nonneg dAt K1 L) as Hn1.
    pose proof (qleS_elim _ _ Hrb) as HrbP.
    pose proof (qleS_elim _ _ Hn1) as Hn1P.
    lra.
  - intros i Hi.
    assert (Hij : (i <= npow16 L)%nat) by lia.
    pose proof (devGrid_shift dAt K1 K2 L (0 + i) HK1 HK Hij) as Hs1.
    rewrite Nat.add_0_l in Hs1.
    pose proof (gridMaxAux_entry_le dAt K1 L (S (npow16 L)) 0%nat i Hi) as Hen.
    replace (0 + i)%nat with i in Hen by lia.
    rewrite Nat.add_0_l.
    apply QleS_trans with (y := remBound K1 K2 + devGrid dAt K1 L i).
    * exact Hs1.
    * apply QleS_plus_compat.
      + exact (QleS_refl (remBound K1 K2)).
      + exact Hen.
Defined.
