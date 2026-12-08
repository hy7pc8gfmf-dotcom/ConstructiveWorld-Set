(* ========================================================================= *)
(* Leaf:           pn5cs_base.v  -- layer 1 of 5 of the certified            *)
(* discrepancy statistics engine (leaf decomposition of                      *)
(* pn5_certified_stats.v, monolith kept read-only).                          *)
(* Mission:        Shared counting carrier: Set-level intro/elim bridges for the Q, Z, nat  *)
(*                 order and equality carriers (QleS QeqS ZleS ZeqS NatLeS NatEqS NatLtS),  *)
(*                 Qle/Qlt transfer across Qeq premises, powers of sixteen in Z/positive/  *)
(*                 nat/Q faces, the nat frequency counters over an abstract digit stream  *)
(*                 (cntGen cntL countDigit blockVal countBlock cntLtWin), the Q arithmetic  *)
(*                 count functions (freqDigit freqBlock remBound), and the count faces  *)
(*                 (le/mono/shift for every counter).                        *)
(*                 Deps: Stdlib Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa  *)
(*                 List; C0_SetOrderQ C0_DigitStream C0_EquidistNormal. Root leaf: no  *)
(*                 pn5cs_* dependency. Monolith lines 34-42, 44-634, 636-644, 673-674, 676-756.  *)
(* Source:         Verbatim transfer; monolith line ranges are               *)
(* recorded in the Mission and Dependencies lines above.                     *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(* -q -Q <sandbox root> "" pn5cs_base.v                                      *)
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

(* ---------------------------------------------------------------- *)
(* Section A.  Set-level bridges for the order and equality carriers *)
(* ---------------------------------------------------------------- *)

Definition NatEqS (x y : nat) : Set := BoolEq (Nat.eqb x y) true.
Definition NatLtS (x y : nat) : Set := BoolEq (Nat.ltb x y) true.

Lemma qleS_intro : forall x y : Q, (x <= y)%Q -> QleS x y.
Proof.
  intros x y H. unfold QleS.
  destruct (Qle_bool x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Qle_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma qleS_elim : forall x y : Q, QleS x y -> (x <= y)%Q.
Proof.
  intros x y H. apply Qle_bool_iff. destruct H. reflexivity.
Defined.

Lemma qltS_intro : forall x y : Q, (x < y)%Q -> QltS x y.
Proof.
  intros x y H. unfold QltS.
  destruct (Qle_bool y x) eqn:E.
  - exfalso. apply Qle_bool_iff in E. lra.
  - exact (booleq_refl true).
Defined.

Lemma qltS_elim : forall x y : Q, QltS x y -> (x < y)%Q.
Proof.
  intros x y H.
  destruct (Qlt_le_dec x y) as [Hlt | Hle].
  - exact Hlt.
  - exfalso. unfold QltS in H.
    pose proof (proj2 (Qle_bool_iff y x) Hle) as Hb.
    rewrite Hb in H. simpl in H. destruct (BoolEq_false_true_empty H).
Defined.

Lemma qeqS_intro : forall x y : Q, x == y -> QeqS x y.
Proof.
  intros x y H. unfold QeqS.
  destruct (Qeq_bool x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Qeq_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma qeqS_eq : forall x y : Q, QeqS x y -> x == y.
Proof.
  intros x y H. apply Qeq_bool_iff. destruct H. reflexivity.
Defined.

Lemma zleS_intro : forall x y : Z, (x <= y)%Z -> ZleS x y.
Proof.
  intros x y H. unfold ZleS.
  destruct (Z.leb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Z.leb_le in H. rewrite H in E. discriminate E.
Defined.

Lemma zleS_elim : forall x y : Z, ZleS x y -> (x <= y)%Z.
Proof.
  intros x y H. apply Z.leb_le. destruct H. reflexivity.
Defined.

Lemma zltS_intro : forall x y : Z, (x < y)%Z -> ZltS x y.
Proof.
  intros x y H. unfold ZltS.
  destruct (Z.ltb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Z.ltb_ge in E. lia.
Defined.

Lemma zltS_elim : forall x y : Z, ZltS x y -> (x < y)%Z.
Proof.
  intros x y H. apply Z.ltb_lt. destruct H. reflexivity.
Defined.

Lemma zeqS_intro : forall x y : Z, x = y -> ZeqS x y.
Proof.
  intros x y H. subst y. unfold ZeqS. rewrite Z.eqb_refl.
  exact (booleq_refl true).
Defined.

Lemma zeqS_eq : forall x y : Z, ZeqS x y -> x = y.
Proof.
  intros x y H. apply Z.eqb_eq. destruct H. reflexivity.
Defined.

Lemma natleS_intro : forall x y : nat, (x <= y)%nat -> NatLeS x y.
Proof.
  intros x y H. unfold NatLeS.
  destruct (Nat.leb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Nat.leb_le in H. rewrite H in E. discriminate E.
Defined.

Lemma natleS_le : forall x y : nat, NatLeS x y -> (x <= y)%nat.
Proof.
  intros x y H. apply Nat.leb_le. destruct H. reflexivity.
Defined.

Lemma nateqS_intro : forall x y : nat, x = y -> NatEqS x y.
Proof.
  intros x y H. subst y. unfold NatEqS. rewrite Nat.eqb_refl.
  exact (booleq_refl true).
Defined.

Lemma nateqS_eq : forall x y : nat, NatEqS x y -> x = y.
Proof.
  intros x y H. apply Nat.eqb_eq. destruct H. reflexivity.
Defined.

Lemma natltS_intro : forall x y : nat, (x < y)%nat -> NatLtS x y.
Proof.
  intros x y H. unfold NatLtS.
  destruct (Nat.ltb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Nat.ltb_lt in H. rewrite H in E. discriminate E.
Defined.

Lemma natltS_lt : forall x y : nat, NatLtS x y -> (x < y)%nat.
Proof.
  intros x y H. apply Nat.ltb_lt. destruct H. reflexivity.
Defined.

(* molecular Qeq-transfer helpers: rewrite-free transfer of Qle/Qlt across Qeq *)
Lemma zmul_le_mono_r0 : forall p n m : Z, (n <= m)%Z -> (0 <= p)%Z -> (n * p <= m * p)%Z.
Proof.
  intros p n m Hnm Hp. destruct (Z_lt_le_dec 0 p) as [Hpp | Hnp].
  - apply (proj1 (Z.mul_le_mono_pos_r _ _ _ Hpp)). exact Hnm.
  - assert (Hz : (p = 0)%Z) by lia. rewrite Hz. lia.
Defined.

Lemma zmul_le_mono_l0 : forall p n m : Z, (n <= m)%Z -> (0 <= p)%Z -> (p * n <= p * m)%Z.
Proof.
  intros p n m Hnm Hp. destruct (Z_lt_le_dec 0 p) as [Hpp | Hnp].
  - apply (proj1 (Z.mul_le_mono_pos_l _ _ _ Hpp)). exact Hnm.
  - assert (Hz : (p = 0)%Z) by lia. rewrite Hz. lia.
Defined.

Lemma qle_transfer : forall x y z : Q, x == y -> (z <= x)%Q -> (z <= y)%Q.
Proof.
  intros x y z Exy Pzx.
  unfold Qle, Qeq in Exy, Pzx. unfold Qle.
  assert (Hpx : (0 < Z.pos (Qden x))%Z) by (apply Pos2Z.is_pos).
  assert (Hpy : (0 < Z.pos (Qden y))%Z) by (apply Pos2Z.is_pos).
  nia.
Defined.

Lemma qlt_transfer : forall x y z : Q, x == y -> (z < x)%Q -> (z < y)%Q.
Proof.
  intros x y z Exy Pzx.
  unfold Qlt, Qeq in Exy, Pzx. unfold Qlt.
  assert (Hpx : (0 < Z.pos (Qden x))%Z) by (apply Pos2Z.is_pos).
  assert (Hpy : (0 < Z.pos (Qden y))%Z) by (apply Pos2Z.is_pos).
  nia.
Defined.

Lemma qle_transfer_l : forall x y z : Q, x == y -> (x <= z)%Q -> (y <= z)%Q.
Proof.
  intros x y z Exy Pxz.
  unfold Qle, Qeq in Exy, Pxz. unfold Qle.
  assert (Hpx : (0 < Z.pos (Qden x))%Z) by (apply Pos2Z.is_pos).
  assert (Hpy : (0 < Z.pos (Qden y))%Z) by (apply Pos2Z.is_pos).
  nia.
Defined.

Lemma qlt_transfer_l : forall x y z : Q, x == y -> (x < z)%Q -> (y < z)%Q.
Proof.
  intros x y z Exy Pxz.
  unfold Qlt, Qeq in Exy, Pxz. unfold Qlt.
  assert (Hpx : (0 < Z.pos (Qden x))%Z) by (apply Pos2Z.is_pos).
  assert (Hpy : (0 < Z.pos (Qden y))%Z) by (apply Pos2Z.is_pos).
  nia.
Defined.

Lemma qabs_ge_opp_l : forall y : Q, (- Qabs y <= y)%Q.
Proof.
  intro y. destruct y as [n d]. qcross.
  assert (HD : (0 < Z.pos d)%Z) by (apply Pos2Z.is_pos).
  pose proof (proj1 (Z.abs_le n (Z.abs n)) (Z.le_refl (Z.abs n))) as Hg.
  apply (proj1 (Z.mul_le_mono_pos_r _ _ _ HD)).
  exact (proj1 Hg).
Defined.

Lemma qleS_eq_left : forall x y z : Q, QeqS x y -> QleS x z -> QleS y z.
Proof.
  intros x y z Hxy Hxz.
  pose proof (qeqS_eq _ _ Hxy) as Exy.
  pose proof (qleS_elim _ _ Hxz) as Pxz.
  apply qleS_intro. exact (qle_transfer_l x y z Exy Pxz).
Defined.

Lemma qltS_eq_left : forall x y z : Q, QeqS x y -> QltS x z -> QltS y z.
Proof.
  intros x y z Hxy Hxz.
  pose proof (qeqS_eq _ _ Hxy) as Exy.
  pose proof (qltS_elim _ _ Hxz) as Pxz.
  apply qltS_intro. exact (qlt_transfer_l x y z Exy Pxz).
Defined.

Lemma qltS_eq_right : forall x y z : Q, QeqS x y -> QltS z x -> QltS z y.
Proof.
  intros x y z Hxy Hzx.
  pose proof (qeqS_eq _ _ Hxy) as Exy.
  pose proof (qltS_elim _ _ Hzx) as Pzx.
  apply qltS_intro. exact (qlt_transfer x y z Exy Pzx).
Defined.

(* ---------------------------------------------------------------- *)
(* Section B.  Powers of 16 in Z, positive, nat, and Q faces         *)
(* ---------------------------------------------------------------- *)

Fixpoint zpow16 (k : nat) : Z :=
  match k with
  | O => 1%Z
  | S k' => 16%Z * zpow16 k'
  end.

Fixpoint pospow16 (k : nat) : positive :=
  match k with
  | O => 1%positive
  | S k' => Pos.mul 16%positive (pospow16 k')
  end.

Fixpoint npow16 (k : nat) : nat :=
  match k with
  | O => 1%nat
  | S k' => 16%nat * npow16 k'
  end.

Definition q16n (k : nat) : Q := Qmake (zpow16 k) 1%positive.
Definition q16inv (k : nat) : Q := Qmake 1%Z (pospow16 k).

Fixpoint qpowQ (q : Q) (k : nat) : Q :=
  match k with
  | O => 1
  | S k' => qpowQ q k' * q
  end.

Lemma zpow16_succ_eq : forall k : nat, zpow16 (S k) = (16 * zpow16 k)%Z.
Proof. intro k. reflexivity. Defined.

Lemma zpow16_pos : forall k : nat, ZleS 1 (zpow16 k).
Proof.
  induction k as [|k IH].
  - exact (booleq_refl true).
  - apply zleS_intro. rewrite zpow16_succ_eq.
    pose proof (zleS_elim 1 (zpow16 k) IH) as Pi. lia.
Defined.

Lemma zpow16_ge16 : forall k : nat, (1 <= k)%nat -> ZleS 16 (zpow16 k).
Proof.
  intros k HK. destruct k as [|k'].
  - exact (False_rect _ (Nat.nle_succ_0 0 HK)).
  - apply zleS_intro. rewrite zpow16_succ_eq.
    pose proof (zleS_elim 1 (zpow16 k') (zpow16_pos k')) as Pi. lia.
Defined.

Lemma pospow16_to_Z : forall k : nat, Z.pos (pospow16 k) = zpow16 k.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - cbn [pospow16]. rewrite Pos2Z.inj_mul. rewrite IH. reflexivity.
Defined.

Lemma npow16_to_Z : forall k : nat, Z.of_nat (npow16 k) = zpow16 k.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - cbn [npow16]. rewrite Nat2Z.inj_mul.
    assert (H16 : Z.of_nat 16%nat = 16%Z) by reflexivity.
    rewrite H16, IH. reflexivity.
Defined.

Lemma q16n_pos : forall k : nat, QltS 0 (q16n k).
Proof.
  intro k. apply qltS_intro. qcross.
  pose proof (zleS_elim 1 (zpow16 k) (zpow16_pos k)) as Pi. lia.
Defined.

Lemma q16inv_pos : forall k : nat, QltS 0 (q16inv k).
Proof.
  intro k. apply qltS_intro. qcross. lia.
Defined.

Lemma q16inv_le_half : forall L : nat, (1 <= L)%nat -> QleS (q16inv L) (1#2).
Proof.
  intros L HL. apply qleS_intro. qcross.
  assert (HD : Z.pos (pospow16 L) = zpow16 L) by (apply pospow16_to_Z).
  pose proof (zleS_elim 16 (zpow16 L) (zpow16_ge16 L HL)) as P16. lia.
Defined.

Lemma q16n_mul_inv : forall k : nat, QeqS (q16n k * q16inv k) 1.
Proof.
  intro k. apply qeqS_intro. qcross.
  assert (HD : Z.pos (pospow16 k) = zpow16 k) by (apply pospow16_to_Z).
  lia.
Defined.

Lemma inject_Z_pos : forall p : positive, QltS 0 (inject_Z (Z.pos p)).
Proof.
  intro p. apply qltS_intro. unfold inject_Z. qcross.
  pose proof (Pos2Z.is_pos p) as Pp. lia.
Defined.

Lemma qlt_pos_num : forall x : Q, (0 < x)%Q <-> (0 < Qnum x)%Z.
Proof.
  intro x. split; intro H; qcrossh H; qcross.
  - assert (HD : (0 < Zpos (Qden x))%Z) by (apply Pos2Z.is_pos). lia.
  - assert (HD : (0 < Zpos (Qden x))%Z) by (apply Pos2Z.is_pos). lia.
Defined.

Lemma qlt_mul_pos : forall a b : Q, (0 < a)%Q -> (0 < b)%Q -> (0 < a * b)%Q.
Proof.
  intros a b Ha Hb. apply qlt_pos_num.
  pose proof (proj1 (qlt_pos_num a) Ha) as Ha'.
  pose proof (proj1 (qlt_pos_num b) Hb) as Hb'.
  unfold Qmult, Qnum. simpl. apply Z.mul_pos_pos; assumption.
Defined.

Lemma qpowQ_pos : forall (q : Q) (k : nat), QltS 0 q -> QltS 0 (qpowQ q k).
Proof.
  intros q k Hq. induction k as [|k IH].
  - exact (booleq_refl true).
  - simpl qpowQ. apply qltS_intro. apply qlt_mul_pos.
    + apply qltS_elim. exact IH.
    + apply qltS_elim. exact Hq.
Defined.

Lemma zpos_of_posOf_nat : forall K : nat, (1 <= K)%nat -> Z.pos (Pos.of_nat K) = Z.of_nat K.
Proof.
  intros K HK. destruct K as [|K'].
  - exact (False_rect _ (Nat.nle_succ_0 0 HK)).
  - destruct K' as [|K''].
    + reflexivity.
    + change (Z.of_nat (S (S K''))) with (Z.pos (Pos.of_succ_nat (S K''))).
      assert (Hnz : (S K'') <> 0%nat) by lia.
      rewrite <- (Pos.succ_of_nat (S K'') Hnz).
      reflexivity.
Defined.

Lemma z_div_uniq : forall b q1 q2 r1 r2 : Z,
  (0 < b)%Z -> (b * q1 + r1 = b * q2 + r2)%Z ->
  (0 <= r1 < b)%Z -> (0 <= r2 < b)%Z -> q1 = q2.
Proof.
  intros b q1 q2 r1 r2 Hb Heq H1 H2.
  assert (Hd1 : (b * q1 - b * q2 = r2 - r1)%Z) by lia.
  assert (Hd2 : (b * q2 - b * q1 = r1 - r2)%Z) by lia.
  destruct (Z_lt_le_dec q1 q2) as [Hlt | Hge].
  - exfalso.
    assert (Hpos : (0 < q2 - q1)%Z) by lia.
    assert (Hm0 : (1%Z * b <= (q2 - q1) * b)%Z) by (apply zmul_le_mono_r0; lia).
    assert (Hm1 : (b <= b * (q2 - q1))%Z).
    { rewrite Z.mul_1_l in Hm0.
      assert (Hr : ((q2 - q1) * b = b * (q2 - q1))%Z) by ring.
      rewrite Hr in Hm0. exact Hm0. }
    assert (Hm2 : (b * (q2 - q1) = b * q2 - b * q1)%Z) by ring.
    rewrite Hm2 in Hm1.
    assert (Hcon : (r1 - r2 < b)%Z) by lia.
    rewrite <- Hd2 in Hcon. lia.
  - destruct (Z_lt_le_dec q2 q1) as [Hlt2 | Hge2].
    + exfalso.
      assert (Hpos : (0 < q1 - q2)%Z) by lia.
      assert (Hm0 : (1%Z * b <= (q1 - q2) * b)%Z) by (apply zmul_le_mono_r0; lia).
      assert (Hm1 : (b <= b * (q1 - q2))%Z).
      { rewrite Z.mul_1_l in Hm0.
        assert (Hr : ((q1 - q2) * b = b * (q1 - q2))%Z) by ring.
        rewrite Hr in Hm0. exact Hm0. }
      assert (Hm2 : (b * (q1 - q2) = b * q1 - b * q2)%Z) by ring.
      rewrite Hm2 in Hm1.
      assert (Hcon : (r2 - r1 < b)%Z) by lia.
      rewrite <- Hd1 in Hcon. lia.
    + assert (Hq : q1 = q2) by lia. exact Hq.
Defined.

Lemma zpos_pos : forall d : positive, (0 < Z.pos d)%Z.
Proof. intro d. apply Pos2Z.is_pos. Defined.

(* ---------------------------------------------------------------- *)
(* Section C.  Frequency counters over an abstract digit stream      *)
(* ---------------------------------------------------------------- *)

Fixpoint cntGen (g : nat -> bool) (K : nat) : nat :=
  match K with
  | O => 0%nat
  | S K' => (if g K' then 1%nat else 0%nat) + cntGen g K'
  end.

Fixpoint cntL (g : nat -> bool) (l : list nat) : nat :=
  match l with
  | nil => 0%nat
  | x :: r => (if g x then 1%nat else 0%nat) + cntL g r
  end.

Fixpoint countDigit (dAt : nat -> nat) (K d : nat) : nat :=
  match K with
  | O => 0%nat
  | S K' => (if Nat.eqb (dAt K') d then 1%nat else 0%nat) + countDigit dAt K' d
  end.

Fixpoint blockVal (dAt : nat -> nat) (L n : nat) : nat :=
  match L with
  | O => 0%nat
  | S L' => (blockVal dAt L' n * 16 + dAt (n + L'))%nat
  end.

Fixpoint countBlock (dAt : nat -> nat) (K L w : nat) : nat :=
  match K with
  | O => 0%nat
  | S K' => (if Nat.eqb (blockVal dAt L K') w then 1%nat else 0%nat) + countBlock dAt K' L w
  end.

Fixpoint cntLtWin (dAt : nat -> nat) (K L j : nat) : nat :=
  match K with
  | O => 0%nat
  | S K' => (if Nat.ltb (blockVal dAt L K') j then 1%nat else 0%nat) + cntLtWin dAt K' L j
  end.

Lemma countDigit_cntGen : forall (dAt : nat -> nat) (K d : nat),
  NatEqS (countDigit dAt K d) (cntGen (fun n => Nat.eqb (dAt n) d) K).
Proof.
  intros dAt K d. induction K as [|K IH].
  - simpl. exact (nateqS_intro _ _ eq_refl).
  - simpl. rewrite (nateqS_eq _ _ IH). exact (nateqS_intro _ _ eq_refl).
Defined.

Lemma countBlock_cntGen : forall (dAt : nat -> nat) (K L w : nat),
  NatEqS (countBlock dAt K L w) (cntGen (fun n => Nat.eqb (blockVal dAt L n) w) K).
Proof.
  intros dAt K L w. induction K as [|K IH].
  - simpl. exact (nateqS_intro _ _ eq_refl).
  - simpl. rewrite (nateqS_eq _ _ IH). exact (nateqS_intro _ _ eq_refl).
Defined.

Lemma cntLtWin_cntGen : forall (dAt : nat -> nat) (K L j : nat),
  NatEqS (cntLtWin dAt K L j) (cntGen (fun n => Nat.ltb (blockVal dAt L n) j) K).
Proof.
  intros dAt K L j. induction K as [|K IH].
  - simpl. exact (nateqS_intro _ _ eq_refl).
  - simpl. rewrite (nateqS_eq _ _ IH). exact (nateqS_intro _ _ eq_refl).
Defined.

Lemma cntGen_ext : forall (g1 g2 : nat -> bool) (K : nat),
  (forall n : nat, (n < K)%nat -> BoolEq (g1 n) (g2 n)) ->
  NatEqS (cntGen g1 K) (cntGen g2 K).
Proof.
  intros g1 g2 K. induction K as [|K IH]; intro Hpt.
  - simpl. exact (nateqS_intro _ _ eq_refl).
  - simpl.
    assert (Hstep : (forall n : nat, (n < K)%nat -> BoolEq (g1 n) (g2 n))).
    { intros n Hn.
      assert (Hle : (n <= K)%nat) by (apply Nat.lt_le_incl; exact Hn).
      apply Hpt. lia. }
    rewrite (nateqS_eq _ _ (IH Hstep)).
    pose proof (Hpt K (Nat.lt_succ_diag_r K)) as Hk.
    destruct (g1 K); destruct (g2 K).
    + exact (nateqS_intro _ _ eq_refl).
    + exfalso. destruct (BoolEq_true_false_empty Hk).
    + exfalso. destruct (BoolEq_true_false_empty (BoolEq_sym _ _ Hk)).
    + exact (nateqS_intro _ _ eq_refl).
Defined.

Lemma cntGen_le : forall (g : nat -> bool) (K : nat), NatLeS (cntGen g K) K.
Proof.
  intros g K. induction K as [|K IH].
  - simpl. exact (natleS_intro _ _ (Nat.le_refl 0)).
  - simpl cntGen. destruct (g K).
    + apply natleS_intro. pose proof (natleS_le _ _ IH). lia.
    + apply natleS_intro. pose proof (natleS_le _ _ IH). lia.
Defined.

Lemma cntGen_mono : forall (g : nat -> bool) (K1 K2 : nat),
  (K1 <= K2)%nat -> NatLeS (cntGen g K1) (cntGen g K2).
Proof.
  intros g K1 K2. revert K2.
  induction K2 as [|K2 IH]; intros H.
  - assert (HK : K1 = 0%nat) by lia. subst K1.
    simpl. exact (NatLeS_refl _).
  - simpl cntGen. destruct (Nat.eq_dec K1 (S K2)) as [Heq | Hne].
    + subst K1. exact (NatLeS_refl _).
    + assert (HK : (K1 <= K2)%nat) by lia.
      pose proof (IH HK) as Pi.
      destruct (g K2).
      * apply natleS_intro. pose proof (natleS_le _ _ Pi). lia.
      * apply natleS_intro. pose proof (natleS_le _ _ Pi). lia.
Defined.

Lemma cntGen_shift : forall (g : nat -> bool) (K1 K2 : nat),
  (K1 <= K2)%nat -> NatLeS (cntGen g K2) (cntGen g K1 + (K2 - K1)%nat).
Proof.
  intros g K1 K2. revert K2.
  induction K2 as [|K2 IH]; intros H.
  - assert (HK : K1 = 0%nat) by lia. subst K1.
    rewrite Nat.sub_diag. simpl. exact (natleS_intro _ _ (Nat.le_refl 0)).
  - simpl cntGen. destruct (Nat.eq_dec K1 (S K2)) as [Heq | Hne].
    + subst K1. rewrite Nat.sub_diag. simpl cntGen. apply natleS_intro.
      destruct (g K2); lia.
    + assert (HK : (K1 <= K2)%nat) by lia.
      pose proof (IH HK) as Pi.
      destruct (g K2).
      * apply natleS_intro. pose proof (natleS_le _ _ Pi). lia.
      * apply natleS_intro. pose proof (natleS_le _ _ Pi). lia.
Defined.

Lemma cntL_app : forall (g : nat -> bool) (l1 l2 : list nat),
  NatEqS (cntL g (l1 ++ l2)) (cntL g l1 + cntL g l2)%nat.
Proof.
  intros g l1 l2. induction l1 as [|x r IH].
  - simpl. exact (nateqS_intro _ _ eq_refl).
  - simpl cntL. rewrite (nateqS_eq _ _ IH). apply nateqS_intro. lia.
Defined.

Lemma cntL_concat : forall (g : nat -> bool) (ls : list (list nat)),
  NatEqS (cntL g (concat ls))
         (fold_right (fun l acc => (cntL g l + acc)%nat) 0%nat ls).
Proof.
  intros g ls. induction ls as [|l rest IH].
  - simpl. exact (nateqS_intro _ _ eq_refl).
  - simpl concat. simpl fold_right.
    rewrite (nateqS_eq _ _ (cntL_app g l (concat rest))).
    rewrite (nateqS_eq _ _ IH).
    apply nateqS_intro. lia.
Defined.

Lemma seq_app_own : forall (len1 len2 s : nat),
  seq s (len1 + len2) = seq s len1 ++ seq (s + len1) len2.
Proof.
  intros len1. induction len1 as [|len1 IH]; intros len2 s.
  - simpl. rewrite Nat.add_0_r. reflexivity.
  - simpl seq. rewrite (IH len2 (S s)). rewrite Nat.add_succ_r.
    reflexivity.
Defined.

Lemma seq_concat_segs : forall W m : nat,
  seq 0%nat (W * m) = concat (map (fun j => seq (W * j) W) (seq 0%nat m)).
Proof.
  intros W m. induction m as [|m IH].
  - simpl. rewrite Nat.mul_0_r. reflexivity.
  - rewrite Nat.mul_succ_r. rewrite seq_app_own. rewrite IH.
    rewrite seq_S. rewrite map_app. simpl map.
    rewrite concat_app. simpl concat. rewrite app_nil_r.
    repeat rewrite Nat.add_0_l. reflexivity.
Defined.

Lemma cntL_singleton : forall (g : nat -> bool) (x : nat),
  cntL g (x :: nil) = (if g x then 1%nat else 0%nat)%nat.
Proof.
  intros g x. simpl. destruct (g x); reflexivity.
Defined.

Lemma cntGen_seq_shift : forall (g : nat -> bool) (K s : nat),
  NatEqS (cntGen (fun n => (g (s + n))%nat) K) (cntL g (seq s K)).
Proof.
  intros g K s. induction K as [|K IH].
  - simpl. exact (nateqS_intro _ _ eq_refl).
  - simpl cntGen. rewrite seq_S.
    rewrite (nateqS_eq _ _ (cntL_app g (seq s K) ((s + K)%nat :: nil))).
    rewrite (nateqS_eq _ _ IH).
    rewrite (cntL_singleton g (s + K)).
    destruct (g ((s + K)%nat)); apply nateqS_intro; lia.
Defined.

Lemma cntL_comp_seq : forall (g : nat -> bool) (f : nat -> nat) (K s : nat),
  NatEqS (cntGen (fun n => (g (f (s + n))%nat)) K) (cntL g (map f (seq s K))).
Proof.
  intros g f K s. induction K as [|K IH].
  - simpl. exact (nateqS_intro _ _ eq_refl).
  - simpl cntGen. rewrite seq_S. rewrite map_app. simpl map.
    rewrite (nateqS_eq _ _ (cntL_app g (map f (seq s K)) (f (s + K)%nat :: nil))).
    rewrite (nateqS_eq _ _ IH).
    rewrite (cntL_singleton g (f ((s + K)%nat))).
    destruct (g (f ((s + K)%nat))); apply nateqS_intro; lia.
Defined.

Lemma blockVal_1 : forall (dAt : nat -> nat) (n : nat), NatEqS (blockVal dAt 1%nat n) (dAt n).
Proof.
  intros dAt n. simpl. rewrite Nat.add_0_r.
  exact (nateqS_intro _ _ eq_refl).
Defined.

Lemma countBlock_1 : forall (dAt : nat -> nat) (K w : nat),
  NatEqS (countBlock dAt K 1%nat w) (countDigit dAt K w).
Proof.
  intros dAt K w.
  rewrite (nateqS_eq _ _ (countBlock_cntGen dAt K 1%nat w)).
  rewrite (nateqS_eq _ _ (countDigit_cntGen dAt K w)).
  apply cntGen_ext. intros n Hn.
  rewrite (nateqS_eq _ _ (blockVal_1 dAt n)).
  exact (booleq_refl _).
Defined.

(* ---------------------------------------------------------------- *)
(* Section D.  Q statistics: frequencies, deviations, folds          *)
(* ---------------------------------------------------------------- *)

Definition freqDigit (dAt : nat -> nat) (K d : nat) : Q :=
  Qmake (Z.of_nat (countDigit dAt K d)) (Pos.of_nat K).

Definition freqBlock (dAt : nat -> nat) (K L w : nat) : Q :=
  Qmake (Z.of_nat (countBlock dAt K L w)) (Pos.of_nat K).

Definition remBound (K1 K2 : nat) : Q :=
  Qmake (Z.of_nat (K2 - K1) * (Z.of_nat K1 + 1)) (Pos.mul (Pos.of_nat K1) (Pos.of_nat K2)).

(* ---------------------------------------------------------------- *)
(* Section E.  Count faces and fold faces                            *)
(* ---------------------------------------------------------------- *)

Lemma countDigit_le : forall (dAt : nat -> nat) (K d : nat),
  NatLeS (countDigit dAt K d) K.
Proof.
  intros dAt K d.
  rewrite (nateqS_eq _ _ (countDigit_cntGen dAt K d)).
  apply cntGen_le.
Defined.

Lemma countBlock_le : forall (dAt : nat -> nat) (K L w : nat),
  NatLeS (countBlock dAt K L w) K.
Proof.
  intros dAt K L w.
  rewrite (nateqS_eq _ _ (countBlock_cntGen dAt K L w)).
  apply cntGen_le.
Defined.

Lemma cntLtWin_le : forall (dAt : nat -> nat) (K L j : nat),
  NatLeS (cntLtWin dAt K L j) K.
Proof.
  intros dAt K L j.
  rewrite (nateqS_eq _ _ (cntLtWin_cntGen dAt K L j)).
  apply cntGen_le.
Defined.

Lemma countDigit_mono : forall (dAt : nat -> nat) (K1 K2 d : nat),
  (K1 <= K2)%nat -> NatLeS (countDigit dAt K1 d) (countDigit dAt K2 d).
Proof.
  intros dAt K1 K2 d HK.
  rewrite (nateqS_eq _ _ (countDigit_cntGen dAt K1 d)).
  rewrite (nateqS_eq _ _ (countDigit_cntGen dAt K2 d)).
  apply cntGen_mono. exact HK.
Defined.

Lemma countDigit_shift : forall (dAt : nat -> nat) (K1 K2 d : nat),
  (K1 <= K2)%nat -> NatLeS (countDigit dAt K2 d) (countDigit dAt K1 d + (K2 - K1)%nat).
Proof.
  intros dAt K1 K2 d HK.
  rewrite (nateqS_eq _ _ (countDigit_cntGen dAt K2 d)).
  rewrite (nateqS_eq _ _ (countDigit_cntGen dAt K1 d)).
  apply cntGen_shift. exact HK.
Defined.

Lemma countBlock_mono : forall (dAt : nat -> nat) (K1 K2 L w : nat),
  (K1 <= K2)%nat -> NatLeS (countBlock dAt K1 L w) (countBlock dAt K2 L w).
Proof.
  intros dAt K1 K2 L w HK.
  rewrite (nateqS_eq _ _ (countBlock_cntGen dAt K1 L w)).
  rewrite (nateqS_eq _ _ (countBlock_cntGen dAt K2 L w)).
  apply cntGen_mono. exact HK.
Defined.

Lemma countBlock_shift : forall (dAt : nat -> nat) (K1 K2 L w : nat),
  (K1 <= K2)%nat -> NatLeS (countBlock dAt K2 L w) (countBlock dAt K1 L w + (K2 - K1)%nat).
Proof.
  intros dAt K1 K2 L w HK.
  rewrite (nateqS_eq _ _ (countBlock_cntGen dAt K2 L w)).
  rewrite (nateqS_eq _ _ (countBlock_cntGen dAt K1 L w)).
  apply cntGen_shift. exact HK.
Defined.

Lemma cntLtWin_mono : forall (dAt : nat -> nat) (K1 K2 L j : nat),
  (K1 <= K2)%nat -> NatLeS (cntLtWin dAt K1 L j) (cntLtWin dAt K2 L j).
Proof.
  intros dAt K1 K2 L j HK.
  rewrite (nateqS_eq _ _ (cntLtWin_cntGen dAt K1 L j)).
  rewrite (nateqS_eq _ _ (cntLtWin_cntGen dAt K2 L j)).
  apply cntGen_mono. exact HK.
Defined.

Lemma cntLtWin_shift : forall (dAt : nat -> nat) (K1 K2 L j : nat),
  (K1 <= K2)%nat -> NatLeS (cntLtWin dAt K2 L j) (cntLtWin dAt K1 L j + (K2 - K1)%nat).
Proof.
  intros dAt K1 K2 L j HK.
  rewrite (nateqS_eq _ _ (cntLtWin_cntGen dAt K2 L j)).
  rewrite (nateqS_eq _ _ (cntLtWin_cntGen dAt K1 L j)).
  apply cntGen_shift. exact HK.
Defined.
