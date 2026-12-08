(* ========================================================================= *)
(* Mission:        Digit and block frequency counters over an abstract       *)
(*                 digit stream digitAt : nat -> nat (countDigit, blockVal,  *)
(*                 countBlock, cntLtWin, with the generic counter cntGen and *)
(*                 list counter cntL), the Q statistics they feed            *)
(*                 (digit and block frequencies, block and grid deviations,  *)
(*                 the star discrepancy over blocks of length 16^L, the      *)
(*                 full-period grid deviation, the cutoff remainder bound    *)
(*                 remBound), and their count faces: boundedness,            *)
(*                 monotonicity, shift bounds, fold faces over seq and       *)
(*                 segments, and the qmax2 maximum auxiliaries with their    *)
(*                 bound, nonnegativity, and entry lemmas.                   *)
(* Dependencies:   pn5cs_base (carrier bridges, powers of sixteen);          *)
(*                 C0_SetOrderQ; Stdlib Bool, PeanoNat, NArith, ZArith,      *)
(*                 QArith, Qabs, Qminmax, Lia, Lqa, List.                    *)
(* References:     Star discrepancy of uniform grids; equidistribution       *)
(*                 statistics of digit streams.                              *)
(* Constructivity: Zero assumption imports, zero Prop statement faces, zero Obj.magic.   *)
(*                 All proofs end in Defined.                                *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <project root> "" pn5cs_counts.v                     *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa List.
Require Import C0_SetOrderQ pn5cs_base.

Open Scope Q_scope.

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
