(* ========================================================================= *)
(* u5c_n54_ot_spectrum                                                       *)
(* Mission. Strict win predicate UWin(b,n) for the sqrt(2) Newton sequence:  *)
(*   the term ir2_x n beats every rational a/b' with b' <= b. (A) log upper  *)
(*   UWin(2*log2(b)+4, b); (B) library window UWin(b+3, b); (C) self-witness *)
(*   failure via the companion pair n54_wnum/n54_wden and tower n54_grow n = *)
(*   2^(2^(n+2)-2); (D) infinite tier: no strict win over a rational target  *)
(*   r with den(r) <= b; (E) sqrt(5) anchor |dms5_x 2 - 9/4| < 1/64 (pin).   *)
(* Dependencies. S01_BaseRing; S02_CauchyComplete (QltT/QeqT/QleT' faces);   *)
(*   S03_QExp; SumInvFactEscape; UpReqBanachNormOpp;                         *)
(*   UpReqIrrationalCriterion; UpReqSqrt3Irrational (ir2_x/ir2_e and the Q   *)
(*   order lemmas ir2_add_lt_r/ir2_qpos_add/ir2_inv_le/ir2_delta_pos);       *)
(*   u5c_dm_escape_window (dmew_e_pow_le/dmew_e_bnd/dmew_Qinv_1p);           *)
(*   u5c_sqrt2_closed_measure (dmcm_margin_closed);                          *)
(*   u5c_sqrt5_closed_measure (dms5_x); Stdlib QArith/ZArith/Arith/Bool/     *)
(*   Lia/Setoid/Morphisms/Qfield.                                            *)
(* References. Landing form NsepBudgetVerify.v (header + tail audit style);  *)
(*   QltT/QeqT/QleT' bridge family in S02_CauchyComplete; Id in S01_BaseRing.*)
(* Constructivity. Statement faces are Set-carried: conclusions use the      *)
(*   decidable predicates QltT/QleT'/QeqT or Empty_set, never bare Qlt or    *)
(*   Qle or Qeq. Set faces end Defined; Qed closes only pure Prop proof      *)
(*   bridges (nat/Z/positive order steps, Qeq identities, the bool pin       *)
(*   n54_abs_nlt0) that feed proof bodies and never enter a Set carrier.     *)
(*   Zero axioms, zero surrenders, zero classical logic; vm_compute only on  *)
(*   concrete pin n54_sqrt5_quarter_witness.                                 *)
(* Build. rocq c -native-compiler no -q -Q <this directory> ""               *)
(*   u5c_n54_ot_spectrum.v                                                   *)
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
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith Bool.Bool.
From Stdlib Require Import Lia Setoid Morphisms Qfield.

(* ============================================================ *)
(* S0: the win predicate (Q-layer carrier) and the growth tower *)
(* ============================================================ *)

(* UWin(n,b): the sqrt(2) Newton term x(n) at index n strictly beats every *)
(* rational number with denominator at most b. *)
Definition n54_uwin (b : positive) (n : nat) : Set :=
  forall (a : Z) (b' : positive), (Z.pos b' <= Z.pos b)%Z ->
    QltT (ir2_e n) (Qabs (((a # b')%Q - ir2_x n)%Q)).

(* Growth tower T(n) := 2^(2^(n+2)-2) (self-witness lower bound seal). *)
Definition n54_grow (n : nat) : nat :=
  (2 ^ (2 ^ (Datatypes.S (Datatypes.S n)) - 2))%nat.

(* ============================================================ *)
(* S1: win core (margin core reuse: e(n) <= 1/(12b'^2) implies  *)
(*     winning against (a,b'))                                  *)
(* ============================================================ *)

Lemma n54_win_at : forall (a : Z) (b' : positive) (n : nat),
  (1 <= n)%nat ->
  QleT' (ir2_e n) ((1 # (12 * (b' * b')))%Q) ->
  QltT (ir2_e n) (Qabs (((a # b')%Q - ir2_x n)%Q)).
Proof.
  intros a b' n Hn1 He.
  pose proof (QleT'_to_Qle _ _ (dmcm_margin_closed a b' n Hn1 He)) as Hm.
  assert (Hc0 : QltT 0 ((1 # (12 * (b' * b')))%Q)).
  { apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. nia. }
  assert (Hw0 : Qlt 0 ((1 # (12 * (b' * b')))%Q + (1 # (12 * (b' * b')))%Q)%Q).
  { apply (ir2_qpos_add (1 # (12 * (b' * b')))%Q (1 # (12 * (b' * b')))%Q).
    - apply QltT_to_Qlt. exact Hc0.
    - apply QltT_to_Qlt. exact Hc0. }
  pose proof (ir2_add_lt_r 0%Q
               ((1 # (12 * (b' * b')))%Q + (1 # (12 * (b' * b')))%Q)%Q
               (ir2_e n) Hw0) as Hlt0.
  rewrite (Qplus_comm 0%Q (ir2_e n)) in Hlt0.
  apply Qlt_to_QltT.
  setoid_rewrite <- (Qplus_0_r (ir2_e n)).
  apply (Qlt_le_trans (ir2_e n + 0)%Q
          ((1 # (12 * (b' * b')))%Q + (1 # (12 * (b' * b')))%Q + ir2_e n)%Q).
  - exact Hlt0.
  - exact Hm.
Defined.

(* ============================================================ *)
(* S2: logarithmic upper bound (A) -- the log2 spectral tower   *)
(* ============================================================ *)

(* Tower step: p < 2^(L+1) (Z layer) implies 12p^2 <= 2^(2L+6)     *)
(* (12 <= 64 is absorbed by the +4 in the exponent).               *)
Lemma n54_pow12_log : forall (p : positive) (L : nat),
  (Z.pos p < 2 ^ (Z.succ (Z.of_nat L)))%Z ->
  (12 * (Z.pos p * Z.pos p) <= Z.of_nat (2 ^ (2 * L + 6)))%Z.
Proof.
  intros p L Hp.
  assert (HL0 : (0 < 2 ^ L)%nat).
  { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
  pose proof (proj1 (Nat2Z.inj_lt 0%nat (2 ^ L)%nat) HL0) as HW0.
  cbn [Z.of_nat] in HW0.
  assert (Hs : (2 ^ (Z.succ (Z.of_nat L)) = 2 * Z.of_nat (2 ^ L))%Z).
  { rewrite Z.pow_succ_r by (apply Nat2Z.is_nonneg).
    rewrite Nat2Z.inj_pow. reflexivity. }
  rewrite Hs in Hp.
  replace (2 * L + 6)%nat with ((L + 3) + (L + 3))%nat by lia.
  rewrite (Nat.pow_add_r 2%nat (L + 3) (L + 3)).
  rewrite Nat2Z.inj_mul.
  replace (L + 3)%nat with (Datatypes.S (Datatypes.S (Datatypes.S L)))%nat by lia.
  rewrite !Nat.pow_succ_r'.
  replace (2 * (2 * (2 * 2 ^ L)))%nat with (8 * 2 ^ L)%nat by ring.
  rewrite Nat2Z.inj_mul.
  cbn [Z.of_nat] in *.
  nia.
Qed.

(* Logarithmic main theorem: UWin(2*log2(b) + 4, b). *)
Theorem n54_uwin_log_upper : forall b : positive,
  n54_uwin b (2 * Z.to_nat (Z.log2 (Z.pos b)) + 4)%nat.
Proof.
  intros b a b' Hble.
  assert (Hn1 : (1 <= 2 * Z.to_nat (Z.log2 (Z.pos b)) + 4)%nat) by lia.
  assert (Hmono : (Z.log2 (Z.pos b') <= Z.log2 (Z.pos b))%Z).
  { apply Z.log2_le_mono; solve [exact Hble | apply Pos2Z.is_pos]. }
  pose proof (Z.log2_spec (Z.pos b') (Pos2Z.is_pos b')) as [Hlo Hhi].
  assert (HLb : Z.of_nat (Z.to_nat (Z.log2 (Z.pos b))) = Z.log2 (Z.pos b))
    by (apply Z2Nat.id; apply Z.log2_nonneg).
  assert (Hlt : (Z.pos b' < 2 ^ (Z.succ (Z.log2 (Z.pos b))))%Z).
  { apply (Z.lt_le_trans (Z.pos b') (2 ^ (Z.succ (Z.log2 (Z.pos b'))))
             (2 ^ (Z.succ (Z.log2 (Z.pos b))))).
    - exact Hhi.
    - apply Z.pow_le_mono_r;
        solve [lia | exact Hmono | apply Z.succ_le_mono; exact Hmono
             | apply Z.log2_nonneg]. }
  rewrite <- HLb in Hlt.
  pose proof (n54_pow12_log b' (Z.to_nat (Z.log2 (Z.pos b))) Hlt) as H12.
  pose proof (dmew_e_pow_le (2 * Z.to_nat (Z.log2 (Z.pos b)) + 4)%nat Hn1) as Hep.
  replace (Datatypes.S (Datatypes.S (2 * Z.to_nat (Z.log2 (Z.pos b)) + 4)))%nat
    with (2 * Z.to_nat (Z.log2 (Z.pos b)) + 6)%nat in Hep by lia.
  assert (Hq' : Qinv ((12 * (Z.pos b' * Z.pos b')) # 1)
                == (1 # (12 * (b' * b')))%Q).
  { rewrite <- (Pos2Z.inj_mul b' b'), <- (Pos2Z.inj_mul 12 (b' * b')).
    apply qeqT_imp_qeq. apply dmew_Qinv_1p. }
  apply (n54_win_at a b' (2 * Z.to_nat (Z.log2 (Z.pos b)) + 4)%nat Hn1).
  apply Qle_to_QleT'.
  rewrite <- Hq'.
  apply (Qle_trans (ir2_e (2 * Z.to_nat (Z.log2 (Z.pos b)) + 4))
          (Qinv ((Z.of_nat (2 ^ (2 * Z.to_nat (Z.log2 (Z.pos b)) + 6))) # 1))).
  - exact (QleT'_to_Qle _ _ Hep).
  - apply (ir2_inv_le ((12 * (Z.pos b' * Z.pos b')) # 1)
            ((Z.of_nat (2 ^ (2 * Z.to_nat (Z.log2 (Z.pos b)) + 6))) # 1)).
    + pose proof (Pos2Z.is_pos b') as Hb0.
      unfold Qlt. cbn [Qnum Qden Qinv]. nia.
    + unfold Qle. cbn [Qnum Qden Qinv]. lia.
Defined.

(* ============================================================ *)
(* S3: library-window linear comparison (B) -- uniform window   *)
(*     n0 = b+3 conformance check                               *)
(* ============================================================ *)

Theorem n54_uwin_lin_upper : forall b : positive,
  n54_uwin b (Z.to_nat (Z.pos b) + 3)%nat.
Proof.
  intros b a b' Hble.
  assert (Hn1 : (1 <= Z.to_nat (Z.pos b) + 3)%nat) by lia.
  pose proof (dmew_e_bnd b (Z.to_nat (Z.pos b) + 3)%nat
               (Nat.le_refl (Z.to_nat (Z.pos b) + 3))) as Heb.
  assert (Hq' : Qinv ((12 * (Z.pos b' * Z.pos b')) # 1)
                == (1 # (12 * (b' * b')))%Q).
  { rewrite <- (Pos2Z.inj_mul b' b'), <- (Pos2Z.inj_mul 12 (b' * b')).
    apply qeqT_imp_qeq. apply dmew_Qinv_1p. }
  apply (n54_win_at a b' (Z.to_nat (Z.pos b) + 3)%nat Hn1).
  apply Qle_to_QleT'.
  rewrite <- Hq'.
  apply (Qle_trans (ir2_e (Z.to_nat (Z.pos b) + 3))
          (Qinv ((12 * (Z.pos b * Z.pos b)) # 1))).
  - exact (QleT'_to_Qle _ _ Heb).
  - apply (ir2_inv_le ((12 * (Z.pos b' * Z.pos b')) # 1)
            ((12 * (Z.pos b * Z.pos b)) # 1)).
    + pose proof (Pos2Z.is_pos b') as Hb0.
      unfold Qlt. cbn [Qnum Qden Qinv]. nia.
    + pose proof (Pos2Z.is_pos b) as Hb1.
      unfold Qle. cbn [Qnum Qden Qinv]. nia.
Defined.

(* ============================================================ *)
(* S4: self-witness lower bound (C/C2) -- positive track pair   *)
(*     and the growth tower                                     *)
(* ============================================================ *)

(* Positive track pair: numerator and denominator both positive (every *)
(* sqrt(2) Newton step has positive numerator and denominator);         *)
(* x(n) == (wnum n # wden n)%Q throughout, explicit at the Q layer. *)
Fixpoint n54_wtrack (n : nat) : positive * positive :=
  match n with
  | O => (2%positive, 1%positive)
  | Datatypes.S m =>
      let '(a, b) := n54_wtrack m in
      ((a * a + 2 * (b * b))%positive, (2 * (a * b))%positive)
  end.

Definition n54_wnum (n : nat) : positive := fst (n54_wtrack n).
Definition n54_wden (n : nat) : positive := snd (n54_wtrack n).

(* Qeq stepping identity (the explicit shape of one sqrt(2) Newton  *)
(* step; positive carrier throughout). *)
Lemma n54_stepQ : forall p q : positive,
  (((Z.pos p # q)%Q + 2%Q / (Z.pos p # q)%Q) * (1 # 2)%Q
   == ((Z.pos (p * p + 2 * (q * q))) # (2 * (p * q)))%Q).
Proof.
  intros p q.
  unfold Qeq.
  cbn [Qnum Qden Qplus Qmult Qdiv Qinv].
  repeat (rewrite ?Pos2Z.inj_mul; rewrite ?Pos2Z.inj_add).
  ring.
Qed.

Lemma n54_x_eq_wnum : forall n : nat,
  ir2_x n == ((Z.pos (n54_wnum n)) # (n54_wden n))%Q.
Proof.
  assert (Hmain : forall n : nat,
    ir2_x n == ((Z.pos (fst (n54_wtrack n))) # (snd (n54_wtrack n)))%Q).
  { induction n as [|n IH].
    - reflexivity.
    - cbn [ir2_x]. setoid_rewrite IH.
      cbn [n54_wtrack fst snd].
      destruct (n54_wtrack n) as [a b] eqn:E.
      cbn [fst snd].
      apply n54_stepQ. }
  intros n. apply Hmain.
Qed.

(* Growth tower: Pos.to_nat (wnum) + Pos.to_nat (wden) <= T(n). *)
Lemma n54_tower : forall n : nat,
  (Pos.to_nat (n54_wnum n) + Pos.to_nat (n54_wden n) <= n54_grow n)%nat.
Proof.
  assert (Hstep : forall j : nat, (2 <= j)%nat ->
    (2 * 2 ^ (j - 2) * 2 ^ (j - 2) <= 2 ^ (2 * j - 2))%nat).
  { intros j Hj.
    replace (2 * j - 2)%nat with (Datatypes.S (Datatypes.S ((j - 2) + (j - 2))))%nat by lia.
    rewrite !Nat.pow_succ_r'.
    rewrite Nat.pow_add_r.
    lia. }
  assert (Hmain : forall n : nat,
    (Pos.to_nat (fst (n54_wtrack n)) + Pos.to_nat (snd (n54_wtrack n))
      <= n54_grow n)%nat).
  { induction n as [|n IH].
    - cbn [n54_wtrack fst snd n54_grow]. cbn. lia.
    - destruct (n54_wtrack n) as [a b] eqn:E.
      cbn [fst snd] in IH |- *.
      unfold n54_wnum, n54_wden, n54_grow in IH |- *.
      cbn [n54_wtrack]. rewrite E. cbn [fst snd].
      rewrite !Pos2Nat.inj_mul, !Pos2Nat.inj_add.
      cbn [Pos.to_nat].
      replace (2 ^ (Datatypes.S (Datatypes.S (Datatypes.S n))))%nat
        with (2 * 2 ^ (Datatypes.S (Datatypes.S n)))%nat
        by (rewrite Nat.pow_succ_r'; reflexivity).
      assert (Hpow : (2 <= 2 ^ (Datatypes.S (Datatypes.S n)))%nat).
      { assert (HL0 : (0 < 2 ^ n)%nat).
        { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
        rewrite !Nat.pow_succ_r'. lia. }
      pose proof (Hstep (2 ^ (Datatypes.S (Datatypes.S n)))%nat Hpow) as Hs.
      remember (Pos.to_nat a) as ua eqn:Hua.
      remember (Pos.to_nat b) as ub eqn:Hub.
      assert (Hsq : (ua * ua + 2 * (ub * ub) + 2 * (ua * ub)
                     <= 2 * ((ua + ub) * (ua + ub)))%nat) by nia.
      assert (Hmono : ((ua + ub) * (ua + ub)
                       <= (2 ^ (2 ^ (Datatypes.S (Datatypes.S n)) - 2))
                          * (2 ^ (2 ^ (Datatypes.S (Datatypes.S n)) - 2)))%nat) by nia.
      lia. }
  intros n. apply Hmain.
Qed.

(* Small bridge: Q self-subtraction is zero (stdlib Qsub_diag not on *)
(* the shelf; ring proves it). *)
Lemma n54_sub_diag : forall u : Q, (u - u) == 0%Q.
Proof. intros u. ring. Qed.

(* Small bridge: positive <= into the Z layer (Pos2Z.inj_le not on  *)
(* the shelf; rebuilt by the Pos2Nat/Nat2Z double hop). *)
Lemma n54_pos_le_Z : forall p q : positive,
  (p <= q)%positive -> (Z.pos p <= Z.pos q)%Z.
Proof. exact (Pos2Z.pos_le_pos). Qed.

(* Winning is impossible (self-witness): when the track denominator *)
(* is <= b, take the witness point to be x(n) itself (distance 0). *)
Theorem n54_uwin_witness_fail : forall (n : nat) (b : positive),
  (n54_wden n <= b)%positive -> n54_uwin b n -> Empty_set.
Proof.
  intros n b Hden Hu.
  pose proof (Hu (Z.pos (n54_wnum n)) (n54_wden n)
               (n54_pos_le_Z _ _ Hden)) as Hw.
  apply QltT_to_Qlt in Hw.
  pose proof (n54_x_eq_wnum n) as Hxe.
  setoid_rewrite <- Hxe in Hw.
  setoid_rewrite (n54_sub_diag (ir2_x n)) in Hw.
  cbn [Qabs] in Hw.
  pose proof (ir2_delta_pos n) as Hd.
  pose proof (Qmult_lt_0_compat (1 # 2)%Q (ir2_delta n)
               (ltac:(unfold Qlt; cbn [Qnum Qden]; lia)) Hd) as Hepos.
  exact (False_rect Empty_set
          (Qlt_not_le (ir2_e n) 0%Q Hw (Qlt_le_weak _ _ Hepos))).
Defined.

(* Loglog-tier lower bound seal: T(n) <= b implies winning is *)
(* impossible. *)
Theorem n54_uwin_loglog_lower : forall (n : nat) (b : positive),
  (n54_grow n <= Pos.to_nat b)%nat -> n54_uwin b n -> Empty_set.
Proof.
  intros n b Hg Hu.
  apply (n54_uwin_witness_fail n b).
  - apply (proj2 (Pos2Nat.inj_le (n54_wden n) b)).
    pose proof (n54_tower n) as Ht.
    unfold n54_wnum, n54_wden in Ht |- *.
    lia.
  - exact Hu.
Defined.

(* ============================================================ *)
(* S5: infinite tier (INF) -- the window over a rational target *)
(*     never closes, for any sequence                           *)
(* ============================================================ *)

(* Absorption pin: Qabs(u) >= 0 implies Qlt_bool (Qabs u) 0 = false. *)
Lemma n54_abs_nlt0 : forall u : Q, Qlt_bool (Qabs u) 0%Q = false.
Proof.
  intros [zn pd]. unfold Qabs, Qlt_bool. cbn [Qnum Qden].
  destruct zn; reflexivity.
Qed.

Theorem n54_win_inf : forall (s : nat -> Q) (r : Q) (n : nat) (b : positive),
  (Qden r <= b)%positive ->
  (forall (a : Z) (b' : positive), (Z.pos b' <= Z.pos b)%Z ->
     QltT (Qabs ((r - s n)%Q)) (Qabs ((r - (a # b'))%Q)%Q)) ->
  Empty_set.
Proof.
  intros s r n b Hden Hw.
  pose proof (Hw (Qnum r) (Qden r) (n54_pos_le_Z _ _ Hden)) as Hspec.
  assert (Hqq : r == (Qnum r # Qden r)%Q) by reflexivity.
  assert (Hz : Qabs ((r - (Qnum r # Qden r))%Q) == 0%Q).
  { setoid_rewrite <- Hqq. setoid_rewrite (n54_sub_diag r). reflexivity. }
  apply QltT_to_Qlt in Hspec.
  setoid_rewrite Hz in Hspec.
  cbn [Qabs] in Hspec.
  assert (Hge : (0 <= Qabs (r - s n))%Q) by (apply Qabs_nonneg).
  exact (False_rect Empty_set (Qlt_not_le _ _ Hspec Hge)).
Defined.

(* ============================================================ *)
(* S6: sqrt(5) first anchor (E) -- slope-1/4 certificate failure *)
(*     witness at 9/4                                           *)
(* ============================================================ *)

(* Numeric witness (recomputation law: the spectral point is pinned *)
(* by full vm_compute):                                             *)
(* |x2 - 9/4| < 1/64, so slope-1/(4b^2) style all-b certificates   *)
(* are unreachable at 9/4 (the real-layer bridge |sqrt5 - 9/4| <=  *)
(* |x2 - 9/4| belongs to later pieces). *)
Lemma n54_sqrt5_quarter_witness :
  QltT (Qabs (((9 # 4)%Q - dms5_x 2)%Q)) ((1 # (4 * (4 * 4)))%Q).
Proof.
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions line per named face  *)
(* ============================================================ *)

Print Assumptions n54_uwin.
Print Assumptions n54_grow.
Print Assumptions n54_wtrack.
Print Assumptions n54_wnum.
Print Assumptions n54_wden.
Print Assumptions n54_win_at.
Print Assumptions n54_pow12_log.
Print Assumptions n54_uwin_log_upper.
Print Assumptions n54_uwin_lin_upper.
Print Assumptions n54_stepQ.
Print Assumptions n54_x_eq_wnum.
Print Assumptions n54_tower.
Print Assumptions n54_sub_diag.
Print Assumptions n54_pos_le_Z.
Print Assumptions n54_uwin_witness_fail.
Print Assumptions n54_uwin_loglog_lower.
Print Assumptions n54_abs_nlt0.
Print Assumptions n54_win_inf.
Print Assumptions n54_sqrt5_quarter_witness.
