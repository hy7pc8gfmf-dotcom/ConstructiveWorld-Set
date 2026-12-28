(* Mission. BBP pi rationality q-definition module (p-1): the rational q-series
   definition face for the BBP-type evaluation chain, with digit-extraction
   definitions on Set-compatible faces.
   Dependencies. the standard library.
   References. RED32-016 BBP-to-pi integral series (batch SETCI-RSI-ZBY58-001), part p-1.
   Constructivity. admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* Provenance block, content preserved: *)
(* ========================================================================= *)
(* Module   : bbp_pi_qdef                                                    *)
(* Batch    : RED32-016 p-1 (definition face, pre-requirement leaf)          *)
(* Mission. piQ definition face per the survey decision (scope.md sec.3,     *)
(*   route A Q1): the BBP series at the Q layer as the machine carrier for   *)
(*   the named piQ of the G3-link. Content: (1) the four sub-segment faces   *)
(*   seg_inv / tseg (t-form, the named object sum_k t^(8k+s)/(8k+s),         *)
(*   partial sum definition and first values) and useg (u-form, the machine  *)
(*   normalization sum_k 16^-k/(8k+s), first values and tail control);       *)
(*   (2) the BBP term core, term, and partial sums bbp_sum_nat / bbp_sum     *)
(*   with four-segment coefficients (4,-2,-1,-1); (3) the geometric tail     *)
(*   machinery geo16b; (4) the convergence lemma |bbp_sum m - bbp_sum k|     *)
(*   <= 2^-k (unconditional) and the QReal witness pi_qreal with the         *)
(*   qr_cauchy slot filled (C0_SetOrderQ.v:855-859 record shape);            *)
(*   (5) the open statement face bbp_sharp_room (RED-16a corrected room      *)
(*   shape, statement only, nothing proven about it in this leaf).           *)
(* Honesty (E-a). Nothing here asserts BBP = pi as a proven identity: the    *)
(*   BBP 1995 identity is consumed as the definitional face of pi_qreal      *)
(*   (route A Q1, scope.md sec.3). No normality claim, no digit-stream       *)
(*   claim, no promotion of value-layer readings to theorem grade.           *)
(*   pi_qreal is a Cauchy witness; its identification with the real number   *)
(*   pi is the literature identity, not a theorem of this file.              *)
(*   bbp16_pending_face (pn3_bailey_crandall.v:613-614) stays unpopulated.   *)
(* Consumption (paths-not-contents). C0_SetOrderQ.v:100 NleS; :350           *)
(*   Qabs_triangle_S; :561 qpow2_neg; :583-591 the Z.pos-shift = 2^Z.of_N    *)
(*   helper (transcribed below as zshift_pow2N with citation); :855-859      *)
(*   QReal record. pn3_atan_series.v:41-59 qeqS/qleS carriers; :113          *)
(*   qle_mul_cancel_r; :201 natQ; :243 natQ_inv_antitone; :277 natQ_pos;     *)
(*   :282 natQ_inv_pos; :296-334 QeqS_Qabs_id/QeqS_Qabs_neg/qabs_split;      *)
(*   :397 qabs_sum4; :406 qabs_mult_ge0; :488 qpow_nat.                      *)
(*   t1/pi_track_instant.v:178-182 kick data family (pattern source);        *)
(*   :365-371 bsum_nat/bsum shape (pattern source); :570-574 the G3-link     *)
(*   premise piQ : Q (the face this leaf recasts onto QReal per Q1).         *)
(* Proof-style note. Setoid rewriting with == is used only inside Qeq        *)
(*   goals (the pn3 house pattern); Qle/QeqS closures go through lra with    *)
(*   the == facts as linear atom hypotheses, never through setoid rewrite.   *)
(* Grades. Every theorem carries unconditional / VALUE / OPEN-STATEMENT in   *)
(*   its comment. Zero axiom, zero Admit, zero skip.                         *)
(* Build. coqc -native-compiler no -bytecode-compiler yes                    *)
(*          -Q <LIVE> "" -Q <this dir> "" bbp_pi_qdef.v  (Rocq 9.3.0,        *)
(*        cpu_guard wrapped, empty cwd; the .vo stays in the build volume,   *)
(*        never LIVE).                                                       *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Lia Lqa.
Require Import C0_SetOrderQ pn3_atan_series.

Open Scope Q_scope.

(* -- 0. natQ helpers and nat pow facts ----------------------------------- *)

Lemma natQ_nonneg : forall n : nat, QleS 0 (natQ n).
Proof.
  intro n. apply qleS_intro.
  unfold natQ, inject_Z, Qle. simpl. lia.
Defined.

Lemma natQ_le : forall a b : nat, (a <= b)%nat -> QleS (natQ a) (natQ b).
Proof.
  intros a b H. apply qleS_intro.
  unfold natQ, inject_Z, Qle in *. simpl in *. lia.
Defined.

Lemma natQ_neq0_pos : forall n : nat, (1 <= n)%nat -> ~ (natQ n == 0).
Proof.
  intros n Hn Hzz.
  pose proof (qltS_imp _ _ (natQ_pos n Hn)) as Hlt.
  rewrite Hzz in Hlt. exact (Qlt_irrefl 0 Hlt).
Defined.

(* Qabs respects == (needed for lra-based Qabs closures).           *)
Lemma qabs_respeq : forall x y : Q, x == y -> QeqS (Qabs x) (Qabs y).
Proof.
  intros x y E.
  destruct (qabs_split x) as [[H1 H2]|[H1 H2]];
  destruct (qabs_split y) as [[H3 H4]|[H3 H4]]; apply qeqS_intro.
  - pose proof (qeqS_eq_arg _ _ H2) as A. pose proof (qeqS_eq_arg _ _ H4) as B.
    pose proof (qleS_imp _ _ H1) as C. pose proof (qleS_imp _ _ H3) as D. lra.
  - pose proof (qeqS_eq_arg _ _ H2) as A. pose proof (qeqS_eq_arg _ _ H4) as B.
    pose proof (qleS_imp _ _ H1) as C. pose proof (qleS_imp _ _ H3) as D. lra.
  - pose proof (qeqS_eq_arg _ _ H2) as A. pose proof (qeqS_eq_arg _ _ H4) as B.
    pose proof (qleS_imp _ _ H1) as C. pose proof (qleS_imp _ _ H3) as D. lra.
  - pose proof (qeqS_eq_arg _ _ H2) as A. pose proof (qeqS_eq_arg _ _ H4) as B.
    pose proof (qleS_imp _ _ H1) as C. pose proof (qleS_imp _ _ H3) as D. lra.
Defined.

Lemma pow16_ge1 : forall k : nat, (1 <= 16 ^ k)%nat.
Proof. induction k as [|k IH]; [simpl; lia | simpl; lia]. Defined.

Lemma pow2_16_mono : forall k : nat, (2 ^ k <= 16 ^ k)%nat.
Proof.
  intro k. induction k as [|k IH].
  - reflexivity.
  - change (2 ^ S k)%nat with (2 * 2 ^ k)%nat.
    change (16 ^ S k)%nat with (16 * 16 ^ k)%nat.
    lia.
Defined.

Lemma pow2_pow4_mono : forall k : nat, (2 ^ k <= 2 ^ (4 * k))%nat.
Proof.
  intro k. induction k as [|k IH].
  - reflexivity.
  - change (2 ^ S k)%nat with (2 * 2 ^ k)%nat.
    rewrite Nat.mul_succ_r, Nat.pow_add_r.
    change (2 ^ 4)%nat with 16%nat.
    pose proof (pow2_16_mono k) as Hm. lia.
Defined.

Lemma pow16_mono : forall k1 k2 : nat, (k1 <= k2)%nat -> (16 ^ k1 <= 16 ^ k2)%nat.
Proof.
  intros k1 k2 H. induction H as [|k2 H IH].
  - reflexivity.
  - change (16 ^ S k2)%nat with (16 * 16 ^ k2)%nat. lia.
Defined.

Lemma pow16_eq_2pow4 : forall k : nat, (16 ^ k = 2 ^ (4 * k))%nat.
Proof.
  intro k. induction k as [|k IH].
  - reflexivity.
  - change (16 ^ S k)%nat with (16 * 16 ^ k)%nat.
    rewrite Nat.mul_succ_r, Nat.pow_add_r.
    rewrite <- IH.
    rewrite (Nat.mul_comm (16 ^ k) (2 ^ 4)).
    reflexivity.
Defined.

Lemma pow_8_15 : forall k : nat, (8 * 2 ^ k <= 15 * 2 ^ (4 * k))%nat.
Proof. intros k. pose proof (pow2_pow4_mono k) as Hm. lia. Defined.

Lemma natQ_mul : forall a b : nat, QeqS (natQ (a * b)) (natQ a * natQ b).
Proof.
  intros a b. apply qeqS_intro.
  unfold natQ, inject_Z, Qmult, Qnum, Qden. simpl.
  rewrite Nat2Z.inj_mul. ring.
Defined.

Lemma zofN_Nof_nat : forall n : nat, Z.of_N (N.of_nat n) = Z.of_nat n.
Proof. intro n. induction n as [|n IH]; reflexivity. Defined.

Lemma of_nat_to_nat_N : forall k : N, N.of_nat (N.to_nat k) = k.
Proof.
  intro k. exact (N2Nat.inj (N.of_nat (N.to_nat k)) k (Nat2N.id (N.to_nat k))).
Defined.

(* -- 1. The Z-level bridge: Z.of_nat (2^k) = Z.pos (Pos.shiftl 1 (N k)) -- *)

(* Transcribed from C0_SetOrderQ.v:583-591 (the inline helper of
   qpow2_neg_anti); citation per paths-not-contents. *)
Lemma zshift_pow2N : forall n : N, Z.pos (Pos.shiftl 1%positive n) = (2 ^ Z.of_N n)%Z.
Proof.
  intros [| p]; [reflexivity |].
  unfold Pos.shiftl, Z.of_N.
  induction p using Pos.peano_ind.
  - reflexivity.
  - rewrite Pos.iter_succ, Pos2Z.inj_xO, IHp, Pos2Z.inj_succ, Z.pow_succ_r by lia.
    lia.
Defined.

Lemma znat2_shift : forall k : nat, Z.of_nat (2 ^ k) = Z.pos (Pos.shiftl 1%positive (N.of_nat k)).
Proof.
  intro k.
  rewrite zshift_pow2N.
  rewrite zofN_Nof_nat.
  induction k as [|k IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ.
    rewrite Z.pow_succ_r by lia.
    change (2 ^ S k)%nat with (2 * 2 ^ k)%nat.
    rewrite Nat2Z.inj_mul.
    rewrite IH. reflexivity.
Defined.

Lemma qpow2neg_inject1 : forall k : nat,
  QeqS (qpow2_neg (N.of_nat k) * inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k)))) 1.
Proof.
  intro k. apply qeqS_intro.
  unfold qpow2_neg, inject_Z, Qmult, Qnum, Qden, Qeq. simpl. ring.
Defined.

Lemma natQ16_inject : forall k : nat,
  QeqS (natQ (16 ^ k)) (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat (4 * k))))).
Proof.
  intro k. apply qeqS_intro. unfold natQ, inject_Z, Qeq.
  assert (E16 : Z.of_nat (16 ^ k) = Z.of_nat (2 ^ (4 * k))).
  { rewrite pow16_eq_2pow4. reflexivity. }
  rewrite E16. rewrite <- znat2_shift. reflexivity.
Defined.

(* The final Z-level comparison, standalone: 8*2^-k <= 15*16^-k rendered
   through the inject_Z bridge. All rewrites are Leibniz (Z/nat eq);
   the closure goes through zify-lia with nat fact pow_8_15.   *)
Lemma inj8_le_15nat16 : forall k : nat,
  QleS ((8#1) * inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k))))
       ((15#1) * natQ (16 ^ k)).
Proof.
  intro k.
  apply qleS_intro.
  change (((8 * Z.pos (Pos.shiftl 1%positive (N.of_nat k))) * 1
           <= (15 * Z.of_nat (16 ^ k)) * 1)%Z).
  rewrite <- znat2_shift.
  rewrite (pow16_eq_2pow4 k).
  pose proof (pow_8_15 k) as Hfact.
  lia.
Defined.

(* -- 2. i16 : the 16^-k Q face ------------------------------------------- *)

Definition i16 (k : nat) : Q := Qinv (natQ (16 ^ k)).

Lemma i16_pos : forall k : nat, QltS 0 (i16 k).
Proof. intro k. apply (natQ_inv_pos (16 ^ k)). apply pow16_ge1. Defined.

Lemma i16_nonneg : forall k : nat, QleS 0 (i16 k).
Proof.
  intro k. apply qleS_of_le.
  apply (Qlt_le_weak 0 (i16 k)). apply (qltS_imp _ _ (i16_pos k)).
Defined.

Lemma i16_0 : QeqS (i16 0) 1.
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma i16_1 : QeqS (i16 1) (1#16).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma i16_add : forall k m : nat, QeqS (i16 (k + m)) (i16 k * i16 m).
Proof.
  intros k m. apply qeqS_intro.
  unfold i16.
  rewrite Nat.pow_add_r.
  rewrite (qeqS_eq_arg _ _ (natQ_mul (16 ^ k) (16 ^ m))).
  rewrite Qinv_mult_distr.
  reflexivity.
Defined.

Lemma i16_mult_inv : forall k : nat, QeqS (i16 k * natQ (16 ^ k)) 1.
Proof.
  intro k. apply qeqS_intro.
  rewrite (Qmult_comm (i16 k) (natQ (16 ^ k))).
  apply (Qmult_inv_r (natQ (16 ^ k)) (natQ_neq0_pos (16 ^ k) (pow16_ge1 k))).
Defined.

Lemma i16_succ : forall k : nat, QeqS (i16 (S k)) (i16 k * (1#16)).
Proof.
  intro k.
  replace (S k) with (k + 1)%nat by lia.
  apply qeqS_intro.
  rewrite (qeqS_eq_arg _ _ (i16_add k 1)).
  rewrite (qeqS_eq_arg _ _ i16_1).
  reflexivity.
Defined.

Lemma i16_anti : forall k1 k2 : nat, (k1 <= k2)%nat -> QleS (i16 k2) (i16 k1).
Proof.
  intros k1 k2 H. apply (natQ_inv_antitone (16 ^ k1) (16 ^ k2)).
  - apply pow16_ge1.
  - apply pow16_mono. exact H.
Defined.

(* -- 3. Sub-segment denominators ------------------------------------------ *)

Definition seg_inv (s k : nat) : Q := Qinv (natQ (8 * k + s)).

Lemma seg_inv_nonneg : forall s k : nat, (1 <= s)%nat -> QleS 0 (seg_inv s k).
Proof.
  intros s k Hs.
  assert (Hp : (1 <= 8 * k + s)%nat) by lia.
  apply qleS_of_le. apply (Qlt_le_weak 0 (seg_inv s k)).
  apply (qltS_imp _ _ (natQ_inv_pos (8 * k + s) Hp)).
Defined.

Lemma seg_inv_anti : forall s k1 k2 : nat, (1 <= s)%nat -> (k1 <= k2)%nat -> QleS (seg_inv s k2) (seg_inv s k1).
Proof.
  intros s k1 k2 Hs H.
  assert (H1 : (1 <= 8 * k1 + s)%nat) by lia.
  assert (H2 : (8 * k1 + s <= 8 * k2 + s)%nat) by lia.
  apply (natQ_inv_antitone (8 * k1 + s) (8 * k2 + s) H1 H2).
Defined.

Lemma seg_inv_s_anti : forall s1 s2 k : nat, (1 <= s1)%nat -> (s1 <= s2)%nat -> QleS (seg_inv s2 k) (seg_inv s1 k).
Proof.
  intros s1 s2 k Hs1 H.
  assert (H1 : (1 <= 8 * k + s1)%nat) by lia.
  assert (H2 : (8 * k + s1 <= 8 * k + s2)%nat) by lia.
  apply (natQ_inv_antitone (8 * k + s1) (8 * k + s2) H1 H2).
Defined.

Lemma seg_inv_le1 : forall s k : nat, (1 <= s)%nat -> QleS (Qabs (seg_inv s k)) 1.
Proof.
  intros s k Hs.
  assert (Hle : QleS (seg_inv s k) (Qinv (natQ 1))).
  { assert (H1 : (1 <= 8 * k + s)%nat) by lia.
    apply (natQ_inv_antitone 1 (8 * k + s) (Nat.le_refl 1) H1). }
  assert (E1 : Qinv (natQ 1) == 1) by exact (qeqS_eq_arg _ _ i16_0).
  pose proof (qleS_imp _ _ Hle) as HleQ.
  pose proof E1 as E1q.
  apply qleS_intro.
  destruct (qabs_split (seg_inv s k)) as [[H1 H2]|[H1 H2]].
  - pose proof (qeqS_eq_arg _ _ H2) as E2. lra.
  - pose proof (qeqS_eq_arg _ _ H2) as E2.
    pose proof (qleS_imp _ _ H1) as Ha.
    pose proof (qleS_imp _ _ (seg_inv_nonneg s k Hs)) as Hb.
    lra.
Defined.

(* -- 4. The t-form four sub-segments (named object) ---------------------- *)
(* Partial sums of sum_k t^(8k+s)/(8k+s) for s in {1,4,5,6}, t : Q param.  *)

Fixpoint tseg (t : Q) (s k : nat) : Q :=
  match k return Q with
  | O%nat => qpow_nat t s * seg_inv s 0
  | S k'%nat => tseg t s k' + qpow_nat t (8 * S k' + s) * seg_inv s (S k')
  end.

Lemma tseg_0 : forall (t : Q) (s : nat), QeqS (tseg t s 0) (qpow_nat t s * seg_inv s 0).
Proof. intros t s. apply QeqS_refl. Defined.

Lemma tseg_step : forall (t : Q) (s k : nat),
  QeqS (tseg t s (S k) - tseg t s k) (qpow_nat t (8 * S k + s) * seg_inv s (S k)).
Proof.
  intros t s k. apply qeqS_intro. cbn [tseg]. ring.
Defined.

(* First values at t = 1/2. GRADE: unconditional (value layer, no upgrade). *)
Lemma tseg12_first : QeqS (tseg (1#2) 1 0) (1#2).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma tseg42_first : QeqS (tseg (1#2) 4 0) (1#64).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma tseg52_first : QeqS (tseg (1#2) 5 0) (1#160).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma tseg62_first : QeqS (tseg (1#2) 6 0) (1#384).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* First block of the four t-form sub-segments. *)
Lemma tseg_block0 : QeqS
  ((4#1) * tseg (1#2) 1 0 + (-2#1) * tseg (1#2) 4 0
   + (-1#1) * tseg (1#2) 5 0 + (-1#1) * tseg (1#2) 6 0) ((3763#1920)).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* -- 5. The u-form four sub-segments (machine normalization) ------------- *)

Fixpoint useg (s k : nat) : Q :=
  match k return Q with
  | O%nat => seg_inv s 0
  | S k'%nat => useg s k' + i16 (S k') * seg_inv s (S k')
  end.

Lemma useg_first_s1 : QeqS (useg 1 0) (1#1).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma useg_first_s4 : QeqS (useg 4 0) (1#4).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma useg_first_s5 : QeqS (useg 5 0) (1#5).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma useg_first_s6 : QeqS (useg 6 0) (1#6).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Fixpoint useg_tail (s k d : nat) : Q :=
  match d return Q with
  | O%nat => 0
  | S d'%nat => useg_tail s k d' + i16 (k + S d') * seg_inv s (k + S d')
  end.

Lemma useg_tailsum : forall s k d : nat, QeqS (useg s (k + d) - useg s k) (useg_tail s k d).
Proof.
  intros s k d. induction d as [|d IH].
  - replace (k + 0)%nat with k by lia. apply qeqS_intro. cbn [useg_tail]. ring.
  - replace (k + S d)%nat with (S (k + d))%nat by lia.
    cbn [useg useg_tail].
    rewrite Nat.add_succ_r.
    apply qeqS_intro.
    apply (Qeq_trans _ (useg s (k + d) - useg s k + i16 (S (k + d)) * seg_inv s (S (k + d)))).
    + ring.
    + rewrite (qeqS_eq_arg _ _ IH). ring.
Defined.

Fixpoint uabs (s k d : nat) : Q :=
  match d return Q with
  | O%nat => 0
  | S d'%nat => uabs s k d' + Qabs (i16 (k + S d') * seg_inv s (k + S d'))
  end.

Lemma uabs_ge : forall s k d : nat, QleS (Qabs (useg_tail s k d)) (uabs s k d).
Proof.
  intros s k d. induction d as [|d IH].
  - apply qleS_intro. cbn [useg_tail uabs].
    pose proof (qeqS_eq_arg _ _ (QeqS_Qabs_id 0 (qleS_intro 0 0 (Qle_refl 0)))) as E0.
    lra.
  - cbn [useg_tail uabs]. apply qleS_intro.
    pose proof (qleS_imp _ _ (Qabs_triangle_S (useg_tail s k d)
                        (i16 (k + S d) * seg_inv s (k + S d)))) as Htri.
    pose proof (qleS_imp _ _ IH) as HIH. lra.
Defined.

Fixpoint geo16b (k d : nat) : Q :=
  match d return Q with
  | O%nat => 0
  | S d'%nat => geo16b k d' + i16 (k + S d')
  end.

(* -- 7. Geometric tail machinery (step 16) -------------------------------- *)

Lemma geo16b_geom : forall k d : nat, QeqS (geo16b k d * (15#1)) (i16 k * (1 - i16 d)).
Proof.
  intros k d. induction d as [|d IH].
  - apply qeqS_intro. cbn [geo16b]. rewrite (qeqS_eq_arg _ _ i16_0). ring.
  - apply qeqS_intro. cbn [geo16b]. rewrite Qmult_plus_distr_l.
    rewrite (qeqS_eq_arg _ _ (i16_succ d)).
    rewrite (qeqS_eq_arg _ _ (i16_add k (S d))).
    rewrite (qeqS_eq_arg _ _ (i16_succ d)).
    rewrite (qeqS_eq_arg _ _ IH).
    ring.
Defined.

Lemma geo16b_le : forall k d : nat, QleS (geo16b k d * (15#1)) (i16 k * (16#1)).
Proof.
  intros k d.
  pose proof (qeqS_eq_arg _ _ (geo16b_geom k d)) as Eg.
  apply qleS_intro.
  pose proof (qleS_imp _ _ (i16_nonneg d)) as Hdd.
  pose proof (qleS_imp _ _ (i16_nonneg k)) as Hk.
  assert (H1 : (1 - i16 d <= 1)%Q) by lra.
  pose proof (Qmult_le_compat_r (1 - i16 d)%Q 1%Q (i16 k) H1 Hk) as H2.
  lra.
Defined.

Lemma uterm_abs : forall s k d : nat, (1 <= s)%nat ->
  QleS (Qabs (i16 (k + S d) * seg_inv s (k + S d))) (i16 (k + S d)).
Proof.
  intros s k d Hs.
  pose proof (qeqS_eq_arg _ _
            (qabs_mult_ge0 (i16 (k + S d)) (seg_inv s (k + S d)) (i16_nonneg (k + S d)))) as Emul.
  assert (Hle : (i16 (k + S d) * Qabs (seg_inv s (k + S d)) <= i16 (k + S d) * 1)%Q).
  { pose proof (qleS_imp _ _ (seg_inv_le1 s (k + S d) Hs)) as Hx.
    pose proof (Qmult_le_compat_r _ _ _ Hx (qleS_imp _ _ (i16_nonneg (k + S d)))) as H1.
    assert (Esw : (Qabs (seg_inv s (k + S d)) * i16 (k + S d)
                   == i16 (k + S d) * Qabs (seg_inv s (k + S d)))%Q) by ring.
    assert (E1 : (1%Q * i16 (k + S d) == i16 (k + S d) * 1)%Q) by ring.
    exact (Qle_trans _ _ _ (Qeq_le_helper _ _ (Qeq_sym _ _ Esw))
             (Qle_trans _ _ _ H1 (Qeq_le_helper _ _ E1))). }
  apply qleS_intro.
  pose proof Emul as Emulq.
  lra.
Defined.

Lemma uabs_le_geo : forall s k d : nat, (1 <= s)%nat -> QleS (uabs s k d) (geo16b k d).
Proof.
  intros s k d Hs. induction d as [|d IH].
  - apply qleS_intro. cbn [uabs geo16b]. lra.
  - cbn [uabs geo16b]. apply qleS_intro.
    pose proof (qleS_imp _ _ IH) as HIH.
    pose proof (qleS_imp _ _ (uterm_abs s k d Hs)) as HT.
    lra.
Defined.

Lemma useg_tail_abs15 : forall s k d : nat, (1 <= s)%nat ->
  QleS (Qabs (useg_tail s k d) * (15#1)) ((16#1) * i16 (S k)).
Proof.
  intros s k d Hs.
  assert (HA : QleS (Qabs (useg_tail s k d)) (uabs s k d)) by exact (uabs_ge s k d).
  assert (HB : QleS (uabs s k d) (geo16b k d)) by exact (uabs_le_geo s k d Hs).
  assert (HC : QleS (Qabs (useg_tail s k d)) (geo16b k d)).
  { apply qleS_intro.
    pose proof (qleS_imp _ _ HA) as H1. pose proof (qleS_imp _ _ HB) as H2. lra. }
  assert (H15 : (0 <= (15#1))%Q) by (unfold Qle; simpl; lia).
  assert (HD : QleS (Qabs (useg_tail s k d) * (15#1)) (geo16b k d * (15#1))).
  { apply qleS_intro. exact (Qmult_le_compat_r _ _ _ (qleS_imp _ _ HC) H15). }
  pose proof (qeqS_eq_arg _ _ (geo16b_geom k d)) as Eg.
  assert (Ei : i16 k == ((16#1) * i16 (S k))).
  { rewrite (qeqS_eq_arg _ _ (i16_succ k)). ring. }
  apply qleS_intro.
  pose proof (qleS_imp _ _ HD) as HDq.
  pose proof Eg as Egq.
  pose proof (qleS_imp _ _ (i16_nonneg k)) as Hk.
  pose proof (qleS_imp _ _ (i16_nonneg d)) as Hdd.
  assert (H1 : (1 - i16 d <= 1)%Q) by lra.
  pose proof (Qmult_le_compat_r (1 - i16 d)%Q 1%Q (i16 k) H1 Hk) as H2.
  pose proof Ei as Eiq.
  lra.
Defined.

(* -- 6. BBP term core, term, partial sums -------------------------------- *)

Definition bbp_core (k : nat) : Q :=
  (4#1) * seg_inv 1 k - (2#1) * seg_inv 4 k - seg_inv 5 k - seg_inv 6 k.

Lemma core_abs : forall k : nat, QleS (Qabs (bbp_core k)) ((8#1) * seg_inv 1 k).
Proof.
  intro k.
  assert (Hb : QleS (seg_inv 4 k) (seg_inv 1 k)) by exact (seg_inv_s_anti 1 4 k ltac:(lia) ltac:(lia)).
  assert (Hc : QleS (seg_inv 5 k) (seg_inv 1 k)) by exact (seg_inv_s_anti 1 5 k ltac:(lia) ltac:(lia)).
  assert (Hd : QleS (seg_inv 6 k) (seg_inv 1 k)) by exact (seg_inv_s_anti 1 6 k ltac:(lia) ltac:(lia)).
  assert (P4 : QleS 0 ((4#1) * seg_inv 1 k)).
  { apply qleS_intro. pose proof (qleS_imp _ _ (seg_inv_nonneg 1 k ltac:(lia))) as Ha. lra. }
  assert (M2 : QleS ((-2#1) * seg_inv 4 k) 0).
  { apply qleS_intro. pose proof (qleS_imp _ _ (seg_inv_nonneg 4 k ltac:(lia))) as Hx. lra. }
  assert (M5 : QleS ((-1#1) * seg_inv 5 k) 0).
  { apply qleS_intro. pose proof (qleS_imp _ _ (seg_inv_nonneg 5 k ltac:(lia))) as Hx. lra. }
  assert (M6 : QleS ((-1#1) * seg_inv 6 k) 0).
  { apply qleS_intro. pose proof (qleS_imp _ _ (seg_inv_nonneg 6 k ltac:(lia))) as Hx. lra. }
  pose proof (qleS_imp _ _ (qabs_sum4 ((4#1) * seg_inv 1 k) ((-2#1) * seg_inv 4 k)
                                      ((-1#1) * seg_inv 5 k) ((-1#1) * seg_inv 6 k))) as Htri.
  pose proof (qeqS_eq_arg _ _ (QeqS_Qabs_id ((4#1) * seg_inv 1 k) P4)) as E4.
  pose proof (qeqS_eq_arg _ _ (QeqS_Qabs_neg ((-2#1) * seg_inv 4 k) M2)) as E2.
  pose proof (qeqS_eq_arg _ _ (QeqS_Qabs_neg ((-1#1) * seg_inv 5 k) M5)) as E5.
  pose proof (qeqS_eq_arg _ _ (QeqS_Qabs_neg ((-1#1) * seg_inv 6 k) M6)) as E6.
  assert (Eexp : bbp_core k == ((4#1) * seg_inv 1 k + (-2#1) * seg_inv 4 k
                                + (-1#1) * seg_inv 5 k + (-1#1) * seg_inv 6 k))
    by (unfold bbp_core; ring).
  pose proof (qabs_respeq _ _ Eexp) as Eqabs.
  apply qleS_intro.
  pose proof (qeqS_eq_arg _ _ Eqabs) as Eqq.
  pose proof E4 as E4q. pose proof E2 as E2q.
  pose proof E5 as E5q. pose proof E6 as E6q.
  pose proof (qleS_imp _ _ Hb) as Hbq.
  pose proof (qleS_imp _ _ Hc) as Hcq.
  pose proof (qleS_imp _ _ Hd) as Hdq.
  lra.
Defined.

Definition bbp_term (k : nat) : Q := i16 k * bbp_core k.

Lemma bterm_abs : forall j : nat, QleS (Qabs (bbp_term j)) ((8#1) * i16 j).
Proof.
  intro j. unfold bbp_term.
  pose proof (qeqS_eq_arg _ _ (qabs_mult_ge0 (i16 j) (bbp_core j) (i16_nonneg j))) as Emul.
  assert (HcQ : (Qabs (bbp_core j) <= (8#1))%Q).
  { pose proof (qleS_imp _ _ (core_abs j)) as Hc.
    pose proof (qleS_imp _ _ (seg_inv_le1 1 j ltac:(lia))) as Hs.
    assert (Es1 : seg_inv 1 j == Qabs (seg_inv 1 j)).
    { destruct (qabs_split (seg_inv 1 j)) as [[H1 H2]|[H1 H2]].
      - exact (Qeq_sym _ _ (qeqS_eq_arg _ _ H2)).
      - pose proof (qeqS_eq_arg _ _ H2) as E2.
        pose proof (qleS_imp _ _ H1) as Ha.
        pose proof (qleS_imp _ _ (seg_inv_nonneg 1 j ltac:(lia))) as Hb.
        lra. }
    pose proof Es1 as Es1q.
    lra. }
  pose proof (Qmult_le_compat_r _ _ _ HcQ (qleS_imp _ _ (i16_nonneg j))) as H1raw.
  assert (Eh1 : (Qabs (bbp_core j) * i16 j == i16 j * Qabs (bbp_core j))%Q) by ring.
  pose proof (Qle_trans _ _ _ (Qeq_le_helper _ _ (Qeq_sym _ _ Eh1)) H1raw) as H1.
  apply qleS_intro.
  pose proof Emul as Emulq.
  lra.
Defined.

Fixpoint bbp_sum_nat (k : nat) : Q :=
  match k return Q with
  | O%nat => bbp_term 0
  | S k'%nat => bbp_sum_nat k' + bbp_term (S k')
  end.

Definition bbp_sum (n : N) : Q := bbp_sum_nat (N.to_nat n).

(* Value anchors (t1:272 kick0 = 47/15 family; cross-checked).
   GRADE: unconditional (value layer, no upgrade).         *)
Lemma bbp_term0_4715 : QeqS (bbp_term 0) ((47#15)).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma bbp_term1_536552 : QeqS (bbp_term 1) ((53#6552)).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma bbp_sum1_102913_32760 : QeqS (bbp_sum_nat 1) ((102913#32760)).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* -- 8. The bsum tail faces ----------------------------------------------- *)

Fixpoint btail (k d : nat) : Q :=
  match d return Q with
  | O%nat => 0
  | S d'%nat => btail k d' + bbp_term (k + S d')
  end.

Lemma bsum_nat_diff : forall k d : nat,
  QeqS (bbp_sum_nat (k + d) - bbp_sum_nat k) (btail k d).
Proof.
  intros k d. induction d as [|d IH].
  - replace (k + 0)%nat with k by lia. apply qeqS_intro. cbn [btail]. ring.
  - replace (k + S d)%nat with (S (k + d))%nat by lia.
    cbn [bbp_sum_nat btail].
    rewrite Nat.add_succ_r.
    apply qeqS_intro.
    apply (Qeq_trans _ (bbp_sum_nat (k + d) - bbp_sum_nat k + bbp_term (S (k + d)))).
    + ring.
    + rewrite (qeqS_eq_arg _ _ IH). ring.
Defined.

Fixpoint babs (k d : nat) : Q :=
  match d return Q with
  | O%nat => 0
  | S d'%nat => babs k d' + Qabs (bbp_term (k + S d'))
  end.

Lemma babs_ge : forall k d : nat, QleS (Qabs (btail k d)) (babs k d).
Proof.
  intros k d. induction d as [|d IH].
  - apply qleS_intro. cbn [btail babs].
    pose proof (qeqS_eq_arg _ _ (QeqS_Qabs_id 0 (qleS_intro 0 0 (Qle_refl 0)))) as E0.
    lra.
  - cbn [btail babs]. apply qleS_intro.
    pose proof (qleS_imp _ _ (Qabs_triangle_S (btail k d) (bbp_term (k + S d)))) as Htri.
    pose proof (qleS_imp _ _ IH) as HIH. lra.
Defined.

Lemma babs_le_geo : forall k d : nat, QleS (babs k d) ((8#1) * geo16b k d).
Proof.
  intros k d. induction d as [|d IH].
  - apply qleS_intro. cbn [babs geo16b]. lra.
  - cbn [babs geo16b]. apply qleS_intro.
    pose proof (qleS_imp _ _ IH) as HIH.
    pose proof (qleS_imp _ _ (bterm_abs (k + S d))) as HT.
    lra.
Defined.

Lemma geo15 : forall k d : nat, QleS ((8#1) * geo16b k d * (15#1)) ((8#1) * i16 k).
Proof.
  intros k d.
  pose proof (qeqS_eq_arg _ _ (geo16b_geom k d)) as Eg.
  apply qleS_intro.
  pose proof (qleS_imp _ _ (i16_nonneg d)) as Hdd.
  pose proof (qleS_imp _ _ (i16_nonneg k)) as Hk.
  assert (H1 : (1 - i16 d <= 1)%Q) by lra.
  assert (H08 : (0 <= (8#1) * i16 k)%Q) by lra.
  pose proof (Qmult_le_compat_r (1 - i16 d)%Q 1%Q ((8#1) * i16 k) H1 H08) as H2.
  lra.
Defined.

(* -- 9. The qpow2_neg bridge and the Cauchy rate --------------------------- *)

Lemma i16_le_qpow2 : forall k : nat,
  QleS ((8#1) * i16 k) (qpow2_neg (N.of_nat k) * (15#1)).
Proof.
  intro k.
  assert (Hq0 : ~ (qpow2_neg (N.of_nat k) == 0)).
  { intro Hzz. pose proof (qltS_imp _ _ (qpow2_neg_pos (N.of_nat k))) as Hlt.
    rewrite Hzz in Hlt. exact (Qlt_irrefl 0 Hlt). }
  assert (Hiq : QltS 0 (Qinv (qpow2_neg (N.of_nat k)))).
  { apply qltS_of_lt. apply Qinv_lt_0_compat.
    apply (qltS_imp _ _ (qpow2_neg_pos (N.of_nat k))). }
  assert (Hc : QltS 0 (natQ (16 ^ k) * Qinv (qpow2_neg (N.of_nat k)))).
  { apply qltS_of_lt. apply Qmult_lt_0_compat;
      [apply qltS_imp; apply natQ_pos; apply pow16_ge1 | apply (qltS_imp _ _ Hiq)]. }
  assert (Einv : inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k)))
                 == Qinv (qpow2_neg (N.of_nat k))).
  { apply (Qeq_trans _ (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k))) * (qpow2_neg (N.of_nat k) * Qinv (qpow2_neg (N.of_nat k))))).
    - rewrite (Qmult_inv_r (qpow2_neg (N.of_nat k)) Hq0). ring.
    - rewrite (Qmult_assoc (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k)))) (qpow2_neg (N.of_nat k)) (Qinv (qpow2_neg (N.of_nat k)))).
      rewrite (Qmult_comm (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k)))) (qpow2_neg (N.of_nat k))).
      rewrite (qeqS_eq_arg _ _ (qpow2neg_inject1 k)). ring. }
  assert (Hcancel : QeqS (((8#1) * i16 k) * (natQ (16 ^ k) * Qinv (qpow2_neg (N.of_nat k))))
                         ((8#1) * inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k))))).
  { apply qeqS_intro.
    rewrite <- (Qmult_assoc (8#1) (i16 k) (natQ (16 ^ k) * Qinv (qpow2_neg (N.of_nat k)))).
    rewrite (Qmult_assoc (i16 k) (natQ (16 ^ k)) (Qinv (qpow2_neg (N.of_nat k)))).
    rewrite (qeqS_eq_arg _ _ (i16_mult_inv k)).
    rewrite <- Einv.
    ring. }
  assert (Hcancel2 : QeqS ((qpow2_neg (N.of_nat k) * (15#1)) * (natQ (16 ^ k) * Qinv (qpow2_neg (N.of_nat k))))
                          ((15#1) * natQ (16 ^ k))).
  { apply qeqS_intro.
    assert (E1 : (((qpow2_neg (N.of_nat k) * (15#1)) * (natQ (16 ^ k) * Qinv (qpow2_neg (N.of_nat k)))) ==
                  (((15#1) * (qpow2_neg (N.of_nat k) * Qinv (qpow2_neg (N.of_nat k)))) * natQ (16 ^ k)))%Q) by ring.
    rewrite E1.
    rewrite (Qmult_inv_r (qpow2_neg (N.of_nat k)) Hq0).
    ring. }
  pose proof (qeqS_eq_arg _ _ Hcancel) as Hc1.
  pose proof (qeqS_eq_arg _ _ Hcancel2) as Hc2.
  pose proof (qleS_imp _ _ (inj8_le_15nat16 k)) as Hfin.
  apply (qle_mul_cancel_r ((8#1) * i16 k) (qpow2_neg (N.of_nat k) * (15#1))
           (natQ (16 ^ k) * Qinv (qpow2_neg (N.of_nat k))) Hc).
  apply qleS_intro.
  apply (Qle_trans _ ((8#1) * inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k))))).
  - exact (Qeq_le_helper _ _ Hc1).
  - exact (Qle_trans _ _ _ Hfin (Qeq_le_helper _ _ (Qeq_sym _ _ Hc2))).
Defined.

Lemma bbp_sum_nat_cauchy_nat : forall k d : nat,
  QleS (Qabs (bbp_sum_nat (k + d) - bbp_sum_nat k)) (qpow2_neg (N.of_nat k)).
Proof.
  intros k d.
  assert (H15 : (0 <= (15#1))%Q) by (unfold Qle; simpl; lia).
  assert (HAB : QleS (Qabs (btail k d)) ((8#1) * geo16b k d)).
  { apply qleS_intro.
    pose proof (qleS_imp _ _ (babs_ge k d)) as H1.
    pose proof (qleS_imp _ _ (babs_le_geo k d)) as H2.
    lra. }
  assert (HAD : QleS (Qabs (bbp_sum_nat (k + d) - bbp_sum_nat k)) ((8#1) * geo16b k d)).
  { pose proof (qeqS_eq_arg _ _ (bsum_nat_diff k d)) as Ed.
    pose proof (qabs_respeq _ _ Ed) as Ea.
    apply qleS_intro.
    pose proof (qeqS_eq_arg _ _ Ea) as Eaq.
    pose proof (qleS_imp _ _ HAB) as H2. lra. }
  assert (HA : QleS (Qabs (bbp_sum_nat (k + d) - bbp_sum_nat k) * (15#1))
                    ((8#1) * geo16b k d * (15#1))).
  { apply qleS_intro. exact (Qmult_le_compat_r _ _ _ (qleS_imp _ _ HAD) H15). }
  pose proof (geo15 k d) as HG.
  pose proof (i16_le_qpow2 k) as HP.
  assert (HAT : QleS (Qabs (bbp_sum_nat (k + d) - bbp_sum_nat k) * (15#1))
                     (qpow2_neg (N.of_nat k) * (15#1))).
  { apply qleS_intro.
    apply (Qle_trans _ (8 * geo16b k d * 15) _).
    - exact (qleS_imp _ _ HA).
    - apply (Qle_trans _ (8 * i16 k) _).
      + exact (qleS_imp _ _ HG).
      + exact (qleS_imp _ _ HP). }
  assert (H15S : QltS 0 ((15#1))) by (apply qltS_of_lt; unfold Qlt; simpl; lia).
  exact (qle_mul_cancel_r (Qabs (bbp_sum_nat (k + d) - bbp_sum_nat k))
           (qpow2_neg (N.of_nat k)) (15#1) H15S HAT).
Defined.

(* -- 10. The QReal witness ------------------------------------------------- *)

Lemma qabs_minus_comm : forall x y : Q, QeqS (Qabs (x - y)) (Qabs (y - x)).
Proof.
  intros x y.
  destruct (qabs_split (x - y)) as [[H1 H2]|[H1 H2]];
  destruct (qabs_split (y - x)) as [[H3 H4]|[H3 H4]];
  apply qeqS_intro.
  - pose proof (qeqS_eq_arg _ _ H2) as A. pose proof (qeqS_eq_arg _ _ H4) as B.
    pose proof (qleS_imp _ _ H1) as C. pose proof (qleS_imp _ _ H3) as D. lra.
  - pose proof (qeqS_eq_arg _ _ H2) as A. pose proof (qeqS_eq_arg _ _ H4) as B.
    rewrite A, B. ring.
  - pose proof (qeqS_eq_arg _ _ H2) as A. pose proof (qeqS_eq_arg _ _ H4) as B.
    rewrite A, B. ring.
  - pose proof (qeqS_eq_arg _ _ H2) as A. pose proof (qeqS_eq_arg _ _ H4) as B.
    pose proof (qleS_imp _ _ H1) as C. pose proof (qleS_imp _ _ H3) as D. lra.
Defined.

Lemma to_nat_mono_of_NleS : forall k m : N, NleS k m -> (N.to_nat k <= N.to_nat m)%nat.
Proof.
  intros k m H.
  assert (Hle : (k <= m)%N) by (apply N.leb_le; destruct H; reflexivity).
  apply (proj2 (Nat2Z.inj_le _ _)).
  rewrite <- zofN_Nof_nat.
  rewrite <- zofN_Nof_nat.
  rewrite (of_nat_to_nat_N k), (of_nat_to_nat_N m).
  exact (proj1 (N2Z.inj_le k m) Hle).
Defined.

Definition piQ_approx (n : N) : Q := bbp_sum_nat (N.to_nat n).

(* The qr_cauchy slot, filled unconditionally. GRADE: unconditional. *)
Lemma piQ_cauchy_field : forall k m : N, NleS k m ->
  QleS (Qabs (piQ_approx k - piQ_approx m)) (qpow2_neg k).
Proof.
  intros k m Hle.
  assert (Hkm : (N.to_nat k <= N.to_nat m)%nat) by exact (to_nat_mono_of_NleS k m Hle).
  destruct (Nat.eq_dec (N.to_nat k) (N.to_nat m)) as [Heq | Hne].
  - unfold piQ_approx. rewrite Heq.
    assert (Ez : (bbp_sum_nat (N.to_nat m) - bbp_sum_nat (N.to_nat m) == 0)%Q) by ring.
    pose proof (qeqS_eq_arg _ _ (qabs_respeq _ _ Ez)) as Ea.
    pose proof (qeqS_eq_arg _ _ (QeqS_Qabs_id 0 (qleS_intro 0 0 (Qle_refl 0)))) as E0.
    apply qleS_intro.
    pose proof (qltS_imp _ _ (qpow2_neg_pos k)) as Hp.
    lra.
  - unfold piQ_approx.
    assert (Hd : (N.to_nat k + (N.to_nat m - N.to_nat k))%nat = N.to_nat m) by lia.
    rewrite <- Hd.
    pose proof (qeqS_eq_arg _ _ (qabs_minus_comm
              (bbp_sum_nat (N.to_nat k + (N.to_nat m - N.to_nat k)))
              (bbp_sum_nat (N.to_nat k)))) as Eac.
    assert (Hkid : QeqS (qpow2_neg k) (qpow2_neg (N.of_nat (N.to_nat k)))).
    { apply qeqS_intro. rewrite <- of_nat_to_nat_N at 1. reflexivity. }
    apply qleS_intro.
    pose proof Eac as Eacq.
    pose proof (qeqS_eq_arg _ _ Hkid) as Hkidq.
    pose proof (qleS_imp _ _
                (bbp_sum_nat_cauchy_nat (N.to_nat k) (N.to_nat m - N.to_nat k))) as Hc.
    lra.
Defined.

(* THE piQ definition face: route A Q1. BBP = pi is consumed as the
   definitional face (literature identity); this is a Cauchy witness, not a
   normality theorem (E-a). GRADE: unconditional as a witness definition. *)
Definition pi_qreal : QReal := mkQReal piQ_approx piQ_cauchy_field.

Lemma pi_qreal_approx_eq : forall n : N, QeqS (qr_approx pi_qreal n) (bbp_sum_nat (N.to_nat n)).
Proof. intro n. apply QeqS_refl. Defined.

(* -- 11. The four-segment assembly and the open statement face ------------ *)

(* SS6 at the truncation level: the tree kernel equals the literature
   four-term combination at every cutoff (numeric backing: cross-checked,
   k = 0..12 zero mismatch). GRADE: unconditional.  *)
Lemma bbp_sum_fourseg : forall k : nat,
  QeqS (bbp_sum_nat k)
       ((4#1) * useg 1 k + (-2#1) * useg 4 k
        + (-1#1) * useg 5 k + (-1#1) * useg 6 k).
Proof.
  induction k as [|k IH].
  - apply qeqS_intro. vm_compute. reflexivity.
  - apply qeqS_intro. cbn [bbp_sum_nat useg]. unfold bbp_term, bbp_core.
    rewrite (qeqS_eq_arg _ _ IH). ring.
Defined.

(* OPEN STATEMENT FACE. Nothing about bbp_sharp_room is proven in this
   leaf; it is the reshape target of t1:572-574 (RED-16a corrected room
   shape, scope.md sec.6) recast on the QReal carrier per route A Q1.
   Keeping it a Definition uses zero axioms and zero admits.   *)
Definition bbp_sharp_room (pi : QReal) : Set :=
  forall n : nat,
    QleS (natQ ((S n) * (S n)) * natQ (16 ^ (S n))
          * Qabs (qr_approx pi (N.of_nat (S n)) - bbp_sum_nat n))
         ((2#3)).
