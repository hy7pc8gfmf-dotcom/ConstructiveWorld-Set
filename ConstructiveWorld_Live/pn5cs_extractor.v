(* ========================================================================= *)
(* Mission:        Reference instance of the certified digit extractor:      *)
(*                 the record HexQSource of rationals in [0,1), the floor    *)
(*                 sequence hexFloorZ, the raw and clamped hex digits        *)
(*                 hexDigitRaw and hexDigitQ, the reconstruction brackets    *)
(*                 hexFloorZ_zbracket, hexFloorZ_window, hexFloorZ_bracket,  *)
(*                 the successor split hexFloorZ_succ_split, agreement of    *)
(*                 floors from digit agreement, the range certificate        *)
(*                 record StreamCert, the fixed-precision window verdict     *)
(*                 uniqueness win_index_unique with its value-path face and  *)
(*                 index uniqueness, and the digit-path agreement            *)
(*                 win_verdict_agree.                                        *)
(* Dependencies:   pn5cs_counts (blockVal); pn5cs_base (powers of sixteen,   *)
(*                 division uniqueness); C0_SetOrderQ; Stdlib Bool,          *)
(*                 PeanoNat, NArith, ZArith, QArith, Qabs, Qminmax, Lia,     *)
(*                 Lqa, List.                                                *)
(* References:     Bailey-Borwein-Plouffe hex digit extraction, Math.        *)
(*                 Comp. 66, 903-913; Bailey-Crandall, Exp. Math. 10.        *)
(* Constructivity: Zero assumption imports, zero Prop statement faces, zero Obj.magic.   *)
(*                 The digit source stays abstract: downstream certified     *)
(*                 extractors plug in through StreamCert.  All proofs end    *)
(*                 in Defined.                                               *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <project root> "" pn5cs_extractor.v                  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa List.
Require Import C0_SetOrderQ pn5cs_base pn5cs_counts.

Open Scope Q_scope.

(* ---------------------------------------------------------------- *)
(* Section G.  Certified rational digit extractor and window faces   *)
(*                                                                   *)
(* The engine is parameterized over the abstract interface digitAt   *)
(* with the range certificate StreamCert.  This section supplies the *)
(* reference instance: the base-16 digit extractor of a certified    *)
(* rational source, the unique window lemma through reconstruction   *)
(* brackets, and the fixed-precision window verdict uniqueness.      *)
(* A downstream certified extractor plugs in through StreamCert.     *)
(* ---------------------------------------------------------------- *)

Record HexQSource : Set := mkHexQSource {
  hqs_num : Z;
  hqs_den : positive;
  hqs_ge0 : QleS 0 (Qmake hqs_num hqs_den);
  hqs_lt1 : QltS (Qmake hqs_num hqs_den) 1
}.

Definition srcVal (s : HexQSource) : Q := Qmake (hqs_num s) (hqs_den s).

Definition hexFloorZ (s : HexQSource) (k : nat) : Z :=
  Z.div (zpow16 k * hqs_num s) (Z.pos (hqs_den s)).

Definition hexDigitRaw (s : HexQSource) (n : nat) : Z :=
  Z.modulo (hexFloorZ s (S n)) 16.

Definition hexDigitQ (s : HexQSource) (n : nat) : nat :=
  Z.to_nat (Z.min 15%Z (Z.max 0%Z (hexDigitRaw s n))).

Definition srcStream (s : HexQSource) : nat -> nat := hexDigitQ s.

Lemma hexFloorZ_zbracket : forall (s : HexQSource) (k : nat),
  prod (ZleS (Z.pos (hqs_den s) * hexFloorZ s k) (zpow16 k * hqs_num s))
       (ZleS (zpow16 k * hqs_num s)
             (Z.pos (hqs_den s) * hexFloorZ s k + Z.pos (hqs_den s) - 1)).
Proof.
  intros s k.
  pose proof (hqs_ge0 s) as H0.
  pose proof (hqs_lt1 s) as H1.
  assert (HD : (Z.pos (hqs_den s) <> 0)%Z) by discriminate.
  assert (HP : (0 < Z.pos (hqs_den s))%Z) by (apply zpos_pos).
  assert (HN0 : (0 <= hqs_num s)%Z).
  { pose proof (qleS_elim _ _ H0) as P0. qcrossh P0. lia. }
  assert (HND : (hqs_num s < Z.pos (hqs_den s))%Z).
  { pose proof (qltS_elim _ _ H1) as P1. qcrossh P1. lia. }
  pose proof (Z.div_mod (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) HD) as Hdm.
  pose proof (Z.mod_pos_bound (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) HP) as Hmp.
  split.
  - apply zleS_intro. unfold hexFloorZ in *. lia.
  - apply zleS_intro. unfold hexFloorZ in *. lia.
Defined.

Lemma hexFloorZ_window : forall (s : HexQSource) (k : nat),
  prod (ZleS 0 (hexFloorZ s k)) (ZltS (hexFloorZ s k) (zpow16 k)).
Proof.
  intros s k.
  pose proof (hexFloorZ_zbracket s k) as Bs. destruct Bs as [Bs1 Bs2].
  pose proof (zleS_elim _ _ Bs1) as P1.
  pose proof (zleS_elim _ _ Bs2) as P2.
  assert (HP : (0 < Z.pos (hqs_den s))%Z) by (apply zpos_pos).
  assert (HN0 : (0 <= hqs_num s)%Z).
  { pose proof (hqs_ge0 s) as G0. pose proof (qleS_elim _ _ G0) as P0. qcrossh P0. lia. }
  assert (HND : (hqs_num s < Z.pos (hqs_den s))%Z).
  { pose proof (hqs_lt1 s) as G1. pose proof (qltS_elim _ _ G1) as Pnd. qcrossh Pnd. lia. }
  assert (HAN0 : (0 <= zpow16 k * hqs_num s)%Z)
    by (apply Z.mul_nonneg_nonneg;
        [pose proof (zleS_elim 1 (zpow16 k) (zpow16_pos k)); lia | exact HN0]).
  assert (Hdm : (Z.pos (hqs_den s) * hexFloorZ s k = zpow16 k * hqs_num s
                 - (zpow16 k * hqs_num s - Z.pos (hqs_den s) * hexFloorZ s k))%Z).
  { unfold hexFloorZ in *.
    pose proof (Z.div_mod (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) (ltac:(discriminate))) as Hdm2.
    pose proof (Z.mod_pos_bound (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) HP) as Hmp2.
    lia. }
  assert (Hmp : (0 <= zpow16 k * hqs_num s - Z.pos (hqs_den s) * hexFloorZ s k
                 < Z.pos (hqs_den s))%Z).
  { unfold hexFloorZ in *.
    pose proof (Z.div_mod (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) (ltac:(discriminate))) as Hdm2.
    pose proof (Z.mod_pos_bound (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) HP) as Hmp2.
    lia. }
  assert (HA1 : (1 <= zpow16 k)%Z) by (apply zleS_elim; apply zpow16_pos).
  assert (HUB : (zpow16 k * hqs_num s <= zpow16 k * Z.pos (hqs_den s) - zpow16 k)%Z).
  { assert (HPk : (0 < zpow16 k)%Z) by lia.
    assert (Hmono : (zpow16 k * hqs_num s <= zpow16 k * (Z.pos (hqs_den s) - 1))%Z)
      by (apply (proj1 (Z.mul_le_mono_pos_l _ _ _ HPk)); lia).
    assert (Hr : (zpow16 k * (Z.pos (hqs_den s) - 1)
                  = zpow16 k * Z.pos (hqs_den s) - zpow16 k)%Z) by ring.
    rewrite Hr in Hmono. exact Hmono. }
  split.
  - apply zleS_intro.
    assert (Hdm2 : (Z.pos (hqs_den s) * hexFloorZ s k
                    = zpow16 k * hqs_num s
                    - (zpow16 k * hqs_num s - Z.pos (hqs_den s) * hexFloorZ s k))%Z).
    { unfold hexFloorZ in *.
      pose proof (Z.div_mod (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) (ltac:(discriminate))) as Hdm3.
      pose proof (Z.mod_pos_bound (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) HP) as Hmp3.
      lia. }
    assert (Hmp2 : (0 <= zpow16 k * hqs_num s - Z.pos (hqs_den s) * hexFloorZ s k
                    < Z.pos (hqs_den s))%Z).
    { unfold hexFloorZ in *.
      pose proof (Z.div_mod (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) (ltac:(discriminate))) as Hdm3.
      pose proof (Z.mod_pos_bound (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) HP) as Hmp3.
      lia. }
    assert (Hpos1 : (0 < Z.pos (hqs_den s) * (hexFloorZ s k + 1))%Z).
    { assert (Hr : (Z.pos (hqs_den s) * (hexFloorZ s k + 1)
                    = Z.pos (hqs_den s) * hexFloorZ s k + Z.pos (hqs_den s))%Z) by ring.
      rewrite Hr. lia. }
    assert (Hgt : (0 < hexFloorZ s k + 1)%Z)
      by (exact (proj2 (Z.mul_lt_mono_pos_l (Z.pos (hqs_den s)) 0
                              (hexFloorZ s k + 1) HP)
                       (ltac:(rewrite Z.mul_0_r; exact Hpos1)))).
    lia.
  - apply zltS_intro.
    assert (Hkey : (Z.pos (hqs_den s) * hexFloorZ s k
                    < Z.pos (hqs_den s) * zpow16 k)%Z) by lia.
    exact (proj2 (Z.mul_lt_mono_pos_l (Z.pos (hqs_den s)) (hexFloorZ s k) (zpow16 k) HP) Hkey).
Defined.

Lemma hexFloorZ_bracket : forall (s : HexQSource) (k : nat),
  prod (QleS (inject_Z (hexFloorZ s k)) (q16n k * srcVal s))
       (QltS (q16n k * srcVal s) (inject_Z (hexFloorZ s k + 1))).
Proof.
  intros s k.
  pose proof (hexFloorZ_zbracket s k) as Bs. destruct Bs as [Bs1 Bs2].
  pose proof (zleS_elim _ _ Bs1) as P1.
  pose proof (zleS_elim _ _ Bs2) as P2.
  assert (HP : (0 < Z.pos (hqs_den s))%Z) by (apply zpos_pos).
  assert (Hdm : (zpow16 k * hqs_num s
                 = Z.pos (hqs_den s) * hexFloorZ s k
                 + (zpow16 k * hqs_num s - Z.pos (hqs_den s) * hexFloorZ s k))%Z).
  { unfold hexFloorZ in *.
    pose proof (Z.div_mod (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) (ltac:(discriminate))) as Hdm2.
    pose proof (Z.mod_pos_bound (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) HP) as Hmp2.
    lia. }
  assert (Hmp : (0 <= zpow16 k * hqs_num s - Z.pos (hqs_den s) * hexFloorZ s k
                 < Z.pos (hqs_den s))%Z).
  { unfold hexFloorZ in *.
    pose proof (Z.div_mod (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) (ltac:(discriminate))) as Hdm2.
    pose proof (Z.mod_pos_bound (zpow16 k * hqs_num s) (Z.pos (hqs_den s)) HP) as Hmp2.
    lia. }
  split.
  - apply qleS_intro. unfold srcVal. qcross. lia.
  - apply qltS_intro. unfold srcVal. qcross. lia.
Defined.

Lemma hexDigitRaw_range : forall (s : HexQSource) (n : nat),
  prod (ZleS 0 (hexDigitRaw s n)) (ZltS (hexDigitRaw s n) 16%Z).
Proof.
  intros s n.
  destruct (hexFloorZ_window s (S n)) as [Hw1 Hw2].
  pose proof (zleS_elim _ _ Hw1) as Pw1.
  assert (HP16 : (0 < 16%Z)%Z) by lia.
  pose proof (Z.mod_pos_bound (hexFloorZ s (S n)) 16%Z HP16) as Hmp.
  assert (Hmin : (0 <= Z.min 15%Z (Z.max 0%Z (Z.modulo (hexFloorZ s (S n)) 16%Z)) <= 15%Z)%Z).
  { split.
    - assert (Hge : (0 <= Z.max 0%Z (Z.modulo (hexFloorZ s (S n)) 16%Z))%Z)
        by (apply Z.le_max_l).
      assert (Hmr : (Z.max 0%Z (Z.modulo (hexFloorZ s (S n)) 16%Z)
                     <= Z.min 15%Z (Z.max 0%Z (Z.modulo (hexFloorZ s (S n)) 16%Z)))%Z)
        by lia.
      lia.
    - assert (Hml : (Z.min 15%Z (Z.max 0%Z (Z.modulo (hexFloorZ s (S n)) 16%Z)) <= 15%Z)%Z)
        by (apply Z.le_min_l).
      lia. }
  unfold hexDigitRaw.
  assert (Hle : (Z.of_nat (Z.to_nat (Z.min 15%Z (Z.max 0%Z (Z.modulo (hexFloorZ s (S n)) 16%Z)))) <= 15)%Z).
  { apply Z2Nat.inj_le; lia. }
  split; [apply zleS_intro | apply zltS_intro]; lia.
Defined.

Lemma clamp_range : forall z : Z, NatLeS (Z.to_nat (Z.min 15%Z (Z.max 0%Z z))) 15%nat.
Proof.
  intro z. apply natleS_intro.
  assert (Hlo : (0 <= Z.max 0%Z z)%Z) by (apply Z.le_max_l).
  assert (Hm2 : (Z.min 15%Z (Z.max 0%Z z) <= 15%Z)%Z) by (apply Z.le_min_l).
  assert (Hb : (0 <= Z.min 15%Z (Z.max 0%Z z))%Z)
    by lia.
  assert (Hle : (Z.to_nat (Z.min 15%Z (Z.max 0%Z z)) <= Z.to_nat 15%Z)%nat)
    by (apply Z2Nat.inj_le; [exact Hb | lia | exact Hm2]).
  assert (H15 : Z.to_nat 15%Z = 15%nat) by reflexivity.
  rewrite H15 in Hle. exact Hle.
Defined.

Lemma hexDigitQ_range : forall (s : HexQSource) (n : nat),
  NatLeS (hexDigitQ s n) 15%nat.
Proof.
  intros s n. exact (clamp_range (hexDigitRaw s n)).
Defined.

Record StreamCert (dAt : nat -> nat) : Set := mkStreamCert {
  sc_range : forall n : nat, NatLeS (dAt n) 15%nat
}.

Lemma srcStream_cert : forall s : HexQSource, StreamCert (srcStream s).
Proof.
  intro s. apply mkStreamCert. intro n. apply hexDigitQ_range.
Defined.

Lemma hexDigitQ_eq_raw : forall (s : HexQSource) (n : nat),
  (0 <= hexDigitRaw s n <= 15%Z)%Z -> hexDigitQ s n = Z.to_nat (hexDigitRaw s n).
Proof.
  intros s n Hb.
  unfold hexDigitQ.
  assert (Hmx : Z.max 0%Z (hexDigitRaw s n) = hexDigitRaw s n)
    by (apply Z.max_r; lia).
  assert (Hmn : Z.min 15%Z (Z.max 0%Z (hexDigitRaw s n)) = hexDigitRaw s n).
  { rewrite Hmx. apply Z.min_r. lia. }
  rewrite Hmn.
  reflexivity.
Defined.

Lemma hexFloorZ_succ_split : forall (s : HexQSource) (k : nat),
  ZeqS (hexFloorZ s (S k)) (16 * hexFloorZ s k + hexDigitRaw s k).
Proof.
  intros s k.
  pose proof (hexFloorZ_zbracket s k) as Bs. destruct Bs as [Bs1 Bs2].
  pose proof (hexFloorZ_zbracket s (S k)) as Bs'. destruct Bs' as [Bs1' Bs2'].
  pose proof (zleS_elim _ _ Bs1) as P1.
  pose proof (zleS_elim _ _ Bs2) as P2.
  pose proof (zleS_elim _ _ Bs1') as P1'.
  pose proof (zleS_elim _ _ Bs2') as P2'.
  assert (HP : (0 < Z.pos (hqs_den s))%Z) by (apply zpos_pos).
  assert (HD16 : (16%Z <> 0)%Z) by discriminate.
  assert (HP16 : (0 < 16%Z)%Z) by lia.
  pose proof (Z.div_mod (hexFloorZ s (S k)) 16%Z HD16) as Hdm16.
  pose proof (Z.mod_pos_bound (hexFloorZ s (S k)) 16%Z HP16) as Hmp16.
  assert (HAn : (zpow16 (S k) * hqs_num s = 16 * (zpow16 k * hqs_num s))%Z).
  { cbn [zpow16]. ring. }
  rewrite HAn in P1', P2'.
  assert (P2x : (16 * (zpow16 k * hqs_num s)
                 <= 16 * (Z.pos (hqs_den s) * hexFloorZ s k + Z.pos (hqs_den s) - 1))%Z)
    by (apply (proj1 (Z.mul_le_mono_pos_l _ _ _ HP16)); exact P2).
  assert (HU : (Z.pos (hqs_den s) * hexFloorZ s (S k)
                < Z.pos (hqs_den s) * (16 * hexFloorZ s k + 16))%Z) by lia.
  assert (HUb : (hexFloorZ s (S k) < 16 * hexFloorZ s k + 16%Z)%Z)
    by (exact (proj2 (Z.mul_lt_mono_pos_l (Z.pos (hqs_den s))
                (hexFloorZ s (S k)) (16 * hexFloorZ s k + 16) HP) HU)).
  assert (P1x : (16 * (Z.pos (hqs_den s) * hexFloorZ s k)
                 <= 16 * (zpow16 k * hqs_num s))%Z)
    by (apply (proj1 (Z.mul_le_mono_pos_l _ _ _ HP16)); exact P1).
  assert (Hlowmul : (Z.pos (hqs_den s) * (16 * hexFloorZ s k - 1)
                     < Z.pos (hqs_den s) * hexFloorZ s (S k))%Z).
  { assert (Hr : (Z.pos (hqs_den s) * (16 * hexFloorZ s k - 1)
                  = 16 * (Z.pos (hqs_den s) * hexFloorZ s k) - Z.pos (hqs_den s))%Z)
      by ring.
    rewrite Hr. lia. }
  assert (HLt : (16 * hexFloorZ s k - 1 < hexFloorZ s (S k))%Z)
    by (exact (proj2 (Z.mul_lt_mono_pos_l (Z.pos (hqs_den s))
              (16 * hexFloorZ s k - 1) (hexFloorZ s (S k)) HP) Hlowmul)).
  assert (HLb : (16 * hexFloorZ s k <= hexFloorZ s (S k))%Z) by lia.
  assert (Hwin : (0 <= hexFloorZ s (S k) - 16 * hexFloorZ s k < 16%Z)%Z) by lia.
  assert (Heq : (16%Z * (hexFloorZ s (S k) / 16%Z) + hexFloorZ s (S k) mod 16%Z
                 = 16%Z * hexFloorZ s k + (hexFloorZ s (S k) - 16%Z * hexFloorZ s k))%Z)
    by lia.
  assert (Hq : (hexFloorZ s (S k) / 16%Z = hexFloorZ s k)%Z)
    by (apply (z_div_uniq 16%Z _ _ _ _ HP16 Heq Hmp16 Hwin)).
  apply zeqS_intro. rewrite <- Hq. exact Hdm16.
Defined.

Lemma hexFloorZ_agree_of_digits : forall (s t : HexQSource) (w : nat),
  (forall n : nat, (n < w)%nat -> ZeqS (hexDigitRaw s n) (hexDigitRaw t n)) ->
  ZeqS (hexFloorZ s w) (hexFloorZ t w).
Proof.
  intros s t w Hag.
  induction w as [|w IH].
  - pose proof (hexFloorZ_window s 0%nat) as Hs. destruct Hs as [Hs1 Hs2].
    pose proof (hexFloorZ_window t 0%nat) as Ht. destruct Ht as [Ht1 Ht2].
    pose proof (zleS_elim _ _ Hs1) as Ps1.
    pose proof (zltS_elim _ _ Hs2) as Ps2.
    pose proof (zleS_elim _ _ Ht1) as Pt1.
    pose proof (zltS_elim _ _ Ht2) as Pt2.
    assert (Hz0 : zpow16 0%nat = 1%Z) by reflexivity.
    apply zeqS_intro. lia.
  - pose proof (hexFloorZ_succ_split s w) as Hs.
    pose proof (hexFloorZ_succ_split t w) as Ht.
    pose proof (zeqS_eq _ _ (Hag w (Nat.lt_succ_diag_r w))) as Hrw.
    pose proof (IH (fun n Hn => Hag n (Nat.lt_lt_succ_r n w Hn))) as IHex.
    pose proof (zeqS_eq _ _ IHex) as Hiw.
    pose proof (zeqS_eq _ _ Hs) as Ps.
    pose proof (zeqS_eq _ _ Ht) as Pt.
    apply zeqS_intro. lia.
Defined.

(* fixed-precision window verdict uniqueness: two window indices cannot
   both contain the same scaled value *)
Theorem win_index_unique : forall (w : nat) (val : Q) (j1 j2 : Z),
  QleS (Qmake j1 (pospow16 w)) val ->
  QltS val (Qmake (j1 + 1) (pospow16 w)) ->
  QleS (Qmake j2 (pospow16 w)) val ->
  QltS val (Qmake (j2 + 1) (pospow16 w)) ->
  ZeqS j1 j2.
Proof.
  intros w val j1 j2 Ha1 Hb1 Ha2 Hb2.
  pose proof (qleS_elim _ _ Ha1) as Pa1.
  pose proof (qltS_elim _ _ Hb1) as Pb1.
  pose proof (qleS_elim _ _ Ha2) as Pa2.
  pose proof (qltS_elim _ _ Hb2) as Pb2.
  qcrossh Pa1. qcrossh Pb1. qcrossh Pa2. qcrossh Pb2.
  assert (HD : (0 < Zpos (Qden val))%Z) by (apply Pos2Z.is_pos).
  qcrossh HD.
  assert (HP : (0 < Zpos (pospow16 w))%Z) by (apply Pos2Z.is_pos).
  assert (Hc1 : (j1 * Zpos (Qden val) < (j2 + 1) * Zpos (Qden val))%Z).
  { apply Z.le_lt_trans with (m := (Qnum val * Z.pos (pospow16 w))%Z).
    - exact Pa1.
    - exact Pb2. }
  assert (Hc2 : (j2 * Zpos (Qden val) < (j1 + 1) * Zpos (Qden val))%Z).
  { apply Z.le_lt_trans with (m := (Qnum val * Z.pos (pospow16 w))%Z).
    - exact Pa2.
    - exact Pb1. }
  assert (Hd1 : (j1 < j2 + 1)%Z)
    by (exact (proj2 (Z.mul_lt_mono_pos_r (Zpos (Qden val)) j1 (j2 + 1) HD) Hc1)).
  assert (Hd2 : (j2 < j1 + 1)%Z)
    by (exact (proj2 (Z.mul_lt_mono_pos_r (Zpos (Qden val)) j2 (j1 + 1) HD) Hc2)).
  apply zeqS_intro. lia.
Defined.

(* the floor verdict is a genuine window index: the value lies in window j *)
Lemma hexFloorZ_window_face : forall (s : HexQSource) (k : nat),
  prod (QleS (Qmake (hexFloorZ s k) (pospow16 k)) (srcVal s))
       (QltS (srcVal s) (Qmake (hexFloorZ s k + 1) (pospow16 k))).
Proof.
  intros s k.
  pose proof (hexFloorZ_zbracket s k) as Bs. destruct Bs as [Bs1 Bs2].
  pose proof (zleS_elim _ _ Bs1) as P1.
  pose proof (zleS_elim _ _ Bs2) as P2.
  assert (HP : (0 < Z.pos (hqs_den s))%Z) by (apply zpos_pos).
  assert (HPD : (0 < Z.pos (pospow16 k))%Z) by (apply Pos2Z.is_pos).
  assert (HD : Z.pos (pospow16 k) = zpow16 k) by (apply pospow16_to_Z).
  split.
  - apply qleS_intro. unfold srcVal. qcross. lia.
  - apply qltS_intro. unfold srcVal. qcross. lia.
Defined.

Lemma hexFloorZ_index_unique : forall (s : HexQSource) (k : nat) (j : Z),
  QleS (Qmake j (pospow16 k)) (srcVal s) ->
  QltS (srcVal s) (Qmake (j + 1) (pospow16 k)) ->
  ZeqS j (hexFloorZ s k).
Proof.
  intros s k j H1 H2.
  pose proof (hexFloorZ_window_face s k) as Hw. destruct Hw as [W1 W2].
  pose proof (win_index_unique k (srcVal s) j (hexFloorZ s k) H1 H2 W1 W2) as E.
  exact E.
Defined.

(* the digit-path verdict (block value of the clamped digit stream at the
   origin) coincides with the value-path window verdict (the scaled floor):
   the fixed-precision window verdict is unique across both computation paths *)
Lemma win_verdict_agree : forall (s : HexQSource) (w : nat),
  NatEqS (blockVal (srcStream s) w 0%nat) (Z.to_nat (hexFloorZ s w)).
Proof.
  intros s w.
  pose proof (hexFloorZ_window s w) as Hw. destruct Hw as [Hw1 Hw2].
  pose proof (zleS_elim _ _ Hw1) as Hge.
  assert (Hbase : hexFloorZ s 0%nat = 0%Z).
  { pose proof (hexFloorZ_window s 0%nat) as H0. destruct H0 as [H01 H02].
    pose proof (zleS_elim _ _ H01) as Pa.
    pose proof (zltS_elim _ _ H02) as Pb.
    assert (Hz0 : zpow16 0%nat = 1%Z) by reflexivity.
    lia. }
  assert (Hclamp : forall n : nat, (0 <= hexDigitRaw s n <= 15%Z)%Z).
  { intro n. destruct (hexDigitRaw_range s n) as [Dr1 Dr2].
    pose proof (zleS_elim _ _ Dr1) as Pa.
    pose proof (zltS_elim _ _ Dr2) as Pb.
    split; lia. }
  assert (HsrcEq : forall n : nat, srcStream s n = Z.to_nat (hexDigitRaw s n)).
  { intro n. unfold srcStream. apply hexDigitQ_eq_raw. apply Hclamp. }
  assert (HZraw : forall n : nat, (0 <= hexDigitRaw s n)%Z).
  { intro n. destruct (Hclamp n). exact H. }
  induction w as [|w IH].
  - simpl blockVal. rewrite Hbase. simpl.
    exact (nateqS_intro _ _ eq_refl).
  - simpl blockVal.
    assert (Hclamp' : forall n : nat, (0 <= hexDigitRaw s n <= 15%Z)%Z).
    { intro n. destruct (hexDigitRaw_range s n) as [Dr1 Dr2].
      pose proof (zleS_elim _ _ Dr1) as Pa.
      pose proof (zltS_elim _ _ Dr2) as Pb.
      split; lia. }
    assert (HsrcEq' : forall n : nat, srcStream s n = Z.to_nat (hexDigitRaw s n)).
    { intro n. unfold srcStream. apply hexDigitQ_eq_raw. apply Hclamp'. }
    assert (HZraw' : forall n : nat, (0 <= hexDigitRaw s n)%Z).
    { intro n. destruct (Hclamp' n). exact H. }
    pose proof (hexFloorZ_window s w) as Hw'.
    destruct Hw' as [Hw1' Hw2'].
    pose proof (zleS_elim _ _ Hw1') as Hge'.
    rewrite (nateqS_eq _ _ (IH Hw1' Hw2' Hge')).
    rewrite HsrcEq'.
    rewrite (zeqS_eq _ _ (hexFloorZ_succ_split s w)).
    pose proof (HZraw' w) as Hrw0.
    rewrite Z2Nat.inj_add by lia.
    rewrite Z2Nat.inj_mul by lia.
    assert (H16 : Z.to_nat 16%Z = 16%nat) by reflexivity.
    rewrite H16.
    apply nateqS_intro. lia.
Defined.
