(* ========================================================================= *)
(* Leaf:           pn5cs_certificates.v  -- layer 3 of 5 of the certified    *)
(* discrepancy statistics engine (leaf decomposition of                      *)
(* pn5_certified_stats.v, monolith kept read-only).                          *)
(* Mission:        Error certificate trio: certified rational reference extractor  *)
(*                 (HexQSource hexFloorZ hexDigitRaw hexDigitQ srcStream), reconstruction  *)
(*                 brackets (hexFloorZ_zbracket _window _bracket _succ_split  *)
(*                 _agree_of_digits), fixed-precision window-verdict uniqueness  *)
(*                 (win_index_unique hexFloorZ_window_face _index_unique), extraction  *)
(*                 correctness (hexDigitRaw_range clamp_range hexDigitQ_range _eq_raw  *)
(*                 win_verdict_agree StreamCert srcStream_cert), geometric tail plus mu  *)
(*                 bound in one explicit Q statement (window_geo_close window_mu_bound  *)
(*                 window_geo_mu_twoinone demo_src).                         *)
(*                 Deps: pn5cs_base (one-way). Monolith lines 1328-1721, 1723-1883.  *)
(* Source:         Verbatim transfer; monolith line ranges are               *)
(* recorded in the Mission and Dependencies lines above.                     *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(* -q -Q <sandbox root> "" pn5cs_certificates.v                              *)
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


(* ---------------------------------------------------------------- *)
(* Section G.  Local minimal certified extractor and window faces    *)
(*                                                                   *)
(* pn3_hex_extractor.v is absent from this sandbox; the engine is     *)
(* therefore parameterized over the abstract interface digitAt with  *)
(* the range certificate StreamCert, and this section supplies the   *)
(* reference instance: the base-16 digit extractor of a certified    *)
(* rational source, with the unique window lemma (reconstruction     *)
(* brackets) and the fixed-precision window verdict uniqueness.       *)
(* A downstream certified extractor plugs in through StreamCert.      *)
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

(* ---------------------------------------------------------------- *)
(* Section H.  Geometric tail face and mu upper bound face           *)
(*                                                                   *)
(* Two-in-one explicit Q certificate: agreement of the first w hex    *)
(* digits pins two source values to the same window (geometric tail   *)
(* |val_s - val_t| * 16^w < 1), and under the irrationality-window    *)
(* premise c <= |val_s - p/q| * q^mu the agreeing rational must have  *)
(* denominator bounded by the mu window: c * 16^w < q^mu.             *)
(* ---------------------------------------------------------------- *)

Theorem window_geo_close : forall (s t : HexQSource) (w : nat),
  (forall n : nat, (n < w)%nat -> ZeqS (hexDigitRaw s n) (hexDigitRaw t n)) ->
  QltS (Qabs (srcVal s - srcVal t) * q16n w) 1.
Proof.
  intros s t w Hag.
  pose proof (hexFloorZ_agree_of_digits s t w Hag) as Hagf.
  pose proof (zeqS_eq _ _ Hagf) as Hfe.
  pose proof (hexFloorZ_zbracket s w) as Bs. destruct Bs as [Bs1 Bs2].
  pose proof (hexFloorZ_zbracket t w) as Bt. destruct Bt as [Bt1 Bt2].
  pose proof (zleS_elim _ _ Bs1) as P1.
  pose proof (zleS_elim _ _ Bs2) as P2.
  pose proof (zleS_elim _ _ Bt1) as P3.
  pose proof (zleS_elim _ _ Bt2) as P4.
  rewrite <- Hfe in P3, P4.
  assert (HPs : (0 < Z.pos (hqs_den s))%Z) by (apply zpos_pos).
  assert (HPt : (0 < Z.pos (hqs_den t))%Z) by (apply zpos_pos).
  assert (HPw : (0 < zpow16 w)%Z).
  { pose proof (zleS_elim 1 (zpow16 w) (zpow16_pos w)) as Pi. lia. }
  assert (HE1 : (zpow16 w * (hqs_num s * Z.pos (hqs_den t))
                 = (zpow16 w * hqs_num s) * Z.pos (hqs_den t))%Z) by ring.
  assert (HE3 : (zpow16 w * (hqs_num t * Z.pos (hqs_den s))
                 = (zpow16 w * hqs_num t) * Z.pos (hqs_den s))%Z) by ring.
  assert (HE4 : (Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                 = (Z.pos (hqs_den s) * hexFloorZ s w) * Z.pos (hqs_den t))%Z) by ring.
  assert (HE4b : (Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                  = (Z.pos (hqs_den t) * hexFloorZ s w) * Z.pos (hqs_den s))%Z) by ring.
  assert (HU1 : (Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                 <= zpow16 w * (hqs_num s * Z.pos (hqs_den t)))%Z).
  { assert (Hr : (Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                  = (Z.pos (hqs_den s) * hexFloorZ s w) * Z.pos (hqs_den t))%Z) by ring.
    rewrite Hr, HE1. apply (proj1 (Z.mul_le_mono_pos_r _ _ _ HPt)). exact P1. }
  assert (HU2 : (zpow16 w * (hqs_num s * Z.pos (hqs_den t))
                 <= Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                    + (Z.pos (hqs_den s) - 1) * Z.pos (hqs_den t))%Z).
  { rewrite HE1.
    assert (Hr : (Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                  + (Z.pos (hqs_den s) - 1) * Z.pos (hqs_den t)
                  = (Z.pos (hqs_den s) * hexFloorZ s w + (Z.pos (hqs_den s) - 1))
                     * Z.pos (hqs_den t))%Z) by ring.
    rewrite Hr. apply (proj1 (Z.mul_le_mono_pos_r _ _ _ HPt)). lia. }
  assert (HV1 : (Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                 <= zpow16 w * (hqs_num t * Z.pos (hqs_den s)))%Z).
  { assert (Hr : (Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                  = (Z.pos (hqs_den t) * hexFloorZ s w) * Z.pos (hqs_den s))%Z) by ring.
    rewrite Hr, HE3. apply (proj1 (Z.mul_le_mono_pos_r _ _ _ HPs)). exact P3. }
  assert (HV2 : (zpow16 w * (hqs_num t * Z.pos (hqs_den s))
                 <= Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                    + (Z.pos (hqs_den t) - 1) * Z.pos (hqs_den s))%Z).
  { rewrite HE3.
    assert (Hr : (Z.pos (hqs_den s) * Z.pos (hqs_den t) * hexFloorZ s w
                  + (Z.pos (hqs_den t) - 1) * Z.pos (hqs_den s)
                  = (Z.pos (hqs_den t) * hexFloorZ s w + (Z.pos (hqs_den t) - 1))
                     * Z.pos (hqs_den s))%Z) by ring.
    rewrite Hr. apply (proj1 (Z.mul_le_mono_pos_r _ _ _ HPs)). lia. }
  assert (HM1 : ((Z.pos (hqs_den t) - 1) * Z.pos (hqs_den s)
                 <= Z.pos (hqs_den s) * Z.pos (hqs_den t) - 1)%Z).
  { assert (Hr : ((Z.pos (hqs_den t) - 1) * Z.pos (hqs_den s)
                  = Z.pos (hqs_den s) * Z.pos (hqs_den t) - Z.pos (hqs_den s))%Z) by ring.
    rewrite Hr. lia. }
  assert (HM2 : ((Z.pos (hqs_den s) - 1) * Z.pos (hqs_den t)
                 <= Z.pos (hqs_den s) * Z.pos (hqs_den t) - 1)%Z).
  { assert (Hr : ((Z.pos (hqs_den s) - 1) * Z.pos (hqs_den t)
                  = Z.pos (hqs_den s) * Z.pos (hqs_den t) - Z.pos (hqs_den t))%Z) by ring.
    rewrite Hr. lia. }
  assert (HRw : ((hqs_num s * Z.pos (hqs_den t) - hqs_num t * Z.pos (hqs_den s)) * zpow16 w
                 = zpow16 w * (hqs_num s * Z.pos (hqs_den t))
                 - zpow16 w * (hqs_num t * Z.pos (hqs_den s)))%Z) by ring.
  assert (HPw0 : (0 <= zpow16 w)%Z) by lia.
  assert (Habsmul : (Z.abs (hqs_num s * Z.pos (hqs_den t) - hqs_num t * Z.pos (hqs_den s))
                     * zpow16 w
                     = Z.abs ((hqs_num s * Z.pos (hqs_den t)
                                - hqs_num t * Z.pos (hqs_den s)) * zpow16 w))%Z).
  { rewrite Z.abs_mul. rewrite (Z.abs_eq (zpow16 w) HPw0). reflexivity. }
  assert (Habs : (Z.abs (hqs_num s * Z.pos (hqs_den t) - hqs_num t * Z.pos (hqs_den s))
                  * zpow16 w <= Z.pos (hqs_den s) * Z.pos (hqs_den t) - 1)%Z).
  { rewrite Habsmul. apply (proj2 (Z.abs_le _ _)). split; rewrite HRw; lia. }
  apply qltS_intro. qcross.
  pose proof Habs as HabsP.
  rewrite Pos2Z.inj_mul.
  lia.
Defined.

Theorem window_mu_bound : forall (s t : HexQSource) (w : nat) (mu : nat) (c : Q),
  (forall n : nat, (n < w)%nat -> ZeqS (hexDigitRaw s n) (hexDigitRaw t n)) ->
  (forall (p : Z) (q : positive),
      QleS c (Qabs (srcVal s - Qmake p q) * qpowQ (inject_Z (Z.pos q)) mu)) ->
  QltS (c * q16n w) (qpowQ (inject_Z (Z.pos (hqs_den t))) mu).
Proof.
  intros s t w mu c Hag Hmu.
  pose proof (window_geo_close s t w Hag) as Hgeo.
  pose proof (Hmu (hqs_num t) (hqs_den t)) as Hp.
  pose proof (qpowQ_pos (inject_Z (Z.pos (hqs_den t))) mu
              (inject_Z_pos (hqs_den t))) as Hqp.
  pose proof (q16n_pos w) as Hpw.
  pose proof (Qlt_le_weak 0 (q16n w) (qltS_elim _ _ Hpw)) as Hpw0.
  destruct (Qlt_le_dec 0 c) as [Hcpos | Hcneg].
  - pose proof (qleS_elim _ _ Hp) as HpP.
    pose proof (qltS_elim _ _ Hgeo) as HgeoP.
    pose proof (qltS_elim _ _ Hqp) as HqpP.
    assert (Ht1 : (c * q16n w
                   <= (Qabs (srcVal s - Qmake (hqs_num t) (hqs_den t)) * qpowQ (inject_Z (Z.pos (hqs_den t))) mu) * q16n w)%Q)
      by (apply Qmult_le_compat_r; [exact HpP | exact Hpw0]).
    assert (Ht2 : ((Qabs (srcVal s - Qmake (hqs_num t) (hqs_den t)) * q16n w) * qpowQ (inject_Z (Z.pos (hqs_den t))) mu
                   < 1%Q * qpowQ (inject_Z (Z.pos (hqs_den t))) mu)%Q)
      by (apply Qmult_lt_compat_r; [exact HqpP | exact HgeoP]).
    assert (Hassoc : QeqS ((Qabs (srcVal s - Qmake (hqs_num t) (hqs_den t)) * qpowQ (inject_Z (Z.pos (hqs_den t))) mu) * q16n w)
                          ((Qabs (srcVal s - Qmake (hqs_num t) (hqs_den t)) * q16n w) * qpowQ (inject_Z (Z.pos (hqs_den t))) mu))
      by (apply qeqS_intro; lra).
    pose proof (QeqS_sym _ _ Hassoc) as HassocS.
    assert (Hone : QeqS (1 * qpowQ (inject_Z (Z.pos (hqs_den t))) mu)
                         (qpowQ (inject_Z (Z.pos (hqs_den t))) mu))
      by (apply qeqS_intro; lra).
    pose proof (qltS_intro _ _ Ht2) as Ht2S.
    pose proof (qltS_eq_left ((Qabs (srcVal s - Qmake (hqs_num t) (hqs_den t)) * q16n w) * qpowQ (inject_Z (Z.pos (hqs_den t))) mu)
                             ((Qabs (srcVal s - Qmake (hqs_num t) (hqs_den t)) * qpowQ (inject_Z (Z.pos (hqs_den t))) mu) * q16n w)
                             (1 * qpowQ (inject_Z (Z.pos (hqs_den t))) mu) HassocS Ht2S) as Ht2a.
    pose proof (qltS_eq_right (1 * qpowQ (inject_Z (Z.pos (hqs_den t))) mu)
                              (qpowQ (inject_Z (Z.pos (hqs_den t))) mu)
                              ((Qabs (srcVal s - Qmake (hqs_num t) (hqs_den t)) * qpowQ (inject_Z (Z.pos (hqs_den t))) mu) * q16n w)
                              Hone Ht2a) as Ht2b.
    apply QleS_ltS_trans with (y := (Qabs (srcVal s - Qmake (hqs_num t) (hqs_den t)) * qpowQ (inject_Z (Z.pos (hqs_den t))) mu) * q16n w).
    + apply qleS_intro. exact Ht1.
    + exact Ht2b.
  - assert (Hr0 : QeqS (0 * q16n w) 0) by (apply qeqS_intro; lra).
    pose proof (Qmult_le_compat_r c 0 (q16n w) Hcneg Hpw0) as Ht3.
    apply QleS_ltS_trans with (y := 0 * q16n w).
    + apply qleS_intro. exact Ht3.
    + apply QleS_ltS_trans with (y := 0%Q).
      * apply QeqS_leS. exact Hr0.
      * exact Hqp.
Defined.

Theorem window_geo_mu_twoinone : forall (s t : HexQSource) (w : nat) (mu : nat) (c : Q),
  (forall n : nat, (n < w)%nat -> ZeqS (hexDigitRaw s n) (hexDigitRaw t n)) ->
  (forall (p : Z) (q : positive),
      QleS c (Qabs (srcVal s - Qmake p q) * qpowQ (inject_Z (Z.pos q)) mu)) ->
  prod (QltS (Qabs (srcVal s - srcVal t) * q16n w) 1)
       (QltS (c * q16n w) (qpowQ (inject_Z (Z.pos (hqs_den t))) mu)).
Proof.
  intros s t w mu c Hag Hmu.
  split.
  - apply (window_geo_close s t w). exact Hag.
  - apply (window_mu_bound s t w mu c); assumption.
Defined.

(* reference source: the rational 1/7 with its certified faces *)
Definition demo_src : HexQSource :=
  mkHexQSource 1%Z 7%positive
    (qleS_intro (Qmake 0%Z 1%positive) (Qmake 1%Z 7%positive)
      (ltac:(unfold Qle; simpl; lia)))
    (qltS_intro (Qmake 1%Z 7%positive) 1 (ltac:(unfold Qlt; simpl; lia))).
