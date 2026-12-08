(* ========================================================================= *)
(* Mission:        Window certificates and the master soundness theorem:     *)
(*                 geometric closeness of two sources whose first w hex      *)
(*                 digits agree (window_geo_close), the mu-window            *)
(*                 denominator bound under a separation premise              *)
(*                 (window_mu_bound), their conjunction                      *)
(*                 window_geo_mu_twoinone, the reference source 1/7, the     *)
(*                 StatFace record collecting every engine interval, and     *)
(*                 certified_stats_sound: under a StreamCert every engine    *)
(*                 statistic lies in its explicit Q interval.                *)
(* Dependencies:   pn5cs_extractor (HexQSource, StreamCert, window faces);   *)
(*                 pn5cs_intervals (bounds and remainders); pn5cs_counts     *)
(*                 (counters, statistics, faces); pn5cs_base (carrier        *)
(*                 bridges, powers of sixteen); C0_SetOrderQ; Stdlib Bool,   *)
(*                 PeanoNat, NArith, ZArith, QArith, Qabs, Qminmax, Lia,     *)
(*                 Lqa, List.                                                *)
(* References:     Bailey-Borwein-Plouffe, Math. Comp. 66, 903-913;          *)
(*                 Bailey-Crandall, Exp. Math. 10; star discrepancy.         *)
(* Constructivity: Zero assumption imports, zero Prop statement faces, zero Obj.magic.   *)
(*                 All proofs end in Defined.                                *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <project root> "" pn5cs_windows.v                    *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa List.
Require Import C0_SetOrderQ pn5cs_base pn5cs_counts pn5cs_intervals pn5cs_extractor.

Open Scope Q_scope.

(* ---------------------------------------------------------------- *)
(* Section H.  Geometric tail face and mu upper bound face           *)
(*                                                                   *)
(* One explicit Q certificate with two parts: agreement of the first *)
(* w hex digits pins two source values to the same window, with      *)
(* geometric tail |val_s - val_t| * 16^w < 1; and under the          *)
(* irrationality-window premise c <= |val_s - p/q| * q^mu the        *)
(* agreeing rational has denominator bounded by the mu window:       *)
(* c * 16^w < q^mu.                                                  *)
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

(* ---------------------------------------------------------------- *)
(* Section I.  Master interval theorem                               *)
(*                                                                   *)
(* Every statistic the engine outputs lies in an explicit Q interval: *)
(* single-digit and block frequencies in [0, 1], both deviation      *)
(* families in [0, 1 - 16^(-L)] and [0, 1], and the K-cutoff         *)
(* remainder face of any frequency inside remBound.                  *)
(* ---------------------------------------------------------------- *)

Record StatFace (dAt : nat -> nat) (K L : nat) : Set := mkStatFace {
  sf_cnt_digit : forall d : nat,
    prod (NatLeS 0%nat (countDigit dAt K d)) (NatLeS (countDigit dAt K d) K);
  sf_freq_digit : forall d : nat,
    prod (QleS 0 (freqDigit dAt K d)) (QleS (freqDigit dAt K d) 1);
  sf_freq_block : forall w : nat,
    prod (QleS 0 (freqBlock dAt K L w)) (QleS (freqBlock dAt K L w) 1);
  sf_dev_block : forall w : nat,
    prod (QleS 0 (devBlock dAt K L w)) (QleS (devBlock dAt K L w) (1 - q16inv L));
  sf_star :
    prod (QleS 0 (starDev dAt K L)) (QleS (starDev dAt K L) (1 - q16inv L));
  sf_dev_grid : forall j : nat, (j <= npow16 L)%nat ->
    prod (QleS 0 (devGrid dAt K L j)) (QleS (devGrid dAt K L j) 1);
  sf_full :
    prod (QleS 0 (fullDev dAt K L)) (QleS (fullDev dAt K L) 1);
  sf_remainder : forall (d K2 : nat), (K <= K2)%nat ->
    QleS (Qabs (freqDigit dAt K2 d - freqDigit dAt K d)) (remBound K K2)
}.

Theorem certified_stats_sound : forall (dAt : nat -> nat) (sc : StreamCert dAt) (K L : nat),
  (0 < K)%nat -> (0 < L)%nat -> StatFace dAt K L.
Proof.
  intros dAt sc K L HK HL.
  apply mkStatFace.
  - intros d. split.
    + apply natleS_intro. apply Nat.le_0_l.
    + apply countDigit_le.
  - intros d. apply freqDigit_bounds. exact HK.
  - intros w. apply freqBlock_bounds. exact HK.
  - intros w. split.
    + apply Qabs_nonneg_S.
    + apply devBlock_bound; assumption.
  - split.
    + apply starDev_nonneg.
    + apply starDev_bound; assumption.
  - intros j Hj. split.
    + apply Qabs_nonneg_S.
    + apply devGrid_bound1; [exact HK | exact Hj].
  - split.
    + apply fullDev_nonneg.
    + apply fullDev_bound. exact HK.
  - intros d K2 HK2. apply freqDigit_remainder; assumption.
Defined.
