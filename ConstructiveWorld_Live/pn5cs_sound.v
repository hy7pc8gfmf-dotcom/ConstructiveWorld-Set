(* ========================================================================= *)
(* Leaf:           pn5cs_sound.v  -- layer 4 of 5 of the certified           *)
(* discrepancy statistics engine (leaf decomposition of                      *)
(* pn5_certified_stats.v, monolith kept read-only).                          *)
(* Mission.        Master soundness theorem: the StatFace record collecting every engine  *)
(*                 interval (count, digit/block frequency, block/star/grid deviation,  *)
(*                 full-period deviation, K-cutoff remainder) and certified_stats_sound:  *)
(*                 under a StreamCert and 0 < K, 0 < L every engine statistic lies in an  *)
(*                 explicit Q interval.                                      *)
(* Dependencies.   pn5cs_base pn5cs_discrepancy pn5cs_certificates (one-way). *)
(*                 Monolith lines 1885-1936.                                 *)
(* Source:         Verbatim transfer; monolith line ranges are               *)
(* recorded in the Mission and Dependencies lines above.                     *)
(* Constructivity. Every audited statement is expected to print verdict      *)
(*                 Closed under the global context.                          *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(* -q -Q <sandbox root> "" pn5cs_sound.v                                     *)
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
Require Import pn5cs_base pn5cs_discrepancy pn5cs_certificates.


(* -- *)
(* Section I.  Master interval theorem                               *)
(*                                                                   *)
(* Every statistic the engine outputs lies in an explicit Q interval: *)
(* single-digit and block frequencies in [0, 1], both deviation      *)
(* families in [0, 1 - 16^(-L)] and [0, 1], and the K-cutoff         *)
(* remainder face of any frequency inside remBound.                  *)
(* -- *)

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
