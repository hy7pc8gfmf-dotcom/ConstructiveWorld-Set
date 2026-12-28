(* Mission. stats_u3 module (Zeng-side pi-normality formalization batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: C0_SetOrderQ pn3_atan_series.
   References. pi-norm deliverable packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: the deliverable packs archived under that batch code.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        U2 upgrade face for the pi normality line, stats batch 2: *)
(*                 a base-16 window theorem of width 16 digits.              *)
(*                 For every Machin partial sum pi_part J of the parent      *)
(*                 file with J >= 16, the scaled rational 16^16 *            *)
(*                 (pi_part J - 3) lies in the half-open integer window      *)
(*                 [winC, winC + 1), where winC = 2611923443488327891, and   *)
(*                 the same result is machine-pinned at the minimal depth    *)
(*                 J >= 14. Two vm_compute closed legs per depth (lower and  *)
(*                 upper) carry the pinning; the parent bracket lemma        *)
(*                 pi_bracket (pn3_atan_series.v:1096) carries the forall.   *)
(*                 At depth 13 two witness legs record the boundary: the     *)
(*                 lower leg sits one cell below winC while the upper leg    *)
(*                 is already inside, so K = 14 is minimal for this method.  *)
(* Honesty.        E-a anchor: normality of pi is unproven (Bailey           *)
(*                 Crandall is the level 5 wall). Everything here is a       *)
(*                 pre-wall, machine-verifiable step about partial sums of   *)
(*                 the Machin series. No statement below asserts a digit of  *)
(*                 the real number pi; the parent file deliberately leaves   *)
(*                 the infinite sum face implicit (pn3_atan_series.v:19-27), *)
(*                 and this file inherits that posture verbatim. The data    *)
(*                 face for winC is the c02 row of wave2-stats-bbp           *)
(*                 (fire1.out:95, value 2611923443488327891, re-run True     *)
(*                 in verification); its role here is material, not theorem. *)
(* Dependencies.   C0_SetOrderQ (BoolEq and QleS/QltS/QeqS/ZeqS carriers);   *)
(*                 pn3_atan_series (pi_part :1037, pi_width :1039,           *)
(*                 pi_bracket :1096, qpow_nat :488, qle_mult_l :131,         *)
(*                 bridges qleS_imp :51, qltS_imp :61); Stdlib Bool,         *)
(*                 PeanoNat, NArith, ZArith, QArith, Qabs, Qminmax, Lia,     *)
(*                 Lqa. The uncompiled pn3_hex_extractor.v Z window core is  *)
(*                 intentionally NOT cited: it has no .vo in the LIVE tree   *)
(*                 (as of this run), and this face must stand on compiled    *)
(*                 ground only.                                              *)
(* References.     wave2-stats-bbp/verdict.md:112 (candidate U2 row);        *)
(*                 the shared common document under OUT/pi-zeng/, md5        *)
(*                 4d42b0bbe482ee9da0c9c266e10a0039 (re-hashed, byte         *)
(*                 diff 0); discipline labels E-a, D-b, D-c, G-b.            *)
(* Constructivity. admission-free and postulate-free, zero skip. All         *)
(*                 statements are Set-carried (BoolEq carriers and prod      *)
(*                 over Set); the only Prop-side steps are the Z divisibility*)
(*                 bookkeeping inside qfloorZ_pin, which is a helper lemma   *)
(*                 in the parent file's house style. All proofs Defined.     *)
(*                 The scale constant is written as qpow_nat (16#1) 16 and   *)
(*                 never as a decimal transcription; the only wide literal   *)
(*                 in the file is the window constant winC itself plus the   *)
(*                 hex form it is checked against.                          *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <ConstructiveWorld_Live root> "" stats_u3.v          *)
(*                 (coqc: Rocq 9.3.0, D:/ComplexAnalysis/attn/opam93/        *)
(*                 default/bin/coqc.exe; the .vo output goes to the batch    *)
(*                 write domain; the LIVE tree is consumed read-only.)       *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn3_atan_series.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.

Open Scope Q_scope.

(* -- *)
(* Section A.  Window constants                                        *)
(* -- *)

(* The base-16 window scale 16^16, in computational form. *)
Definition piW16 : Q := qpow_nat (16#1) 16.

(* The dp1..dp16 window integer, 0x243F6A8885A308D3. This is the U2      *)
(* statement constant; it enters the file once, here.                    *)
Definition winC : Z := 2611923443488327891.

(* Hex self-check: the decimal constant and its hex reading agree, as    *)
(* computed by the kernel's own hexadecimal parser.                      *)
Lemma winC_hex : ZeqS winC (Z.of_N (0x243F6A8885A308D3)%N).
Proof. vm_compute. reflexivity. Defined.

Lemma piW16_pos : QleS 0 piW16.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* Section B.  The window pinning lemma (pure Z bookkeeping)           *)
(* -- *)

(* Floor of a nonnegative rational with positive denominator. Only used  *)
(* on the scaled window value, where the denominator is positive.        *)
Definition qfloorZ (x : Q) : Z := Z.div (Qnum x) (QDen x).

Lemma qfloorZ_pin : forall x : Q,
  QleS (winC#1) x -> QltS x ((winC+1)#1) -> ZeqS (qfloorZ x) winC.
Proof.
  intros [n d] H1 H2.
  pose proof (qleS_imp _ _ H1) as H1'.
  pose proof (qltS_imp _ _ H2) as H2'.
  unfold Qle in H1'. unfold Qlt in H2'.
  cbn [Qnum Qden] in H1', H2'.
  rewrite Z.mul_1_r in H1', H2'.
  rewrite (Z.mul_comm winC (Z.pos d)) in H1'.
  rewrite (Z.mul_comm (winC+1) (Z.pos d)) in H2'.
  assert (Hdp : (0 < Z.pos d)%Z) by lia.
  assert (L1 : (winC <= Z.div n (Z.pos d))%Z)
    by exact (Z.div_le_lower_bound n (Z.pos d) winC Hdp H1').
  assert (L2 : (Z.div n (Z.pos d) < winC + 1)%Z)
    by exact (Z.div_lt_upper_bound n (Z.pos d) (winC+1) Hdp H2').
  assert (Hfin : Z.div n (Z.pos d) = winC) by lia.
  unfold qfloorZ. cbn [Qnum Qden].
  rewrite Hfin. unfold ZeqS. rewrite Z.eqb_refl.
  exact (booleq_refl true).
Defined.

(* Additive shift by the integer part 3; linear step, closed by lra. *)
Lemma shift3 : forall a b : Q, QleS a b -> QleS (a - 3) (b - 3).
Proof.
  intros a b H.
  apply qleS_intro.
  pose proof (qleS_imp _ _ H) as H'.
  lra.
Defined.

(* Scaling by the positive window scale preserves the Set carrier order. *)
Lemma scale_mono : forall a b : Q, QleS a b -> QleS (piW16 * a) (piW16 * b).
Proof.
  intros a b H.
  exact (qle_mult_l piW16 a b piW16_pos H).
Defined.

(* -- *)
(* Section C.  The fractional window faces of a depth                  *)
(* -- *)

(* Fractional window faces of pi_part K, integer part 3 removed. *)
Definition frac_lo (K : nat) : Q := pi_part K - pi_width K - 3.
Definition frac_hi (K : nat) : Q := pi_part K + pi_width K - 3.

(* -- *)
(* Section D.  Depth 16: the two vm_compute closed legs                *)
(* -- *)

Lemma leg16_lo : QleS (winC#1) (piW16 * frac_lo 16).
Proof. vm_compute. reflexivity. Defined.

Lemma leg16_hi : QltS (piW16 * frac_hi 16) ((winC+1)#1).
Proof. vm_compute. reflexivity. Defined.

(* Width witness: the depth 16 bracket is far thinner than one cell. *)
Lemma width16_lt_cell : QltS (pi_width 16) (Qinv piW16).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* Section E.  Depth 14: minimal viable depth, two closed legs         *)
(* -- *)

Lemma leg14_lo : QleS (winC#1) (piW16 * frac_lo 14).
Proof. vm_compute. reflexivity. Defined.

Lemma leg14_hi : QltS (piW16 * frac_hi 14) ((winC+1)#1).
Proof. vm_compute. reflexivity. Defined.

Lemma width14_lt_cell : QltS (pi_width 14) (Qinv piW16).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* Section F.  Depth 13 boundary witnesses (K = 13 is one short)       *)
(* -- *)

(* At depth 13 the upper face is already inside the window: below the   *)
(* window top and at or above the window start. *)
Lemma leg13_hi : QltS (piW16 * frac_hi 13) ((winC+1)#1).
Proof. vm_compute. reflexivity. Defined.

Lemma leg13_hi_in : QleS (winC#1) (piW16 * frac_hi 13).
Proof. vm_compute. reflexivity. Defined.

(* ... but the lower face lies strictly below the window start, so the   *)
(* depth 13 bracket cannot be pinned to [winC, winC+1) by this method.   *)
Lemma leg13_lo_below : QltS (piW16 * frac_lo 13) (winC#1).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* Section G.  The window theorems                                     *)
(* -- *)

Theorem dp_window16 : forall J : nat, (16 <= J)%nat ->
  prod (QleS (winC#1) (piW16 * (pi_part J - 3)))
       (QltS (piW16 * (pi_part J - 3)) ((winC+1)#1)).
Proof.
  intros J HJ.
  destruct (pi_bracket 16 J HJ) as [Hb1 Hb2].
  pose proof (shift3 _ _ Hb1) as S1.
  pose proof (shift3 _ _ Hb2) as S2.
  pose proof (scale_mono _ _ S1) as S1m.
  pose proof (scale_mono _ _ S2) as S2m.
  split.
  - exact (QleS_trans _ _ _ leg16_lo S1m).
  - exact (QleS_ltS_trans _ _ _ S2m leg16_hi).
Defined.

Theorem dp_window16_Z : forall J : nat, (16 <= J)%nat ->
  ZeqS (qfloorZ (piW16 * (pi_part J - 3))) winC.
Proof.
  intros J HJ.
  destruct (dp_window16 J HJ) as [A B].
  exact (qfloorZ_pin _ A B).
Defined.

Theorem dp_window14 : forall J : nat, (14 <= J)%nat ->
  prod (QleS (winC#1) (piW16 * (pi_part J - 3)))
       (QltS (piW16 * (pi_part J - 3)) ((winC+1)#1)).
Proof.
  intros J HJ.
  destruct (pi_bracket 14 J HJ) as [Hb1 Hb2].
  pose proof (shift3 _ _ Hb1) as S1.
  pose proof (shift3 _ _ Hb2) as S2.
  pose proof (scale_mono _ _ S1) as S1m.
  pose proof (scale_mono _ _ S2) as S2m.
  split.
  - exact (QleS_trans _ _ _ leg14_lo S1m).
  - exact (QleS_ltS_trans _ _ _ S2m leg14_hi).
Defined.

Theorem dp_window14_Z : forall J : nat, (14 <= J)%nat ->
  ZeqS (qfloorZ (piW16 * (pi_part J - 3))) winC.
Proof.
  intros J HJ.
  destruct (dp_window14 J HJ) as [A B].
  exact (qfloorZ_pin _ A B).
Defined.

(* -- *)
(* Section H.  Instantiations at the bracket depths (smoke faces)      *)
(* -- *)

Lemma dp_at16 : ZeqS (qfloorZ (piW16 * (pi_part 16 - 3))) winC.
Proof. exact (dp_window16_Z 16 (Nat.le_refl 16)). Defined.

Lemma dp_at14 : ZeqS (qfloorZ (piW16 * (pi_part 14 - 3))) winC.
Proof. exact (dp_window14_Z 14 (Nat.le_refl 14)). Defined.

(* -- *)
(* Section I.  Downstream instantiation at a verdict depth (360)        *)
(* -- *)

Lemma dp_at360 : ZeqS (qfloorZ (piW16 * (pi_part 360 - 3))) winC.
Proof. exact (dp_window16_Z 360 ltac:(lia)). Defined.

