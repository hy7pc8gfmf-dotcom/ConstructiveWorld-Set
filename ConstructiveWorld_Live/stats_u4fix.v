(* Mission. stats_u4fix module (Zeng-side pi-normality formalization batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: C0_SetOrderQ pn3_atan_series.
   References. pi-norm formalization packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: the pi-u4fix batch directory.
   Constructivity. machine scan: admission-free and postulate-free; statements
     carried on Set-compatible carriers; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        U4 fix face for the pi normality formalization,           *)
(*                 stats line: the guarded dual-floor statement at scale     *)
(*                 16^360. The original U4 draft claimed that a Machin       *)
(*                 bracket thinner than 16^-360 forces the two scaled        *)
(*                 floors to coincide. That draft is false at K = 308: the   *)
(*                 bracket there is thinner than the cell yet straddles a    *)
(*                 grid top, so the lower and upper floors differ by one.    *)
(*                 This file states the corrected, guarded statement face:   *)
(*                 under the guard K >= 309 the width leg holds and the      *)
(*                 dual floors coincide, every deeper partial sum floors     *)
(*                 into the one certified cell, and the boundary is pinned   *)
(*                 by machine witnesses: K = 307 already fails the width     *)
(*                 leg, K = 308 passes the width leg but splits the floors,  *)
(*                 K = 309 passes both. Hence 309 is the minimal depth for   *)
(*                 this method, witnessed from both sides in this volume.    *)
(* Honesty.        E-a anchor: normality of pi is unproven (Bailey           *)
(*                 Crandall is the level-5 barrier). Everything here is a    *)
(*                 machine-verifiable step short of that barrier, about      *)
(*                 the partial sums of the Machin series and their floor    *)
(*                 images at scale 16^360. No statement below asserts a     *)
(*                 digit of the real number pi; the common floor value is   *)
(*                 left as the computed constant M of the 309 bracket and   *)
(*                 never written as a transcription of the 360-digit table  *)
(*                 (data face pins M against that table, not this file).    *)
(*                 The pointwise claim for every K >= 309 with the two       *)
(*                 K-bracket floors as the two sides is not proved here:     *)
(*                 the parent file carries no width-monotonicity lemma, and  *)
(*                 that claim is recorded as an open residual, not silently  *)
(*                 covered by the guarded window theorem below.              *)
(* Statement form. Conditional: the guard (309 <= J)%nat is an explicit      *)
(*                 assumption of u4fix_guarded; the width and dual-floor     *)
(*                 conjunction is pinned at the anchor depth in              *)
(*                 u4fix_dualfloor309; the unguarded implication of the      *)
(*                 original draft is deliberately absent.                    *)
(* Dependencies.   C0_SetOrderQ (BoolEq and QleS/QltS/QeqS/ZeqS carriers);   *)
(*                 pn3_atan_series (atan_term :597, atan_part :603,          *)
(*                 atan_term_form :662, pi_part :1037, pi_width :1039,       *)
(*                 pi_bracket :1096, qpow_nat :488, qle_mult_l :131,         *)
(*                 bridges qeqS_imp :41, qeqS_intro :46, qleS_imp :51,       *)
(*                 qltS_of_lt); Stdlib Bool, PeanoNat, NArith, ZArith,       *)
(*                 QArith, Qabs, Qminmax, Lia, Lqa. The uncompiled           *)
(*                 pn3_hex_extractor.v Z window core is intentionally NOT    *)
(*                 cited: it has no .vo, and this module cites only          *)
(*                 compiled artifacts.                                       *)
(* Compute face.   The parent accumulator atan_part adds Q terms without     *)
(*                 reduction, so its unreduced denominator at depth 309      *)
(*                 explodes (about 5^(310^2) bits) and direct vm_compute     *)
(*                 on pi_part 309 is out of practical reach: a measured      *)
(*                 Qred-per-step run exceeded ten minutes; topics.md flags   *)
(*                 exactly this risk at the 16^360 scale). The closed legs   *)
(*                 therefore run on a companion face piPartCC built by       *)
(*                 integer-domain linear recurrences (aN, aDp, aP: one       *)
(*                 small multiply per step, no gcd anywhere), and a          *)
(*                 symbolic bridge (atan_cc_eq, value equality at every      *)
(*                 depth, induction plus definitional term algebra) carries  *)
(*                 the legs to the parent face. Floors are                   *)
(*                 representation-independent (qfloorZ_ext), which is what   *)
(*                 licenses the transfer.                                    *)
(* References.     wave2-stats-bbp/verdict.md:114 (original U4 row);         *)
(*                 wave2-stats-upgrade/topics.md:76-83 and :119 (the K=308   *)
(*                 counterexample survey, GAP-[PI-STATS-U]-1, fix shapes);   *)
(*                 wave2-stats-upgrade/verdict.md:146 (merged GAP account);  *)
(*                 the shared common brief in OUT/pi-zeng/, md5              *)
(*                 4d42b0bbe482ee9da0c9c266e10a0039 (md5 re-verified);       *)
(*                 formalization discipline codes E-a, D-b, D-c, G-b.        *)
(* Constructivity. admission-free and postulate-free, zero skip. All         *)
(*                 statements are Set-carried (BoolEq carriers and prod      *)
(*                 over Set); the only Prop-side steps are the Z divisibility*)
(*                 bookkeeping inside qfloorZ_eq_pin and qfloorZ_ext, in the *)
(*                 parent file's house style. All proofs Defined.            *)
(* Build.          Dependency event, recorded in full: the LIVE              *)
(*                 C0_SetOrderQ.vo was rebuilt by a parallel session while   *)
(*                 the LIVE pn3_atan_series.vo predated that rebuild, so the *)
(*                 LIVE pair was mutually inconsistent (coqc rejected the    *)
(*                 Require with inconsistent assumptions). LIVE is consumed  *)
(*                 read-only, so this module's build rebuilt both dependency *)
(*                 artifacts inside its own output directory from the LIVE   *)
(*                 sources and compiled against that consistent pair:        *)
(*                   coqc -native-compiler no -bytecode-compiler yes         *)
(*                     -o ./C0_SetOrderQ.vo  <LIVE>/C0_SetOrderQ.v           *)
(*                     -Q . "" -o ./pn3_atan_series.vo                       *)
(*                     <LIVE>/pn3_atan_series.v                              *)
(*                     -Q . "" coqc ... stats_u4fix.v                        *)
(*                 (coqc: Rocq 9.3.0, D:/ComplexAnalysis/attn/opam93/        *)
(*                 default/bin/coqc.exe; all .vo files are written to the    *)
(*                 wave2-u4fix output directory, never into the LIVE tree.)  *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn3_atan_series.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.

Open Scope Q_scope.

(* -- *)
(* Section A.  Scale, parent-face windows, floors                     *)
(* -- *)

(* The base-16 scale 16^360, in computational form. *)
Definition piW360 : Q := qpow_nat (16#1) 360.

Lemma piW360_pos : QleS 0 piW360.
Proof. vm_compute. reflexivity. Defined.

(* Parent-face bracket endpoints at scale 16^360, integer part 3 removed. *)
Definition frac_lo360 (K : nat) : Q := pi_part K - pi_width K - 3.
Definition frac_hi360 (K : nat) : Q := pi_part K + pi_width K - 3.

(* Floor of a rational over its given representation; representation       *)
(* independence is proven in Section B.                                    *)
Definition qfloorZ (x : Q) : Z := Z.div (Qnum x) (QDen x).

(* Anchor cell values: the floors of the two 309-bracket faces, and the    *)
(* two 308-bracket faces (the counterexample depth).                       *)
Definition mlo309 : Z := qfloorZ (piW360 * frac_lo360 309).
Definition mhi309 : Z := qfloorZ (piW360 * frac_hi360 309).
Definition mlo308 : Z := qfloorZ (piW360 * frac_lo360 308).
Definition mhi308 : Z := qfloorZ (piW360 * frac_hi360 308).

(* -- *)
(* Section B.  Z bookkeeping: floor bounds and representation independence *)
(* -- *)

Lemma zeqS_eq : forall a b : Z, ZeqS a b -> a = b.
Proof.
  intros a b H. unfold ZeqS in H. inversion H.
  apply Z.eqb_eq. assumption.
Defined.

Lemma cell_lo_of_floor : forall x : Q, QleS (qfloorZ x#1) x.
Proof.
  intros [n d].
  assert (Hdp : (0 < Z.pos d)%Z) by lia.
  assert (Hne : (Z.pos d <> 0)%Z) by lia.
  pose proof (Z.div_mod n (Z.pos d) Hne) as A1.
  pose proof (Z.mod_pos_bound n (Z.pos d) Hdp) as A2.
  unfold qfloorZ. cbn [Qnum Qden].
  apply qleS_intro. unfold Qle. cbn [Qnum Qden].
  rewrite Z.mul_1_r. lia.
Defined.

Lemma cell_hi_of_floor : forall x : Q, QltS x ((qfloorZ x + 1)#1).
Proof.
  intros [n d].
  assert (Hdp : (0 < Z.pos d)%Z) by lia.
  assert (Hne : (Z.pos d <> 0)%Z) by lia.
  pose proof (Z.div_mod n (Z.pos d) Hne) as A1.
  pose proof (Z.mod_pos_bound n (Z.pos d) Hdp) as A2.
  unfold qfloorZ. cbn [Qnum Qden].
  apply qltS_of_lt. unfold Qlt. cbn [Qnum Qden].
  rewrite Z.mul_1_r. lia.
Defined.

(* Floor pinned to a given cell [m, m+1): the workhorse of the window      *)
(* theorems (skeleton follows the parent-volume qfloorZ_pin shape).        *)
Lemma qfloorZ_eq_pin : forall (x : Q) (m : Z),
  QleS (m#1) x -> QltS x ((m+1)#1) -> ZeqS (qfloorZ x) m.
Proof.
  intros [n d] m H1 H2.
  pose proof (qleS_imp _ _ H1) as H1'.
  pose proof (qltS_imp _ _ H2) as H2'.
  unfold Qle in H1'. unfold Qlt in H2'.
  cbn [Qnum Qden] in H1', H2'.
  rewrite Z.mul_1_r in H1', H2'.
  rewrite (Z.mul_comm m (Z.pos d)) in H1'.
  rewrite (Z.mul_comm (m+1) (Z.pos d)) in H2'.
  assert (Hdp : (0 < Z.pos d)%Z) by lia.
  assert (L1 : (m <= Z.div n (Z.pos d))%Z)
    by exact (Z.div_le_lower_bound n (Z.pos d) m Hdp H1').
  assert (L2 : (Z.div n (Z.pos d) < m + 1)%Z)
    by exact (Z.div_lt_upper_bound n (Z.pos d) (m+1) Hdp H2').
  assert (Hfin : Z.div n (Z.pos d) = m) by lia.
  unfold qfloorZ. cbn [Qnum Qden].
  rewrite Hfin. unfold ZeqS. rewrite Z.eqb_refl.
  exact (booleq_refl true).
Defined.

(* Floors are representation-independent: value-equal rationals have the   *)
(* same floor. This is what carries a closed leg across the companion      *)
(* compute face to the parent face.                                        *)
Lemma qfloorZ_ext : forall x y : Q, QeqS x y -> ZeqS (qfloorZ x) (qfloorZ y).
Proof.
  intros [n1 d1] [n2 d2] H.
  assert (E0 : (n1 * Z.pos d2 =? n2 * Z.pos d1)%Z = true).
  { unfold QeqS, Qeq_bool in H. cbn [Qnum Qden] in H. destruct H. reflexivity. }
  apply Z.eqb_eq in E0.
  assert (Hd1 : (0 < Z.pos d1)%Z) by lia.
  assert (Hd2 : (0 < Z.pos d2)%Z) by lia.
  assert (Hd1ne : (Z.pos d1 <> 0)%Z) by lia.
  pose proof (Z.div_mod n1 (Z.pos d1) Hd1ne) as A1.
  pose proof (Z.mod_pos_bound n1 (Z.pos d1) Hd1) as A2.
  remember (Z.div n1 (Z.pos d1)) as q1 eqn:Eqq.
  assert (K1 : (q1 * Z.pos d1 * Z.pos d2 <= n1 * Z.pos d2)%Z).
  { nia. }
  assert (K3 : (q1 * Z.pos d2 <= n2)%Z).
  { nia. }
  assert (K4 : (n1 * Z.pos d2 < (q1 * Z.pos d2 + Z.pos d2) * Z.pos d1)%Z).
  { nia. }
  assert (K5 : (n2 < q1 * Z.pos d2 + Z.pos d2)%Z).
  { nia. }
  assert (Hr : ((0 <= n2 - q1 * Z.pos d2 < Z.pos d2)%Z
                \/ (Z.pos d2 < n2 - q1 * Z.pos d2 <= 0)%Z)) by lia.
  assert (Heq : (n2 = Z.pos d2 * q1 + (n2 - q1 * Z.pos d2))%Z) by lia.
  unfold ZeqS, qfloorZ. cbn [Qnum Qden].
  rewrite <- (Z.div_unique n2 (Z.pos d2) q1 (n2 - q1 * Z.pos d2) Hr Heq).
  rewrite <- Eqq. rewrite Z.eqb_refl. exact (booleq_refl true).
Defined.

(* -- *)
(* Section C.  Shift and scale monotonicity                               *)
(* -- *)

Lemma shift3 : forall a b : Q, QleS a b -> QleS (a - 3) (b - 3).
Proof.
  intros a b H.
  apply qleS_intro.
  pose proof (qleS_imp _ _ H) as H'.
  lra.
Defined.

Lemma scale_mono : forall a b : Q, QleS a b -> QleS (piW360 * a) (piW360 * b).
Proof.
  intros a b H.
  exact (qle_mult_l piW360 a b piW360_pos H).
Defined.

(* -- *)
(* Section D.  The companion compute face: integer-domain recurrences     *)
(*   accVal q K  ==  sum_{k=0..K} (-1)^k / (q^(2k+1) * (2k+1))            *)
(*   carried over a common denominator q^(2K+1) * (odd product 1*3*..*(2K+1)). *)
(*   One small multiply per step; no gcd anywhere.                        *)
(* -- *)

Fixpoint aP (K : nat) : Z :=
  match K with
  | 0%nat => 1
  | S K' => aP K' * Z.of_nat (2 * K' + 3)
  end.

Fixpoint aDp (q : positive) (K : nat) : positive :=
  match K with
  | 0%nat => q
  | S K' => aDp q K' * q * q * Pos.of_nat (2 * K' + 3)
  end.

Fixpoint aN (q : positive) (K : nat) : Z :=
  match K with
  | 0%nat => 1
  | S K' => Z.of_nat (2 * K' + 3) * Z.pos q * Z.pos q * aN q K'
            + Z.pow (-1)%Z (Z.of_nat (S K')) * aP K'
  end.

Definition accVal (q : positive) (K : nat) : Q :=
  Qmake (aN q K) (aDp q K).

Definition piPartCC (K : nat) : Q :=
  4 * (4 * accVal 5%positive K - accVal 239%positive K).

(* Positive-power split at the odd-exponent shape used throughout.        *)
Lemma shift_ok : forall (K : nat),
  (Pos.of_nat (2 * K + 3) = Pos.succ (Pos.succ (Pos.of_nat (2 * K + 1))))%positive.
Proof. intros K. lia. Defined.

Lemma pos_pow_succ2 : forall (q : positive) (K : nat),
  (q ^ Pos.of_nat (2 * K + 3) = q * (q * q ^ Pos.of_nat (2 * K + 1)))%positive.
Proof.
  intros q K. rewrite shift_ok. rewrite !Pos.pow_succ_r. reflexivity.
Defined.

(* The natural-to-positive exponent bridge, valid from 1 upward. *)
Lemma zofnat_pos : forall n : nat, (1 <= n)%nat ->
  (Z.of_nat n = Z.pos (Pos.of_nat n))%Z.
Proof.
  intros n Hn. destruct n as [|n']. lia.
  cbn [Z.of_nat]. rewrite <- Pos.of_nat_succ. reflexivity.
Defined.

(* The Qinv of the parent's natQ term at the odd index, in clean fraction *)
(* form; representation-level bridge used once inside atan_term_val.      *)
Lemma Qinv_natQ_eq : forall K : nat,
  QeqS (Qinv (natQ (2 * K + 3))) ((1 # Pos.of_nat (2 * K + 3))%positive).
Proof.
  intros K. replace (2 * K + 3)%nat with (S (2 * K + 2))%nat by lia.
  apply qeqS_intro. unfold Qeq, Qeq_bool, natQ, inject_Z.
  rewrite <- Pos.of_nat_succ.
  cbn [Qnum Qden Z.of_nat Qinv Pos.of_succ_nat].
  reflexivity.
Defined.

(* Denominator invariant: aDp is exactly q^(2K+1) times the odd product.  *)
Lemma aD_inv : forall (q : positive) (K : nat),
  (Z.pos (aDp q K) = Z.pos (q ^ Pos.of_nat (2 * K + 1)) * aP K)%Z.
Proof.
  intros q K. induction K as [|K' IH].
  - cbn [aDp aP]. replace (2 * 0 + 1)%nat with 1%nat by lia.
    cbn [Pos.of_nat Pos.of_succ_nat Pos.pow Nat.mul]. lia.
  - cbn [aDp aP].
    rewrite ?Pos2Z.inj_mul.
    rewrite IH.
    rewrite ?Pos2Z.inj_mul.
    rewrite (zofnat_pos (2 * K' + 3) ltac:(lia)).
    replace (2 * S K' + 1)%nat with (2 * K' + 3)%nat by lia.
    rewrite pos_pow_succ2.
    rewrite ?Pos2Z.inj_mul.
    ring.
Defined.

(* One step of the accumulator adds exactly the next alternating term.    *)
Lemma acc_step : forall (q : positive) (K : nat),
  accVal q (S K) ==
  accVal q K
  + (Z.pow (-1)%Z (Z.of_nat (S K))
     # ((q ^ Pos.of_nat (2 * S K + 1))%positive
        * Pos.of_nat (2 * S K + 1))%positive)%Q.
Proof.
  intros q K. unfold Qeq.
  cbn [accVal aN aDp Qplus Qnum Qden Qeq_bool].
  replace (Pos.of_nat (2 * S K + 1)) with (Pos.of_nat (2 * K + 3))
    by (f_equal; lia).

  rewrite (zofnat_pos (2 * K + 3) ltac:(lia)).
  rewrite ?Pos2Z.inj_mul.
  rewrite aD_inv. rewrite pos_pow_succ2.
  rewrite ?Pos2Z.inj_mul.
  ring.
Defined.

(* The parent term in closed form at x = 1/q.                             *)
Lemma atan_term_val : forall (q : positive) (K : nat),
  atan_term (1#q) K ==
  (Z.pow (-1)%Z (Z.of_nat K)
   # ((q ^ Pos.of_nat (2 * K + 1))%positive
      * Pos.of_nat (2 * K + 1))%positive)%Q.
Proof.
  intros q K. induction K as [|K' IH].
  - unfold Qeq.
    replace (2 * 0 + 1)%nat with 1%nat by lia.
    cbn [atan_term Qmult Qopp Qnum Qden Qeq_bool Nat.mul Z.of_nat Pos.of_nat Pos.of_succ_nat Pos.pow Z.pow].
    rewrite ?Pos.mul_1_r, ?Pos.pow_1_r, ?Pos2Z.inj_mul. ring.
  - apply (Qeq_trans _
      (Qmult (Qmult (- ((1#q) * (1#q))) (Z.pow (-1)%Z (Z.of_nat K')
                       # ((q ^ Pos.of_nat (2 * K' + 1))%positive
                          * Pos.of_nat (2 * K' + 1))%positive)%Q)
             (Qmult (natQ (2 * K' + 1)) ((1 # Pos.of_nat (2 * K' + 3))%positive)))).
    + apply qmult_pair_comp.
      * apply qmult_pair_comp; [ reflexivity | exact IH ].
      * apply qmult_pair_comp; [ reflexivity | exact (qeqS_imp _ _ (Qinv_natQ_eq K')) ].
    + unfold Qeq.
      cbn [Qmult Qopp Qnum Qden Qeq_bool natQ inject_Z].
      replace (Z.of_nat (S K')) with (Z.of_nat K' + 1)%Z by lia.
      rewrite Z.pow_add_r by lia.
      replace (Z.pow (-1) 1)%Z with (-1)%Z by reflexivity.
      rewrite (zofnat_pos (2 * K' + 1) ltac:(lia)).
      replace (2 * S K' + 1)%nat with (2 * K' + 3)%nat by lia.
      rewrite pos_pow_succ2.
      rewrite ?Pos2Z.inj_mul.
      ring.
Defined.

(* The bridge: the companion face equals the parent partial sum at every  *)
(* depth. Symbolic induction; every step is definitional algebra plus the *)
(* two lemmas above, so no unreduced parent value is ever computed.       *)
Lemma atan_cc_eq : forall (q : positive) (K : nat),
  accVal q K == atan_part (1#q) K.
Proof.
  intros q K. induction K as [|K' IH].
  - cbn [accVal aN aDp atan_part atan_term]. reflexivity.
  - cbn [atan_part]. rewrite acc_step. rewrite IH.
    rewrite atan_term_val. reflexivity.
Defined.

Lemma piPartCC_eq : forall K : nat, piPartCC K == pi_part K.
Proof.
  intros K. unfold piPartCC, pi_part, pi4_part.
  rewrite (atan_cc_eq 5%positive K), (atan_cc_eq 239%positive K).
  ring.
Defined.

Lemma piPartCC_eqS : forall K : nat, QeqS (piPartCC K) (pi_part K).
Proof. intros K. apply qeqS_intro. apply piPartCC_eq. Defined.

(* -- *)
(* Section E.  Closed legs on the companion face                          *)
(* -- *)

(* Cross-check leg: the companion face reproduces the parent's own        *)
(* pinned value atan_part (1#239) 1 = 171362#40955757 (pn3_atan_series    *)
(* :1002), computed here from the recurrences alone.                      *)
Lemma leg_cc_smoke : QeqS (accVal 239%positive 1) (171362#40955757).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* Anchor depth 309: the two scaled floors coincide (the dual-floor leg). *)
Lemma leg309_same_cc : ZeqS
  (qfloorZ (piW360 * (piPartCC 309 - pi_width 309 - 3)))
  (qfloorZ (piW360 * (piPartCC 309 + pi_width 309 - 3))).
Proof. vm_compute. reflexivity. Defined.

(* Counterexample depth 308: the floors split by exactly one cell; the    *)
(* bracket straddles a grid top. This leg, together with width308_lt, is  *)
(* the machine witness that refutes the unguarded draft.                  *)
Lemma leg308_split_cc : ZeqS
  (qfloorZ (piW360 * (piPartCC 308 - pi_width 308 - 3)) + 1)
  (qfloorZ (piW360 * (piPartCC 308 + pi_width 308 - 3))).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* Section F.  Width legs on the parent face (single-fraction compute)    *)
(* -- *)

Lemma width309_lt : QltS (pi_width 309) (Qinv piW360).
Proof. vm_compute. reflexivity. Defined.

Lemma width308_lt : QltS (pi_width 308) (Qinv piW360).
Proof. vm_compute. reflexivity. Defined.

(* One step below: the width leg already fails, completing the two-sided  *)
(* minimality pin of the anchor depth 309.                                *)
Lemma width307_ge : QleS (Qinv piW360) (pi_width 307).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* Section G.  Floor transfer to the parent face                          *)
(* -- *)

Lemma frac_lo309_eq : QeqS (piW360 * (pi_part 309 - pi_width 309 - 3))
                           (piW360 * (piPartCC 309 - pi_width 309 - 3)).
Proof.
  apply qeqS_intro. rewrite (qeqS_imp _ _ (piPartCC_eqS 309)). reflexivity.
Defined.

Lemma frac_hi309_eq : QeqS (piW360 * (pi_part 309 + pi_width 309 - 3))
                           (piW360 * (piPartCC 309 + pi_width 309 - 3)).
Proof.
  apply qeqS_intro. rewrite (qeqS_imp _ _ (piPartCC_eqS 309)). reflexivity.
Defined.

Lemma frac_lo308_eq : QeqS (piW360 * (pi_part 308 - pi_width 308 - 3))
                           (piW360 * (piPartCC 308 - pi_width 308 - 3)).
Proof.
  apply qeqS_intro. rewrite (qeqS_imp _ _ (piPartCC_eqS 308)). reflexivity.
Defined.

Lemma frac_hi308_eq : QeqS (piW360 * (pi_part 308 + pi_width 308 - 3))
                           (piW360 * (piPartCC 308 + pi_width 308 - 3)).
Proof.
  apply qeqS_intro. rewrite (qeqS_imp _ _ (piPartCC_eqS 308)). reflexivity.
Defined.

(* The dual-floor equality at the anchor depth 309, parent face.          *)
Lemma floors309_same : ZeqS mlo309 mhi309.
Proof.
  exact (ZeqS_trans _ _ _ (qfloorZ_ext _ _ frac_lo309_eq)
           (ZeqS_trans _ _ _ leg309_same_cc
              (ZeqS_sym _ _ (qfloorZ_ext _ _ frac_hi309_eq)))).
Defined.

(* The floor split at the counterexample depth 308, parent face: the      *)
(* upper floor is the lower floor plus one.                               *)
Lemma floors308_split : ZeqS (mlo308 + 1) mhi308.
Proof.
  pose proof (qfloorZ_ext _ _ frac_lo308_eq) as H1.
  pose proof (qfloorZ_ext _ _ frac_hi308_eq) as H2.
  assert (Hshift : forall a b : Z, ZeqS a b -> ZeqS (a + 1) (b + 1)).
  { intros a b H0. pose proof (zeqS_eq _ _ H0) as E. rewrite E. apply ZeqS_refl. }
  exact (ZeqS_trans _ _ _ (Hshift _ _ H1)
           (ZeqS_trans _ _ _ leg308_split_cc (ZeqS_sym _ _ H2))).
Defined.

(* -- *)
(* Section H.  The corrected, guarded statement faces                     *)
(* -- *)

Lemma cell309_lo : QleS (mlo309#1) (piW360 * frac_lo360 309).
Proof. exact (cell_lo_of_floor (piW360 * frac_lo360 309)). Defined.

Lemma cell309_hi : QltS (piW360 * frac_hi360 309) ((mhi309+1)#1).
Proof. exact (cell_hi_of_floor (piW360 * frac_hi360 309)). Defined.

(* Guarded cell theorem: under the 309 guard, every deeper partial sum    *)
(* scaled by 16^360 lies inside the single cell [mlo309, mlo309+1) that   *)
(* the dual-floor equality of the 309 bracket certifies.                  *)
Theorem u4fix_cell : forall J : nat, (309 <= J)%nat ->
  prod (QleS (mlo309#1) (piW360 * (pi_part J - 3)))
       (QltS (piW360 * (pi_part J - 3)) ((mlo309+1)#1)).
Proof.
  intros J HJ. destruct (pi_bracket 309 J HJ) as [B1 B2].
  pose proof (cell309_lo) as CLo.
  pose proof (cell309_hi) as CHi.
  pose proof (zeqS_eq _ _ floors309_same) as E. rewrite <- E in CHi.
  split.
  - exact (QleS_trans _ _ _ CLo (scale_mono _ _ (shift3 _ _ B1))).
  - exact (QleS_ltS_trans _ _ _ (scale_mono _ _ (shift3 _ _ B2)) CHi).
Defined.

(* The corrected statement: guarded depth implies the scaled partial sum  *)
(* floors into the one certified cell. Conditional form; the guard is the *)
(* assumption.                                                            *)
Theorem u4fix_guarded : forall J : nat, (309 <= J)%nat ->
  ZeqS (qfloorZ (piW360 * (pi_part J - 3))) mlo309.
Proof.
  intros J HJ. destruct (u4fix_cell J HJ) as [A B].
  exact (qfloorZ_eq_pin _ _ A B).
Defined.

(* The anchor conjunction: width below 16^-360 and coinciding dual floors *)
(* at the minimal depth 309 (the minimality pair's positive witness).     *)
Theorem u4fix_dualfloor309 :
  prod (QltS (pi_width 309) (Qinv piW360)) (ZeqS mlo309 mhi309).
Proof. exact (pair width309_lt floors309_same). Defined.

(* Instantiation at the anchor depth itself.                              *)
Lemma u4fix_at309 : ZeqS (qfloorZ (piW360 * (pi_part 309 - 3))) mlo309.
Proof. exact (u4fix_guarded 309 (Nat.le_refl 309)). Defined.

(* -- *)
(* Section I.  Assumption audit: Print Assumptions on the main results    *)
(* -- *)

Print Assumptions piPartCC_eqS.
Print Assumptions qfloorZ_ext.
Print Assumptions leg_cc_smoke.
Print Assumptions leg309_same_cc.
Print Assumptions leg308_split_cc.
Print Assumptions width309_lt.
Print Assumptions width308_lt.
Print Assumptions width307_ge.
Print Assumptions floors309_same.
Print Assumptions floors308_split.
Print Assumptions u4fix_dualfloor309.
Print Assumptions u4fix_guarded.
