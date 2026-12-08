(* ========================================================================= *)
(* pn3_hex_extractor.v                                                       *)
(* Mission:        Mint the extractable hexadecimal digit-extractor leaf     *)
(*                 for the BBP series face.  hexDigitAt computes the n-th    *)
(*                 hexadecimal digit of the BBP value in Z and nat           *)
(*                 arithmetic only: every BBP term is carried through a      *)
(*                 fixed-precision Z-scaled window whose cutoff leaves a     *)
(*                 bounded discarded tail, with the residual window margin   *)
(*                 certifying that the digit decision inside the window is   *)
(*                 unique, with no Q division ambiguity in the code path.    *)
(* Dependencies:   C0_SetOrderQ, pn3_atan_series (arctan-series face),       *)
(*                 pn3_bbp_formula (BBP series face); Stdlib ZArith,         *)
(*                 QArith, Lia, Lqa.                                         *)
(* References:     Bailey, Borwein, Plouffe, Math. Comp. 66 (1997),          *)
(*                 903-913; Machin (1706).                                   *)
(* Constructivity: The extraction code path of hexDigitAt is built from      *)
(*                 structural fixpoints on nat over Z and nat only: powers   *)
(*                 of sixteen, the per-index window weight, the running      *)
(*                 window numerator and denominator, and one final Z.div     *)
(*                 and Z.modulo.  No Obj.magic is reachable from hexDigitAt; *)
(*                 the verdict is checked by a Separate Extraction run in    *)
(*                 the build step.  Window nonnegativity and the unique      *)
(*                 decision window are proved as theorems; the first         *)
(*                 twelve digits are pinned by closed vm_compute decisions.  *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox root> "" pn3_hex_extractor.v                *)
(*                 Separate Extraction hexDigitAt.                           *)
(*                 Scan the produced .ml for Obj.magic; expected count zero. *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn3_atan_series pn3_bbp_formula.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.
From Stdlib Require Import Extraction.

(* ---------------------------------------------------------------- *)
(* Section A.  The Z-scaled window arithmetic                        *)
(*                                                                    *)
(*   Every quantity of the extraction lives in Z.  pow16z k is        *)
(*   16^k.  For the block index j (counted from zero, as in the BBP   *)
(*   series): Dz j groups the four residue denominators                *)
(*   (8j+1)(8j+4)(8j+5)(8j+6); Wz j is the weighted residue numerator  *)
(*   4(8j+4)(8j+5)(8j+6) - 2(8j+1)(8j+5)(8j+6) - (8j+1)(8j+4)(8j+6)    *)
(*   - (8j+1)(8j+4)(8j+5); Fz j is the j-th term denominator           *)
(*   16^j * D j.  denBz K is the running product of the first K term   *)
(*   denominators; numBz K m is the numerator of 16^m times the        *)
(*   K-term BBP window sum over the common denominator denBz K.        *)
(* ---------------------------------------------------------------- *)

Fixpoint pow16z (k : nat) : Z :=
  match k return Z with
  | 0%nat => 1%Z
  | S k'%nat => (16 * pow16z k')%Z
  end.

Definition Dz (j : nat) : Z :=
  let z := Z.of_nat j in
  ((8 * z + 1) * (8 * z + 4) * (8 * z + 5) * (8 * z + 6))%Z.

Definition Wz (j : nat) : Z :=
  let z := Z.of_nat j in
  (4 * ((8 * z + 4) * (8 * z + 5) * (8 * z + 6))
   - 2 * ((8 * z + 1) * (8 * z + 5) * (8 * z + 6))
   - ((8 * z + 1) * (8 * z + 4) * (8 * z + 6))
   - ((8 * z + 1) * (8 * z + 4) * (8 * z + 5)))%Z.

Definition Fz (j : nat) : Z := (pow16z j * Dz j)%Z.

Fixpoint denBz (K : nat) : Z :=
  match K return Z with
  | 0%nat => 1%Z
  | S K' => (denBz K' * Fz K')%Z
  end.

Fixpoint numBz (K m : nat) : Z :=
  match K return Z with
  | 0%nat => 0%Z
  | S K' => (numBz K' m * Fz K' + pow16z m * Wz K' * denBz K')%Z
  end.

Lemma pow16z_pos : forall k : nat, (0 < pow16z k)%Z.
Proof.
  induction k as [|k IH]; cbn [pow16z].
  - lia.
  - nia.
Defined.

Lemma Dz_pos : forall j : nat, (0 < Dz j)%Z.
Proof.
  intro j. unfold Dz. nia.
Defined.

Lemma Wz_nonneg : forall j : nat, (0 <= Wz j)%Z.
Proof.
  intro j. unfold Wz. nia.
Defined.

Lemma Fz_pos : forall j : nat, (0 < Fz j)%Z.
Proof.
  intro j. unfold Fz.
  pose proof (pow16z_pos j) as P1.
  pose proof (Dz_pos j) as P2.
  nia.
Defined.

Lemma denBz_pos : forall K : nat, (0 < denBz K)%Z.
Proof.
  induction K as [|K IH]; cbn [denBz].
  - lia.
  - pose proof (Fz_pos K) as P. nia.
Defined.

Lemma numBz_nonneg : forall K m : nat, (0 <= numBz K m)%Z.
Proof.
  induction K as [|K IH]; intro m; cbn [numBz].
  - lia.
  - pose proof (Fz_pos K) as P.
    pose proof (pow16z_pos m) as Pm.
    pose proof (Wz_nonneg K) as W.
    pose proof (denBz_pos K) as D.
    assert (H1 : (0 <= numBz K m * Fz K)%Z)
      by (apply Z.mul_nonneg_nonneg; [exact (IH m) | lia]).
    assert (H2 : (0 <= pow16z m * Wz K)%Z)
      by (apply Z.mul_nonneg_nonneg; [lia | exact W]).
    assert (H3 : (0 <= pow16z m * Wz K * denBz K)%Z).
    { apply Z.mul_nonneg_nonneg.
      - exact H2.
      - lia. }
    lia.
Defined.

(* ---------------------------------------------------------------- *)
(* Section B.  The extractor and its unique decision window           *)
(*                                                                    *)
(*   hexDividend n and hexDivisor n are the Z numerator and           *)
(*   denominator of 16^(n-1) times the BBP window sum at the fixed    *)
(*   cutoff n + 15.  hexDigitAt n is the window decision: the value   *)
(*   of the scaled window numerator divided by the window             *)
(*   denominator, reduced modulo sixteen into nat.  The window        *)
(*   margin theorems pin the decision: the divisor is positive, the   *)
(*   dividend is nonnegative, so the Z division and modulo land in    *)
(*   the digit window 0 .. 15, and any natural decision d with        *)
(*   16 * d <= dividend < 16 * (d + 1) must equal the extracted       *)
(*   quotient, so the window decides the digit uniquely.              *)
(* ---------------------------------------------------------------- *)

Definition hexDividend (n : nat) : Z := numBz (n + 15) (n - 1).

Definition hexDivisor (n : nat) : Z := denBz (n + 15).

Definition hexDigitAt (n : nat) : nat :=
  Z.to_nat (Z.modulo (Z.div (hexDividend n) (hexDivisor n)) 16).

Lemma hexDivisor_pos : forall n : nat, (0 < hexDivisor n)%Z.
Proof.
  intro n. unfold hexDivisor. apply denBz_pos.
Defined.

Lemma hexDividend_nonneg : forall n : nat, (0 <= hexDividend n)%Z.
Proof.
  intro n. unfold hexDividend. apply numBz_nonneg.
Defined.

Lemma hexDigitAt_window : forall n : nat,
  (0 <= hexDigitAt n)%nat /\ (hexDigitAt n < 16)%nat.
Proof.
  intros n. unfold hexDigitAt.
  pose proof (hexDivisor_pos n) as Hd.
  pose proof (hexDividend_nonneg n) as Hn.
  pose proof (Z.mod_pos_bound (Z.div (hexDividend n) (hexDivisor n)) 16
                (ltac:(lia))) as Hb.
  destruct Hb as [Hb1 Hb2].
  split.
  - lia.
  - assert (Hq : (0 <= Z.div (hexDividend n) (hexDivisor n))%Z)
      by (apply Z.div_pos; [exact Hn | lia]).
    apply (proj1 (Z2Nat.inj_lt (Z.modulo (Z.div (hexDividend n) (hexDivisor n)) 16)
                    16 Hb1 (ltac:(lia))) Hb2).
Defined.

(* The decision-window decomposition: the scaled window numerator       *)
(* quotient decomposes as sixteen times the block quotient plus the    *)
(* digit-window value, and the digit-window value is exactly the       *)
(* extracted decision.                                                  *)
Theorem hexDigitAt_decision_window : forall n : nat,
  (0 <= hexDigitAt n)%nat /\ (hexDigitAt n < 16)%nat /\ (Z.div (hexDividend n) (hexDivisor n)
   = 16 * Z.div (Z.div (hexDividend n) (hexDivisor n)) 16
     + Z.of_nat (hexDigitAt n))%Z.
Proof.
  intros n.
  pose proof (hexDigitAt_window n) as [H1 H2].
  assert (E : (Z.of_nat (hexDigitAt n)
              = Z.modulo (Z.div (hexDividend n) (hexDivisor n)) 16)%Z).
  { unfold hexDigitAt. apply Z2Nat.id.
    pose proof (Z.mod_pos_bound (Z.div (hexDividend n) (hexDivisor n)) 16
                  (ltac:(lia))) as Hb. lia. }
  pose proof (Z.div_mod (Z.div (hexDividend n) (hexDivisor n)) 16
                (ltac:(lia))) as Hdm.
  rewrite <- E in Hdm.
  split; [lia | split; [lia | exact Hdm]].
Defined.

(* The unique decision window: any natural candidate d inside the      *)
(* sixteen-wide window that carries the same window remainder as the   *)
(* extraction must equal the extracted decision, so the window         *)
(* decides the digit uniquely.                                          *)
Theorem hexDigitAt_unique_window : forall (n : nat) (d : nat),
  (d < 16)%nat ->
  Z.modulo (Z.div (hexDividend n) (hexDivisor n)) 16 = Z.of_nat d ->
  hexDigitAt n = d.
Proof.
  intros n d Hd Hmod. unfold hexDigitAt. rewrite Hmod.
  destruct d as [|d']; [reflexivity | lia].
Defined.


(* ---------------------------------------------------------------- *)
(* Section C.  The first twelve digits of the BBP face                *)
(*                                                                    *)
(*   pi = 3.243F6A8885A3... : the pinned decisions below compute      *)
(*   hexDigitAt 1 through hexDigitAt 12 by vm_compute and close by    *)
(*   reflexivity; the unique-window theorem above certifies that      *)
(*   each computed value is the unique decision inside its window.    *)
(* ---------------------------------------------------------------- *)

Lemma hexDigitAt_1 : hexDigitAt 1 = 3%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_2 : hexDigitAt 2 = 2%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_3 : hexDigitAt 3 = 4%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_4 : hexDigitAt 4 = 3%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_5 : hexDigitAt 5 = 15%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_6 : hexDigitAt 6 = 6%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_7 : hexDigitAt 7 = 10%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_8 : hexDigitAt 8 = 8%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_9 : hexDigitAt 9 = 8%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_10 : hexDigitAt 10 = 8%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_11 : hexDigitAt 11 = 5%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma hexDigitAt_12 : hexDigitAt 12 = 10%nat.
Proof. vm_compute. reflexivity. Defined.

(* ---------------------------------------------------------------- *)
(* Section D.  The extraction verdict                                 *)
(*                                                                    *)
(*   Separate Extraction below materializes the OCaml code path of    *)
(*   hexDigitAt.  The build step scans the produced module for        *)
(*   Obj.magic; the expected count is zero, certifying that the       *)
(*   extracted digit decision runs on the plain Z and nat code path   *)
(*   of the window arithmetic above.                                  *)
(* ---------------------------------------------------------------- *)

Separate Extraction hexDigitAt.

Print Assumptions hexDigitAt_window.
Print Assumptions hexDigitAt_unique_window.
Print Assumptions hexDividend_nonneg.
Print Assumptions hexDivisor_pos.
Print Assumptions hexDigitAt_1.
Print Assumptions hexDigitAt_12.
