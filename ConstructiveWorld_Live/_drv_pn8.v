(* ========================================================================= *)
(* Mission:        Verification driver for the glass-ceiling witness leaf:   *)
(*                 signature checks for all exported faces, Print            *)
(*                 Assumptions audits on every main face, a single-command   *)
(*                 OCaml extraction of the stream and the witness, and       *)
(*                 vm_compute pins tying the first 128 base-3 digits of the  *)
(*                 truncation of x_C to the Thue-Morse digit stream, via     *)
(*                 64-element slices to keep the evaluation footprint small. *)
(* Dependencies:   Rocq Stdlib (Extraction, List) and pn8_glass_ceiling.     *)
(* References:     Thue-Morse sequence; Cantor digit structure in base 3.    *)
(* Constructivity: Every audit must print the literal Closed verdict; the    *)
(*                 extraction must produce Obj.magic-free OCaml; the pins    *)
(*                 are closed by vm_compute followed by reflexivity.         *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" _drv_pn8.v                                        *)
(* ========================================================================= *)

From Stdlib Require Import Extraction PeanoNat NArith ZArith QArith List.
Require Import C0_SetOrderQ pn8_glass_ceiling.

Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Signature checks                                                       *)
(* ------------------------------------------------------------------------- *)

Check tm.
Check d.
Check missingDigitWitness.
Check tm01_all.
Check stream_double.
Check stream_succ_double.
Check digit02_all.
Check digit_never_one.
Check count1_zero.
Check non_simple_normal.
Check orbit_avoids_middle.
Check xc_cauchy_q3.
Check xC_QReal_cauchy.
Check xC_QReal.
Check tm_not_eventually_periodic.
Check dup_exists.
Check xC_irrational.
Check missingDigitWitness_range.
Check missingDigitWitness_next.
Check missingDigitWitness_freq_cert.

(* ------------------------------------------------------------------------- *)
(* 2. premise-freedom audits (literal Closed expected on every line)           *)
(* ------------------------------------------------------------------------- *)

Print Assumptions stream_double.
Print Assumptions stream_succ_double.
Print Assumptions digit_never_one.
Print Assumptions non_simple_normal.
Print Assumptions orbit_avoids_middle.
Print Assumptions xc_cauchy_q3.
Print Assumptions xC_QReal_cauchy.
Print Assumptions tm_not_eventually_periodic.
Print Assumptions xC_irrational.
Print Assumptions missingDigitWitness_range.
Print Assumptions missingDigitWitness_next.
Print Assumptions missingDigitWitness_freq_cert.

(* ------------------------------------------------------------------------- *)
(* 3. OCaml extraction of the stream and the witness                         *)
(* ------------------------------------------------------------------------- *)

Extraction Language OCaml.
Separate Extraction tm d missingDigitWitness.

(* ------------------------------------------------------------------------- *)
(* 4. vm_compute pins: stream values (two 64-element slices each)            *)
(* ------------------------------------------------------------------------- *)

Definition drv_tm64_a : list N :=
  map (fun k : nat => tm (N.of_nat k)) (seq 0 64).

Lemma drv_pin_tm64_a :
  drv_tm64_a =
  [0%N; 1%N; 1%N; 0%N; 1%N; 0%N; 0%N; 1%N;
   1%N; 0%N; 0%N; 1%N; 0%N; 1%N; 1%N; 0%N;
   1%N; 0%N; 0%N; 1%N; 0%N; 1%N; 1%N; 0%N;
   0%N; 1%N; 1%N; 0%N; 1%N; 0%N; 0%N; 1%N;
   1%N; 0%N; 0%N; 1%N; 0%N; 1%N; 1%N; 0%N;
   0%N; 1%N; 1%N; 0%N; 1%N; 0%N; 0%N; 1%N;
   0%N; 1%N; 1%N; 0%N; 1%N; 0%N; 0%N; 1%N;
   1%N; 0%N; 0%N; 1%N; 0%N; 1%N; 1%N; 0%N]%list.
Proof. vm_compute. reflexivity. Defined.

Definition drv_tm64_b : list N :=
  map (fun k : nat => tm (N.of_nat k)) (seq 64 64).

Lemma drv_pin_tm64_b :
  drv_tm64_b =
  [1%N; 0%N; 0%N; 1%N; 0%N; 1%N; 1%N; 0%N;
   0%N; 1%N; 1%N; 0%N; 1%N; 0%N; 0%N; 1%N;
   0%N; 1%N; 1%N; 0%N; 1%N; 0%N; 0%N; 1%N;
   1%N; 0%N; 0%N; 1%N; 0%N; 1%N; 1%N; 0%N;
   0%N; 1%N; 1%N; 0%N; 1%N; 0%N; 0%N; 1%N;
   1%N; 0%N; 0%N; 1%N; 0%N; 1%N; 1%N; 0%N;
   1%N; 0%N; 0%N; 1%N; 0%N; 1%N; 1%N; 0%N;
   0%N; 1%N; 1%N; 0%N; 1%N; 0%N; 0%N; 1%N]%list.
Proof. vm_compute. reflexivity. Defined.

Definition drv_d64_a : list N :=
  map (fun k : nat => d (N.of_nat (S k))) (seq 0 64).

Lemma drv_pin_d64_a :
  drv_d64_a =
  [2%N; 2%N; 0%N; 2%N; 0%N; 0%N; 2%N; 2%N;
   0%N; 0%N; 2%N; 0%N; 2%N; 2%N; 0%N; 2%N;
   0%N; 0%N; 2%N; 0%N; 2%N; 2%N; 0%N; 0%N;
   2%N; 2%N; 0%N; 2%N; 0%N; 0%N; 2%N; 2%N;
   0%N; 0%N; 2%N; 0%N; 2%N; 2%N; 0%N; 0%N;
   2%N; 2%N; 0%N; 2%N; 0%N; 0%N; 2%N; 0%N;
   2%N; 2%N; 0%N; 2%N; 0%N; 0%N; 2%N; 2%N;
   0%N; 0%N; 2%N; 0%N; 2%N; 2%N; 0%N; 2%N]%list.
Proof. vm_compute. reflexivity. Defined.

Definition drv_d64_b : list N :=
  map (fun k : nat => d (N.of_nat (S k))) (seq 64 64).

Lemma drv_pin_d64_b :
  drv_d64_b =
  [0%N; 0%N; 2%N; 0%N; 2%N; 2%N; 0%N; 0%N;
   2%N; 2%N; 0%N; 2%N; 0%N; 0%N; 2%N; 0%N;
   2%N; 2%N; 0%N; 2%N; 0%N; 0%N; 2%N; 2%N;
   0%N; 0%N; 2%N; 0%N; 2%N; 2%N; 0%N; 0%N;
   2%N; 2%N; 0%N; 2%N; 0%N; 0%N; 2%N; 2%N;
   0%N; 0%N; 2%N; 0%N; 2%N; 2%N; 0%N; 2%N;
   0%N; 0%N; 2%N; 0%N; 2%N; 2%N; 0%N; 0%N;
   2%N; 2%N; 0%N; 2%N; 0%N; 0%N; 2%N; 2%N]%list.
Proof. vm_compute. reflexivity. Defined.

(* ------------------------------------------------------------------------- *)
(* 5. vm_compute pins: truncation digits match the stream (two slices)       *)
(* ------------------------------------------------------------------------- *)

Definition drv_trits (K lo len : nat) : bool :=
  forallb (fun n : nat =>
            Z.eqb ((Aof K / Z.pos (p3n (K - n))) mod 3)
                 (Z.of_N (d (N.of_nat n)))) (seq lo len).

Lemma drv_pin_digits_a : drv_trits 128 1 64 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma drv_pin_digits_b : drv_trits 128 65 64 = true.
Proof. vm_compute. reflexivity. Defined.
