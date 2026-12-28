(* Mission. pilot_ln2_orbit_16 module (Zeng-side pi-normality delivery batch).
   Dependencies. the standard library.
   References. pi-norm delivery packs, batch SETCI-RSI-MINT2-PI-ZENG; the RED32-001
     pack directory itself is not present in this tree.
   Constructivity. admission-free and postulate-free; statements
     carried on Set-compatible carriers; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Pilot.    pilot_ln2_orbit_16                                              *)
(* Batch.    pi-norm pilot RED32-001 (batch SETCI-RSI-RED32-001)             *)
(* Mission.  Numeric pilot for module hya_ln2_orbit: print the exact         *)
(*           (numerator, denominator) pairs of the ln2 orbit terms           *)
(*           x_0..x_15, their Qred normal forms, and the nonnegativity       *)
(*           booleans. Fraction/BigInt only, zero floating point.            *)
(* Protocol. This pilot is compiled three times; the three stdout captures   *)
(*           must be byte-identical before any literal from here may be      *)
(*           transcribed into hya_ln2_orbit.v (the module re-derives every   *)
(*           value by vm_compute, so a wrong literal cannot pass silently).  *)
(* Build.    coqc -native-compiler no -bytecode-compiler yes                 *)
(*           -Q <live-root> "" pilot_ln2_orbit_16.v                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith List.
Import ListNotations.
Open Scope Q_scope.

(* Exact fractional part: numerator taken modulo the (positive-typed)       *)
(* denominator, denominator kept. For a nonnegative input this is the       *)
(* mathematical frac in [0,1). The condition is carried in the module.      *)
Definition qfrac (x : Q) : Q :=
  match x with
  | Qmake num den => (num mod Zpos den) # den
  end.

(* Per-step addend of the ln2 orbit: r_n = 1/n for n >= 1 (disk analog:     *)
(* ConstructiveWorld_Live/pn3_bailey_crandall.v:85-87, ln2_r n = 1/(n+1)).  *)
Definition ln2_step_term (n : nat) : Q := (1 # Pos.of_nat (S n))%Q.

(* The orbit itself: x_0 = 0, x_{S m} = frac(2 * x_m + 1/(S m)).            *)
Fixpoint ln2_orbit (n : nat) : Q :=
  match n with
  | O => 0 # 1
  | S m => qfrac ((2 # 1) * ln2_orbit m + ln2_step_term m)
  end.

(* Raw exact values, n = 0..15. *)
Eval vm_compute in
  (map (fun x => (Qnum x, Zpos (Qden x))) (map ln2_orbit (seq 0 16))).

(* Qred normal forms, n = 0..15. *)
Eval vm_compute in
  (map (fun x => (Qnum (Qred x), Zpos (Qden (Qred x))))
       (map ln2_orbit (seq 0 16))).

(* Nonnegativity booleans, n = 0..15 (expected all true). *)
Eval vm_compute in
  (map (fun n => Qle_bool 0%Q (ln2_orbit n)) (seq 0 16)).
