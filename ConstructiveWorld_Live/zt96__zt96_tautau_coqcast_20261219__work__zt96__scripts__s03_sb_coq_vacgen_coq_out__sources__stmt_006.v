(* zt96__...__sources__stmt_006.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the 46dp witness band verdict as a Set-carried boolean face proven by computation. *)
(* Dependencies. From Stdlib Require Import ZArith QArith. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; proof by vm_compute alone. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" <this-file>.v *)
(* References. repair-triage.json row (syntax-cast class); sibling probe-input face in the same batch. *)

(* cast-face repair note: the born artifact stated the claim as an unproven
   conjunction of two Q comparisons; the same two comparisons now ride a
   boolean verdict face, which is decidable by exact rational computation.
   The numeric literals are byte-identical to the transcribed face and to the
   sibling probe-input face. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.

(* anchor numerators, byte-identical to the transcribed face *)
Definition N46 : Z := 71032053341370017275057734228103277434585821130.
Definition P46 : positive := (10 ^ 46)%positive.
(* the witness rational TAU/SIGMA; numeral literals so each # slot elaborates
   at its notation type (num : Z, den : positive) *)
Definition WIT : Q := (202657443708768877 # 28530421714662509)%Q.

(* sb_witness_46dp_band: N46/10^46 <= TAU/SIGMA < (N46+1)/10^46;
   the strict leg rides the linear-order identity x < y <-> negb (Qle_bool y x),
   since this 9.3 stdlib exposes no Qlt_bool (coqc suggestion face evidence). *)
Definition sb_witness_46dp_band_ok : bool :=
  andb (Qle_bool (N46 # P46)%Q WIT)
       (negb (Qle_bool ((N46 + 1)%Z # P46)%Q WIT)).

Theorem sb_witness_46dp_band : sb_witness_46dp_band_ok = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions sb_witness_46dp_band.
