(* zt96__...__sources__stmt_011.v - born-compile repair face, PR105DELTA seat D4. *)
(* Mission. Prove the born shifted-band non-membership verdict on the 33dp witness rational; the theorem statement stays byte-identical to the transcribed face. *)
(* Dependencies. From Stdlib Require Import ZArith QArith Lia. *)
(* Constructivity. Zero axioms, zero admits, zero classical faces; the refutation unfolds the Q order to a closed false Z comparison and rides Z-linear arithmetic. *)
(* Build. coqc -Q <LiveTree> "" <this-file> under cpu_guard_v3; rc0 plus Print Assumptions closed under the global context is acceptance. *)
(* References. REPAIR43 triage row s03_sb_coq_vacgen stmt_011; repaired siblings stmt_001..006 in the same Live tree; Q19 TierB-stmt source. *)

(* repair note: the born artifact stated only the unproven negation; the first
   conjunct is refuted because the witness sits in the base band, so its
   numerator times the step denominator stays strictly below the shifted one. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.
From Stdlib Require Import Lia.

Theorem sb_witness_not_in_shifted_band :
  ~ ((((7103205334137001727505773422810327 + 1) # (10 ^ 33)%positive)%Q
      <= (202657443708768877 # 28530421714662509)%Q)%Q
     /\ ((202657443708768877 # 28530421714662509)%Q
         < ((7103205334137001727505773422810327 + 2)
            # (10 ^ 33)%positive)%Q)%Q).
Proof.
  intros [H1 _].
  unfold Qle in H1.
  change (10 ^ 33)%positive
    with 1000000000000000000000000000000000%positive in H1.
  cbv [Qnum Qden] in H1.
  lia.
Qed.

Print Assumptions sb_witness_not_in_shifted_band.
