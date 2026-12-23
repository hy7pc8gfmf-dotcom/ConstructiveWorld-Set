(* zt96__...__sources__stmt_010.v - born-compile repair face, PR105DELTA seat D4. *)
(* Mission. Prove the born minimal-witness uniqueness verdict on the 33dp band; the theorem statement stays byte-identical to the transcribed face. *)
(* Dependencies. From Stdlib Require Import ZArith QArith Lia; Q_scope closed, Z_scope opened. *)
(* Constructivity. Zero axioms, zero admits, zero classical faces; uniqueness rides the Q-to-Z sandwich, the band width being one denominator step strictly below one power unit. *)
(* Build. coqc -Q <LiveTree> "" <this-file> under cpu_guard_v3; rc0 plus Print Assumptions closed under the global context is acceptance. *)
(* References. REPAIR43 triage row s03_sb_coq_vacgen stmt_010; repaired siblings stmt_001..006 in the same Live tree; Q19 TierB-stmt source. *)

(* repair note: the born artifact stated only the unproven uniqueness; the band
   has width one denominator step, strictly below one power unit, so at most
   one integer projects into it and the two closed anchors pin it to the
   witness numerator by a three-way Z-linear dichotomy. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.
From Stdlib Require Import Lia.
(* Q_scope ships open (QArith_base line 36) and Z_scope does not; closing the
   former and opening the latter keeps the born conclusion numeral on the Z
   reading without touching the statement bytes. *)
Close Scope Q_scope.
Open Scope Z_scope.

Theorem sb_witness_min_unique :
  forall sigma : Z,
    ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q
     <= (sigma # 28530421714662509)%Q)%Q ->
    ((sigma # 28530421714662509)%Q
     < ((7103205334137001727505773422810327 + 1)
        # (10 ^ 33)%positive)%Q)%Q ->
    sigma = 202657443708768877.
Proof.
  intros sigma H1 H2.
  unfold Qle, Qlt in H1, H2.
  change (10 ^ 33)%positive
    with 1000000000000000000000000000000000%positive in H1.
  change (10 ^ 33)%positive
    with 1000000000000000000000000000000000%positive in H2.
  cbv [Qnum Qden] in H1, H2.
  assert (HL : (202657443708768876 * 1000000000000000000000000000000000 <
                7103205334137001727505773422810327 * 28530421714662509)%Z) by lia.
  destruct (Z_lt_le_dec sigma (202657443708768877:Z)) as [Hlt | Hge].
  - lia.
  - destruct (Z_lt_le_dec sigma ((202657443708768877 + 1):Z)) as [Hlt2 | Hge2].
    + assert (Heq : sigma = (202657443708768877:Z)) by lia.
      exact Heq.
    + assert (HU : ((202657443708768878:Z) * 1000000000000000000000000000000000 >
                    (7103205334137001727505773422810327 + 1) * 28530421714662509)%Z) by lia.
      lia.
Qed.

Print Assumptions sb_witness_min_unique.
