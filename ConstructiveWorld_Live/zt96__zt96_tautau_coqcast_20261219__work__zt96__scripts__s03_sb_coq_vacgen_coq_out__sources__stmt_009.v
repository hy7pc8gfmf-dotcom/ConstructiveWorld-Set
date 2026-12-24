(* zt96 s03_sb_coq sources stmt_009.v - return-package statement face, PR105DELTA wave. *)
(* Mission. Carry the sb_farey_window_unique transcription as a name-addressable
   theorem face; Farey window uniqueness closed by a complete constructive proof
   (denominator-gap argument: two distinct rationals with denominators bounded by
   28530421714662509 differ by at least 1/28530421714662509^2, which exceeds the
   window width 1/10^33, so both cannot sit in the same half-open window). *)
(* Dependencies. From Stdlib Require Import ZArith. From Stdlib Require Import QArith. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the
   universal face rides a complete proof, never boolified, never admitted. *)
(* Build. coqc -Q ConstructiveWorld_Live "" <this-file>.v (cpu_guard_v3 wrapped; born-compile rc0) *)
(* References. repair-triage.json row class syntax-cast; receipt-syntax-s03.md;
   certified sibling face scripts s03_sb_coq_probe_input.v Theorem
   sb_farey_window_unique (proof body ported verbatim from that certified face);
   GAP-[PR105DELTA]-[2]. *)

(* recast note: the preserved artifact carried the claim as a Definition with
   type Prop (a gate6 channel-1 statement face).  The statement body below is
   byte-identical to the certified Theorem sb_farey_window_unique in the sibling
   face file scripts s03_sb_coq_probe_input.v (diff-verified); the proof body is
   ported verbatim from that certified face, so the claim now rides a Theorem
   with a complete constructive proof and zero statement-content change. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.
From Stdlib Require Import Lia.

Theorem sb_farey_window_unique :
  forall q r : Q,
    ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q <= q)%Q ->
    (q < ((7103205334137001727505773422810327 + 1)
          # (10 ^ 33)%positive)%Q)%Q ->
    ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q <= r)%Q ->
    (r < ((7103205334137001727505773422810327 + 1)
          # (10 ^ 33)%positive)%Q)%Q ->
    (Z.pos (Qden q) <= 28530421714662509)%Z ->
    (Z.pos (Qden r) <= 28530421714662509)%Z ->
    q == r.
Proof.
  intros q r H1 H2 H3 H4 H5 H6.
  destruct q as [nq dq]. destruct r as [nr dr].
  change ((7103205334137001727505773422810327 * Z.pos dq
           <= nq * 1000000000000000000000000000000000)%Z) in H1.
  change ((nq * 1000000000000000000000000000000000
           < (7103205334137001727505773422810327 + 1) * Z.pos dq)%Z) in H2.
  change ((7103205334137001727505773422810327 * Z.pos dr
           <= nr * 1000000000000000000000000000000000)%Z) in H3.
  change ((nr * 1000000000000000000000000000000000
           < (7103205334137001727505773422810327 + 1) * Z.pos dr)%Z) in H4.
  change ((nq * Z.pos dr)%Z = (nr * Z.pos dq)%Z).
  destruct (Z.eq_dec (nq * Z.pos dr) (nr * Z.pos dq)) as [Heq | Hne].
  - exact Heq.
  - exfalso.
    assert (HPdq : (0 < Z.pos dq)%Z) by (destruct dq; simpl; lia).
    assert (HPdr : (0 < Z.pos dr)%Z) by (destruct dr; simpl; lia).
    assert (HT : (28530421714662509 * 28530421714662509
                  < 1000000000000000000000000000000000)%Z) by lia.
    destruct (Z_lt_le_dec (nr * Z.pos dq) (nq * Z.pos dr)) as [Hlt | Hge].
    + assert (K1 : (nq * 1000000000000000000000000000000000 * Z.pos dr
                    < (7103205334137001727505773422810327 + 1) * Z.pos dq * Z.pos dr)%Z)
        by (apply Z.mul_lt_mono_pos_r; [exact HPdr | exact H2]).
      assert (K2 : (7103205334137001727505773422810327 * Z.pos dr * Z.pos dq
                    <= nr * 1000000000000000000000000000000000 * Z.pos dq)%Z)
        by (apply Z.mul_le_mono_pos_r; [exact HPdq | exact H3]).
      assert (K3 : (nq * 1000000000000000000000000000000000 * Z.pos dr
                    < nr * 1000000000000000000000000000000000 * Z.pos dq
                    + Z.pos dq * Z.pos dr)%Z) by lia.
      assert (KS1 : (Z.pos dq * Z.pos dr
                     <= 28530421714662509 * Z.pos dr)%Z)
        by (apply Z.mul_le_mono_pos_r; [exact HPdr | exact H5]).
      assert (KS2 : (Z.pos dr * 28530421714662509
                     <= 28530421714662509 * 28530421714662509)%Z)
        by (apply Z.mul_le_mono_pos_r; [lia | exact H6]).
      assert (K6 : (Z.pos dq * Z.pos dr
                    <= 28530421714662509 * 28530421714662509)%Z) by lia.
      assert (K7 : (1 * 1000000000000000000000000000000000
                    <= (nq * Z.pos dr - nr * Z.pos dq)
                       * 1000000000000000000000000000000000)%Z)
        by (apply Z.mul_le_mono_pos_r; [lia | lia]).
      lia.
    + assert (K1 : (nr * 1000000000000000000000000000000000 * Z.pos dq
                    < (7103205334137001727505773422810327 + 1) * Z.pos dr * Z.pos dq)%Z)
        by (apply Z.mul_lt_mono_pos_r; [exact HPdq | exact H4]).
      assert (K2 : (7103205334137001727505773422810327 * Z.pos dq * Z.pos dr
                    <= nq * 1000000000000000000000000000000000 * Z.pos dr)%Z)
        by (apply Z.mul_le_mono_pos_r; [exact HPdr | exact H1]).
      assert (K3 : (nr * 1000000000000000000000000000000000 * Z.pos dq
                    < nq * 1000000000000000000000000000000000 * Z.pos dr
                    + Z.pos dq * Z.pos dr)%Z) by lia.
      assert (KS1 : (Z.pos dq * Z.pos dr
                     <= 28530421714662509 * Z.pos dr)%Z)
        by (apply Z.mul_le_mono_pos_r; [exact HPdr | exact H5]).
      assert (KS2 : (Z.pos dr * 28530421714662509
                     <= 28530421714662509 * 28530421714662509)%Z)
        by (apply Z.mul_le_mono_pos_r; [lia | exact H6]).
      assert (K6 : (Z.pos dq * Z.pos dr
                    <= 28530421714662509 * 28530421714662509)%Z) by lia.
      assert (K7 : (1 * 1000000000000000000000000000000000
                    <= (nr * Z.pos dq - nq * Z.pos dr)
                       * 1000000000000000000000000000000000)%Z)
        by (apply Z.mul_le_mono_pos_r; [lia | lia]).
      lia.
Qed.

Print Assumptions sb_farey_window_unique.
