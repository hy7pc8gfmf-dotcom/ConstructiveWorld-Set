(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith List.

Require Import leaf_machine.
Require Import leaf_events_e.
Require Import cp89c_s2_leaf_period.

(* The least divisor at least d of q, by a scan over the integers from   *)
(* d.  The scan stops with q when d * d exceeds q.                        *)
Fixpoint cp89_spf (fuel : nat) (d q : N) : option N :=
  match fuel with
  | O => None
  | S f =>
      if N.ltb q (d * d)
      then Some q
      else if N.eqb (N.modulo q d) 0%N
           then Some d
           else cp89_spf f (N.succ d) q
  end.

(* q with its least divisor p, when q is a power of p. *)
Definition cp89_pp_event (q : N) : option (N * N) :=
  match cp89_spf 400 2%N q with
  | Some p => if cp89_data_powcheck 20 q p then Some (q, p) else None
  | None => None
  end.

Fixpoint cp89_pps_of (l : list N) : list (N * N) :=
  match l with
  | nil => nil
  | x :: r =>
      match cp89_pp_event x with
      | Some qp => qp :: cp89_pps_of r
      | None => cp89_pps_of r
      end
  end.

(* The prime powers up to 100000 in ascending order, by the scan. *)
Definition cp89_expected_pps : list (N * N) := cp89_pps_of (cp89_seqN 99999%nat 2%N).

(* The (q, p) view of the emitted events. *)
Definition cp89_events_qp : list (N * N) :=
  map (fun e : N * N * N * N => match e with (q, p, _, _) => (q, p) end) events_scaled.

Lemma cp89_sweep_eq : cp89_expected_pps = cp89_events_qp.
Proof. vm_compute. reflexivity. Qed.
