(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Import leaf_replay.

Local Open Scope N_scope.

(* ==================== the prime-power search kit ==================== *)

(* Odd-step smallest-prime-factor search: the factor 2 is handled by the
   caller. The run passes every odd d' in [d, d + 2*fuel) that fails the
   d'*d' > m exit. *)
Fixpoint fseg_spf_odd (fuel : nat) (d m : N) : N :=
  match fuel with
  | O => m
  | S f =>
      if N.ltb m (N.mul d d) then m
      else if N.eqb (N.modulo m d) 0%N then d
      else fseg_spf_odd f (N.succ (N.succ d)) m
  end.

Definition fseg_spf (m : N) : N :=
  if N.eqb (N.modulo m 2%N) 0%N then 2%N else fseg_spf_odd 158 3%N m.

(* Strip the factor l out of m; true exactly when m is a pure power of l. *)
Fixpoint fseg_strip_f (fuel : nat) (m l : N) : bool :=
  match fuel with
  | O => false
  | S f =>
      if N.eqb m 1%N then true
      else if N.eqb (N.modulo m l) 0%N then fseg_strip_f f (N.div m l) l
      else false
  end.

(* The prime-power test with fixed fuels: 158 odd steps reach 319, and
   319^2 = 101761 exceeds every m below 100000; 17 strip steps reach the
   exponent of every prime power below 100000 since 2^17 = 131072. *)
Definition fseg_ispp (m : N) : bool :=
  match m with
  | N0 => false
  | Npos _ => if N.ltb m 2%N then false
              else fseg_strip_f 17 m (fseg_spf m)
  end.

(* ==================== the boolean data scans over the pinned list ==== *)

(* the gap scan: for consecutive events (q, q'), all integers in the open
   gap (q, q') fail the prime-power test; the final gap (q_last, 100000)
   is scanned the same way. The walk checks a + 1, a + 2, ... in turn and
   stops at b; the fuel counts the steps, so the checked window is
   [a + 1, a + fuel] clipped at b. The N index travels incrementally, so
   no per-element nat-to-N conversion is paid. *)
Fixpoint fseg_gapwalk (fuel : nat) (a b : N) : bool :=
  match fuel with
  | O => true
  | S f =>
      if N.eqb (N.succ a) b then true
      else andb (negb (fseg_ispp (N.succ a))) (fseg_gapwalk f (N.succ a) b)
  end.

Definition fseg_gapscan (a b : N) : bool :=
  fseg_gapwalk (N.to_nat (N.sub b a)) a b.

Fixpoint fseg_gapwf (evs : list (N * N * N * N)) (prev : N) : bool :=
  match evs with
  | nil => fseg_gapscan prev 100000%N
  | (q, _, _, _) :: rest => andb (fseg_gapscan prev q) (fseg_gapwf rest q)
  end.

Definition fseg_gap_run : bool := fseg_gapwf events_scaled 0%N.

Lemma fseg_gap_true : fseg_gap_run = true.
Proof. vm_compute. reflexivity. Qed.

(* the ascending order of the pinned list below 100000: consecutive event
   points ascend, every event point stays below 100000 *)
Fixpoint fseg_sortedb (evs : list (N * N * N * N)) (prev : N) : bool :=
  match evs with
  | nil => true
  | (q, _, _, _) :: rest =>
      andb (andb (N.ltb prev q) (N.ltb q 100000%N)) (fseg_sortedb rest q)
  end.

Definition fseg_sorted_run : bool := fseg_sortedb events_scaled 0%N.

Lemma fseg_sorted_true : fseg_sorted_run = true.
Proof. vm_compute. reflexivity. Qed.

(* the per-event kit face: every base prime passes the primality walk,
   every event point is below Nbig and a genuine prime power of its base
   with exponent at most 20 *)
Definition fseg_wfchk (e : N * N * N * N) : bool :=
  match e with
  | (q, p, cu, cl) =>
      andb (cp89_data_primeb p)
           (andb (N.leb q cp89_data_Nbig) (cp89_data_powcheck 20 q p))
  end.

Definition fseg_wf_run : bool := forallb fseg_wfchk events_scaled.

Lemma fseg_wf_true : fseg_wf_run = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions fseg_gap_true.
Print Assumptions fseg_sorted_true.
Print Assumptions fseg_wf_true.
