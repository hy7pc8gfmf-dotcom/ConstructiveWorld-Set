(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Import leaf_replay.
Require Import cp89c_s6_leaf_fseg_clscan.
Require Import cp89c_s6_leaf_fseg_scans.

Local Open Scope N_scope.

Lemma fseg_wf_true_b : forall e, In e cp89_data_events_scaled_b -> fseg_wfchk e = true.
Proof.
  intros e He.
  pose proof (proj1 (andb_true_iff _ _)
                (match cp89_data_events_wf_b_true in Id _ y
                 return cp89_data_events_wf_b = y with
                 | id_refl => eq_refl
                 end)) as [_ Hf].
  exact (proj1 (forallb_forall
           (fun ev => match ev with
                      | (q, p, cu, cl) =>
                          andb (cp89_data_primeb p)
                               (andb (N.leb q cp89_data_Nbig)
                                     (cp89_data_powcheck 20 q p))
                      end) cp89_data_events_scaled_b) Hf e He).
Qed.

(* the chunk cl face: every pinned cl of the stock chunk is at most 2^40
   times the certified atanh lower bracket of its base prime. The scan is
   discharged over the chunk alone, and the per-event form never converts
   a run constant against its defining scan. *)
Lemma fseg_cl_true_b : forallb cl_check cp89_data_events_scaled_b = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fseg_cl_of_b : forall e, In e cp89_data_events_scaled_b -> cl_check e = true.
Proof.
  intros e He.
  exact (proj1 (forallb_forall cl_check cp89_data_events_scaled_b)
           fseg_cl_true_b e He).
Qed.

Print Assumptions fseg_wf_true_b.
Print Assumptions fseg_cl_true_b.
Print Assumptions fseg_cl_of_b.
