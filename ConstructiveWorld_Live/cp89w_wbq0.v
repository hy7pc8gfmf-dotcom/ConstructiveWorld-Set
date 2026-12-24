(* Mission. cp89 supply face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import ZArith NArith Arith Bool List.
Require Import certs_gen.

Local Notation pow := N.pow (only parsing).

(* per-entry N-level inequality re-checker: 34^n <= prod_n * 25^n *)
Fixpoint cp89w_wbchk (l : list (N * N)) : bool :=
  match l with
  | nil => true
  | pr :: rest =>
      match pr with
      | (n, v) => andb (N.leb (pow 34 n) (v * pow 25 n)) (cp89w_wbchk rest)
      end
  end.

Lemma cp89w_wbchk_app : forall l1 l2 : list (N * N),
  cp89w_wbchk (l1 ++ l2) = andb (cp89w_wbchk l1) (cp89w_wbchk l2).
Proof.
  induction l1 as [|[n v] t IH]; intro l2; cbn [app cp89w_wbchk].
  - reflexivity.
  - rewrite IH, andb_assoc. reflexivity.
Qed.

(* the halves are further split into quarters so each vm_compute
   re-check stays within a small peak footprint (spec 3.5 cost note) *)
Definition cp89w_e1 : list (N * N) := firstn 272 cp89_data_win_entries_a.
Definition cp89w_e2 : list (N * N) := skipn 272 cp89_data_win_entries_a.
Definition cp89w_e3 : list (N * N) := firstn 272 cp89_data_win_entries_b.
Definition cp89w_e4 : list (N * N) := skipn 272 cp89_data_win_entries_b.

Lemma cp89w_entries_a_eq : cp89_data_win_entries_a = cp89w_e1 ++ cp89w_e2.
Proof. symmetry. apply firstn_skipn. Qed.

Lemma cp89w_entries_b_eq : cp89_data_win_entries_b = cp89w_e3 ++ cp89w_e4.
Proof. symmetry. apply firstn_skipn. Qed.
