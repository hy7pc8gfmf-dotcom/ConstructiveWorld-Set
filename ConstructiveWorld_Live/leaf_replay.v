(* Mission. Zero-axiom closure leaf.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_events_e.


Fixpoint cp89_data_acc_replay (evs : list (N * N * N * N)) (acc_u acc_l : N)
                              : bool :=
  match evs with
  | nil => true
  | ev :: rest =>
      match ev with
      | (q, p, cu, cl) =>
          let acc_u2 := N.add acc_u cu in
          let acc_l2 := N.add acc_l cl in
          let next_q := match rest with
                        | (q2, _, _, _) :: _ => q2
                        | nil => (100000 : N)
                        end in
          let chk_u := if N.leb (114 : N) q
                       then andb (N.leb (N.mul (10000000000 : N) acc_u2)
                                        (N.mul (10383834979 : N)
                                               (N.mul q cp89_data_two40)))
                                  (N.leb (N.mul (26 : N) acc_u2)
                                         (N.mul (27 : N) (N.mul q cp89_data_two40)))
                       else true in
          let chk_l := if N.leb (227 : N) q
                       then andb (N.leb (N.mul (9617766067 : N)
                                                  (N.mul (N.pred next_q) cp89_data_two40))
                                        (N.mul (10000000000 : N) acc_l2))
                                  (N.leb (N.mul (25 : N)
                                                  (N.mul (N.pred next_q) cp89_data_two40))
                                         (N.mul (26 : N) acc_l2))
                       else true in
          andb chk_u (andb chk_l (cp89_data_acc_replay rest acc_u2 acc_l2))
      end
  end.
Definition cp89_data_acc_replay_run : bool :=
  cp89_data_acc_replay events_scaled (0 : N) (0 : N).
Lemma cp89_data_acc_replay_true : cp89_data_acc_replay_run = true.
Proof. vm_compute. reflexivity. Qed.



Print Assumptions cp89_data_acc_replay_true.

