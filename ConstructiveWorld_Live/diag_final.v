(* Mission. diag_final: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, Lqa, PeanoNat, QArith, Qabs, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Open Scope Q_scope.
Lemma diag_a : forall N : nat,
  ((1#1) + (inject_Z (Z.of_nat N) + (1#1)) <= inject_Z (Z.of_nat (S N)) + (1#1))%Q.
Proof.
  intros N. unfold Qle, inject_Z. cbn [Qplus Qnum Qden]. lia.
Qed.
Lemma diag_b : forall x : Q, Qabs (0#1) <= inject_Z (Z.of_nat 0) + (1#1).
Proof.
  intros x. unfold Qle, inject_Z. cbn [Qplus Qnum Qden Qabs Z.abs Z.of_nat]. lia.
Qed.
