(* Mission. liatest2: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Lia, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.
Lemma a41b : forall n : Z, 0 <= n mod 41 -> n mod 41 < 41 -> (n mod 41 = 0 \/ n mod 41 = 1 \/ n mod 41 = 2 \/ n mod 41 = 3 \/ n mod 41 = 4 \/ n mod 41 = 5 \/ n mod 41 = 6 \/ n mod 41 = 7 \/ n mod 41 = 8 \/ n mod 41 = 9 \/ n mod 41 = 10 \/ n mod 41 = 11 \/ n mod 41 = 12 \/ n mod 41 = 13 \/ n mod 41 = 14 \/ n mod 41 = 15 \/ n mod 41 = 16 \/ n mod 41 = 17 \/ n mod 41 = 18 \/ n mod 41 = 19 \/ n mod 41 = 20 \/ n mod 41 = 21 \/ n mod 41 = 22 \/ n mod 41 = 23 \/ n mod 41 = 24 \/ n mod 41 = 25 \/ n mod 41 = 26 \/ n mod 41 = 27 \/ n mod 41 = 28 \/ n mod 41 = 29 \/ n mod 41 = 30 \/ n mod 41 = 31 \/ n mod 41 = 32 \/ n mod 41 = 33 \/ n mod 41 = 34 \/ n mod 41 = 35 \/ n mod 41 = 36 \/ n mod 41 = 37 \/ n mod 41 = 38 \/ n mod 41 = 39 \/ n mod 41 = 40).
Proof. intros. lia. Qed.
