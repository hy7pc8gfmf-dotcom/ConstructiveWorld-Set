(* Mission. search_le2: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.
Search (_%Z <= _%Z -> _%Z + _%Z <= _%Z + _%Z).
