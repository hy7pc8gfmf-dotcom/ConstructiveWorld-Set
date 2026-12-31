(* Mission. micro2: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Lia, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.
Print Z.mod_same.
Check Z.mod_same.
Lemma probe1 : (Z.modulo 1681 1681 =? 0)%Z = true.
Proof. cbn. reflexivity. Qed.
Lemma probe2 : (Z.modulo 1681 1681 =? 0)%Z = true.
Proof. vm_compute. reflexivity. Qed.
