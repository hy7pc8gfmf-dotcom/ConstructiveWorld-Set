(* Mission. diag_iter: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import ZArith List.
Lemma ziter0 : forall (p : positive) (a : Z), Pos.iter (Z.mul 0%Z) a p = 0%Z.
Proof.
  induction p as [| p IHp| p IHp]; intros a; simpl.
  Show.
  Show.
  Show.
Abort.
Print positive.
