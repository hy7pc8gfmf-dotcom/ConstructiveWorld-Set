(* Mission. smoke_c: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import ZArith List Bool.
Open Scope Z_scope.

Definition eul (l : Z) : Z :=
  if (l mod 5 =? 0) then 0
  else let e := (Z.pow 5 ((l - 1) / 2)) mod l in
       if e =? 1 then 1 else if e =? (l - 1) then (-1) else 99.

Example c1 : eul 7 = (-1).
Proof. vm_compute. reflexivity. Qed.

Fail Check (eq_refl : eul 7 = 1).

Fail Check (eq_refl : eul 5 = 1).

Print Assumptions c1.
