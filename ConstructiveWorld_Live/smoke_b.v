(* Mission. smoke_b: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import ZArith List Bool.
Open Scope Z_scope.

Definition e5 (l : Z) : Z :=
  if (l mod 5 =? 0) then 0
  else let e := (Z.pow 5 ((l - 1) / 2)) mod l in
       if e =? 1 then 1 else if e =? (l - 1) then (-1) else 99.

Definition primes_s : list Z := 3 :: 5 :: 7 :: nil.

Example s1 : forallb (fun l => negb (l =? 5) || (e5 l =? 0)) primes_s = true.
Proof. vm_compute. reflexivity. Qed.

Example s2 : forallb (fun l => orb (negb (l =? 5)) (e5 l =? 0)) primes_s = true.
Proof. vm_compute. reflexivity. Qed.

Example s3 : e5 7 = (-1).
Proof. vm_compute. reflexivity. Qed.

Fixpoint sf (fuel : nat) (l x : Z) : bool :=
  match fuel with
  | O => false
  | S f => if (x <=? 0) then false
           else if ((x * x) mod l) =? (5 mod l) then true
           else sf f l (x - 1)
  end.

Example s4 : sf (Z.to_nat 11) 11 10 = true.
Proof. vm_compute. reflexivity. Qed.
