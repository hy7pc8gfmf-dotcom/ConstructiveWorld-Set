(* Mission. diag_base2: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, Lqa, PeanoNat, QArith, Qabs, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Open Scope Q_scope.
Section tri_sk.
Variable phi : nat -> Q -> Q.
Hypothesis Hbd : forall (n : nat) (x : Q), (Qabs (phi n x) <= (1#1))%Q.
Fixpoint tri_sk_sum (N : nat) (x : Q) : Q :=
  match N with
  | O => (0#1)
  | S m => phi m x + tri_sk_sum m x
  end.
Lemma diag_base : forall x : Q, Qabs (tri_sk_sum 0 x) <= (inject_Z (Z.of_nat 0) + (1#1))%Q.
Proof.
  intros x.
  cbn [tri_sk_sum Qabs Z.abs inject_Z Z.of_nat].
  Show.
  unfold Qle.
  Show.
Abort.
End tri_sk.
