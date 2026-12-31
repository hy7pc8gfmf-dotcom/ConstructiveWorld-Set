(* Mission. smoke_tri: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, Lqa, PeanoNat, QArith, Qabs, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* smoke_tri.v - environment smoke face for wave-red32-035 s3 casting. *)
From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Open Scope Q_scope.

Fixpoint zfact (n : nat) : Z :=
  match n with
  | O => 1%Z
  | S m => Z.of_nat (S m) * zfact m
  end.

Lemma zfact_ge1 : forall n : nat, (1 <= zfact n)%Z.
Proof.
  induction n as [| n IH]; simpl.
  - lia.
  - apply (Z.le_trans 1%Z (1 * zfact n)%Z (Z.of_nat (S n) * zfact n)%Z).
    + rewrite Z.mul_1_l. lia.
    + apply Z.mul_le_mono_nonneg_r; lia.
Qed.

Lemma zfact_pos : forall n : nat, (0 < zfact n)%Z.
Proof.
  intros n.
  pose proof (zfact_ge1 n).
  lia.
Qed.

Lemma qabs_tri_avail : forall a b : Q, Qabs (a + b) <= Qabs a + Qabs b.
Proof.
  intros a b.
  apply Qabs_triangle.
Qed.

Lemma zpow_syntax : (16 ^ 16)%Z = 18446744073709551616%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma bigfact_spot : zfact 20 = 2432902008176640000%Z.
Proof. vm_compute. reflexivity. Qed.

Definition qof_nat (n : nat) : Q := inject_Z (Z.of_nat n).

Lemma qeq_face : forall n : nat, qof_nat (S n) == qof_nat n + (1#1).
Proof.
  intros n.
  unfold Qeq.
  simpl.
  lia.
Qed.

Lemma pospow_face : forall n : nat, (0 < Z.of_nat (2 * S n))%Z.
Proof. intros n. lia. Qed.
