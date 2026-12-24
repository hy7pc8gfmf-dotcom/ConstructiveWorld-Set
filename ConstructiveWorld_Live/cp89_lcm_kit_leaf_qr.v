(* Mission. cp89 supply face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.
From Stdlib Require Import List.
Require Import cp89_lcm_kit_leaf_lcm.
Require Import cp89_lcm_kit_leaf_ln.

Open Scope Q_scope.

(* ==================== the certified ln 2 bracket literals ==================== *)

Definition ln2_S40 : Q := (1017993251683865178040715701 # 1468653815862788621126860800)%Q.

Definition ln2_hi : Q := ln2_S40 + (1 # (41 * 2 ^ 40))%Q.

Definition ln2_lo : Q := ln2_S40.

(* the pin: the 40th partial sum of sum 1/(k 2^k) equals the literal *)
Lemma ln2_pin_40 : ln2_pos_partial 40 == ln2_S40.
Proof. vm_compute. reflexivity. Qed.

(* the width face: the bracket is nondegenerate *)
Lemma ln2_width : QltT ln2_lo ln2_hi.
Proof.
  unfold ln2_hi, ln2_lo, QltT. cbv.
  apply id_refl.
Qed.

(* ==================== N-level split sieve data ==================== *)

Lemma cp89_split : forall p : N, N * N * N.
Proof.
  intro p. exact (p, N.log2 p, (p - 2 ^ N.log2 p)%N).
Defined.

Definition logp_ub_data : list (N * N * N) :=
  map cp89_split (primes_upto (100000)%N).

Lemma logp_ub_data_eq : logp_ub_data = map cp89_split (primes_upto (100000)%N).
Proof. reflexivity. Qed.
