(* ========================================================================= *)
(* Module   : u5c_ext                                                        *)
(* Mission. Extraction and assumption-audit driver for u5c_pr_bertrand_close *)
(*   on the nat layer: audits u5c_cprime_gen, u5c_mid_master',               *)
(*   u5c_mid_lower, u5c_master_bound, and u5c_bertrand_full; exposes         *)
(*   Set-carried extraction wrappers u5c_ext_bertrand_witness and            *)
(*   u5c_ext_bertrand_prime with its certified specification; runs           *)
(*   Separate Extraction on u5c_bertrand_full.                               *)
(* Dependencies. Stdlib (Arith.PeanoNat, Extraction); S01_BaseRing (NatLe,   *)
(*   NatLe_drop, And); abl_Pr_core_01 (pr_prime); u5c_pr_bertrand_close.     *)
(* References. ConstructiveWorld-Main module u5c_ext; Bertrand postulate     *)
(*   proof in u5c_pr_bertrand_close.                                         *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; assumption-free, zero Prop statements, no classical     *)
(*   extensions.                                                             *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" u5c_ext.v      *)
(* ========================================================================= *)

From Stdlib Require Import Arith.PeanoNat Extraction.
Require Import S01_BaseRing (NatLe, NatLe_drop, And).
Require Import abl_Pr_core_01 (pr_prime).
Require Import u5c_pr_bertrand_close.

(* Set-carried witness wrapper over u5c_bertrand_full. *)
Definition u5c_ext_bertrand_witness (n : nat) (H : NatLe 2 n) :
  { p : nat & And (NatLe (S n) p) (And (pr_prime p) (NatLe p (2 * n))) } :=
  u5c_bertrand_full n (NatLe_drop 2 n H).

(* Totalized prime-finder entry point for direct OCaml invocation. *)
Definition u5c_ext_bertrand_prime (n : nat) : nat :=
  match n with
  | O => 2
  | S O => 2
  | S (S k) =>
      projT1 (u5c_bertrand_full (S (S k))
                (le_n_S 1 (S k) (le_n_S 0 k (Nat.le_0_l k))))
  end.

(* Certified Set-carried specification of u5c_ext_bertrand_prime. *)
Theorem u5c_ext_bertrand_prime_spec : forall n : nat, NatLe 2 n ->
  And (NatLe (S n) (u5c_ext_bertrand_prime n))
      (And (pr_prime (u5c_ext_bertrand_prime n))
           (NatLe (u5c_ext_bertrand_prime n) (2 * n))).
Proof.
  intros [| [| k]] H.
  - apply False_rect. pose proof (NatLe_drop 2 0 H) as H0. inversion H0.
  - apply False_rect. pose proof (NatLe_drop 2 1 H) as H1.
    inversion H1 as [| m Hm]. inversion Hm.
  - exact (projT2 (u5c_bertrand_full (S (S k))
                     (le_n_S 1 (S k) (le_n_S 0 k (Nat.le_0_l k))))).
Defined.

Print Assumptions u5c_cprime_gen.
Print Assumptions u5c_mid_master'.
Print Assumptions u5c_mid_lower.
Print Assumptions u5c_master_bound.
Print Assumptions u5c_bertrand_full.
Print Assumptions u5c_ext_bertrand_prime_spec.

Separate Extraction u5c_bertrand_full u5c_ext_bertrand_witness
  u5c_ext_bertrand_prime u5c_ext_bertrand_prime_spec.
