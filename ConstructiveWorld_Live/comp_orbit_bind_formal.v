(* Mission. comp_orbit_bind_formal module (pi-norm formalization, return batch pi-red32-002).
   Dependencies. the standard library; local: C0_DigitStream C0_EquidistNormal
   C0_SetOrderQ comp_orbit_bind pn3_bailey_crandall.
   References. pi-norm formalization records RED32-007..014 (return batch pi-red32-002).
   Constructivity. admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* comp_orbit_bind_formal.v - formal companion module of comp_orbit_bind.  *)
(*                                                                           *)
(* Why a separate file: with the QArith + C0_* + pn3_bailey_crandall       *)
(* imports present in the same file, the vm_compute evaluation of          *)
(* ((1999+12)*2 <? 2^36) exhausted the available memory, so the formal     *)
(* statements here live in their own file.  The dependency is              *)
(* one-directional: this file imports comp_orbit_bind; comp_orbit_bind     *)
(* does not import this file, and pn3_bailey_crandall is cited             *)
(* read-only here.                                                          *)
(*                                                                           *)
(* Mission.        The formal BBP orbit as a bc_orbit instance, satisfying  *)
(*                 the specified recursion x_n = frac(16*x_{n-1} + c(n))    *)
(*                 verbatim; unconditional, zero assumptions.               *)
(* Dependencies.   Rocq Stdlib (NArith, ZArith, QArith) + C0_SetOrderQ +    *)
(*                 C0_DigitStream + C0_EquidistNormal + pn3_bailey_crandall *)
(*                 (read-only .vo citation of bc_orbit / bc_orbit_succ;     *)
(*                 :92-94 carries the only concrete orbit available, the ln2 *)
(*                 analogue).                                               *)
(* Evidence.       The step lemma is a direct instance of bc_orbit_succ;    *)
(*                 its proof term is that citation alone, with no numeric   *)
(*                 computation embedded.                                    *)
(* Bound.          This file binds the BBP orbit as a bc_orbit instance; it *)
(*                 asserts no normality and assumes nothing about the       *)
(*                 development left open at pn3_bailey_crandall.v:616-618.  *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes          *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/             *)
(*                 ConstructiveWorld_Live "" comp_orbit_bind_formal.v       *)
(* ========================================================================= *)

From Stdlib Require Import NArith ZArith QArith.
Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal pn3_bailey_crandall.
Require Import comp_orbit_bind.

(* The BBP bracket terms as exact rationals; the integers p and q come
   from bbp_p and bbp_q in comp_orbit_bind.  The import direction is
   one-way: this file imports comp_orbit_bind, never the reverse. *)

Definition cob_bbp_c (n : N) : Q :=
  inject_Z (bbp_p (Z.of_N n)) / inject_Z (bbp_q (Z.of_N n)).

(* No separate formal-recursion module is present in the archive; the
   definition below is shaped so that such a recursion instantiates c
   directly. *)

Definition cob_pi_orbit (c : N -> Q) : N -> Q :=
  bc_orbit 16%N 0%Q (fun k => c (N.succ k)).

(* The formal orbit satisfies the specified recursion verbatim:
   x_(n+1) = frac(16 * x_n + c(n+1)).  Unconditional, zero assumptions.    *)

Lemma cob_pi_orbit_step : forall (c : N -> Q) (n : N),
  QeqS (cob_pi_orbit c (N.succ n))
       (Qfrac (inject_Z (Z.of_N 16%N) * cob_pi_orbit c n + c (N.succ n))).
Proof.
  intros c n. unfold cob_pi_orbit.
  exact (bc_orbit_succ 16%N 0%Q (fun k => c (N.succ k)) n).
Defined.
