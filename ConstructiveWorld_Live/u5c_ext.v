(* ========================================================================= *)
(* Module   : u5c_ext                                                        *)
(* Mission.  Audit and extraction driver for the full-strength Bertrand      *)
(*            postulate block.  One Print Assumptions line per master        *)
(*            statement (u5c_cprime_gen, u5c_mid_master', u5c_mid_lower,     *)
(*            u5c_master_bound) plus one for the extraction unit itself      *)
(*            (u5c_bertrand_full: for every n >= 2 there is a prime p with   *)
(*            n < p <= 2n, a computable sigT witness over nat), then         *)
(*            Separate Extraction of u5c_bertrand_full.  No statements and   *)
(*            no definitions live here: pure audit and extraction commands.  *)
(* Dependencies.  u5c_pr_bertrand_close (read-only Require; supplies         *)
(*            u5c_bertrand_full and the four audited master statements;      *)
(*            itself stands on S01_BaseRing, HansonLcm, abl_Pr_core_01,      *)
(*            abl_Pr_erdos_core, abl_Pr_erdos_theta, abl_Pr_bertrand);       *)
(*            Stdlib Extraction.                                             *)
(* References.  u5c_pr_bertrand_close for the statement faces, the sigT      *)
(*            witness convention, and its own assumption-audit sections;     *)
(*            the Erdos binomial-window proof of the Bertrand postulate.     *)
(* Constructivity.  Zero statements, zero definitions, zero axioms, zero     *)
(*            gaps: every audited name must report Closed-under-the-global-  *)
(*            context.  The extraction unit is Set-carried in its home       *)
(*            module (sigT over nat with And/NatLe/pr_prime payload, ends    *)
(*            Defined); the only Prop face it carries is the stdlib order    *)
(*            premise 2 <= n, a proof argument erased at extraction       *)
(*            (stdlib-mirror form, declared here).  Qed faces live in the    *)
(*            home module as pure Prop proof bridges; none is data here.     *)
(* Build.  rocq c -native-compiler no -q -Q <Set Live root> "" u5c_ext.v     *)
(*            (this directory as workdir; the emitted OCaml files land in    *)
(*            the same directory).                                           *)
(* ========================================================================= *)

From Stdlib Require Import Extraction.
Require Import u5c_pr_bertrand_close.

(* ---- Assumption audit: one Print Assumptions line per named statement ---- *)

Print Assumptions u5c_cprime_gen.
Print Assumptions u5c_mid_master'.
Print Assumptions u5c_mid_lower.
Print Assumptions u5c_master_bound.
Print Assumptions u5c_bertrand_full.

(* ---- Extraction: the full Bertrand statement, sigT witness over nat ---- *)

Separate Extraction u5c_bertrand_full.
