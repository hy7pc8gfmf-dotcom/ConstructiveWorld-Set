(* ===================================================================== *)
(* Module   : planb4_calib_chain_host_n28                                *)
(* Mission. Two integer-sequence anchors at the window point n = 28:    *)
(*   the assembled rationals planb4_abqA 28 and planb4_abqB 28,         *)
(*   canonicalized elements of Q, have numerators - compared by the     *)
(*   decidable boolean equality Z.eqb - equal to the rows 28 of the     *)
(*   frozen integer tables planb3_g1_A and planb3_g1_B. Each proof      *)
(*   rewrites with its chain-tail literal certificate                   *)
(*   pb4cwin_abqXeq_n28 imported from the build file and closes with    *)
(*   one small integer comparison; no anchor re-runs the chain.         *)
(* Dependencies. planb4_g1_ab_def (planb4_abqA, planb4_abqB);           *)
(*   planb3_g1_calib (frozen tables planb3_g1_A, planb3_g1_B);          *)
(*   planb4_calib_chain_build_n28 (pb4cwin_abqAeq_n28,                  *)
(*   pb4cwin_abqBeq_n28, the typed reifier pb4cwin_rwQ); stdlib         *)
(*   QArith, ZArith.                                                    *)
(* References. planb4_g1_ab_def.v:157-181 (the anchor face this file    *)
(*   instantiates at n = 28); planb4_calib_chain_build_n28.v:374-406.   *)
(* Constructivity. Statement faces are decidable boolean equalities     *)
(*   (Z.eqb ... = true); the only Qed faces are these two pure Prop     *)
(*   proofs of boolean equations - justified: the compared boolean is   *)
(*   itself a Set value, so both anchors extract with the carrier       *)
(*   data; propositional equality lives only inside proof bodies,       *)
(*   entered through the explicitly typed carrier-pinned reifier        *)
(*   pb4cwin_rwQ; vm_compute confined to the two concrete value pins;   *)
(*   definitions transparent; zero axioms, zero classical logic.        *)
(* Build. rocq c -native-compiler no -q -Q <module tree root> ""        *)
(*   planb4_calib_chain_host_n28.v (Rocq 9.3.0; run in this file's      *)
(*   directory; products stay beside it; the module tree is read-only). *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n28.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n28 :
  Z.eqb (Qnum (planb4_abqA 28)) (planb3_g1_A 28) = true.
Proof.
  rewrite (pb4cwin_rwQ pb4cwin_abqAeq_n28).
  vm_compute. reflexivity.
Qed.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n28 :
  Z.eqb (Qnum (planb4_abqB 28)) (planb3_g1_B 28) = true.
Proof.
  rewrite (pb4cwin_rwQ pb4cwin_abqBeq_n28).
  vm_compute. reflexivity.
Qed.

(* Assumption audit: one line per theorem. *)
Print Assumptions pb4cwin_ab_Acal_n28.
Print Assumptions pb4cwin_ab_Bcal_n28.
