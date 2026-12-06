(* ========================================================================= *)
(* Module   : zzphi_e_leaf56                                                 *)
(* Mission. The 16-wide segment product piu_zz_zprod_seg 1024%nat            *)
(*   (512%nat + 896%nat) 16%nat over the balanced-tree zzPhi_1024 face       *)
(*   equals the literal certificate piu_zz_lit_segA56 = 1%Z; the equality    *)
(*   is carried in Set as Id over Z.                                         *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (piu_zz_zprod_seg),              *)
(*   S01_BaseRing (Id), piu_zz_poincare_engine, piu_zz_padic_clearing;       *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. Statement twin piu_zz_segleaf_1024_56 in                      *)
(*   piu_zz_tau_segtree_1024_leaf_e.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: the literal certificate value. *)
Definition piu_zz_lit_segA56 : Z := 1%Z.

(* Section 2: the computed segment product, kept as a named closed term so
   the certificate proof and the runtime witness check evaluate the same
   expression. *)
Definition piu_zz_segA56_value : Z :=
  piu_zz_zprod_seg 1024%nat (512%nat + 896%nat) 16%nat.

(* Section 3: the Set-carried certificate; vm_compute normalises both sides
   to one Z numeral and the identity constructor closes the goal. *)
Lemma piu_zz_segleaf_1024_56 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat) 16%nat) piu_zz_lit_segA56.
Proof. vm_compute. constructor. Defined.
