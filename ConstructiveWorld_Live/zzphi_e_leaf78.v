(* ========================================================================= *)
(* Module   : zzphi_e_leaf78                                                 *)
(* Mission. The 16-wide segment product of the 1024 face of zzPhi_1024 at    *)
(*   start index 512 + 1248 equals 1, carried as a Set-level Z equality:     *)
(*   Id (piu_zz_zprod_seg 1024%nat (512%nat + 1248%nat) 16%nat)              *)
(*     piu_zz_lit_segA78, with piu_zz_lit_segA78 = 1%Z.                      *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of piu_zz_segleaf_1024_78 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_g.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level identity carrier for values of any Set type. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

(* Section 2: segment literal and its machine-checked product certificate. *)
Definition piu_zz_lit_segA78 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_78 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1248%nat) 16%nat) piu_zz_lit_segA78.
Proof. vm_compute. constructor. Defined.
