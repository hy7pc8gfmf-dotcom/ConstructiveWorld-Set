(* ========================================================================= *)
(* Module   : zzphi_e_leaf80                                                 *)
(* Mission. The 16-wide segment product piu_zz_zprod_seg 1024%nat            *)
(*   (512%nat + 1280%nat) 16%nat of the 1024 face of the zzPhi_1024          *)
(*   balanced-tree factorisation, taken at the segment starting at index     *)
(*   512 + 1280, equals 1801; the claim is carried as the Set-level boolean  *)
(*   identity                                                                *)
(*   Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat) 16%nat)       *)
(*   piu_zz_lit_segA80) true with piu_zz_lit_segA80 := 1801%Z.               *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate in                   *)
(*   piu_zz_tau_segtree_1024_leaf_g.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf80.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level identity carrier (no Prop face anywhere). *)
Inductive Id {A : Set} (x : A) : A -> Set := id_refl : Id x x.

(* Section 2: the leaf 80 segment literal. *)
Definition piu_zz_lit_segA80 : Z := 1801%Z.

(* Section 3: the certificate, Set-carried and transparent. *)
Definition piu_zz_segleaf_1024_80 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat) 16%nat) piu_zz_lit_segA80) true.
Proof. vm_compute. exact (id_refl true). Defined.
