(* ========================================================================= *)
(* Module   : zzphi_e_leaf44                                                 *)
(* Mission. The 16-wide segment product of the 1024 face starting at index   *)
(*   512 + 704 is piu_zz_zprod_seg 1024%nat (512%nat + 704%nat) 16%nat =     *)
(*   piu_zz_lit_segA44 = 1%Z; the certificate is carried as                  *)
(*   Id (Z.eqb product piu_zz_lit_segA44) true, a Set-level boolean          *)
(*   equality for leaf 44 of 96 in the balanced-tree factorisation of        *)
(*   zzPhi_1024.                                                             *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of piu_zz_segleaf_1024_44 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_d.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf44.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Set-layer identity carrier; all statements are expressed through it. *)
Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Definition piu_zz_lit_segA44 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_44 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat) 16%nat) piu_zz_lit_segA44) true.
Proof. vm_compute. exact (id_refl true). Defined.
