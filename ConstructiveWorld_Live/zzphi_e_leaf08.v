(* ========================================================================= *)
(* Module   : zzphi_e_leaf08                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 128%nat) 16%nat equals      *)
(*   piu_zz_lit_segA8 = 174135158033%Z: the 16-wide segment product of the   *)
(*   1024 face starting at index 512 + 128, stated as a Set-level Id.        *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_08 in piu_zz_tau_segtree_1024_leaf_a.v; certificate *)
(*   shape follows piu_zz_tau_enclosure_literals.v.                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf08.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1. Set-level equality carrier and the segment literal. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA8 : Z := 174135158033%Z.

Lemma piu_zz_segleaf_1024_8 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat) 16%nat) piu_zz_lit_segA8.
Proof. vm_compute. constructor. Defined.
