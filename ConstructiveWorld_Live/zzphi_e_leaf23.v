(* ========================================================================= *)
(* Module   : zzphi_e_leaf23                                                 *)
(* Mission. The 16-wide segment product piu_zz_zprod_seg 1024                *)
(*   ((512 + 352) + 16) 16 of the balanced-tree factorisation of zzPhi_1024  *)
(*   equals 1, stated as a Set-level Z identity against the literal          *)
(*   piu_zz_lit_segA23.                                                      *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of piu_zz_segleaf_1024_23 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_b.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf23.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level identity carrier for Z equality. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

(* Section 2: literal certificate value of the 16-wide segment A23. *)
Definition piu_zz_lit_segA23 : Z := 1%Z.

(* Section 3: certificate carried in Set over Id, not over Prop eq. *)
Lemma piu_zz_segleaf_1024_23 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 352%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA23.
Proof. vm_compute. apply Id_refl. Defined.
