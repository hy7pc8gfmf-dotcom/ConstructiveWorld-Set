(* ========================================================================= *)
(* Module   : zzphi_e_leaf63                                                 *)
(* Mission. The 16-wide segment product of the balanced-tree factorisation   *)
(*   of zzPhi_1024, taken on the 1024 face at index ((512 + 992) + 16),      *)
(*   equals the literal piu_zz_lit_segA63 = 1%Z. The statement is carried    *)
(*   in Set as                                                               *)
(*   Id (piu_zz_zprod_seg 1024%nat ((512%nat + 992%nat)%nat + 16%nat)        *)
(*        16%nat) piu_zz_lit_segA63.                                         *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_63 in piu_zz_tau_segtree_1024_leaf_f.v;            *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   -Q <rolling vo dir> "" zzphi_e_leaf63.v                                 *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level equality carrier for Z values. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

(* Section 2: literal certificate for the leaf segment product. *)
Definition piu_zz_lit_segA63 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_63 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 992%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA63.
Proof. vm_compute. apply Id_refl. Defined.
