(* ========================================================================= *)
(* Module   : zzphi_e_leaf12                                                 *)
(* Mission. Literal certificate for leaf 12 of 96: the 16-wide segment       *)
(*   product of the 1024 face starting at index 512 + 192 equals 1, i.e.     *)
(*   piu_zz_zprod_seg 1024 (512 + 192) 16 = piu_zz_lit_segA12, carried as    *)
(*   a Set-level identity on Z.                                              *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, piu_zz_tau_enclosure_base; Stdlib QArith,        *)
(*   ZArith, Arith, PArith, Lia, List.                                       *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_12 in piu_zz_tau_segtree_1024_leaf_b.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf12.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level identity carrier and the segment literal. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA12 : Z := 1%Z.

(* Section 2: Set-carried certificate for the 16-wide segment product. *)
Definition piu_zz_segleaf_1024_12 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat) 16%nat) piu_zz_lit_segA12.
Proof. vm_compute. constructor. Defined.
