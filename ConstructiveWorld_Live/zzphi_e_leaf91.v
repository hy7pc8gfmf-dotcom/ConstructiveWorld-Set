(* ========================================================================= *)
(* Module   : zzphi_e_leaf91                                                 *)
(* Mission. The 16-wide segment product of the 1024 face starting at index   *)
(*   ((512 + 1440) + 16) equals 3904567:                                     *)
(*   piu_zz_segleaf_1024_91 : Id (Z.eqb (piu_zz_zprod_seg 1024%nat           *)
(*   ((512%nat + 1440%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA91) true,    *)
(*   with the literal carrier piu_zz_lit_segA91 := 3904567%Z.                *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (piu_zz_zprod_seg); Stdlib       *)
(*   QArith, ZArith, Arith, PArith, Lia, List.                               *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_91 in piu_zz_tau_segtree_1024_leaf_h.v.             *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf91.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.

(* Section 1 : Set-level equality carrier *)

Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

(* Section 2 : segment literal and its Set-level certificate *)

Definition piu_zz_lit_segA91 : Z := 3904567%Z.

Lemma piu_zz_segleaf_1024_91 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat ((512%nat + 1440%nat)%nat + 16%nat) 16%nat)
             piu_zz_lit_segA91) true.
Proof. vm_compute. constructor. Defined.
