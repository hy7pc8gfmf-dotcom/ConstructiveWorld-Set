(* ========================================================================= *)
(* Module   : zzphi_e_leaf86                                                 *)
(* Mission. piu_zz_zprod_seg 1024 (512 + 1376) 16 equals 3590989 as Z: the   *)
(*   16-wide segment product over the 1024 face of zzPhi_1024 under the      *)
(*   balanced-tree factorisation, starting at index 512 + 1376.              *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_86 *)
(*   in piu_zz_tau_segtree_1024_leaf_h.v; certificate shape follows          *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf86.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set carrier for the boolean equality face. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

(* Section 2: literal carrier for the leaf value. *)
Definition piu_zz_lit_segA86 : Z := 3590989%Z.

(* Section 3: Set-carried certificate for the 16-wide segment product. *)
Lemma piu_zz_segleaf_1024_86 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 1376%nat) 16%nat)
            piu_zz_lit_segA86) true.
Proof. vm_compute. constructor. Defined.
