(* ========================================================================= *)
(* Module   : zzphi_e_leaf90                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 1440%nat) 16%nat is         *)
(*   witnessed equal to piu_zz_lit_segA90 (= 1%Z): the 16-wide segment       *)
(*   product of the 1024 face starting at index 512 + 1440, carried as a     *)
(*   Set-level Z equality via the Id carrier.                                *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_90 *)
(*   in piu_zz_tau_segtree_1024_leaf_h.v; certificate shape follows          *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf90.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level equality carrier for Z certificates. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA90 : Z := 1%Z.

(* Section 2: Set-level certificate for the leaf 90 segment product. *)
Lemma piu_zz_segleaf_1024_90 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1440%nat) 16%nat) piu_zz_lit_segA90.
Proof. vm_compute. exact (Id_refl 1%Z). Defined.
