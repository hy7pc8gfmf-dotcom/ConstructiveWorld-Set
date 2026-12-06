(* ========================================================================= *)
(* Module   : zzphi_e_leaf24                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 384%nat) 16%nat equals      *)
(*   piu_zz_lit_segA24 (the literal 1%Z): the 16-wide segment product of     *)
(*   the 1024 face starting at index 896, carried as a Set-sorted Id on Z.   *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin piu_zz_segleaf_1024_24 of                      *)
(*   piu_zz_tau_segtree_1024_leaf_c; certificate shape follows               *)
(*   piu_zz_tau_enclosure_literals.                                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf24.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Set-sorted identity carrier replacing statement-face equality. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA24 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_24 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat) 16%nat) piu_zz_lit_segA24.
Proof. vm_compute. constructor. Defined.
