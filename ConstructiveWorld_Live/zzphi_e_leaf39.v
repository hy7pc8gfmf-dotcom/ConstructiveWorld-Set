(* ========================================================================= *)
(* Module   : zzphi_e_leaf39                                                 *)
(* Mission. The 16-wide segment product of the 1024 factorisation face       *)
(*   starting at index ((512 + 608) + 16) equals 1:                          *)
(*   piu_zz_zprod_seg 1024 ((512 + 608) + 16) 16 = piu_zz_lit_segA39 (= 1),  *)
(*   stated as a Set-level Z identity over the Id carrier.                   *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_ *)
(*   39 in piu_zz_tau_segtree_1024_leaf_d.v; certificate shape follows       *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf39.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level identity carrier; the statement face holds zero Prop. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA39 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_39 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 608%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA39.
Proof. vm_compute. constructor. Defined.
