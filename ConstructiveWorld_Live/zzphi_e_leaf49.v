(* ========================================================================= *)
(* Module   : zzphi_e_leaf49                                                 *)
(* Mission. piu_zz_zprod_seg 1024 ((512 + 768) + 16) 16 = piu_zz_lit_segA49  *)
(*   (= 1%Z), the 16-wide segment product of the 1024 face starting at       *)
(*   index 1296, stated as the Set-level boolean equality                    *)
(*   Id (Z.eqb product piu_zz_lit_segA49) true.                              *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_49 in piu_zz_tau_segtree_1024_leaf_e.v; shape       *)
(*   follows piu_zz_tau_enclosure_literals.v.                                *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf49.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1 : Set-level equality carrier *)
Inductive Id {A : Set} (x : A) : A -> Set := id_refl : Id x x.

(* Section 2 : literal and segment certificate *)
Definition piu_zz_lit_segA49 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_49 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat ((512%nat + 768%nat)%nat + 16%nat) 16%nat)
             piu_zz_lit_segA49) true.
Proof. vm_compute. exact (id_refl true). Defined.
