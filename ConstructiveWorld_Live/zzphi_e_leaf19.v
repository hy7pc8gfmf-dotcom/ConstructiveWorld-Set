(* ========================================================================= *)
(* Module   : zzphi_e_leaf19                                                 *)
(* Mission. Literal certificate for leaf 19 of the balanced-tree             *)
(*   factorisation of zzPhi_1024: the 16-wide segment product                *)
(*   piu_zz_zprod_seg 1024 ((512 + 288) + 16) 16 equals piu_zz_lit_segA19    *)
(*   (= 1%Z), i.e. the product of face positions 816 to 831 equals 1.        *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_19 in piu_zz_tau_segtree_1024_leaf_b; certificate   *)
(*   shape follows piu_zz_tau_enclosure_literals.                            *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf19.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA19 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_19 :
  piu_zz_zprod_seg 1024%nat ((512%nat + 288%nat)%nat + 16%nat) 16%nat
  = piu_zz_lit_segA19.
Proof. vm_compute. reflexivity. Defined.
