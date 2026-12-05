(* ========================================================================= *)
(* Module   : zzphi_e_leaf83                                                 *)
(* Mission. Literal certificate for leaf 83 of 96 in the balanced-tree       *)
(*   factorisation of zzPhi_1024: the 16-wide segment product of the 1024    *)
(*   face starting at index (512 + 1312) + 16 equals the literal 1847,       *)
(*   carried as Id (Z.eqb (piu_zz_zprod_seg 1024 index 16) literal) true     *)
(*   on Z, with piu_zz_lit_segA83 := 1847.                                   *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_83 in piu_zz_tau_segtree_1024_leaf_g; certificate   *)
(*   shape follows piu_zz_tau_enclosure_literals.                            *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf83.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA83 : Z := 1847%Z.

Lemma piu_zz_segleaf_1024_83 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat ((512%nat + 1312%nat)%nat + 16%nat) 16%nat)
             piu_zz_lit_segA83)
     true.
Proof. vm_compute. constructor. Defined.
