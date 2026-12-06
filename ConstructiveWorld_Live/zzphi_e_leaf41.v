(* ========================================================================= *)
(* Module   : zzphi_e_leaf41                                                 *)
(* Mission. The 16-wide segment product piu_zz_zprod_seg 1024                *)
(*   ((512 + 640) + 16) 16 of the zzPhi_1024 face equals 1; the Z equality   *)
(*   is carried in Set by the identity type Id, with no Prop statement.      *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_41 in piu_zz_tau_segtree_1024_leaf_d.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*   zzphi_e_leaf41.v                                                        *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.
Arguments Id {A} x _.
Arguments Id_refl {A} x.

Definition piu_zz_lit_segA41 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_41 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 640%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA41.
Proof. vm_compute. exact (Id_refl _). Defined.
