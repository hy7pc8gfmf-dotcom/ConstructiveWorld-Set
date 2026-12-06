(* ========================================================================= *)
(* Module   : zzphi_e_leaf71                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat ((512%nat + 1120%nat)%nat + 16%nat)    *)
(*   16%nat equals piu_zz_lit_segA71, that is 2755591%Z; the equality is     *)
(*   carried as Id at Z in Set, certifying the 16-wide segment product of    *)
(*   the 1024 face of the balanced-tree factorisation of zzPhi_1024,         *)
(*   leaf 71 of 96.                                                          *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (piu_zz_zprod_seg via            *)
(*   piu_zz_tau_enclosure_base); Stdlib QArith, ZArith, Arith, PArith,       *)
(*   Lia, List.                                                              *)
(* References. Statement twin of the inline certificate                     *)
(*   piu_zz_segleaf_1024_71 in piu_zz_tau_segtree_1024_leaf_f.v;            *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.             *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf71.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.

(* Set-level equality carrier: Id x y is built by Id_refl exactly when x and
   y are convertible, so each certificate is kernel-checked at compile time. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA71 : Z := 2755591%Z.

Lemma piu_zz_segleaf_1024_71 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 1120%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA71.
Proof. vm_compute. apply Id_refl. Defined.
