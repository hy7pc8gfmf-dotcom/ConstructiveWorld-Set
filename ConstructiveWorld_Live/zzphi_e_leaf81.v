(* ========================================================================= *)
(* Module   : zzphi_e_leaf81                                                 *)
(* Mission. The 16-wide segment product of the balanced-tree factorisation   *)
(*   of zzPhi_1024: piu_zz_zprod_seg 1024 ((512 + 1280) + 16) 16 equals      *)
(*   3301453 in Z. The equality is stated as Set-level data [Id value        *)
(*   literal] and closed by vm_compute normalisation at compile time.        *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Export chain reaching          *)
(*   piu_zz_tau_enclosure_base, home of piu_zz_zprod_seg),                   *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,  *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Statement twin of the inline certificate                     *)
(*   piu_zz_segleaf_1024_81 in piu_zz_tau_segtree_1024_leaf_g.v;            *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf81.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* ========================================================================= *)
(* Section 1. The Set-layer statement carrier. [Id x y] over a Set [A] is   *)
(* inhabited exactly when [x] and [y] are convertible, so the certificate    *)
(* below is carried as data rather than as a proposition and extracts with   *)
(* zero Obj.magic.                                                          *)
(* ========================================================================= *)
Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ========================================================================= *)
(* Section 2. The segment certificate: the 16-wide product over the 1024    *)
(* face starting at index ((512 + 1280) + 16) is the Z literal 3301453.     *)
(* ========================================================================= *)
Definition piu_zz_lit_segA81 : Z := 3301453%Z.

Lemma piu_zz_segleaf_1024_81 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 1280%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA81.
Proof. vm_compute. apply id_refl. Defined.
