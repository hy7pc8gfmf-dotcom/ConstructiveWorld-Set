(* ========================================================================= *)
(* Module   : zzphi_e_leaf69                                                 *)
(* Mission. The 16-wide segment product of the zzPhi_1024 face starting at   *)
(*   index ((512 + 1088) + 16) equals the literal 4269897173; the equality   *)
(*   is carried at the Set level by the identity type Id.                    *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia,       *)
(*   List.                                                                   *)
(* References. Statement twin piu_zz_segleaf_1024_69 in                      *)
(*   piu_zz_tau_segtree_1024_leaf_f.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <vo pool root> "" -Q <cross-run   *)
(*   vo cache> "" zzphi_e_leaf69.v                                           *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1. Set-level identity carrier and the segment literal. *)

Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA69 : Z := 4269897173%Z.

(* Section 2. Set-carried segment certificate. *)

Definition piu_zz_segleaf_1024_69 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 1088%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA69.
Proof. vm_compute. apply Id_refl. Defined.
