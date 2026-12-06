(* ========================================================================= *)
(* Module   : zzphi_e_leaf95                                                 *)
(* Mission. The 16-wide segment product of the balanced-tree factorisation   *)
(*   of zzPhi_1024, taken at start index ((512 + 1504) + 16), equals 2039,   *)
(*   stated as a Set-level identity between the computed product and the     *)
(*   literal piu_zz_lit_segA95.                                              *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_95 *)
(*   in piu_zz_tau_segtree_1024_leaf_h.v; certificate shape follows          *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf95.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level identity carrier for certificate statements. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

(* Section 2: literal certificate value for the segment product. *)
Definition piu_zz_lit_segA95 : Z := 2039%Z.

(* Section 3: computed 16-wide segment product of the 1024 range. *)
Definition piu_zz_segA95_value : Z :=
  piu_zz_zprod_seg 1024%nat ((512%nat + 1504%nat)%nat + 16%nat) 16%nat.

(* Section 4: certificate, computed product matches the literal. *)
Lemma piu_zz_segleaf_1024_95 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 1504%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA95.
Proof. vm_compute. apply Id_refl. Defined.
