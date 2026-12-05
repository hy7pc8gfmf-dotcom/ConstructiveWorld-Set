(* ========================================================================= *)
(* Module   : zzphi_e_leaf57                                                 *)
(* Mission. The 16-wide segment product of the 1024 face of the balanced-    *)
(*   tree factorisation of zzPhi_1024, taken at index (512 + 896) + 16,      *)
(*   equals the literal 1: piu_zz_zprod_seg 1024 1424 16 = piu_zz_lit_segA57 *)
(*   holds as a Set-level Id certificate on Z.                               *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_57 *)
(*   in piu_zz_tau_segtree_1024_leaf_e; certificate shape follows            *)
(*   piu_zz_tau_enclosure_literals.                                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf57.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level equality carrier and the segment literal. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA57 : Z := 1%Z.

(* Section 2: the segment product certificate, carried by Id on Z. *)
Lemma piu_zz_segleaf_1024_57 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 896%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA57.
Proof. vm_compute. apply Id_refl. Defined.
