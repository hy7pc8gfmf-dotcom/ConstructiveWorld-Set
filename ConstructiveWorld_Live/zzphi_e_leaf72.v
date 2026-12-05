(* =========================================================================== *)
(* Module   : zzphi_e_leaf72                                                   *)
(* Mission. The 16-wide segment product of the balanced-tree factorisation     *)
(*   of zzPhi_1024, taken at face 1024 starting at index 512 + 1152, equals    *)
(*   the literal 2782223 in Z: piu_zz_zprod_seg 1024 (512 + 1152) 16           *)
(*   reduces to piu_zz_lit_segA72, stated as a Set-level identity.             *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,           *)
(*   piu_zz_padic_clearing; AbsLeId and S01_BaseRing for the Set identity      *)
(*   carrier Id; Stdlib QArith, ZArith, Arith, PArith, Lia, List.              *)
(* References. Statement twin of the inline certificate                        *)
(*   piu_zz_segleaf_1024_72 in piu_zz_tau_segtree_1024_leaf_g.v;               *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.                *)
(* Constructivity. All conclusions live in Set; proofs are constructive,       *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.        *)
(* Build. rocq c -native-compiler no -q -Q                                     *)
(*   D:/ComplexAnalysis/attn/_local_set_vo_93 "" zzphi_e_leaf72.v              *)
(* =========================================================================== *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import AbsLeId S01_BaseRing.

(* Section 1 : literal certificate value. *)
Definition piu_zz_lit_segA72 : Z := 2782223%Z.

(* Section 2 : machine-checked segment product identity. *)
Lemma piu_zz_segleaf_1024_72 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat) 16%nat) piu_zz_lit_segA72.
Proof. vm_compute. apply id_refl. Defined.
