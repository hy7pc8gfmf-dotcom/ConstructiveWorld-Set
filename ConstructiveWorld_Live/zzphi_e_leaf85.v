(* ========================================================================= *)
(* Module   : zzphi_e_leaf85                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat ((512%nat + 1344%nat)%nat + 16%nat)    *)
(*   16%nat equals 6605851859%Z: the 16-wide segment product of the          *)
(*   zzPhi_1024 balanced-tree face, leaf 85 of 96, carried in Set through    *)
(*   the boolean bridge Id (Z.eqb x y) true.                                 *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing (Set-level Id carrier);             *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_85 in piu_zz_tau_segtree_1024_leaf_h.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q D:/ComplexAnalysis/               *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live "" zzphi_e_leaf85.v        *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1 : segment literal and its Set-carried certificate. *)

Definition piu_zz_lit_segA85 : Z := 6605851859%Z.

Lemma piu_zz_segleaf_1024_85 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat ((512%nat + 1344%nat)%nat + 16%nat)
       16%nat) piu_zz_lit_segA85) true.
Proof.
  vm_compute. exact id_refl.
Defined.
