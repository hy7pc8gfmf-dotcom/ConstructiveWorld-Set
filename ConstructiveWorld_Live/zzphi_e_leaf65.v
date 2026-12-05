(* ========================================================================= *)
(* Module   : zzphi_e_leaf65                                                 *)
(* Mission. The 16-wide segment product of the 1024 face of the balanced-    *)
(*   tree factorisation of zzPhi_1024, taken at start index                  *)
(*   ((512 + 1024) + 16): piu_zz_zprod_seg 1024 ((512 + 1024) + 16) 16       *)
(*   equals 3793906009, stated as a Set-carried boolean equality.            *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing (compiled Set modules); the Set identity carrier  *)
(*   S01_BaseRing; Stdlib QArith, ZArith, Arith, PArith, Lia, List.          *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_65 in piu_zz_tau_segtree_1024_leaf_f.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf65.v *)
(* ========================================================================= *)
Require S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: segment product literal for leaf 65 of 96. *)
Definition piu_zz_lit_segA65 : Z := 3793906009%Z.

(* Section 2: certificate, carried in Set through the boolean identity. *)
Lemma piu_zz_segleaf_1024_65 :
  S01_BaseRing.Id
    (Z.eqb (piu_zz_zprod_seg 1024%nat ((512%nat + 1024%nat)%nat + 16%nat) 16%nat)
           piu_zz_lit_segA65) true.
Proof. vm_compute. apply S01_BaseRing.id_refl. Defined.
