(* ========================================================================= *)
(* Module   : zzphi_e_leaf51                                                 *)
(* Mission. piu_zz_zprod_seg 1024 ((512 + 800) + 16) 16 = piu_zz_lit_segA51  *)
(*   (= 1), the 16-wide segment product of the 1024 face at offset           *)
(*   ((512 + 800) + 16), carried as a Set-level identity Id on Z.            *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith, ZArith, Arith,      *)
(*   PArith, Lia, List.                                                      *)
(* References. Statement twin of piu_zz_segleaf_1024_51 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_e.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf51.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1 : literal value and the Set-level segment identity. *)

Definition piu_zz_lit_segA51 : Z := 1%Z.

Definition piu_zz_segleaf_1024_51
  : Id (piu_zz_zprod_seg 1024%nat ((512%nat + 800%nat)%nat + 16%nat) 16%nat)
      piu_zz_lit_segA51.
Proof. vm_compute. constructor. Defined.
