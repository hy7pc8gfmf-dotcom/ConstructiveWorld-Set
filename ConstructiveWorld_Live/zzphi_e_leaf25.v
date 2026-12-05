(* ========================================================================= *)
(* Module   : zzphi_e_leaf25                                                 *)
(* Mission. The 16-wide segment product of the zzPhi_1024 face over the      *)
(*   window starting at index ((512 + 384) + 16) equals the literal          *)
(*   certificate piu_zz_lit_segA25 = 1%Z, stated as a Set-level Id on Z.     *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (which carries piu_zz_zprod_seg  *)
(*   from piu_zz_tau_enclosure_base), piu_zz_poincare_engine,                *)
(*   piu_zz_padic_clearing, S01_BaseRing (the Set-level Id carrier);         *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_25 in piu_zz_tau_segtree_1024_leaf_c; certificate   *)
(*   shape follows piu_zz_tau_enclosure_literals.                            *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

Definition piu_zz_lit_segA25 : Z := 1%Z.

(* Section 1: Set-level certificate for the 16-wide segment window. *)
Lemma piu_zz_segleaf_1024_25 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 384%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA25.
Proof. vm_compute. exact id_refl. Defined.
