(* ========================================================================= *)
(* Module   : zzphi_e_leaf70                                                 *)
(* Mission. The 16-wide segment product of the 1024 face starting at index   *)
(*   1632 equals 1637: piu_zz_zprod_seg 1024 (512 + 1120) 16 = 1637, stated  *)
(*   as a Set-level Z identity between the computed product and the literal  *)
(*   piu_zz_lit_segA70.                                                      *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of piu_zz_segleaf_1024_70 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_f.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*   zzphi_e_leaf70.v                                                        *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set carrier for equality on a Set type. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA70 : Z := 1637%Z.

(* Section 2: the 16-wide segment product certificate, Set-carried. *)
Lemma piu_zz_segleaf_1024_70 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1120%nat) 16%nat) piu_zz_lit_segA70.
Proof.
  vm_compute.
  exact (Id_refl (piu_zz_zprod_seg 1024%nat (512%nat + 1120%nat) 16%nat)).
Defined.
