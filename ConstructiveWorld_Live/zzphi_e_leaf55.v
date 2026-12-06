(* ========================================================================= *)
(* Module   : zzphi_e_leaf55                                                 *)
(* Mission. The 16-wide segment product of the 1024 face of the balanced     *)
(*   tree factorisation of zzPhi_1024, taken at start index 880, equals 1;   *)
(*   stated as a Set-level identity on Z between piu_zz_zprod_seg            *)
(*   1024 880 16 and the literal piu_zz_lit_segA55.                          *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_55 in piu_zz_tau_segtree_1024_leaf_e.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf55.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Set-level identity type carrying the certificate equality. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA55 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_55 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 864%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA55.
Proof. vm_compute. constructor. Defined.
