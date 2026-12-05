(* ========================================================================= *)
(* Module   : zzphi_e_leaf33                                                 *)
(* Mission. Literal certificate for leaf 33 of 96 in the balanced-tree       *)
(*   factorisation of zzPhi_1024: the 16-wide segment product of the 1024    *)
(*   face starting at index (512 + 512) + 16 equals the literal 1, stated    *)
(*   as a Set-level Id equality on Z.                                        *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (transitively                    *)
(*   piu_zz_tau_enclosure_base for piu_zz_zprod_seg), piu_zz_poincare_engine,*)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_33 in piu_zz_tau_segtree_1024_leaf_c.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1. Set-level equality carrier and segment literal. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA33 : Z := 1%Z.

(* Section 2. Certificate: the segment product reduces to the literal. *)
Lemma piu_zz_segleaf_1024_33 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 512%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA33.
Proof. vm_compute. apply Id_refl. Defined.
