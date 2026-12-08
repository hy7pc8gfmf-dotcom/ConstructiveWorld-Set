(* ========================================================================= *)
(* Module   : zzphi_e_leaf24                                                *)
(* Mission. Literal certificate for leaf 24 of 96 of the balanced-tree      *)
(*            factorisation of zzPhi_1024: the 16-wide segment product      *)
(*            piu_zz_zprod_seg 1024%nat (512%nat + 384%nat) 16%nat equals   *)
(*            the anchor constant piu_zz_lit_segA24 = 1%Z, stated as a     *)
(*            concrete Z equality over the Set-valued segment product.     *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (re-exports the segment        *)
(*            product piu_zz_zprod_seg defined in piu_zz_tau_enclosure_base)*)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, *)
(*            ZArith, Arith, PArith, Lia, List.                             *)
(* References. Statement twin of the inline certificate                    *)
(*            piu_zz_segleaf_1024_24 in piu_zz_tau_segtree_1024_leaf_c.v;  *)
(*            segment product defined at piu_zz_tau_enclosure_base.v:1351.  *)
(* Constructivity. The only conclusion face is a concrete Z equality; the   *)
(*            proof body is vm_compute normalisation closed by reflexivity, *)
(*            so the certificate value is machine-checked at compile time.  *)
(*            Qed is used solely on this pure-Prop equality-proof face (no  *)
(*            opaque data is hidden: piu_zz_lit_segA24 is a transparent     *)
(*            Definition); zero axioms, zero classical logic, zero admits,  *)
(*            extraction-clean.                                             *)
(* Build. rocq c -native-compiler no -q -Q <live root> "" zzphi_e_leaf24.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Anchor constant: the segment product value certified below. *)
Definition piu_zz_lit_segA24 : Z := 1%Z.

(* The leaf-24 certificate: 16-wide segment product of the 1024 face
   starting at index (512%nat + 384%nat) reduces to the anchor. *)
Lemma piu_zz_segleaf_1024_24 :
  piu_zz_zprod_seg 1024%nat (512%nat + 384%nat) 16%nat = piu_zz_lit_segA24.
Proof. vm_compute. reflexivity. Qed.

(* Assumption audit. *)
Print Assumptions piu_zz_segleaf_1024_24.
