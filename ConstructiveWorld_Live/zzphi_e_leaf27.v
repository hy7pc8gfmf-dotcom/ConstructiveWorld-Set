(* ========================================================================= *)
(* Module   : zzphi_e_leaf27                                                *)
(* Mission. Literal certificate for leaf 27 of 96 of the balanced-tree     *)
(*            factorisation of zzPhi_1024: the 16-wide segment product of   *)
(*            the 1024 face starting at index (512 + 416) + 16 equals the   *)
(*            pinned literal 1, carried as a decidable equality between     *)
(*            concrete Z carriers:                                          *)
(*            piu_zz_zprod_seg 1024%nat ((512%nat + 416%nat)%nat + 16%nat)  *)
(*            16%nat = piu_zz_lit_segA27.                                   *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (re-exporting, through the      *)
(*            bank chain, piu_zz_tau_enclosure_base with the segment        *)
(*            product piu_zz_zprod_seg), piu_zz_poincare_engine,            *)
(*            piu_zz_padic_clearing (discretised membership zz_in_Pn);      *)
(*            Stdlib QArith/ZArith/Arith/PArith/Lia/List.                   *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_27 in piu_zz_tau_segtree_1024_leaf_c;     *)
(*            certificate shape follows the segment-product literal         *)
(*            certificates of that module.                                  *)
(* Constructivity. The statement face is a decidable equality between       *)
(*            concrete Z carriers (Set-carried, extraction-safe); the       *)
(*            proof body is vm_compute normalisation on the pinned          *)
(*            numerals closed by reflexivity; zero axioms, zero classical   *)
(*            logic, zero admits; Qed appears only on this pure Prop        *)
(*            computation bridge.                                           *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>    *)
(*            "" zzphi_e_leaf27.v (single shot).                            *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine
  piu_zz_padic_clearing.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.

Definition piu_zz_lit_segA27 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_27 : piu_zz_zprod_seg 1024%nat ((512%nat + 416%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA27.
Proof. vm_compute. reflexivity. Qed.

(* Assumption audit. *)
Print Assumptions piu_zz_segleaf_1024_27.

(* Computation spot check on the pinned segment. *)
Eval vm_compute in (piu_zz_zprod_seg 1024%nat ((512%nat + 416%nat)%nat + 16%nat) 16%nat).
