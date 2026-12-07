(* piu_zz_tau_segtree_1024_leaf_e.v -- literal certificates for leaves 48..59
   of the balanced-tree factorisation of the 1024 face of the ZZ-2020
   constructive prime-set development.
   Mission. the twelve 16-wide segment products piu_zz_zprod_seg 1024
     (512 + 16*j) 16 for j = 48..59, spanning the index window 1280..1471,
     each pinned to its literal Z certificate; every product on this window
     equals 1, because the P_n membership test combines p^2 > 3n (p >= 56)
     with 2*(n mod p) >= p and 3*(n mod p) < 2p, and for n = 1024 < p the
     last two force p > 1536 = 3n/2, above every index tested here.
   Dependencies. piu_zz_tau_enclosure_base (piu_zz_zprod_seg),
     piu_zz_padic_clearing (Set-valued identity Bid/Bid_intro; zz_in_Pn);
     Stdlib ZArith, Arith. The upstream additive-splitting face
     (piu_zz_tau_segaddsplit) is not consumed on this certificate face and
     is not Required.
   References. certificate shape follows the literal chain of
     piu_zz_tau_enclosure_base (piu_zz_lit_lcm_512, piu_zz_lcmr_512); the
     twelve certificates feed the 95-node balanced merge
     piu_zz_tau_segtree_1024_merge.v.
   Constructivity. all twelve statement faces are carried by Set through the
     Set-valued identity Bid (piu_zz_padic_clearing, Section 0); zero Prop
     statement faces, zero axioms, zero classical logic; Prop equality
     appears only inside proof bodies (the Bid_intro bridge) and every proof
     ends in vm_compute normalisation on fully concrete pins; each lemma is
     closed Defined so the Set witness stays transparent; no Qed here.
   Build. coqc -native-compiler no -q -Q <ConstructiveWorld_Live root> ""
     piu_zz_tau_segtree_1024_leaf_e.v (single shot, this directory as
     workdir).
  *)
From Stdlib Require Import ZArith Arith.
Require Import piu_zz_padic_clearing piu_zz_tau_enclosure_base.

(* ============================================================ *)
(* Section L0: the twelve literal certificates (window 1280..1471)          *)
(* ============================================================ *)

Definition piu_zz_lit_segA48 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_48 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat) 16%nat) piu_zz_lit_segA48.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA49 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_49 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 768%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA49.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA50 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_50 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 800%nat) 16%nat) piu_zz_lit_segA50.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA51 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_51 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 800%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA51.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA52 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_52 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat) 16%nat) piu_zz_lit_segA52.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA53 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_53 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 832%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA53.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA54 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_54 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 864%nat) 16%nat) piu_zz_lit_segA54.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA55 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_55 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 864%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA55.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA56 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_56 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat) 16%nat) piu_zz_lit_segA56.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA57 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_57 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 896%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA57.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA58 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_58 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 928%nat) 16%nat) piu_zz_lit_segA58.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA59 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_59 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 928%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA59.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section A: assumption audit (the twelve certificates of this piece)      *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_48.
Print Assumptions piu_zz_segleaf_1024_49.
Print Assumptions piu_zz_segleaf_1024_50.
Print Assumptions piu_zz_segleaf_1024_51.
Print Assumptions piu_zz_segleaf_1024_52.
Print Assumptions piu_zz_segleaf_1024_53.
Print Assumptions piu_zz_segleaf_1024_54.
Print Assumptions piu_zz_segleaf_1024_55.
Print Assumptions piu_zz_segleaf_1024_56.
Print Assumptions piu_zz_segleaf_1024_57.
Print Assumptions piu_zz_segleaf_1024_58.
Print Assumptions piu_zz_segleaf_1024_59.
