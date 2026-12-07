(* ========================================================================= *)
(* Module   : piu_zz_tau_segtree_1024_leaf_f                                *)
(* Mission. literal segment-product certificates for leaves 60..71 of the   *)
(*            96-leaf balanced-tree factorisation of the zzPhi_1024 face:   *)
(*            for j = 60..71 the 16-wide segment product                    *)
(*            piu_zz_zprod_seg 1024 (512 + 16*j) 16 equals its literal      *)
(*            integer piu_zz_lit_segA*; every statement is an equality      *)
(*            between one concrete Z computation and one literal, so each   *)
(*            pin extracts to a plain integer.                              *)
(* Dependencies. piu_zz_tau_enclosure_base (piu_zz_zprod_seg, backed by     *)
(*            zz_in_Pn of piu_zz_padic_clearing); Stdlib ZArith, Arith.     *)
(* References. consumed by the 95-node balanced merge                       *)
(*            piu_zz_tau_segtree_1024_merge; certificate shape follows      *)
(*            piu_zz_tau_enclosure_literals.                                *)
(* Constructivity. assumption-free, zero classical logic, zero admits;      *)
(*            all conclusions are equalities over the Set carrier Z and     *)
(*            extract as Z values. The twelve Qed closers are pure Prop     *)
(*            proof faces: vm_compute normalisation on concrete numeral     *)
(*            pins discharged by reflexivity; none enters an extraction     *)
(*            unit.                                                         *)
(* Build. rocq c -native-compiler no -q -Q <live root> ""                   *)
(*            piu_zz_tau_segtree_1024_leaf_f.v                              *)
(* ========================================================================= *)
From Stdlib Require Import ZArith.ZArith Arith.Arith.
Require Import piu_zz_tau_enclosure_base.

(* ============================================================ *)
(* Section L1: leaves 60..63 -- empty-window pins, both sides 1 *)
(* ============================================================ *)

Definition piu_zz_lit_segA60 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_60 : piu_zz_zprod_seg 1024%nat (512%nat + 960%nat) 16%nat = piu_zz_lit_segA60.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA61 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_61 : piu_zz_zprod_seg 1024%nat (512%nat + 976%nat) 16%nat = piu_zz_lit_segA61.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA62 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_62 : piu_zz_zprod_seg 1024%nat (512%nat + 992%nat) 16%nat = piu_zz_lit_segA62.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA63 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_63 : piu_zz_zprod_seg 1024%nat (512%nat + 1008%nat) 16%nat = piu_zz_lit_segA63.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(* Section L2: leaves 64..67 -- single-prime and product pins   *)
(* ============================================================ *)

Definition piu_zz_lit_segA64 : Z := 2390107%Z.
Lemma piu_zz_segleaf_1024_64 : piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat) 16%nat = piu_zz_lit_segA64.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA65 : Z := 3793906009%Z.
Lemma piu_zz_segleaf_1024_65 : piu_zz_zprod_seg 1024%nat (512%nat + 1040%nat) 16%nat = piu_zz_lit_segA65.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA66 : Z := 3926804047%Z.
Lemma piu_zz_segleaf_1024_66 : piu_zz_zprod_seg 1024%nat (512%nat + 1056%nat) 16%nat = piu_zz_lit_segA66.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA67 : Z := 1597%Z.
Lemma piu_zz_segleaf_1024_67 : piu_zz_zprod_seg 1024%nat (512%nat + 1072%nat) 16%nat = piu_zz_lit_segA67.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(* Section L3: leaves 68..71 -- larger-product pins             *)
(* ============================================================ *)

Definition piu_zz_lit_segA68 : Z := 6677249744819%Z.
Lemma piu_zz_segleaf_1024_68 : piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat) 16%nat = piu_zz_lit_segA68.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA69 : Z := 4269897173%Z.
Lemma piu_zz_segleaf_1024_69 : piu_zz_zprod_seg 1024%nat (512%nat + 1104%nat) 16%nat = piu_zz_lit_segA69.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA70 : Z := 1637%Z.
Lemma piu_zz_segleaf_1024_70 : piu_zz_zprod_seg 1024%nat (512%nat + 1120%nat) 16%nat = piu_zz_lit_segA70.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA71 : Z := 2755591%Z.
Lemma piu_zz_segleaf_1024_71 : piu_zz_zprod_seg 1024%nat (512%nat + 1136%nat) 16%nat = piu_zz_lit_segA71.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(* Section V4: assumption audit (the twelve pins of this piece) *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_60.
Print Assumptions piu_zz_segleaf_1024_61.
Print Assumptions piu_zz_segleaf_1024_62.
Print Assumptions piu_zz_segleaf_1024_63.
Print Assumptions piu_zz_segleaf_1024_64.
Print Assumptions piu_zz_segleaf_1024_65.
Print Assumptions piu_zz_segleaf_1024_66.
Print Assumptions piu_zz_segleaf_1024_67.
Print Assumptions piu_zz_segleaf_1024_68.
Print Assumptions piu_zz_segleaf_1024_69.
Print Assumptions piu_zz_segleaf_1024_70.
Print Assumptions piu_zz_segleaf_1024_71.
