(* ========================================================================= *)
(* Module   : zzphi_e_leaf02                                                *)
(* Mission. Literal certificate for leaf 02 of 96 of the balanced-tree      *)
(*           factorisation of the 1024 face: the 16-wide segment product    *)
(*           piu_zz_zprod_seg 1024 544 16 over indices 544..559 equals 1,   *)
(*           pinned against the literal piu_zz_lit_segA2 = 1 through the    *)
(*           Set-carried identity [Bid Z].  Every factor is 1 because the   *)
(*           P_n membership test forces p > 1536 = 3*1024/2 whenever        *)
(*           p > n = 1024, and every index tested here lies below that.     *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (export chain down to           *)
(*           piu_zz_tau_enclosure_base :1417, home of piu_zz_zprod_seg),    *)
(*           piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46,        *)
(*           Bid_intro :55); Stdlib QArith/ZArith/Arith/PArith/Lia/List.    *)
(* References. Statement twin of the inline certificate                     *)
(*           piu_zz_segleaf_1024_02 in piu_zz_tau_segtree_1024_leaf_a.v;    *)
(*           certificate shape follows the sibling leaf chain               *)
(*           piu_zz_tau_segtree_1024_leaf_e.v (Bid-carried literal pins).   *)
(* Constructivity. The statement face is carried by Set through [Bid]       *)
(*           (Set-valued identity, piu_zz_padic_clearing Section 0); zero   *)
(*           Prop statements, zero axioms, zero admits, zero hypotheses.    *)
(*           The only Prop bridge consumed is Bid_intro (Qed in its home    *)
(*           module; mirrors the stdlib identity form). vm_compute is       *)
(*           confined to the fully concrete pin 1024/544/16; the carrier    *)
(*           lemma closes Defined so the Set witness stays transparent and  *)
(*           extraction-clean.                                              *)
(* Build. rocq c -native-compiler no -q -Q <module root> "" on this file,   *)
(*           single shot, this directory as workdir.                        *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section L0: the literal certificate for the segment window 544..559. *)

Definition piu_zz_lit_segA2 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_2 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 32%nat)%nat 16%nat)
       piu_zz_lit_segA2.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

(* Section L1: assumption audit. *)

Print Assumptions piu_zz_segleaf_1024_2.
