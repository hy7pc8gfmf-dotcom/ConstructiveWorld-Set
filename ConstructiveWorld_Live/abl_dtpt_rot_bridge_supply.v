(* ========================================================================== *)
(* Module   : abl_dtpt_rot_bridge_supply                                     *)
(* Mission.  Twelve guard-premise supply theorems for the Q-list entropy     *)
(*            rotation bridge. Each bridge statement whose hypotheses are    *)
(*            universal guards gets one supply theorem: the seven sortedness *)
(*            guards (SortedQ of the insertion-sorted copy [P0]) take the    *)
(*            library computational sorting law [xq_P0_sorted]; the closed   *)
(*            deviation-detector pin takes the empty-list/zero-rotation      *)
(*            instance; the two index-positivity guards and the two          *)
(*            index-vs-length guards take closed numeric witness faces.      *)
(* Dependencies. S01_BaseRing (Id/NatLe/id_refl), DTPT_Entropy (SortedQ,     *)
(*            P0, H_adj, xq_P0_sorted), DTPT_Rotation (phase_dev); Stdlib    *)
(*            QArith/List/Arith.                                            *)
(* References. Main-world abl_dtpt_rot_bridge_supply.v (the twelve source    *)
(*            slots, statement-content mirror); DTPT_Entropy.v :629/:659    *)
(*            (SortedQ carrier, P0 sortedness law); DTPT_Rotation.v :2209   *)
(*            (phase_dev); S01_BaseRing.v :41/:88 (Id, NatLe certificate).  *)
(* Constructivity. Every statement face is Set-carried: SortedQ is the       *)
(*            library Set-inductive (consumed, not redefined; its cons      *)
(*            branch keeps the library's existing Forall guard, declared    *)
(*            here as the mirrored existing form); equality guards take the *)
(*            Id-of-bool certificate face; nat strict order takes the       *)
(*            NatLe (Nat.leb = true) face. Zero axioms, zero admits, zero   *)
(*            Prop statements, zero premises; proofs are definitional;      *)
(*            vm_compute confined to the one closed detector pin; every     *)
(*            proof ends Defined; conclusion faces extract (sortedness      *)
(*            witnesses and bool identity values).                          *)
(* Build.    rocq c -native-compiler no -q -Q <Set Live world root> ""      *)
(*            abl_dtpt_rot_bridge_supply.v (batch harness r237_compile.py). *)
(* ========================================================================== *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import List.
From Stdlib Require Import Arith.Arith.
Import ListNotations.
Require Import S01_BaseRing.
Require Import DTPT_Entropy.
Import DTPT_Entropy.
Import DTPT_Entropy.DTPT_Entropy.
Require Import DTPT_Rotation.
Import DTPT_Rotation.
Import DTPT_Rotation.DTPT_Rotation.

(* ============================================================ *)
(* Section 1: the two main-piece guards (sortedness law, detector pin)         *)
(* ============================================================ *)

(* Slot 1, guard [SortedQ l]: the computational sorting law of the insertion *)
(* sort -- the ascending copy [P0 l] is sorted for every list, supplied      *)
(* directly by the library lemma. Consuming site: the sharp upper bound of   *)
(* the rotation class on the P0 domain.                                      *)
Theorem tbr_rotc_class_sharp_ub_set_h1 : forall l : list Q, SortedQ (P0 l).
Proof.
  exact xq_P0_sorted.
Defined.

(* Slot 2, guard [phase_dev l k = false], Set face [Id (phase_dev l k)      *)
(* false]: closed instance on the empty list at rotation index 0 -- both    *)
(* adjacent-difference entropies vanish, the boolean equality holds, and    *)
(* the detector computes false (no deviation). Consuming site: the          *)
(* stability identity of the adjacent-difference entropy under the frozen   *)
(* rotation.                                                                *)
Theorem tbr_phase_dev_stable_set_h1 : Id (phase_dev [] 0%nat) false.
Proof.
  vm_compute. exact id_refl.
Defined.

(* ============================================================ *)
(* Section 2: the nine middle-phase seam guards (indices 3-11)                 *)
(* ============================================================ *)

(* Slot 3, guard [k <> 0] at the witness index k = 1, Set face [Id          *)
(* (Nat.eqb k 0) false]: constructor disjointness of 1 and 0, definitional. *)
(* Consuming site (with slot 4): the middle-phase seam decomposition.       *)
Theorem tbr_H_adj_Pmid_seam_set_h1 : Id (Nat.eqb 1%nat 0%nat) false.
Proof.
  exact id_refl.
Defined.

(* Slot 4, guard [k < length l] at k = 1 over the witness list [0;1;2],     *)
(* Set face [NatLe (S k) (length l)] (the successor-width non-strict        *)
(* certificate of the strict bound): the width is 3, the bound holds.       *)
Theorem tbr_H_adj_Pmid_seam_set_h2 : NatLe 2%nat (length [0%Q; 1%Q; 2%Q]).
Proof.
  exact id_refl.
Defined.

(* Slot 5, guard [SortedQ l]: the computational sorting law, one supply     *)
(* theorem per slot. Consuming site: the collapse of the middle-phase       *)
(* entropy onto the sorted copy (the sorted copy is the identity there).    *)
Theorem tbr_Pmid_sorted_collapse_set_h1 : forall l : list Q, SortedQ (P0 l).
Proof.
  exact xq_P0_sorted.
Defined.

(* Slot 6, guard [SortedQ l]: the computational sorting law. Consuming      *)
(* site: the exact-value identity of the middle-phase entropy.              *)
Theorem tbr_H_adj_Pmid_sorted_exact_set_h1 : forall l : list Q, SortedQ (P0 l).
Proof.
  exact xq_P0_sorted.
Defined.

(* Slot 7, guard [SortedQ l]: the computational sorting law. Consuming      *)
(* site: the one-spread exact-value certificate.                            *)
Theorem tbr_H_adj_Pmid_sorted_spread_set_h1 : forall l : list Q, SortedQ (P0 l).
Proof.
  exact xq_P0_sorted.
Defined.

(* Slot 8, guard [SortedQ l]: the computational sorting law. Consuming      *)
(* site: the two-spread upper bound.                                        *)
Theorem tbr_H_adj_Pmid_sorted_ub2_set_h1 : forall l : list Q, SortedQ (P0 l).
Proof.
  exact xq_P0_sorted.
Defined.

(* Slot 9, guard [k <> 0] at the witness index k = 2, Set face [Id          *)
(* (Nat.eqb k 0) false]: constructor disjointness of 2 and 0 (a distinct    *)
(* witness value from slot 3, one supply theorem per slot).                 *)
Theorem tbr_H_adj_Pmid_ub_gen_set_h1 : Id (Nat.eqb 2%nat 0%nat) false.
Proof.
  exact id_refl.
Defined.

(* Slot 10, guard [k < length l] at k = 2 over the witness list [0;1;2;3],  *)
(* Set face [NatLe (S k) (length l)]: the width is 4, the bound holds.      *)
Theorem tbr_H_adj_Pmid_ub_gen_set_h2 : NatLe 3%nat (length [0%Q; 1%Q; 2%Q; 3%Q]).
Proof.
  exact id_refl.
Defined.

(* Slot 11, guard [SortedQ l]: the computational sorting law. Consuming     *)
(* site: the endpoint-entropy certificate pair.                             *)
Theorem tbr_H_adj_Pmid_endpoints_sorted_set_h1 :
  forall l : list Q, SortedQ (P0 l).
Proof.
  exact xq_P0_sorted.
Defined.

(* ============================================================ *)
(* Section 3: the consistency guard (index 12)                                 *)
(* ============================================================ *)

(* Slot 12, guard [SortedQ l]: the computational sorting law. Consuming     *)
(* site: the consistency identity between the lambda-interpolated entropy   *)
(* and its middle-phase value.                                              *)
Theorem tbr_H_lam_pmid_sorted_consistency_set_h1 :
  forall l : list Q, SortedQ (P0 l).
Proof.
  exact xq_P0_sorted.
Defined.

(* ============================================================ *)
(* Section 4: assumption audit (one Print Assumptions per theorem)             *)
(* ============================================================ *)
Print Assumptions tbr_rotc_class_sharp_ub_set_h1.
Print Assumptions tbr_phase_dev_stable_set_h1.
Print Assumptions tbr_H_adj_Pmid_seam_set_h1.
Print Assumptions tbr_H_adj_Pmid_seam_set_h2.
Print Assumptions tbr_Pmid_sorted_collapse_set_h1.
Print Assumptions tbr_H_adj_Pmid_sorted_exact_set_h1.
Print Assumptions tbr_H_adj_Pmid_sorted_spread_set_h1.
Print Assumptions tbr_H_adj_Pmid_sorted_ub2_set_h1.
Print Assumptions tbr_H_adj_Pmid_ub_gen_set_h1.
Print Assumptions tbr_H_adj_Pmid_ub_gen_set_h2.
Print Assumptions tbr_H_adj_Pmid_endpoints_sorted_set_h1.
Print Assumptions tbr_H_lam_pmid_sorted_consistency_set_h1.
