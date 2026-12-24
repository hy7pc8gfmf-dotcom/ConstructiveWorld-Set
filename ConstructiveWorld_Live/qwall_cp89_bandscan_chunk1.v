(* ===================================================================== *)
(* File.         qwall_cp89_bandscan_chunk1.v                           *)
(* Mission.    The 720-point kernel certificate chunk 1 of the band    *)
(*               scan over [121, 3000], with its spec-instantiated      *)
(*               forallb face (qw_band_chunk1_true). Carries exactly   *)
(*               one vm_compute decision.                               *)
(* Source.     Lines 157-162 and 176-183 of the monolith                 *)
(*               qwall_cp89_bandscan.v (264 lines, 22 statements),      *)
(*               split into six leaves; statement faces migrate         *)
(*               verbatim; the Local marker of qw_band_chunk1_true is  *)
(*               dropped because the name crosses the close-leaf        *)
(*               boundary (mechanical file-attribution change).         *)
(* Dependencies. Stdlib PeanoNat, Arith, Lia, NArith, ZArith, List;     *)
(*               qwall_cp89_pins (leaf order only, no name used);       *)
(*               cp89_lcm_kit_leaf_lcm (lcm_upto); leaf dep             *)
(*               qwall_cp89_bandscan_kit (qw_bandscan, qw_lcm_build,    *)
(*               qw_bandscan_spec, qw_lcm_build_eq).                    *)
(* Constructivity. Pure constructive; nat and N; no Reals and no        *)
(*   classical principles; kernel-closed (Print Assumptions clean);     *)
(*   registered in order.txt (custodian: wall9 landing line).           *)
(* Build. coqc 9.3.0 with -native-compiler no -q and the -Q tree        *)
(*   mapping; rc=0 gate, vo magic 436f7121 000160bc, .vo newer than     *)
(*   source (comment-only edits since build).                           *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Arith Lia NArith ZArith.
From Stdlib Require Import List.

Require Import qwall_cp89_pins.
Require Import cp89_lcm_kit_leaf_lcm.
Require Import qwall_cp89_bandscan_kit.

Local Open Scope nat_scope.

(* the four chunk faces: one kernel decision over 720 points each,       *)
(* seeded with qw_lcm_build at the chunk start (equal to the kit fold    *)
(* value by qw_lcm_build_eq, so the spec instantiates unchanged).        *)
Local Lemma qw_band_chunk1 :
  qw_bandscan 720 121 (qw_lcm_build 484) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma qw_band_chunk1_true :
  forallb (fun j : nat => N.leb (lcm_upto (N.of_nat (4 * j)))
                                (N.pow 65 (N.of_nat j)))
          (seq 121 720) = true.
Proof.
  assert (Hs := qw_bandscan_spec 720 121 (qw_lcm_build 484) (qw_lcm_build_eq 484)).
  rewrite <- Hs. exact qw_band_chunk1.
Qed.
