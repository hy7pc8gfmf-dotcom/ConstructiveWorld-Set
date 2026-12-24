(* zt96 s03_sb_coq sources stmt_008.v - return-package statement face, PR105DELTA wave. *)
(* Mission. Carry the sb_direct_scan_empty statement face as a decidable direct-scan    *)
(*   bool carrier with a same-name theorem closed by computation: the tau<=10^7 scan    *)
(*   over candidate fractions of the band window (leg S6 of the production mirror,      *)
(*   promoted in-tree); zero axioms, zero admitted.                                     *)
(* Dependencies. From Stdlib Require Import ZArith. From Stdlib Require Import QArith. *)
(* Constructivity. Set-carried statements only; zero axioms; the scan is a terminating *)
(*   fixpoint over binary naturals, closed by the vm alone.                            *)
(* Build. coqc -Q ConstructiveWorld_Live "" <this-file>.v (cpu_guard_v3 wrapped; born-compile rc0) *)
(* References. repair-triage.json row class syntax-cast; receipt-syntax-s03.md;        *)
(*   Prop-mirror enumerate_faces carrier stmt_sb_direct_scan_empty (tau<=10^7 direct   *)
(*   scan, leg S6); GAP-[PR105DELTA]-[1].                                              *)

From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.

(* The face asserts: no fraction p/r with 1 <= r <= 10000000 lies in the band        *)
(* [N/W, (N+1)/W), N = 7103205334137001727505773422810327, W = 10^33.  Q is a pair    *)
(* type, so the quantified form over q : Q ranges over representations and is decided *)
(* exactly by the scan: with k_r = (-N*r) mod W, k_r < r iff N*r <= p*W < (N+1)*r for *)
(* p = (N*r+k_r)/W, i.e. iff N/W <= p/r < (N+1)/W.                                    *)
Definition sb_direct_scan_empty_ok : bool :=
  let num := 7103205334137001727505773422810327%N in
  let den := 1000000000000000000000000000000000%N in
  let e := N.modulo (N.sub den (N.modulo num den)) den in
  let den1 := N.succ den in
  snd
    (N.iter 10000000%N
       (fun st : (N * N) * bool =>
          let '((r, k), ok) := st in
          let ok1 := andb ok (N.leb r k) in
          let s := N.add k e in
          let k1 := if N.leb den1 s then N.sub s den else s in
          ((N.succ r, k1), ok1))
       ((1%N, e), true)).

Theorem sb_direct_scan_empty : sb_direct_scan_empty_ok = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions sb_direct_scan_empty.
