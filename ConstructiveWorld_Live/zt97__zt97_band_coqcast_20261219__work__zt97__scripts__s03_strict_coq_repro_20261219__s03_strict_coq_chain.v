(* zt97__zt97_band_coqcast_20261219__work__zt97__scripts__s03_strict_coq_repro_20261219__s03_strict_coq_chain.v - return-package statement face, push61 batch. *)
(* Mission. Carry the transcribed statement face as landed; content untouched. *)
(* Dependencies. From Stdlib Require Import ZArith. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" zt97__zt97_band_coqcast_20261219__work__zt97__scripts__s03_strict_coq_repro_20261219__s03_strict_coq_chain.v *)
(* s03-strict-coq_chain.v - global strict chain Coq cross-check leg, wave zt97 prior batch.
 *
 * seat    : s03-strict-coq
 * anchors : SHARED-zt97-prior batch.md section 0 (lines 9, 10, 12), byte-located:
 *           - strict chain row   7.10186 < mu_bai < 7.1032 < band_lo < 1+sigma/tau < band_hi
 *           - mu unconditional band (7.103205334137, 7.103205334138)
 *           - floor31(1+sigma/tau) = 71032053341370017275057734228103 (ZZ2020 published)
 * form    : every strict order on rationals a/b < c/d (b,d > 0) is verified in the
 *           exact Z layer as a*d < c*b - no division, no float, no axiom, no premise,
 *           no premise. 1+sigma/tau rides its floor31 band [N31/10^31,(N31+1)/10^31),
 *           which is exactly what the floor31 anchor pins; the mu_bai segment carries
 *           boundary ordering only (value pin lives in register 07/ZB63, outside this
 *           package - registered as GAP-[ZT-97]-[s03-1], not filled here).
 * witness : chain_ok is a Set-carried boolean recomputed from the numerators, so the
 *           verdict is derived by computation, not hard-coded.
 *)
From Stdlib Require Import ZArith.

Open Scope Z_scope.

(* powers of ten, literal *)
Definition POW31 : Z := 10000000000000000000000000000000.  (* 10^31 *)
Definition POW12 : Z := 1000000000000.                     (* 10^12 *)
Definition POW4  : Z := 10000.                             (* 10^4  *)
Definition POW5  : Z := 100000.                            (* 10^5  *)

(* anchor numerators, byte-located *)
Definition N31     : Z := 71032053341370017275057734228103.  (* floor31(1+sigma/tau) *)
Definition CEIL31  : Z := 71032053341370017275057734228104.  (* N31 + 1 *)
Definition BAND_LO : Z := 7103205334137.                     (* 7.103205334137 *)
Definition BAND_HI : Z := 7103205334138.                     (* 7.103205334138 *)
Definition MU_71032  : Z := 71032.                           (* 7.1032 *)
Definition MU_710186 : Z := 710186.                          (* 7.10186 *)

(* exact strict-order checker for positive-denominator rationals *)
Definition lt_frac (a b c d : Z) : bool := (a * d) <? (c * b).

(* the global strict chain value face, recomputed end to end *)
Definition chain_ok : bool :=
  andb (lt_frac MU_710186 POW5 MU_71032 POW4)
  (andb (lt_frac MU_71032 POW4 BAND_LO POW12)
  (andb (lt_frac BAND_LO POW12 N31 POW31)
        (lt_frac CEIL31 POW31 BAND_HI POW12))).

(* segment theorems - each closes by computation alone *)
Theorem seg_boundary_710186_lt_71032 : lt_frac MU_710186 POW5 MU_71032 POW4 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem seg_71032_lt_band_lo : lt_frac MU_71032 POW4 BAND_LO POW12 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem seg_band_lo_lt_floor31 : lt_frac BAND_LO POW12 N31 POW31 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem seg_floor31ceil_lt_band_hi : lt_frac CEIL31 POW31 BAND_HI POW12 = true.
Proof. vm_compute. reflexivity. Qed.

(* the whole pinned chain in one Set-carried boolean *)
Theorem strict_chain_value_face : chain_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* zero-axiom evidence, one line per theorem, printed into the compile log *)
Print Assumptions seg_boundary_710186_lt_71032.
Print Assumptions seg_71032_lt_band_lo.
Print Assumptions seg_band_lo_lt_floor31.
Print Assumptions seg_floor31ceil_lt_band_hi.
Print Assumptions strict_chain_value_face.
