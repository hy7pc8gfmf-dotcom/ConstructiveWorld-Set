(* zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the tau cast faces (value bound, sharpness, witness, anchor, lock) as landed; this repair restores the zz_scale46 literal to 10^46 so tau_lock_digits matches the source-arbitrated lock digits. *)
(* Dependencies. Require Import ZArith (stdlib). No sibling requires. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q ConstructiveWorld_Live "" <this-file>.v *)
(* References. repair-triage.json row (content-unify, line 107 wound); anchor provenance: prior zt96 shared brief lines 12 and 18 (published floor31; Stern-Brocot exhaustive tau lower bound); machine leg: prior tau bound battery, 25/25 PASS. *)

Require Import ZArith.
Open Scope Z_scope.

(* ---- anchored constants (byte-verbatim from the SHARED anchor table) *)

Definition zz_floor31 : Z := 71032053341370017275057734228103.
Definition zz_scale : Z := 10000000000000000000000000000000.
Definition zz_sigma_lo : Z := 61032053341370017275057734228103.

Definition tau_value_min : Z := 7557095634663203.
Definition tau_witness_p : Z := 46122506388059911.
Definition tau_witness_q : Z := tau_value_min.

Definition tau_anchor : Z := 28530421714662509.
Definition tau_anchor_sigma : Z := 174127021994106368.
Definition mu_locked_num : Z := tau_anchor + tau_anchor_sigma.

(* ---- computational faces (Set-carried, no Prop leakage into data) *)

Definition in_zz_bracket (p q : Z) : bool :=
  andb (zz_sigma_lo * q <=? p * zz_scale)
       (p * zz_scale <? (zz_sigma_lo + 1) * q).

Definition zz_sigma_unique (q : Z) : option Z :=
  let p0 := (zz_sigma_lo * q + (zz_scale - 1)) / zz_scale in
  if in_zz_bracket p0 q then Some p0 else None.

(* ---- T1 value-bracket hard bound: universal statement faces.
   Maturity: statement cast only - the proof engine is a
   Stern-Brocot / continued-fraction lemma chain owned by the
   compile-authorized wave; certified numerically by the battery
   (sharp minimum, 2000/2000 twin agreement). *)

Inductive tau_Id {A : Set} (x : A) : A -> Set :=
| tau_id_refl : tau_Id x x.
(* Set-sorted identity carrier, shape mirror of zt21_Id
   (zt21_hcage_narrowed.v:61-63) renamed per the mirror convention: the
   extraction face stays free of a Prop-sorted Id in Set position. *)

Definition tau_value_hard_bound_face : Set :=
  forall p q : Z,
    tau_Id (0 <? q) true ->
    tau_Id (in_zz_bracket p q) true ->
    tau_Id (tau_value_min <=? q) true.

Definition tau_value_sharpness_face : Set :=
  forall p q : Z,
    tau_Id (0 <? q) true ->
    tau_Id (q <? tau_value_min) true ->
    tau_Id (in_zz_bracket p q) false.

(* ---- T1w witness faces (computation-backed Qed today) *)

Theorem tau_witness_in_bracket :
  in_zz_bracket tau_witness_p tau_witness_q = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tau_witness_reduced :
  Z.gcd tau_witness_p tau_witness_q = 1.
Proof. vm_compute. reflexivity. Qed.

(* ---- T2 anchor admissibility faces (computation-backed Qed today) *)

Theorem tau_anchor_in_bracket :
  in_zz_bracket tau_anchor_sigma tau_anchor = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tau_anchor_reduced :
  Z.gcd tau_anchor_sigma tau_anchor = 1.
Proof. vm_compute. reflexivity. Qed.

Theorem tau_anchor_sigma_unique :
  zz_sigma_unique tau_anchor = Some tau_anchor_sigma.
Proof. vm_compute. reflexivity. Qed.

(* ---- T3 gap face: the ZB82 anchor is NOT implied by the published
   value bracket alone - an explicit smaller witness exists.
   Provenance consequence: the anchor bound needs a strictly stronger
   predicate than the ZZ2020 published 31 digits (predicate body lives
   in the ZB82 evidence pack, unreachable from this seat - loud
   registration). *)

Theorem tau_bracket_smaller_witness_exists :
  andb (andb (0 <? tau_witness_q)
             (in_zz_bracket tau_witness_p tau_witness_q))
       (tau_witness_q <? tau_anchor) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- T4 lock face (falsifiable prediction for the s06 cross-lane
   comparison): IF tau_ZZ2020 = tau_anchor THEN sigma is forced to
   tau_anchor_sigma, mu is the exact rational below, and the fractional
   digits 32..46 of mu are 277434585821130. *)

Theorem tau_lock_floor31 :
  (mu_locked_num * zz_scale) / tau_anchor = zz_floor31.
Proof. vm_compute. reflexivity. Qed.

Definition zz_scale46 : Z :=
  10000000000000000000000000000000000000000000000.
Definition mu_lock_digits_32_46 : Z := 277434585821130.

Theorem tau_lock_digits :
  ((mu_locked_num * zz_scale46) / tau_anchor) mod 1000000000000000 =
  mu_lock_digits_32_46.
Proof. vm_compute. reflexivity. Qed.
