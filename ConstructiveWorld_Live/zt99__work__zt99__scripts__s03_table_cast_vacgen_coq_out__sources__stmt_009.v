(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_009.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the product-below bound row with floor31 wired from the landed zt97 band13 table face and the tau_z, n_chk7 pins inlined; the as-cast comparison is re-encoded as the Z.ltb boolean form, identical intended claim (zt99 tfix face precedent). *)
(* Dependencies. From Stdlib Require Import ZArith. floor31 wired from the landed zt97 band13 table face; pins n_chk7, tau_z transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_009.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 v5 canonical table face return-package pins; zt97 band13 table face for floor31. *)
From Stdlib Require Import ZArith.
Require Import zt97__zt97_band_coqcast_20261219__work__zt97__scripts__s01_band_coq_band13_table.
Open Scope Z_scope.

(* value pins, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.

(* as-cast compared a Z-domain inequality with boolean true; re-encoded as the
   Z.ltb boolean form, identical intended claim (zt99 tfix face precedent). *)
Theorem t_prod_below_n :
  (Z.ltb (tau_z * floor31) (n_chk7 * 10000000000000000000000000000000))%bool = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_prod_below_n.
