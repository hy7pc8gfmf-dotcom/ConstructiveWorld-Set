(* Mission. Computation-time check module for the pi-normality formalization:
   one Eval command evaluates cob_shot_upto 1999 of comp_orbit_bind, the
   BBP-style orbit enumeration over pinned hex-digit slots 0..1999 (pi digits
   1..2000), and prints its length, its equality with map Some
   cob_ledger_digits (the pinned digit ledger), cob_all_some of it, and the
   orbit itself. The
   module states no theorem; the honest anchor is the printed result together
   with the binding theorems of comp_orbit_bind (cob_bind_shot_64,
   cob_bind_shot_256).
   Dependencies. ZArith, List, NArith from the standard library; the local
   module comp_orbit_bind.
   References. pi-normality formalization records RED32-007..014; cleaning
   batch SETCI-RSI-ZBY58-001.
   Constructivity. admission-free and postulate-free; this file adds no
   definition and no proof, it only evaluates constructive code from
   comp_orbit_bind.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
From Stdlib Require Import ZArith List NArith.
Import ListNotations.
Open Scope Z_scope.
Require Import comp_orbit_bind.
Eval vm_compute in ((length (cob_shot_upto 1999)), (cob_list_eq_bool (cob_shot_upto 1999) (map Some cob_ledger_digits)), (cob_all_some (cob_shot_upto 1999)), (cob_shot_upto 1999)).
