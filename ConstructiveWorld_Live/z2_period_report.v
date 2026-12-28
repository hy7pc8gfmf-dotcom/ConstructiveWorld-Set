(* Mission. z2_period_report module (Zeng-side pi-normality formalization batch).
   Dependencies. the standard library; local modules: z2_period z2_period_battery.
   References. pi-normality evidence packs (SETCI-RSI-MINT2-PI-ZENG);
     provenance: the pi-red32-002 evidence package.
   Constructivity. scan-clean: admission-free and postulate-free; the file
     defines no statements of its own and evaluates closed terms only.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
From Stdlib Require Import ZArith List.
Require Import z2_period z2_period_battery.
Open Scope Z_scope.
Import ListNotations.
(* Numeric report: least order of 2 mod D for the odd battery entries, *)
(* the battery validity flag, and the negative controls. Each command  *)
(* evaluates a closed term, so the printed output is deterministic.    *)
Eval vm_compute in ord_table.
Eval vm_compute in battery_ok.
Eval vm_compute in (findleast 4 4, findleast 6 6, periodb 4 4, periodb 6 6).
Eval vm_compute in (stream_ok 7 1 2 12, stream_ok 31 1 4 20, stream_ok 5 1 3 16).
