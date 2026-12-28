(* Mission. pi_norm_pilot_numeric module (Zeng-side pi-normality formalization batch
   SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: C0_SetOrderQ hya_badset_face.
   References. pi-normality formalization packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: pi-red32-001 pack of that batch.
   Constructivity. scan-clean: admission-free and postulate-free; the file
     has no definitions or theorem statements, only Compute probes; no conditional carriers.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* Numeric pilot for hya_badset_face.v: zero-float Q arithmetic, three      *)
(* runs must emit byte-identical output. Also carries the concrete          *)
(* counterexample data used to justify negative control NEG-A: the zero     *)
(* orbit point 0 carries a witness in the sample family (in_Edelta_at       *)
(* (1#4) 0%N 0%Q = true), so any unconditional-avoidance claim is false.    *)
From Stdlib Require Import Bool PArith NArith ZArith QArith List.
Require Import C0_SetOrderQ hya_badset_face.
Open Scope Q_scope.

Compute in_band 0%Q (1#4) 0%Q.
Compute in_band 0%Q (1#4) (1#4).
Compute in_band 0%Q (1#4) (7#32).
Compute (gf_hit (1#4) sample_fam 0%N).
Compute (gf_hit (1#4) sample_fam 1%N).
Compute (in_Edelta_at (1#4) 0%N 0%Q).
Compute (in_Edelta_at (1#4) 0%N (1#4)).
Compute (in_Edelta_at (1#4) 0%N (7#32)).
Compute (in_Edelta_at (1#4) 1%N (1#8)).
