(* Mission. z2_period_checks module: assumption audit for the z2_period
   theorems named below, via Print Assumptions commands (Zeng-side
   pi-normality return batch, SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: z2_period.
   References. pi-norm formalization return packs, SETCI-RSI-MINT2-PI-ZENG;
     provenance: the pi-red32-002 return pack directory.
   Constructivity. this file defines no statements, proofs, or conditional
     carriers of its own; the audited names come from z2_period; admission-free
     and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
From Stdlib Require Import ZArith.
Require Import z2_period.
Print Assumptions divides_2_cases.
Print Assumptions even_divide_contra.
Print Assumptions gcd_2_odd.
Print Assumptions mod_eq_divide.
Print Assumptions divide_mod0.
Print Assumptions mod0_divide.
Print Assumptions divide_cong_mod.
Print Assumptions geom_divide.
Print Assumptions pow_pow_z.
Print Assumptions scan_i_true.
Print Assumptions scan_i_false.
Print Assumptions findrep_some.
Print Assumptions findrep_none.
Print Assumptions nodup_map_inj.
Print Assumptions findrep_cases.
Print Assumptions order_exists_coprime.
Print Assumptions findleast_none.
Print Assumptions findleast_some.
Print Assumptions findleast_cases.
Print Assumptions minimal_order_divides.
Print Assumptions stream_periodic_of_period.
Print Assumptions stream_int_gap.
Print Assumptions bbp_stream_least_period.
