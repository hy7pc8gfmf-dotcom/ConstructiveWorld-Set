(* Extraction driver for the pn16 assembly header witness symbols.       *)
Require Import pn16_assembly_header.
From Stdlib Require Import Extraction.
Separate Extraction twinB_seed twinB_carrier tail_upper
  wpend_slot_row wpend_dieoff_chain.
