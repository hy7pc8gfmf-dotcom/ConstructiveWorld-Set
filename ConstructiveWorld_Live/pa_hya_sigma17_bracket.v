(* PA-audit receipt face for hya_sigma17_bracket (house abl9 pattern).
   Mission. In-module assumption census: one Print Assumptions line per
   delivered face of the named module (84 faces); the expected verdict on
   every line is "Closed under the global context", i.e. PA Closed with zero
   axiom entries; any open assumption is a loud audit red.
   Dependencies. hya_sigma17_bracket, consumed via its registered .vo (compiled first in the
   sandbox topo order).
   References. The W4 cleaning canon (window W4); the named module's own
   header carries the campaign provenance and the liberation-state labels.
   Constructivity. No statement face of its own: zero Definition, zero
   Theorem, zero axioms; the file only audits the dependency's assumption
   state. The audit rides this receipt-level file so no PA block sits inside
   the delivered module itself.
   Build. compile after the named dependency: bare rocq compile -Q <sandbox>
   "" on this file, then read the per-face verdict lines from the log. *)

Require Import hya_sigma17_bracket.
Print Assumptions t17_row.
Print Assumptions t17_table.
Print Assumptions b17_n.
Print Assumptions b17_bl.
Print Assumptions b17_im.
Print Assumptions t17_table_len.
Print Assumptions argmax_row6.
Print Assumptions bracket_lo_num.
Print Assumptions bracket_lo_den.
Print Assumptions bracket_hi_num.
Print Assumptions bracket_hi_den.
Print Assumptions bracket_den_pos.
Print Assumptions lo_hit.
Print Assumptions hi_alive.
Print Assumptions row_edges_ok.
Print Assumptions zbl.
Print Assumptions coq_bl_d1.
Print Assumptions coq_bl_d2.
Print Assumptions coq_bl_d3.
Print Assumptions bracket_a1_log2.
Print Assumptions bracket_a2_log2.
Print Assumptions bracket_a3_log2.
Print Assumptions transcribe_anchor_row0.
Print Assumptions transcribe_anchor_row1.
Print Assumptions coq_lo_miss_d1.
Print Assumptions coq_lo_miss_d2.
Print Assumptions coq_lo_miss_d3.
Print Assumptions coq_hi_alive_d1.
Print Assumptions coq_hi_alive_d2.
Print Assumptions coq_hi_alive_d3.
Print Assumptions row0_ok_fire1.
Print Assumptions row0_ok_fire2.
Print Assumptions row0_ok_fire3.
Print Assumptions row1_ok_fire1.
Print Assumptions row1_ok_fire2.
Print Assumptions row1_ok_fire3.
Print Assumptions row2_ok_fire1.
Print Assumptions row2_ok_fire2.
Print Assumptions row2_ok_fire3.
Print Assumptions row3_ok_fire1.
Print Assumptions row3_ok_fire2.
Print Assumptions row3_ok_fire3.
Print Assumptions row4_ok_fire1.
Print Assumptions row4_ok_fire2.
Print Assumptions row4_ok_fire3.
Print Assumptions row5_ok_fire1.
Print Assumptions row5_ok_fire2.
Print Assumptions row5_ok_fire3.
Print Assumptions row6_ok_fire1.
Print Assumptions row6_ok_fire2.
Print Assumptions row6_ok_fire3.
Print Assumptions t17_hi_alive_all_fire1.
Print Assumptions t17_hi_alive_all_fire2.
Print Assumptions t17_hi_alive_all_fire3.
Print Assumptions t17_lo_flags_pattern_fire1.
Print Assumptions t17_lo_flags_pattern_fire2.
Print Assumptions t17_lo_flags_pattern_fire3.
Print Assumptions t17_lo_count_fire1.
Print Assumptions t17_lo_count_fire2.
Print Assumptions t17_lo_count_fire3.
Print Assumptions t17_im_col_zero_fire1.
Print Assumptions t17_im_col_zero_fire2.
Print Assumptions t17_im_col_zero_fire3.
Print Assumptions narrow_lo_14_4.
Print Assumptions hi14_hit.
Print Assumptions hi14_5_above.
Print Assumptions narrow_lo_reject_300_fire1.
Print Assumptions narrow_lo_reject_300_fire2.
Print Assumptions narrow_lo_reject_300_fire3.
Print Assumptions narrow_lo_reject_384_fire1.
Print Assumptions narrow_lo_reject_384_fire2.
Print Assumptions narrow_lo_reject_384_fire3.
Print Assumptions upper14_refuted_fire1.
Print Assumptions upper14_refuted_fire2.
Print Assumptions upper14_refuted_fire3.
Print Assumptions upper14_5_in_domain_below_fire1.
Print Assumptions upper14_5_in_domain_below_fire2.
Print Assumptions upper14_5_in_domain_below_fire3.
Print Assumptions nc1_lo_raise_1440_refuted.
Print Assumptions nc2_hi_drop_14_refuted.
Print Assumptions nc3_slot14_d2_kill_refuted.
Print Assumptions nc4_argmax_below_lo_refuted.
Print Assumptions b17_im_a2_zero.
Print Assumptions b17_im_a3_zero.
