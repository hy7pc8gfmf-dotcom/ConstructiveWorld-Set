(* ========================================================================= *)
(* Module   : _drv_pn1c                                                     *)
(* Mission. Assumption audit and extraction probe for pn1_top_connector:   *)
(*            one Print Assumptions line per named statement, and one       *)
(*            single-command Separate Extraction of every data-carrying    *)
(*            statement (the lemma faces are proof-only consumers).        *)
(* Dependencies. Stdlib Extraction; pn1_top_connector.                     *)
(* References. Certificate shape follows the repository leaf exemplar.     *)
(* Constructivity. Audit-only module; no new statements.                   *)
(* Build. rocq c -native-compiler no -bytecode-compiler yes -q            *)
(*            -Q <sandbox>/src "" _drv_pn1c.v (run from the extract dir).  *)
(* ========================================================================= *)
From Stdlib Require Import Extraction.
Require Import pn1_top_connector.

Print Assumptions nu_pn1_eq.
Print Assumptions nu_pn1_sentinel.
Print Assumptions run_pair_le_count.
Print Assumptions freq_face_cap.
Print Assumptions freq_face_cap_div.
Print Assumptions modulus_face_bridge.
Print Assumptions run_pair_prod_bound.
Print Assumptions run_bound_upper.
Print Assumptions run_forbidden_zone.
Print Assumptions bound_forms_equiv.
Print Assumptions cert_w16_digit_counts.
Print Assumptions cert_w16_balanced.
Print Assumptions cert_w16_in_range.
Print Assumptions cert_form1_w16.
Print Assumptions cert_form2_w16.
Print Assumptions cert_freq_cap_w16.
Print Assumptions cert_modulus_w16.
Print Assumptions cert_runs_total_w16.
Print Assumptions cert_nu_lock_w16.

(* Extraction probe: single command, all data-carrying statements. *)
Separate Extraction nu_pn1 digit_count residue_count runsp_aux runs_pairs
  max_list longest_run run_cap digits_in_range balanced_wordb w16.
