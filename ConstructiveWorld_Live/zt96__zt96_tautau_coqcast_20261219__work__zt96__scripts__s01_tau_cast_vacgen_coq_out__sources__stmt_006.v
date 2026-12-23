From Stdlib Require Import ZArith.
Require Import zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces.
Open Scope Z_scope.
Theorem tau_bracket_smaller_witness_exists :
  andb (andb (0 <? tau_witness_q)
             (in_zz_bracket tau_witness_p tau_witness_q))
       (tau_witness_q <? tau_anchor) = true.
Proof. vm_compute; reflexivity. Qed.