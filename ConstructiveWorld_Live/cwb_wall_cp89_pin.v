(* Mission. Wall bridge/pin face of the closure.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith.
Require Import cwb_cp89_lnkit.
Require Import leaf_constants.

Local Open Scope Q_scope.

Lemma cwbw_pin_Lplus_lt_c41u : QltT Lplus_cert cp89_data_c41u.
Proof. vm_compute. apply id_refl. Qed.

Lemma cwbw_pin_54_13_lt_6ln2 : QltT (54 # 13)%Q (6 * ln2_lo).
Proof. vm_compute. apply id_refl. Qed.

Print Assumptions cwbw_pin_Lplus_lt_c41u.
Print Assumptions cwbw_pin_54_13_lt_6ln2.
