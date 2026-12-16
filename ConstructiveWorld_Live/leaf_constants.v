(* Mission. Zero-axiom closure leaf.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_fscan.


(* ---------------- block B: certified Q constants ---------------- *)
Definition cp89_data_cP : Q := (1038821 # 1000000)%Q.
Definition cp89_data_c41u : Q := (27 # 26)%Q.
Definition cp89_data_c41l : Q := (25 # 26)%Q.
Definition cp89_data_cPm41u : Q := (4673 # 13000000)%Q.
Lemma cp89_data_cP_c41u_margin_eq :
  Qeq_bool (Qred (Qminus cp89_data_cP cp89_data_c41u)) (Qred cp89_data_cPm41u) = true.
Proof. vm_compute. reflexivity. Qed.

(* omega: certified Q interval plus the derived omega-minus/plus bounds. *)
Definition cp89_omega_lo : Q := (26163110570711 # 25000000000000)%Q.
Definition cp89_omega_hi : Q := (13081555285717 # 12500000000000)%Q.
Definition cp89_data_omega_minus : Q := (10460250063 # 10000000000)%Q.
Definition cp89_data_omega_plus : Q := (5235119197 # 5000000000)%Q.
Lemma cp89_data_omega_order :
  andb (Qle_bool cp89_data_omega_minus cp89_omega_lo)
       (andb (Qle_bool cp89_omega_lo cp89_omega_hi)
             (Qle_bool cp89_omega_hi cp89_data_omega_plus)) = true.
Proof. vm_compute. reflexivity. Qed.

(* h: certified upper bound of the Lemma-3 constant. *)
Definition cp89_h_cert : Q := (528854869 # 25000000)%Q.

(* Corollary-1 endpoints, safe-rounded per the endpoint-precision policy;  *)
(* the generator re-solved the 2x2 system in exact Q from the emitted      *)
(* omega-minus/plus bounds and asserts these fit before emission.          *)
Definition Lplus_cert : Q := (10383834979 # 10000000000)%Q.
Definition Lminus_cert : Q := (9617766067 # 10000000000)%Q.
Lemma Lplus_lt_27_26 : negb (Qle_bool cp89_data_c41u Lplus_cert) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Lminus_gt_25_26 : negb (Qle_bool Lminus_cert cp89_data_c41l) = true.
Proof. vm_compute. reflexivity. Qed.



(* fixed scale of the grid transcription: 2^40 and its positive    *)
(* denominator form, shared by the event grid and the wb grid.     *)


Definition cp89_data_two40 : N := N.pow (2 : N) (40 : N).
Definition cp89_data_two40pos : positive := cp89_data_Npos cp89_data_two40.



