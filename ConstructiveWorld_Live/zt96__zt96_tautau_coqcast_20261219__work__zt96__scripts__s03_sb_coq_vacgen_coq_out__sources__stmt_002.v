(* zt96 s03-sb-coq vacgen stmt_002 statement face, repair43 batch. *)
(* Mission. Carry the band31-prefix decimal-window inclusion as a Q conjunction face. *)
(* Dependencies. From Stdlib Require Import QArith. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" <this-file>.v *)
(* References. repair-triage.json row; sb sibling statement face in the same batch. *)

From Stdlib Require Import QArith.
Theorem sb_band31_prefix :
  ((71032053341370017275057734228103 # (10 ^ 31)%positive)%Q
   <= (7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q)%Q
  /\ ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q
      < ((71032053341370017275057734228103 + 1)
         # (10 ^ 31)%positive)%Q)%Q.
Proof. repeat split; vm_compute; easy. Qed.