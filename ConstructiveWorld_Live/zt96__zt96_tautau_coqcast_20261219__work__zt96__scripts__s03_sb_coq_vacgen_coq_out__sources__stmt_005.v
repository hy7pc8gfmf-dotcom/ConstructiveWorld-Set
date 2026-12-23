(* zt96 s03-sb-coq vacgen stmt_005 statement face, repair43 batch. *)
(* Mission. Carry the reduced-witness Qred identity and window inclusion as a Q conjunction face. *)
(* Dependencies. From Stdlib Require Import QArith. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" <this-file>.v *)
(* References. repair-triage.json row; sb sibling statement face in the same batch. *)

From Stdlib Require Import QArith.
Theorem sb_witness_face :
  (Qred (202657443708768877 # 28530421714662509)%Q
   = (202657443708768877 # 28530421714662509)%Q)%Q
  /\ (((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q
       <= (202657443708768877 # 28530421714662509)%Q)%Q
      /\ ((202657443708768877 # 28530421714662509)%Q
          < ((7103205334137001727505773422810327 + 1)
             # (10 ^ 33)%positive)%Q)%Q)
  /\ (28530421714662509 = 28530421714662509)%Z
  /\ (Z.pos 28530421714662509 = 28530421714662509)%Z.
Proof. repeat split; vm_compute; easy. Qed.