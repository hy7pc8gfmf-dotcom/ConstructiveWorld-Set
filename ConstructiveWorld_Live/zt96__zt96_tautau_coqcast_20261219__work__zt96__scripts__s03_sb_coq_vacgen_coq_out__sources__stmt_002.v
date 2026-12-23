From Stdlib Require Import QArith.
Theorem sb_band31_prefix :
  ((71032053341370017275057734228103 # (10 ^ 31)%positive)%Q
   <= (7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q)%Q
  /\ ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q
      < ((71032053341370017275057734228103 + 1)
         # (10 ^ 31)%positive)%Q)%Q.
Proof. repeat split; vm_compute; easy. Qed.