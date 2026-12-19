(* Mission.  Skirt certificate face (b24).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in the
     docs and ledger faces of this repository).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith.

Local Open Scope N_scope.

(* ==================== Section 1. The Set-carried identity carrier ==================== *)

(* The statement carrier of every face below is Set: an identity type
   with the truth value as the index. *)

Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ==================== Section 2. The N ledger carriers ==================== *)

(* positiveFixed and negativeFixed sum the weighted ledger entries:
   positiveFixed over the positive weights and negativeFixed over the
   absolute values of the negative weights.  Every weight is in units
   of one millionth. *)

Definition positiveFixed (n : N) : N :=
  N.add (N.mul 1000000 (N.div n 1)) (N.add (N.mul 1000000 (N.div n 6)) (N.add (N.mul 1000000 (N.div n 10)) (N.add (N.mul 1000000 (N.div n 14)) (N.add (N.mul 1000000 (N.div n 15)) (N.add (N.mul 1000000 (N.div n 21)) (N.add (N.mul 1000000 (N.div n 22)) (N.add (N.mul 1000000 (N.div n 26)) (N.add (N.mul 1000000 (N.div n 35)) (N.add (N.mul 1000000 (N.div n 36)) (N.add (N.mul 205578 (N.div n 39)) (N.add (N.mul 794422 (N.div n 40)) (N.add (N.mul 1000000 (N.div n 55)) (N.add (N.mul 1000000 (N.div n 65)) (N.add (N.mul 483312 (N.div n 88)) (N.add (N.mul 1000000 (N.div n 90)) (N.add (N.mul 2000000 (N.div n 91)) (N.add (N.mul 1000000 (N.div n 99)) (N.add (N.mul 311110 (N.div n 117)) (N.add (N.mul 1091269 (N.div n 120)) (N.add (N.mul 3000000 (N.div n 126)) (N.add (N.mul 386522 (N.div n 140)) (N.add (N.mul 1613478 (N.div n 143)) (N.add (N.mul 1277734 (N.div n 168)) (N.add (N.mul 5205578 (N.div n 210)) (N.add (N.mul 3402378 (N.div n 220)) (N.add (N.mul 1000000 (N.div n 260)) (N.add (N.mul 516688 (N.div n 264)) (N.add (N.mul 193009 (N.div n 280)) (N.add (N.mul 219841 (N.div n 308)) (N.add (N.mul 1369003 (N.div n 312)) (N.add (N.mul 1205578 (N.div n 315)) (N.add (N.mul 2607957 (N.div n 330)) (N.add (N.mul 732601 (N.div n 390)) (N.add (N.mul 191622 (N.div n 396)) (N.add (N.mul 2588360 (N.div n 462)) (N.add (N.mul 1000000 (N.div n 468)) (N.add (N.mul 487053 (N.div n 504)) (N.add (N.mul 1000000 (N.div n 520)) (N.add (N.mul 4234004 (N.div n 546)) (N.add (N.mul 373953 (N.div n 572)) (N.add (N.mul 155368 (N.div n 585)) (N.add (N.mul 1000000 (N.div n 693)) (N.add (N.mul 1794422 (N.div n 728)) (N.add (N.mul 1066094 (N.div n 770)) (N.add (N.mul 1236301 (N.div n 780)) (N.add (N.mul 619635 (N.div n 792)) (N.add (N.mul 894468 (N.div n 819)) (N.add (N.mul 1101056 (N.div n 910)) (N.add (N.mul 264640 (N.div n 924)) (N.add (N.mul 633527 (N.div n 1155)) (N.add (N.mul 1502425 (N.div n 1260)) (N.add (N.mul 1063371 (N.div n 1287)) (N.add (N.mul 929259 (N.div n 1320)) (N.add (N.mul 1805477 (N.div n 1365)) (N.add (N.mul 45745 (N.div n 1386)) (N.add (N.mul 848487 (N.div n 1430)) (N.add (N.mul 73427 (N.div n 1980)) (N.add (N.mul 3207271 (N.div n 2002)) (N.add (N.mul 218627 (N.div n 2520)) (N.add (N.mul 91909 (N.div n 2574)) (N.add (N.mul 1167780 (N.div n 3080)) (N.add (N.mul 427269 (N.div n 3465)) (N.add (N.mul 177542 (N.div n 8008)) (N.mul 2466174 (N.div n 10920)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
.

Definition negativeFixed (n : N) : N :=
  N.add (N.mul 1000000 (N.div n 2)) (N.add (N.mul 1000000 (N.div n 3)) (N.add (N.mul 1000000 (N.div n 5)) (N.add (N.mul 1000000 (N.div n 7)) (N.add (N.mul 1000000 (N.div n 11)) (N.add (N.mul 1000000 (N.div n 13)) (N.add (N.mul 1000000 (N.div n 18)) (N.add (N.mul 1000000 (N.div n 20)) (N.add (N.mul 1000000 (N.div n 24)) (N.add (N.mul 2000000 (N.div n 30)) (N.add (N.mul 2000000 (N.div n 42)) (N.add (N.mul 1000000 (N.div n 44)) (N.add (N.mul 1000000 (N.div n 63)) (N.add (N.mul 2000000 (N.div n 70)) (N.add (N.mul 205578 (N.div n 78)) (N.add (N.mul 277734 (N.div n 84)) (N.add (N.mul 794422 (N.div n 104)) (N.add (N.mul 2205578 (N.div n 105)) (N.add (N.mul 2402378 (N.div n 110)) (N.add (N.mul 2000000 (N.div n 130)) (N.add (N.mul 219841 (N.div n 154)) (N.add (N.mul 574581 (N.div n 156)) (N.add (N.mul 1000000 (N.div n 165)) (N.add (N.mul 483312 (N.div n 180)) (N.add (N.mul 2000000 (N.div n 182)) (N.add (N.mul 394321 (N.div n 195)) (N.add (N.mul 1811257 (N.div n 198)) (N.add (N.mul 2000000 (N.div n 231)) (N.add (N.mul 196800 (N.div n 234)) (N.add (N.mul 2722266 (N.div n 252)) (N.add (N.mul 2205578 (N.div n 273)) (N.add (N.mul 987431 (N.div n 286)) (N.add (N.mul 1402378 (N.div n 360)) (N.add (N.mul 718645 (N.div n 385)) (N.add (N.mul 108788 (N.div n 420)) (N.add (N.mul 819056 (N.div n 429)) (N.add (N.mul 3277734 (N.div n 440)) (N.add (N.mul 2000000 (N.div n 455)) (N.add (N.mul 75412 (N.div n 495)) (N.add (N.mul 1466477 (N.div n 616)) (N.add (N.mul 4296847 (N.div n 630)) (N.add (N.mul 2519652 (N.div n 660)) (N.add (N.mul 2562012 (N.div n 840)) (N.add (N.mul 3172687 (N.div n 1001)) (N.add (N.mul 1939152 (N.div n 1092)) (N.add (N.mul 2707420 (N.div n 1540)) (N.add (N.mul 1955096 (N.div n 1560)) (N.add (N.mul 523470 (N.div n 1638)) (N.add (N.mul 701158 (N.div n 2145)) (N.add (N.mul 597013 (N.div n 2310)) (N.add (N.mul 3063059 (N.div n 2730)) (N.add (N.mul 43821 (N.div n 2772)) (N.add (N.mul 2616536 (N.div n 3640)) (N.add (N.mul 1589734 (N.div n 3960)) (N.add (N.mul 298593 (N.div n 4095)) (N.add (N.mul 1006349 (N.div n 4290)) (N.add (N.mul 1836980 (N.div n 6006)) (N.add (N.mul 234346 (N.div n 6435)) (N.add (N.mul 434282 (N.div n 6552)) (N.add (N.mul 428428 (N.div n 12870)) (N.add (N.mul 870478 (N.div n 18018)) (N.add (N.mul 587950 (N.div n 20020)) (N.add (N.mul 1220010 (N.div n 27720)) (N.add (N.mul 1327486 (N.div n 40040)) (N.add (N.mul 1373945 (N.div n 45045)) (N.add (N.mul 1595971 (N.div n 72072)) (N.add (N.mul 1522774 (N.div n 120120)) (N.add (N.mul 1088091 (N.div n 180180)) (N.mul 3387801 (N.div n 360360)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
.

(* checkFixedBlock: at each of count consecutive inputs beginning at
   start, N.leb judges negative mass plus band credit against positive
   mass, and the walk continues to the next input. *)

Fixpoint checkFixedBlock (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S count' =>
      andb
        (N.leb
           (N.add (negativeFixed start)
              (if andb (N.ltb 0 start) (N.ltb start 60)
               then 1000000
               else 0))
           (positiveFixed start))
        (checkFixedBlock (start + 1) count')
  end.

(* ==================== Section 3. The block certificate faces ==================== *)

(* One face per block window, over the block judgment
   checkFixedBlock <lo> <width>.  Each proof is vm_compute on the
   judgment followed by the identity constructor; the kernel rechecks
   the computation when the face is closed. *)

(* Inputs [149120, 149370). *)
Example factorial_block_149120_149370_check : Id (checkFixedBlock 149120 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [149370, 149620). *)
Example factorial_block_149370_149620_check : Id (checkFixedBlock 149370 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [149620, 149870). *)
Example factorial_block_149620_149870_check : Id (checkFixedBlock 149620 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [149870, 150120). *)
Example factorial_block_149870_150120_check : Id (checkFixedBlock 149870 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [150120, 150150). *)
Example factorial_block_150120_150150_check : Id (checkFixedBlock 150120 30) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [150150, 150400). *)
Example factorial_block_150150_150400_check : Id (checkFixedBlock 150150 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [150400, 150650). *)
Example factorial_block_150400_150650_check : Id (checkFixedBlock 150400 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [150650, 150900). *)
Example factorial_block_150650_150900_check : Id (checkFixedBlock 150650 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [150900, 151150). *)
Example factorial_block_150900_151150_check : Id (checkFixedBlock 150900 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [151150, 151400). *)
Example factorial_block_151150_151400_check : Id (checkFixedBlock 151150 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [151400, 151650). *)
Example factorial_block_151400_151650_check : Id (checkFixedBlock 151400 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [151650, 151900). *)
Example factorial_block_151650_151900_check : Id (checkFixedBlock 151650 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [151900, 152150). *)
Example factorial_block_151900_152150_check : Id (checkFixedBlock 151900 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [152150, 152400). *)
Example factorial_block_152150_152400_check : Id (checkFixedBlock 152150 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [152400, 152650). *)
Example factorial_block_152400_152650_check : Id (checkFixedBlock 152400 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [152650, 152900). *)
Example factorial_block_152650_152900_check : Id (checkFixedBlock 152650 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [152900, 153150). *)
Example factorial_block_152900_153150_check : Id (checkFixedBlock 152900 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [153150, 153400). *)
Example factorial_block_153150_153400_check : Id (checkFixedBlock 153150 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [153400, 153650). *)
Example factorial_block_153400_153650_check : Id (checkFixedBlock 153400 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [153650, 153900). *)
Example factorial_block_153650_153900_check : Id (checkFixedBlock 153650 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [153900, 154150). *)
Example factorial_block_153900_154150_check : Id (checkFixedBlock 153900 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [154150, 154400). *)
Example factorial_block_154150_154400_check : Id (checkFixedBlock 154150 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [154400, 154650). *)
Example factorial_block_154400_154650_check : Id (checkFixedBlock 154400 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [154650, 154900). *)
Example factorial_block_154650_154900_check : Id (checkFixedBlock 154650 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Inputs [154900, 155150). *)
Example factorial_block_154900_155150_check : Id (checkFixedBlock 154900 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.
