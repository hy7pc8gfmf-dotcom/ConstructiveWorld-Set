(* Mission.  Skirt certificate face (b0).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith.

(* =================== Identity type on bool, in Set =================== *)

(* The statement type of every face below.  It is an inductive family on
   bool with one constructor whose two indices are the same value.  So
   Id b true is a type in Set, and it has an element only when b is the
   value true. *)
Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ========= Fixed sums: donor FixedCheck.lean lines 5 through 9 ========= *)

(* The carrier of the faces is nat, the type of the inputs in the donor.
   The two sums below are the donor positiveFixed and negativeFixed with
   every arithmetic operation read on the binary naturals N of the same
   standard library: the same terms, in the same order, with the same
   association.  Each term is weight * (n / divisor) with the integer
   quotient, and the outer scope mark reads every numeral inside as a
   binary natural. *)
Definition positiveFixedN (n : N) : N :=
  (N.add (N.mul 1000000 (N.div n 1)) (N.add (N.mul 1000000 (N.div n 6)) (N.add (N.mul 1000000 (N.div n 10)) (N.add (N.mul 1000000 (N.div n 14)) (N.add (N.mul 1000000 (N.div n 15)) (N.add (N.mul 1000000 (N.div n 21)) (N.add (N.mul 1000000 (N.div n 22)) (N.add (N.mul 1000000 (N.div n 26)) (N.add (N.mul 1000000 (N.div n 35)) (N.add (N.mul 1000000 (N.div n 36)) (N.add (N.mul 205578 (N.div n 39)) (N.add (N.mul 794422 (N.div n 40)) (N.add (N.mul 1000000 (N.div n 55)) (N.add (N.mul 1000000 (N.div n 65)) (N.add (N.mul 483312 (N.div n 88)) (N.add (N.mul 1000000 (N.div n 90)) (N.add (N.mul 2000000 (N.div n 91)) (N.add (N.mul 1000000 (N.div n 99)) (N.add (N.mul 311110 (N.div n 117)) (N.add (N.mul 1091269 (N.div n 120)) (N.add (N.mul 3000000 (N.div n 126)) (N.add (N.mul 386522 (N.div n 140)) (N.add (N.mul 1613478 (N.div n 143)) (N.add (N.mul 1277734 (N.div n 168)) (N.add (N.mul 5205578 (N.div n 210)) (N.add (N.mul 3402378 (N.div n 220)) (N.add (N.mul 1000000 (N.div n 260)) (N.add (N.mul 516688 (N.div n 264)) (N.add (N.mul 193009 (N.div n 280)) (N.add (N.mul 219841 (N.div n 308)) (N.add (N.mul 1369003 (N.div n 312)) (N.add (N.mul 1205578 (N.div n 315)) (N.add (N.mul 2607957 (N.div n 330)) (N.add (N.mul 732601 (N.div n 390)) (N.add (N.mul 191622 (N.div n 396)) (N.add (N.mul 2588360 (N.div n 462)) (N.add (N.mul 1000000 (N.div n 468)) (N.add (N.mul 487053 (N.div n 504)) (N.add (N.mul 1000000 (N.div n 520)) (N.add (N.mul 4234004 (N.div n 546)) (N.add (N.mul 373953 (N.div n 572)) (N.add (N.mul 155368 (N.div n 585)) (N.add (N.mul 1000000 (N.div n 693)) (N.add (N.mul 1794422 (N.div n 728)) (N.add (N.mul 1066094 (N.div n 770)) (N.add (N.mul 1236301 (N.div n 780)) (N.add (N.mul 619635 (N.div n 792)) (N.add (N.mul 894468 (N.div n 819)) (N.add (N.mul 1101056 (N.div n 910)) (N.add (N.mul 264640 (N.div n 924)) (N.add (N.mul 633527 (N.div n 1155)) (N.add (N.mul 1502425 (N.div n 1260)) (N.add (N.mul 1063371 (N.div n 1287)) (N.add (N.mul 929259 (N.div n 1320)) (N.add (N.mul 1805477 (N.div n 1365)) (N.add (N.mul 45745 (N.div n 1386)) (N.add (N.mul 848487 (N.div n 1430)) (N.add (N.mul 73427 (N.div n 1980)) (N.add (N.mul 3207271 (N.div n 2002)) (N.add (N.mul 218627 (N.div n 2520)) (N.add (N.mul 91909 (N.div n 2574)) (N.add (N.mul 1167780 (N.div n 3080)) (N.add (N.mul 427269 (N.div n 3465)) (N.add (N.mul 177542 (N.div n 8008)) (N.mul 2466174 (N.div n 10920))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))%N.

(* The donor negativeFixed (FixedCheck.lean lines 8 and 9), same form. *)
Definition negativeFixedN (n : N) : N :=
  (N.add (N.mul 1000000 (N.div n 2)) (N.add (N.mul 1000000 (N.div n 3)) (N.add (N.mul 1000000 (N.div n 5)) (N.add (N.mul 1000000 (N.div n 7)) (N.add (N.mul 1000000 (N.div n 11)) (N.add (N.mul 1000000 (N.div n 13)) (N.add (N.mul 1000000 (N.div n 18)) (N.add (N.mul 1000000 (N.div n 20)) (N.add (N.mul 1000000 (N.div n 24)) (N.add (N.mul 2000000 (N.div n 30)) (N.add (N.mul 2000000 (N.div n 42)) (N.add (N.mul 1000000 (N.div n 44)) (N.add (N.mul 1000000 (N.div n 63)) (N.add (N.mul 2000000 (N.div n 70)) (N.add (N.mul 205578 (N.div n 78)) (N.add (N.mul 277734 (N.div n 84)) (N.add (N.mul 794422 (N.div n 104)) (N.add (N.mul 2205578 (N.div n 105)) (N.add (N.mul 2402378 (N.div n 110)) (N.add (N.mul 2000000 (N.div n 130)) (N.add (N.mul 219841 (N.div n 154)) (N.add (N.mul 574581 (N.div n 156)) (N.add (N.mul 1000000 (N.div n 165)) (N.add (N.mul 483312 (N.div n 180)) (N.add (N.mul 2000000 (N.div n 182)) (N.add (N.mul 394321 (N.div n 195)) (N.add (N.mul 1811257 (N.div n 198)) (N.add (N.mul 2000000 (N.div n 231)) (N.add (N.mul 196800 (N.div n 234)) (N.add (N.mul 2722266 (N.div n 252)) (N.add (N.mul 2205578 (N.div n 273)) (N.add (N.mul 987431 (N.div n 286)) (N.add (N.mul 1402378 (N.div n 360)) (N.add (N.mul 718645 (N.div n 385)) (N.add (N.mul 108788 (N.div n 420)) (N.add (N.mul 819056 (N.div n 429)) (N.add (N.mul 3277734 (N.div n 440)) (N.add (N.mul 2000000 (N.div n 455)) (N.add (N.mul 75412 (N.div n 495)) (N.add (N.mul 1466477 (N.div n 616)) (N.add (N.mul 4296847 (N.div n 630)) (N.add (N.mul 2519652 (N.div n 660)) (N.add (N.mul 2562012 (N.div n 840)) (N.add (N.mul 3172687 (N.div n 1001)) (N.add (N.mul 1939152 (N.div n 1092)) (N.add (N.mul 2707420 (N.div n 1540)) (N.add (N.mul 1955096 (N.div n 1560)) (N.add (N.mul 523470 (N.div n 1638)) (N.add (N.mul 701158 (N.div n 2145)) (N.add (N.mul 597013 (N.div n 2310)) (N.add (N.mul 3063059 (N.div n 2730)) (N.add (N.mul 43821 (N.div n 2772)) (N.add (N.mul 2616536 (N.div n 3640)) (N.add (N.mul 1589734 (N.div n 3960)) (N.add (N.mul 298593 (N.div n 4095)) (N.add (N.mul 1006349 (N.div n 4290)) (N.add (N.mul 1836980 (N.div n 6006)) (N.add (N.mul 234346 (N.div n 6435)) (N.add (N.mul 434282 (N.div n 6552)) (N.add (N.mul 428428 (N.div n 12870)) (N.add (N.mul 870478 (N.div n 18018)) (N.add (N.mul 587950 (N.div n 20020)) (N.add (N.mul 1220010 (N.div n 27720)) (N.add (N.mul 1327486 (N.div n 40040)) (N.add (N.mul 1373945 (N.div n 45045)) (N.add (N.mul 1595971 (N.div n 72072)) (N.add (N.mul 1522774 (N.div n 120120)) (N.add (N.mul 1088091 (N.div n 180180)) (N.mul 3387801 (N.div n 360360))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))%N.

(* ========= Block check: donor FixedCheck.lean lines 11 through 16 ========= *)

(* checkFixedBlockN is the donor recursion with the input read on N.  A
   block of zero inputs passes.  A block of count + 1 inputs passes when
   the comparison at the input start holds and the block of count inputs
   beginning at start + 1 passes.  The comparison at an input start is
   negativeFixed start + c <= positiveFixed start, where c is 1000000 for
   0 < start < 60 and 0 otherwise. *)
Fixpoint checkFixedBlockN (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S count' =>
      andb
        (N.leb
           (N.add (negativeFixedN start)
              (if andb (N.ltb 0 start) (N.ltb start 60)
               then 1000000
               else 0)%N)
           (positiveFixedN start))
        (checkFixedBlockN (N.succ start) count')
  end.

(* checkFixedBlock is the form the faces use: the donor block check with
   both arguments on nat.  The initial input is carried into N once, and
   the recursion then continues on N. *)
Definition checkFixedBlock (start count : nat) : bool :=
  checkFixedBlockN (N.of_nat start) count.

(* ==================== Batch 0 faces ==================== *)

(* One Example per donor block check, named exactly as the donor faceName,
   over the donor judgment checkFixedBlock <lo> 250.  Every proof is
   vm_compute followed by the identity constructor. *)

(* Face b1-0001, FactorialData00.lean line 13: inputs 0 to 249. *)
Example factorial_block_0_250_check : Id (checkFixedBlock 0 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0002, FactorialData00.lean line 25: inputs 250 to 499. *)
Example factorial_block_250_500_check : Id (checkFixedBlock 250 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0003, FactorialData00.lean line 37: inputs 500 to 749. *)
Example factorial_block_500_750_check : Id (checkFixedBlock 500 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0004, FactorialData00.lean line 49: inputs 750 to 999. *)
Example factorial_block_750_1000_check : Id (checkFixedBlock 750 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0005, FactorialData00.lean line 61: inputs 1000 to 1249. *)
Example factorial_block_1000_1250_check : Id (checkFixedBlock 1000 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0006, FactorialData00.lean line 73: inputs 1250 to 1499. *)
Example factorial_block_1250_1500_check : Id (checkFixedBlock 1250 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0007, FactorialData00.lean line 85: inputs 1500 to 1749. *)
Example factorial_block_1500_1750_check : Id (checkFixedBlock 1500 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0008, FactorialData00.lean line 97: inputs 1750 to 1999. *)
Example factorial_block_1750_2000_check : Id (checkFixedBlock 1750 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0009, FactorialData00.lean line 109: inputs 2000 to 2249. *)
Example factorial_block_2000_2250_check : Id (checkFixedBlock 2000 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0010, FactorialData00.lean line 121: inputs 2250 to 2499. *)
Example factorial_block_2250_2500_check : Id (checkFixedBlock 2250 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0011, FactorialData00.lean line 133: inputs 2500 to 2749. *)
Example factorial_block_2500_2750_check : Id (checkFixedBlock 2500 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0012, FactorialData00.lean line 145: inputs 2750 to 2999. *)
Example factorial_block_2750_3000_check : Id (checkFixedBlock 2750 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0013, FactorialData00.lean line 157: inputs 3000 to 3249. *)
Example factorial_block_3000_3250_check : Id (checkFixedBlock 3000 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0014, FactorialData00.lean line 169: inputs 3250 to 3499. *)
Example factorial_block_3250_3500_check : Id (checkFixedBlock 3250 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0015, FactorialData00.lean line 181: inputs 3500 to 3749. *)
Example factorial_block_3500_3750_check : Id (checkFixedBlock 3500 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0016, FactorialData00.lean line 193: inputs 3750 to 3999. *)
Example factorial_block_3750_4000_check : Id (checkFixedBlock 3750 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0017, FactorialData00.lean line 205: inputs 4000 to 4249. *)
Example factorial_block_4000_4250_check : Id (checkFixedBlock 4000 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0018, FactorialData00.lean line 217: inputs 4250 to 4499. *)
Example factorial_block_4250_4500_check : Id (checkFixedBlock 4250 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0019, FactorialData00.lean line 229: inputs 4500 to 4749. *)
Example factorial_block_4500_4750_check : Id (checkFixedBlock 4500 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0020, FactorialData00.lean line 241: inputs 4750 to 4999. *)
Example factorial_block_4750_5000_check : Id (checkFixedBlock 4750 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0021, FactorialData00.lean line 253: inputs 5000 to 5249. *)
Example factorial_block_5000_5250_check : Id (checkFixedBlock 5000 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0022, FactorialData00.lean line 265: inputs 5250 to 5499. *)
Example factorial_block_5250_5500_check : Id (checkFixedBlock 5250 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0023, FactorialData00.lean line 277: inputs 5500 to 5749. *)
Example factorial_block_5500_5750_check : Id (checkFixedBlock 5500 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0024, FactorialData00.lean line 289: inputs 5750 to 5999. *)
Example factorial_block_5750_6000_check : Id (checkFixedBlock 5750 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-0025, FactorialData00.lean line 301: inputs 6000 to 6249. *)
Example factorial_block_6000_6250_check : Id (checkFixedBlock 6000 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.
