(* Mission.  Skirt certificate face (b53).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith.

Local Open Scope N_scope.

(* ==== Section 1. Set-carried bool identity ==== *)

(* The statement carrier of every face below is Set, after the sandbox
   kit practice of the skirt casts: an identity type on bool with the
   truth value as the index.  This module declares no statement-level
   Prop. *)

Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ==== Section 2. Factorial floor ledger carriers (donor FixedCheck.lean) ==== *)

(* stepFixed, the donor inner correction of FixedCheck.lean: one
   million units on the first 59 positive inputs, zero beyond. *)

Definition stepFixed (n : N) : N :=
  if andb (N.ltb 0 n) (N.ltb n 60) then 1000000 else 0.

(* positiveFixed, the donor expanded positive floor table of
   FixedCheck.lean, term for term in the donor order: 65
   coefficient-times-quotient terms on the binary naturals N. *)

Definition positiveFixed (n : N) : N :=
  1000000 * (n / 1) + 1000000 * (n / 6) + 1000000 * (n / 10) + 1000000 * (n / 14) +
  1000000 * (n / 15) + 1000000 * (n / 21) + 1000000 * (n / 22) + 1000000 * (n / 26) +
  1000000 * (n / 35) + 1000000 * (n / 36) + 205578 * (n / 39) + 794422 * (n / 40) +
  1000000 * (n / 55) + 1000000 * (n / 65) + 483312 * (n / 88) + 1000000 * (n / 90) +
  2000000 * (n / 91) + 1000000 * (n / 99) + 311110 * (n / 117) + 1091269 * (n / 120) +
  3000000 * (n / 126) + 386522 * (n / 140) + 1613478 * (n / 143) + 1277734 * (n / 168) +
  5205578 * (n / 210) + 3402378 * (n / 220) + 1000000 * (n / 260) + 516688 * (n / 264) +
  193009 * (n / 280) + 219841 * (n / 308) + 1369003 * (n / 312) + 1205578 * (n / 315) +
  2607957 * (n / 330) + 732601 * (n / 390) + 191622 * (n / 396) + 2588360 * (n / 462) +
  1000000 * (n / 468) + 487053 * (n / 504) + 1000000 * (n / 520) + 4234004 * (n / 546) +
  373953 * (n / 572) + 155368 * (n / 585) + 1000000 * (n / 693) + 1794422 * (n / 728) +
  1066094 * (n / 770) + 1236301 * (n / 780) + 619635 * (n / 792) + 894468 * (n / 819) +
  1101056 * (n / 910) + 264640 * (n / 924) + 633527 * (n / 1155) + 1502425 * (n / 1260) +
  1063371 * (n / 1287) + 929259 * (n / 1320) + 1805477 * (n / 1365) + 45745 * (n / 1386) +
  848487 * (n / 1430) + 73427 * (n / 1980) + 3207271 * (n / 2002) + 218627 * (n / 2520) +
  91909 * (n / 2574) + 1167780 * (n / 3080) + 427269 * (n / 3465) + 177542 * (n / 8008) +
  2466174 * (n / 10920).

(* negativeFixed, the donor expanded negative floor table of
   FixedCheck.lean, term for term in the donor order: 69
   coefficient-times-quotient terms on the binary naturals N. *)

Definition negativeFixed (n : N) : N :=
  1000000 * (n / 2) + 1000000 * (n / 3) + 1000000 * (n / 5) + 1000000 * (n / 7) +
  1000000 * (n / 11) + 1000000 * (n / 13) + 1000000 * (n / 18) + 1000000 * (n / 20) +
  1000000 * (n / 24) + 2000000 * (n / 30) + 2000000 * (n / 42) + 1000000 * (n / 44) +
  1000000 * (n / 63) + 2000000 * (n / 70) + 205578 * (n / 78) + 277734 * (n / 84) +
  794422 * (n / 104) + 2205578 * (n / 105) + 2402378 * (n / 110) + 2000000 * (n / 130) +
  219841 * (n / 154) + 574581 * (n / 156) + 1000000 * (n / 165) + 483312 * (n / 180) +
  2000000 * (n / 182) + 394321 * (n / 195) + 1811257 * (n / 198) + 2000000 * (n / 231) +
  196800 * (n / 234) + 2722266 * (n / 252) + 2205578 * (n / 273) + 987431 * (n / 286) +
  1402378 * (n / 360) + 718645 * (n / 385) + 108788 * (n / 420) + 819056 * (n / 429) +
  3277734 * (n / 440) + 2000000 * (n / 455) + 75412 * (n / 495) + 1466477 * (n / 616) +
  4296847 * (n / 630) + 2519652 * (n / 660) + 2562012 * (n / 840) + 3172687 * (n / 1001) +
  1939152 * (n / 1092) + 2707420 * (n / 1540) + 1955096 * (n / 1560) + 523470 * (n / 1638) +
  701158 * (n / 2145) + 597013 * (n / 2310) + 3063059 * (n / 2730) + 43821 * (n / 2772) +
  2616536 * (n / 3640) + 1589734 * (n / 3960) + 298593 * (n / 4095) + 1006349 * (n / 4290) +
  1836980 * (n / 6006) + 234346 * (n / 6435) + 434282 * (n / 6552) + 428428 * (n / 12870) +
  870478 * (n / 18018) + 587950 * (n / 20020) + 1220010 * (n / 27720) + 1327486 * (n / 40040) +
  1373945 * (n / 45045) + 1595971 * (n / 72072) + 1522774 * (n / 120120) + 1088091 * (n / 180180) +
  3387801 * (n / 360360).

(* checkFixedBlock, the donor block checker of FixedCheck.lean with the
   same N interior: at each input, require negativeFixed plus stepFixed
   bounded by positiveFixed, advance the input by one, and continue;
   the count runs out on the unary naturals. *)

Fixpoint checkFixedBlock (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S count' =>
      andb (N.leb (negativeFixed start + stepFixed start) (positiveFixed start))
        (checkFixedBlock (start + 1) count')
  end.

(* ==== Section 3. Batch 53 skirt faces ==== *)

(* One Example per donor leaf, named exactly as the donor faceName, over
   the exact donor judgment checkFixedBlock <lo> <width>.  Each proof is
   vm_compute on the judgment followed by the identity constructor; the
   kernel rechecks the computation at Qed. *)

(* Face b1-1326, inputs [329050, 329300), donor FactorialData10.lean:1393. *)
Example factorial_block_329050_329300_check : Id (checkFixedBlock 329050 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1327, inputs [329300, 329550), donor FactorialData10.lean:1405. *)
Example factorial_block_329300_329550_check : Id (checkFixedBlock 329300 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1328, inputs [329550, 329800), donor FactorialData10.lean:1417. *)
Example factorial_block_329550_329800_check : Id (checkFixedBlock 329550 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1329, inputs [329800, 330050), donor FactorialData10.lean:1429. *)
Example factorial_block_329800_330050_check : Id (checkFixedBlock 329800 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1330, inputs [330050, 330300), donor FactorialData10.lean:1441. *)
Example factorial_block_330050_330300_check : Id (checkFixedBlock 330050 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1331, inputs [330300, 330330), donor FactorialData10.lean:1453. *)
Example factorial_block_330300_330330_check : Id (checkFixedBlock 330300 30) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1332, inputs [330330, 330580), donor FactorialData11.lean:13. *)
Example factorial_block_330330_330580_check : Id (checkFixedBlock 330330 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1333, inputs [330580, 330830), donor FactorialData11.lean:25. *)
Example factorial_block_330580_330830_check : Id (checkFixedBlock 330580 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1334, inputs [330830, 331080), donor FactorialData11.lean:37. *)
Example factorial_block_330830_331080_check : Id (checkFixedBlock 330830 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1335, inputs [331080, 331330), donor FactorialData11.lean:49. *)
Example factorial_block_331080_331330_check : Id (checkFixedBlock 331080 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1336, inputs [331330, 331580), donor FactorialData11.lean:61. *)
Example factorial_block_331330_331580_check : Id (checkFixedBlock 331330 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1337, inputs [331580, 331830), donor FactorialData11.lean:73. *)
Example factorial_block_331580_331830_check : Id (checkFixedBlock 331580 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1338, inputs [331830, 332080), donor FactorialData11.lean:85. *)
Example factorial_block_331830_332080_check : Id (checkFixedBlock 331830 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1339, inputs [332080, 332330), donor FactorialData11.lean:97. *)
Example factorial_block_332080_332330_check : Id (checkFixedBlock 332080 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1340, inputs [332330, 332580), donor FactorialData11.lean:109. *)
Example factorial_block_332330_332580_check : Id (checkFixedBlock 332330 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1341, inputs [332580, 332830), donor FactorialData11.lean:121. *)
Example factorial_block_332580_332830_check : Id (checkFixedBlock 332580 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1342, inputs [332830, 333080), donor FactorialData11.lean:133. *)
Example factorial_block_332830_333080_check : Id (checkFixedBlock 332830 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1343, inputs [333080, 333330), donor FactorialData11.lean:145. *)
Example factorial_block_333080_333330_check : Id (checkFixedBlock 333080 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1344, inputs [333330, 333580), donor FactorialData11.lean:157. *)
Example factorial_block_333330_333580_check : Id (checkFixedBlock 333330 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1345, inputs [333580, 333830), donor FactorialData11.lean:169. *)
Example factorial_block_333580_333830_check : Id (checkFixedBlock 333580 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1346, inputs [333830, 334080), donor FactorialData11.lean:181. *)
Example factorial_block_333830_334080_check : Id (checkFixedBlock 333830 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1347, inputs [334080, 334330), donor FactorialData11.lean:193. *)
Example factorial_block_334080_334330_check : Id (checkFixedBlock 334080 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1348, inputs [334330, 334580), donor FactorialData11.lean:205. *)
Example factorial_block_334330_334580_check : Id (checkFixedBlock 334330 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1349, inputs [334580, 334830), donor FactorialData11.lean:217. *)
Example factorial_block_334580_334830_check : Id (checkFixedBlock 334580 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1350, inputs [334830, 335080), donor FactorialData11.lean:229. *)
Example factorial_block_334830_335080_check : Id (checkFixedBlock 334830 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.
