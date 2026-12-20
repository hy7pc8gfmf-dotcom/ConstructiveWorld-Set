(* Mission.  Skirt certificate face (b32).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List NArith.
Import ListNotations.

(* ==== Section 1. Set-carried boolean face carrier ==== *)

(* Boolean into Set: the truth branch carries the unit, the falsehood
   branch the empty set. An inhabitant of zzBoolT b exists exactly when
   b = true, so a face stated over it is carried by Set while remaining
   a pure boolean certificate. *)
Definition zzBoolT (b : bool) : Set :=
  match b with
  | true => unit
  | false => Empty_set
  end.

(* ==== Section 2. Certificate data: the fixed weight expansions ==== *)

(* The two data lists read their numerals in the binary natural scope;
   the scope opens here and closes immediately after, so every numeral
   in the face statements below stays in the default nat scope. *)
Local Open Scope N_scope.

(* Positive part of the expansion: (divisor, weight) pairs reproduced in
   the donor order of positiveFixed in FixedCheck.lean. The value at n is
   the sum of weight * (n / divisor) over the pairs. *)
Definition positive_terms : list (N * N) :=
[
   (1, 1000000); (6, 1000000); (10, 1000000);
   (14, 1000000); (15, 1000000); (21, 1000000);
   (22, 1000000); (26, 1000000); (35, 1000000);
   (36, 1000000); (39, 205578); (40, 794422);
   (55, 1000000); (65, 1000000); (88, 483312);
   (90, 1000000); (91, 2000000); (99, 1000000);
   (117, 311110); (120, 1091269); (126, 3000000);
   (140, 386522); (143, 1613478); (168, 1277734);
   (210, 5205578); (220, 3402378); (260, 1000000);
   (264, 516688); (280, 193009); (308, 219841);
   (312, 1369003); (315, 1205578); (330, 2607957);
   (390, 732601); (396, 191622); (462, 2588360);
   (468, 1000000); (504, 487053); (520, 1000000);
   (546, 4234004); (572, 373953); (585, 155368);
   (693, 1000000); (728, 1794422); (770, 1066094);
   (780, 1236301); (792, 619635); (819, 894468);
   (910, 1101056); (924, 264640); (1155, 633527);
   (1260, 1502425); (1287, 1063371); (1320, 929259);
   (1365, 1805477); (1386, 45745); (1430, 848487);
   (1980, 73427); (2002, 3207271); (2520, 218627);
   (2574, 91909); (3080, 1167780); (3465, 427269);
   (8008, 177542); (10920, 2466174)
  ].

(* Negative part of the expansion: (divisor, weight) pairs reproduced in
   the donor order of negativeFixed in FixedCheck.lean, weights carried
   with positive sign and subtracted at use site, exactly as the donor
   keeps the signed floor sum on the positive side. *)
Definition negative_terms : list (N * N) :=
[
   (2, 1000000); (3, 1000000); (5, 1000000);
   (7, 1000000); (11, 1000000); (13, 1000000);
   (18, 1000000); (20, 1000000); (24, 1000000);
   (30, 2000000); (42, 2000000); (44, 1000000);
   (63, 1000000); (70, 2000000); (78, 205578);
   (84, 277734); (104, 794422); (105, 2205578);
   (110, 2402378); (130, 2000000); (154, 219841);
   (156, 574581); (165, 1000000); (180, 483312);
   (182, 2000000); (195, 394321); (198, 1811257);
   (231, 2000000); (234, 196800); (252, 2722266);
   (273, 2205578); (286, 987431); (360, 1402378);
   (385, 718645); (420, 108788); (429, 819056);
   (440, 3277734); (455, 2000000); (495, 75412);
   (616, 1466477); (630, 4296847); (660, 2519652);
   (840, 2562012); (1001, 3172687); (1092, 1939152);
   (1540, 2707420); (1560, 1955096); (1638, 523470);
   (2145, 701158); (2310, 597013); (2730, 3063059);
   (2772, 43821); (3640, 2616536); (3960, 1589734);
   (4095, 298593); (4290, 1006349); (6006, 1836980);
   (6435, 234346); (6552, 434282); (12870, 428428);
   (18018, 870478); (20020, 587950); (27720, 1220010);
   (40040, 1327486); (45045, 1373945); (72072, 1595971);
   (120120, 1522774); (180180, 1088091); (360360, 3387801)
  ].

Local Close Scope N_scope.

(* ==== Section 3. The fixed floor sums and the block walk ==== *)

(* The fixed floor sum of one expansion at n: weight * (n / divisor)
   accumulated over the pairs, matching the donor Nat.add chains. *)
Definition weighted_sum (terms : list (N * N)) (n : N) : N :=
  fold_right (fun p acc => N.add (N.mul (snd p) (N.div n (fst p))) acc)
             0%N terms.

(* The uniform branch of the certificate: 1000000 on 0 < n < 60 and 0
   elsewhere, the same constant the donor adds to the negative part. *)
Definition uniform_weight (n : N) : N :=
  if andb (N.ltb 0%N n) (N.ltb n 60%N) then 1000000%N else 0%N.

(* The donor walk checkFixedBlock start count: at each n from start
   onward test negative part plus uniform branch <= positive part, then
   advance; count steps decide the window [start, start + count). *)
Fixpoint check_from (n : N) (count : nat) : bool :=
  match count with
  | O => true
  | S c =>
      andb (N.leb (N.add (weighted_sum negative_terms n) (uniform_weight n))
                  (weighted_sum positive_terms n))
           (check_from (N.succ n) c)
  end.

(* Block face at nat grain: the start index and width are nat, the walk
   itself runs on the binary naturals. *)
Definition check_fixed_block (start : nat) (count : nat) : bool :=
  check_from (N.of_nat start) count.

(* ==== Section 4. The 25 batch faces ==== *)

(* Block b1-0801, donor FactorialData06.lean line 901: window [198680, 198930). *)
Example factorial_block_198680_198930_check : zzBoolT (check_fixed_block 198680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0802, donor FactorialData06.lean line 913: window [198930, 199180). *)
Example factorial_block_198930_199180_check : zzBoolT (check_fixed_block 198930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0803, donor FactorialData06.lean line 925: window [199180, 199430). *)
Example factorial_block_199180_199430_check : zzBoolT (check_fixed_block 199180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0804, donor FactorialData06.lean line 937: window [199430, 199680). *)
Example factorial_block_199430_199680_check : zzBoolT (check_fixed_block 199430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0805, donor FactorialData06.lean line 949: window [199680, 199930). *)
Example factorial_block_199680_199930_check : zzBoolT (check_fixed_block 199680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0806, donor FactorialData06.lean line 961: window [199930, 200180). *)
Example factorial_block_199930_200180_check : zzBoolT (check_fixed_block 199930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0807, donor FactorialData06.lean line 973: window [200180, 200430). *)
Example factorial_block_200180_200430_check : zzBoolT (check_fixed_block 200180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0808, donor FactorialData06.lean line 985: window [200430, 200680). *)
Example factorial_block_200430_200680_check : zzBoolT (check_fixed_block 200430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0809, donor FactorialData06.lean line 997: window [200680, 200930). *)
Example factorial_block_200680_200930_check : zzBoolT (check_fixed_block 200680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0810, donor FactorialData06.lean line 1009: window [200930, 201180). *)
Example factorial_block_200930_201180_check : zzBoolT (check_fixed_block 200930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0811, donor FactorialData06.lean line 1021: window [201180, 201430). *)
Example factorial_block_201180_201430_check : zzBoolT (check_fixed_block 201180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0812, donor FactorialData06.lean line 1033: window [201430, 201680). *)
Example factorial_block_201430_201680_check : zzBoolT (check_fixed_block 201430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0813, donor FactorialData06.lean line 1045: window [201680, 201930). *)
Example factorial_block_201680_201930_check : zzBoolT (check_fixed_block 201680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0814, donor FactorialData06.lean line 1057: window [201930, 202180). *)
Example factorial_block_201930_202180_check : zzBoolT (check_fixed_block 201930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0815, donor FactorialData06.lean line 1069: window [202180, 202430). *)
Example factorial_block_202180_202430_check : zzBoolT (check_fixed_block 202180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0816, donor FactorialData06.lean line 1081: window [202430, 202680). *)
Example factorial_block_202430_202680_check : zzBoolT (check_fixed_block 202430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0817, donor FactorialData06.lean line 1093: window [202680, 202930). *)
Example factorial_block_202680_202930_check : zzBoolT (check_fixed_block 202680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0818, donor FactorialData06.lean line 1105: window [202930, 203180). *)
Example factorial_block_202930_203180_check : zzBoolT (check_fixed_block 202930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0819, donor FactorialData06.lean line 1117: window [203180, 203430). *)
Example factorial_block_203180_203430_check : zzBoolT (check_fixed_block 203180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0820, donor FactorialData06.lean line 1129: window [203430, 203680). *)
Example factorial_block_203430_203680_check : zzBoolT (check_fixed_block 203430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0821, donor FactorialData06.lean line 1141: window [203680, 203930). *)
Example factorial_block_203680_203930_check : zzBoolT (check_fixed_block 203680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0822, donor FactorialData06.lean line 1153: window [203930, 204180). *)
Example factorial_block_203930_204180_check : zzBoolT (check_fixed_block 203930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0823, donor FactorialData06.lean line 1165: window [204180, 204430). *)
Example factorial_block_204180_204430_check : zzBoolT (check_fixed_block 204180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0824, donor FactorialData06.lean line 1177: window [204430, 204680). *)
Example factorial_block_204430_204680_check : zzBoolT (check_fixed_block 204430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0825, donor FactorialData06.lean line 1189: window [204680, 204930). *)
Example factorial_block_204680_204930_check : zzBoolT (check_fixed_block 204680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.
