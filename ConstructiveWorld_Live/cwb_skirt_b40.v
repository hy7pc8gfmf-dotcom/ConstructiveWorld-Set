(* Mission.  Skirt certificate face (b40).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's documentation).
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

(* ==== Section 4. The 25 b40 faces ==== *)

(* Each face restates one donor fixed-leaf certificate in Set-carried
   form; vm_compute evaluates the 250-input window and the kernel replays
   the same computation at Qed. *)

(* Face b1-1001, donor FactorialData08.lean line 397: window [248240, 248490). *)
Example factorial_block_248240_248490_check : zzBoolT (check_fixed_block 248240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1002, donor FactorialData08.lean line 409: window [248490, 248740). *)
Example factorial_block_248490_248740_check : zzBoolT (check_fixed_block 248490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1003, donor FactorialData08.lean line 421: window [248740, 248990). *)
Example factorial_block_248740_248990_check : zzBoolT (check_fixed_block 248740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1004, donor FactorialData08.lean line 433: window [248990, 249240). *)
Example factorial_block_248990_249240_check : zzBoolT (check_fixed_block 248990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1005, donor FactorialData08.lean line 445: window [249240, 249490). *)
Example factorial_block_249240_249490_check : zzBoolT (check_fixed_block 249240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1006, donor FactorialData08.lean line 457: window [249490, 249740). *)
Example factorial_block_249490_249740_check : zzBoolT (check_fixed_block 249490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1007, donor FactorialData08.lean line 469: window [249740, 249990). *)
Example factorial_block_249740_249990_check : zzBoolT (check_fixed_block 249740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1008, donor FactorialData08.lean line 481: window [249990, 250240). *)
Example factorial_block_249990_250240_check : zzBoolT (check_fixed_block 249990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1009, donor FactorialData08.lean line 493: window [250240, 250490). *)
Example factorial_block_250240_250490_check : zzBoolT (check_fixed_block 250240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1010, donor FactorialData08.lean line 505: window [250490, 250740). *)
Example factorial_block_250490_250740_check : zzBoolT (check_fixed_block 250490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1011, donor FactorialData08.lean line 517: window [250740, 250990). *)
Example factorial_block_250740_250990_check : zzBoolT (check_fixed_block 250740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1012, donor FactorialData08.lean line 529: window [250990, 251240). *)
Example factorial_block_250990_251240_check : zzBoolT (check_fixed_block 250990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1013, donor FactorialData08.lean line 541: window [251240, 251490). *)
Example factorial_block_251240_251490_check : zzBoolT (check_fixed_block 251240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1014, donor FactorialData08.lean line 553: window [251490, 251740). *)
Example factorial_block_251490_251740_check : zzBoolT (check_fixed_block 251490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1015, donor FactorialData08.lean line 565: window [251740, 251990). *)
Example factorial_block_251740_251990_check : zzBoolT (check_fixed_block 251740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1016, donor FactorialData08.lean line 577: window [251990, 252240). *)
Example factorial_block_251990_252240_check : zzBoolT (check_fixed_block 251990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1017, donor FactorialData08.lean line 589: window [252240, 252490). *)
Example factorial_block_252240_252490_check : zzBoolT (check_fixed_block 252240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1018, donor FactorialData08.lean line 601: window [252490, 252740). *)
Example factorial_block_252490_252740_check : zzBoolT (check_fixed_block 252490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1019, donor FactorialData08.lean line 613: window [252740, 252990). *)
Example factorial_block_252740_252990_check : zzBoolT (check_fixed_block 252740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1020, donor FactorialData08.lean line 625: window [252990, 253240). *)
Example factorial_block_252990_253240_check : zzBoolT (check_fixed_block 252990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1021, donor FactorialData08.lean line 637: window [253240, 253490). *)
Example factorial_block_253240_253490_check : zzBoolT (check_fixed_block 253240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1022, donor FactorialData08.lean line 649: window [253490, 253740). *)
Example factorial_block_253490_253740_check : zzBoolT (check_fixed_block 253490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1023, donor FactorialData08.lean line 661: window [253740, 253990). *)
Example factorial_block_253740_253990_check : zzBoolT (check_fixed_block 253740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1024, donor FactorialData08.lean line 673: window [253990, 254240). *)
Example factorial_block_253990_254240_check : zzBoolT (check_fixed_block 253990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1025, donor FactorialData08.lean line 685: window [254240, 254490). *)
Example factorial_block_254240_254490_check : zzBoolT (check_fixed_block 254240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.
