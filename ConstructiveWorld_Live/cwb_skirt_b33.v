(* Mission.  Skirt certificate face (b33).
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

(* Block b1-0826, donor FactorialData06.lean line 1201: window [204930, 205180). *)
Example factorial_block_204930_205180_check : zzBoolT (check_fixed_block 204930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0827, donor FactorialData06.lean line 1213: window [205180, 205430). *)
Example factorial_block_205180_205430_check : zzBoolT (check_fixed_block 205180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0828, donor FactorialData06.lean line 1225: window [205430, 205680). *)
Example factorial_block_205430_205680_check : zzBoolT (check_fixed_block 205430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0829, donor FactorialData06.lean line 1237: window [205680, 205930). *)
Example factorial_block_205680_205930_check : zzBoolT (check_fixed_block 205680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0830, donor FactorialData06.lean line 1249: window [205930, 206180). *)
Example factorial_block_205930_206180_check : zzBoolT (check_fixed_block 205930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0831, donor FactorialData06.lean line 1261: window [206180, 206430). *)
Example factorial_block_206180_206430_check : zzBoolT (check_fixed_block 206180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0832, donor FactorialData06.lean line 1273: window [206430, 206680). *)
Example factorial_block_206430_206680_check : zzBoolT (check_fixed_block 206430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0833, donor FactorialData06.lean line 1285: window [206680, 206930). *)
Example factorial_block_206680_206930_check : zzBoolT (check_fixed_block 206680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0834, donor FactorialData06.lean line 1297: window [206930, 207180). *)
Example factorial_block_206930_207180_check : zzBoolT (check_fixed_block 206930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0835, donor FactorialData06.lean line 1309: window [207180, 207430). *)
Example factorial_block_207180_207430_check : zzBoolT (check_fixed_block 207180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0836, donor FactorialData06.lean line 1321: window [207430, 207680). *)
Example factorial_block_207430_207680_check : zzBoolT (check_fixed_block 207430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0837, donor FactorialData06.lean line 1333: window [207680, 207930). *)
Example factorial_block_207680_207930_check : zzBoolT (check_fixed_block 207680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0838, donor FactorialData06.lean line 1345: window [207930, 208180). *)
Example factorial_block_207930_208180_check : zzBoolT (check_fixed_block 207930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0839, donor FactorialData06.lean line 1357: window [208180, 208430). *)
Example factorial_block_208180_208430_check : zzBoolT (check_fixed_block 208180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0840, donor FactorialData06.lean line 1369: window [208430, 208680). *)
Example factorial_block_208430_208680_check : zzBoolT (check_fixed_block 208430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0841, donor FactorialData06.lean line 1381: window [208680, 208930). *)
Example factorial_block_208680_208930_check : zzBoolT (check_fixed_block 208680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0842, donor FactorialData06.lean line 1393: window [208930, 209180). *)
Example factorial_block_208930_209180_check : zzBoolT (check_fixed_block 208930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0843, donor FactorialData06.lean line 1405: window [209180, 209430). *)
Example factorial_block_209180_209430_check : zzBoolT (check_fixed_block 209180 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0844, donor FactorialData06.lean line 1417: window [209430, 209680). *)
Example factorial_block_209430_209680_check : zzBoolT (check_fixed_block 209430 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0845, donor FactorialData06.lean line 1429: window [209680, 209930). *)
Example factorial_block_209680_209930_check : zzBoolT (check_fixed_block 209680 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0846, donor FactorialData06.lean line 1441: window [209930, 210180). *)
Example factorial_block_209930_210180_check : zzBoolT (check_fixed_block 209930 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0847, donor FactorialData06.lean line 1453: bridge window [210180, 210210), width 30. *)
Example factorial_block_210180_210210_check : zzBoolT (check_fixed_block 210180 30).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0848, donor FactorialData07.lean line 13: window [210210, 210460). *)
Example factorial_block_210210_210460_check : zzBoolT (check_fixed_block 210210 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0849, donor FactorialData07.lean line 25: window [210460, 210710). *)
Example factorial_block_210460_210710_check : zzBoolT (check_fixed_block 210460 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0850, donor FactorialData07.lean line 37: window [210710, 210960). *)
Example factorial_block_210710_210960_check : zzBoolT (check_fixed_block 210710 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.
