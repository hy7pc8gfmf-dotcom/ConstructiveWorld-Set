(* Mission.  Skirt certificate face (b42).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's documentation).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List NArith.BinNat.
Import ListNotations.

(* ==== Section 1. Correspondence with the source text ==== *)

(* Correspondence with the source text.
   - positiveFixed and negativeFixed in FixedCheck.lean (lines 6 and 9) are
     expanded sums of Nat.mul weight (Nat.div n denominator) over squarefree
     denominators. The two tables below carry exactly those denominator and
     weight pairs, extracted mechanically from the source text.
   - floorNumerator factorialWeights n equals positiveFixed n minus
     negativeFixed n as integers (fixed_floor_eq, FixedCheck.lean line 58).
   - checkFixedBlock_sound (FixedCheck.lean line 65) lifts a passed block
     check to: (if 0 < n and n < 60 then 1000000 else 0) is at most
     floorNumerator factorialWeights n for every row n of the block.
   - Every block here starts past 60, so the lower arm of each row
     is 0 and the certified content of each face is
     negativeFixed n <= positiveFixed n on all 250 rows.
   - skirtCheck below is the source checkFixedBlock judgment: it tests
     Nat.ble (lower n + negativeFixed n) (positiveFixed n) row by row.
     The arithmetic runs on binary N so that vm_compute settles 250 rows
     of quotients near 266740 exactly and quickly. *)

(* ==== Section 2. Set-carried boolean face carrier ==== *)

(* Boolean into Set: the truth branch carries the unit, the falsehood
   branch the empty set. An inhabitant of zzBoolT b exists exactly when
   b = true, so a face stated over it is carried by Set while remaining
   a pure boolean certificate. *)
Definition zzBoolT (b : bool) : Set :=
  match b with
  | true => unit
  | false => Empty_set
  end.

(* ==== Section 3. Certificate data: the fixed weight tables ==== *)

(* positiveFixed table (denominator, weight), FixedCheck.lean line 6. *)
Definition skirtPosTerms : list (N * N) :=
  [ (1%N, 1000000%N); (6%N, 1000000%N); (10%N, 1000000%N); (14%N, 1000000%N); (15%N, 1000000%N); (21%N, 1000000%N); (22%N, 1000000%N); (26%N, 1000000%N); (35%N, 1000000%N); (36%N, 1000000%N); (39%N, 205578%N); (40%N, 794422%N); (55%N, 1000000%N); (65%N, 1000000%N); (88%N, 483312%N); (90%N, 1000000%N); (91%N, 2000000%N); (99%N, 1000000%N); (117%N, 311110%N); (120%N, 1091269%N); (126%N, 3000000%N); (140%N, 386522%N); (143%N, 1613478%N); (168%N, 1277734%N); (210%N, 5205578%N); (220%N, 3402378%N); (260%N, 1000000%N); (264%N, 516688%N); (280%N, 193009%N); (308%N, 219841%N); (312%N, 1369003%N); (315%N, 1205578%N); (330%N, 2607957%N); (390%N, 732601%N); (396%N, 191622%N); (462%N, 2588360%N); (468%N, 1000000%N); (504%N, 487053%N); (520%N, 1000000%N); (546%N, 4234004%N); (572%N, 373953%N); (585%N, 155368%N); (693%N, 1000000%N); (728%N, 1794422%N); (770%N, 1066094%N); (780%N, 1236301%N); (792%N, 619635%N); (819%N, 894468%N); (910%N, 1101056%N); (924%N, 264640%N); (1155%N, 633527%N); (1260%N, 1502425%N); (1287%N, 1063371%N); (1320%N, 929259%N); (1365%N, 1805477%N); (1386%N, 45745%N); (1430%N, 848487%N); (1980%N, 73427%N); (2002%N, 3207271%N); (2520%N, 218627%N); (2574%N, 91909%N); (3080%N, 1167780%N); (3465%N, 427269%N); (8008%N, 177542%N); (10920%N, 2466174%N) ].

(* negativeFixed table (denominator, weight), FixedCheck.lean line 9. *)
Definition skirtNegTerms : list (N * N) :=
  [ (2%N, 1000000%N); (3%N, 1000000%N); (5%N, 1000000%N); (7%N, 1000000%N); (11%N, 1000000%N); (13%N, 1000000%N); (18%N, 1000000%N); (20%N, 1000000%N); (24%N, 1000000%N); (30%N, 2000000%N); (42%N, 2000000%N); (44%N, 1000000%N); (63%N, 1000000%N); (70%N, 2000000%N); (78%N, 205578%N); (84%N, 277734%N); (104%N, 794422%N); (105%N, 2205578%N); (110%N, 2402378%N); (130%N, 2000000%N); (154%N, 219841%N); (156%N, 574581%N); (165%N, 1000000%N); (180%N, 483312%N); (182%N, 2000000%N); (195%N, 394321%N); (198%N, 1811257%N); (231%N, 2000000%N); (234%N, 196800%N); (252%N, 2722266%N); (273%N, 2205578%N); (286%N, 987431%N); (360%N, 1402378%N); (385%N, 718645%N); (420%N, 108788%N); (429%N, 819056%N); (440%N, 3277734%N); (455%N, 2000000%N); (495%N, 75412%N); (616%N, 1466477%N); (630%N, 4296847%N); (660%N, 2519652%N); (840%N, 2562012%N); (1001%N, 3172687%N); (1092%N, 1939152%N); (1540%N, 2707420%N); (1560%N, 1955096%N); (1638%N, 523470%N); (2145%N, 701158%N); (2310%N, 597013%N); (2730%N, 3063059%N); (2772%N, 43821%N); (3640%N, 2616536%N); (3960%N, 1589734%N); (4095%N, 298593%N); (4290%N, 1006349%N); (6006%N, 1836980%N); (6435%N, 234346%N); (6552%N, 434282%N); (12870%N, 428428%N); (18018%N, 870478%N); (20020%N, 587950%N); (27720%N, 1220010%N); (40040%N, 1327486%N); (45045%N, 1373945%N); (72072%N, 1595971%N); (120120%N, 1522774%N); (180180%N, 1088091%N); (360360%N, 3387801%N) ].

(* ==== Section 4. The floor sums and the block walk ==== *)

(* Weighted floor sum: the source chain of Nat.add (Nat.mul w (Nat.div n d)). *)
Definition skirtTermSum (terms : list (N * N)) (n : N) : N :=
  List.fold_right
    (fun dw acc => N.add (N.mul (snd dw) (N.div n (fst dw))) acc)
    0%N terms.

(* Lower arm of the source test: if 0 < n and n < 60 then 1000000 else 0
   (FixedCheck.lean lines 14 and 15). *)
Definition skirtLowerN (n : N) : N :=
  if andb (negb (N.eqb n 0%N)) (N.ltb n 60%N) then 1000000%N else 0%N.

(* One input row: the source test
   Nat.ble (negativeFixed n + lower n) (positiveFixed n). *)
Definition skirtRowOK (n : N) : bool :=
  N.leb (N.add (skirtLowerN n) (skirtTermSum skirtNegTerms n))
        (skirtTermSum skirtPosTerms n).

(* Fixed leaf of at most 250 inputs, the source checkFixedBlock
   (FixedCheck.lean lines 11 through 16): every row of the block passes. *)
Fixpoint skirtCheckRows (n : N) (count : nat) : bool :=
  match count with
  | O => true
  | S c => andb (skirtRowOK n) (skirtCheckRows (N.succ n) c)
  end.

(* Block entry: lo is the block start, count the row count. *)
Definition skirtCheck (lo count : nat) : bool :=
  skirtCheckRows (N.of_nat lo) count.

(* ==== Section 5. The 25 b42 faces ==== *)

(* Face b1-1051, source FactorialData08.lean line 997: fixed leaf
   over rows 260740 through 260990, each row certified nonnegative. *)
Example factorial_block_260740_260990_check : zzBoolT (skirtCheck 260740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1052, source FactorialData08.lean line 1009: fixed leaf
   over rows 260990 through 261240, each row certified nonnegative. *)
Example factorial_block_260990_261240_check : zzBoolT (skirtCheck 260990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1053, source FactorialData08.lean line 1021: fixed leaf
   over rows 261240 through 261490, each row certified nonnegative. *)
Example factorial_block_261240_261490_check : zzBoolT (skirtCheck 261240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1054, source FactorialData08.lean line 1033: fixed leaf
   over rows 261490 through 261740, each row certified nonnegative. *)
Example factorial_block_261490_261740_check : zzBoolT (skirtCheck 261490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1055, source FactorialData08.lean line 1045: fixed leaf
   over rows 261740 through 261990, each row certified nonnegative. *)
Example factorial_block_261740_261990_check : zzBoolT (skirtCheck 261740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1056, source FactorialData08.lean line 1057: fixed leaf
   over rows 261990 through 262240, each row certified nonnegative. *)
Example factorial_block_261990_262240_check : zzBoolT (skirtCheck 261990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1057, source FactorialData08.lean line 1069: fixed leaf
   over rows 262240 through 262490, each row certified nonnegative. *)
Example factorial_block_262240_262490_check : zzBoolT (skirtCheck 262240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1058, source FactorialData08.lean line 1081: fixed leaf
   over rows 262490 through 262740, each row certified nonnegative. *)
Example factorial_block_262490_262740_check : zzBoolT (skirtCheck 262490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1059, source FactorialData08.lean line 1093: fixed leaf
   over rows 262740 through 262990, each row certified nonnegative. *)
Example factorial_block_262740_262990_check : zzBoolT (skirtCheck 262740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1060, source FactorialData08.lean line 1105: fixed leaf
   over rows 262990 through 263240, each row certified nonnegative. *)
Example factorial_block_262990_263240_check : zzBoolT (skirtCheck 262990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1061, source FactorialData08.lean line 1117: fixed leaf
   over rows 263240 through 263490, each row certified nonnegative. *)
Example factorial_block_263240_263490_check : zzBoolT (skirtCheck 263240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1062, source FactorialData08.lean line 1129: fixed leaf
   over rows 263490 through 263740, each row certified nonnegative. *)
Example factorial_block_263490_263740_check : zzBoolT (skirtCheck 263490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1063, source FactorialData08.lean line 1141: fixed leaf
   over rows 263740 through 263990, each row certified nonnegative. *)
Example factorial_block_263740_263990_check : zzBoolT (skirtCheck 263740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1064, source FactorialData08.lean line 1153: fixed leaf
   over rows 263990 through 264240, each row certified nonnegative. *)
Example factorial_block_263990_264240_check : zzBoolT (skirtCheck 263990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1065, source FactorialData08.lean line 1165: fixed leaf
   over rows 264240 through 264490, each row certified nonnegative. *)
Example factorial_block_264240_264490_check : zzBoolT (skirtCheck 264240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1066, source FactorialData08.lean line 1177: fixed leaf
   over rows 264490 through 264740, each row certified nonnegative. *)
Example factorial_block_264490_264740_check : zzBoolT (skirtCheck 264490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1067, source FactorialData08.lean line 1189: fixed leaf
   over rows 264740 through 264990, each row certified nonnegative. *)
Example factorial_block_264740_264990_check : zzBoolT (skirtCheck 264740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1068, source FactorialData08.lean line 1201: fixed leaf
   over rows 264990 through 265240, each row certified nonnegative. *)
Example factorial_block_264990_265240_check : zzBoolT (skirtCheck 264990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1069, source FactorialData08.lean line 1213: fixed leaf
   over rows 265240 through 265490, each row certified nonnegative. *)
Example factorial_block_265240_265490_check : zzBoolT (skirtCheck 265240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1070, source FactorialData08.lean line 1225: fixed leaf
   over rows 265490 through 265740, each row certified nonnegative. *)
Example factorial_block_265490_265740_check : zzBoolT (skirtCheck 265490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1071, source FactorialData08.lean line 1237: fixed leaf
   over rows 265740 through 265990, each row certified nonnegative. *)
Example factorial_block_265740_265990_check : zzBoolT (skirtCheck 265740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1072, source FactorialData08.lean line 1249: fixed leaf
   over rows 265990 through 266240, each row certified nonnegative. *)
Example factorial_block_265990_266240_check : zzBoolT (skirtCheck 265990 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1073, source FactorialData08.lean line 1261: fixed leaf
   over rows 266240 through 266490, each row certified nonnegative. *)
Example factorial_block_266240_266490_check : zzBoolT (skirtCheck 266240 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1074, source FactorialData08.lean line 1273: fixed leaf
   over rows 266490 through 266740, each row certified nonnegative. *)
Example factorial_block_266490_266740_check : zzBoolT (skirtCheck 266490 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Face b1-1075, source FactorialData08.lean line 1285: fixed leaf
   over rows 266740 through 266990, each row certified nonnegative. *)
Example factorial_block_266740_266990_check : zzBoolT (skirtCheck 266740 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.
