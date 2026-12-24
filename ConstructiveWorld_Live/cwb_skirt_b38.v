(* Mission. Skirt certificate face (b38).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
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

(* Block b1-0951, donor FactorialData07.lean line 1249: window [235960, 236210). *)
Example factorial_block_235960_236210_check : zzBoolT (check_fixed_block 235960 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0952, donor FactorialData07.lean line 1261: window [236210, 236460). *)
Example factorial_block_236210_236460_check : zzBoolT (check_fixed_block 236210 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0953, donor FactorialData07.lean line 1273: window [236460, 236710). *)
Example factorial_block_236460_236710_check : zzBoolT (check_fixed_block 236460 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0954, donor FactorialData07.lean line 1285: window [236710, 236960). *)
Example factorial_block_236710_236960_check : zzBoolT (check_fixed_block 236710 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0955, donor FactorialData07.lean line 1297: window [236960, 237210). *)
Example factorial_block_236960_237210_check : zzBoolT (check_fixed_block 236960 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0956, donor FactorialData07.lean line 1309: window [237210, 237460). *)
Example factorial_block_237210_237460_check : zzBoolT (check_fixed_block 237210 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0957, donor FactorialData07.lean line 1321: window [237460, 237710). *)
Example factorial_block_237460_237710_check : zzBoolT (check_fixed_block 237460 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0958, donor FactorialData07.lean line 1333: window [237710, 237960). *)
Example factorial_block_237710_237960_check : zzBoolT (check_fixed_block 237710 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0959, donor FactorialData07.lean line 1345: window [237960, 238210). *)
Example factorial_block_237960_238210_check : zzBoolT (check_fixed_block 237960 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0960, donor FactorialData07.lean line 1357: window [238210, 238460). *)
Example factorial_block_238210_238460_check : zzBoolT (check_fixed_block 238210 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0961, donor FactorialData07.lean line 1369: window [238460, 238710). *)
Example factorial_block_238460_238710_check : zzBoolT (check_fixed_block 238460 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0962, donor FactorialData07.lean line 1381: window [238710, 238960). *)
Example factorial_block_238710_238960_check : zzBoolT (check_fixed_block 238710 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0963, donor FactorialData07.lean line 1393: window [238960, 239210). *)
Example factorial_block_238960_239210_check : zzBoolT (check_fixed_block 238960 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0964, donor FactorialData07.lean line 1405: window [239210, 239460). *)
Example factorial_block_239210_239460_check : zzBoolT (check_fixed_block 239210 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0965, donor FactorialData07.lean line 1417: window [239460, 239710). *)
Example factorial_block_239460_239710_check : zzBoolT (check_fixed_block 239460 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0966, donor FactorialData07.lean line 1429: window [239710, 239960). *)
Example factorial_block_239710_239960_check : zzBoolT (check_fixed_block 239710 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0967, donor FactorialData07.lean line 1441: window [239960, 240210). *)
Example factorial_block_239960_240210_check : zzBoolT (check_fixed_block 239960 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0968, donor FactorialData07.lean line 1453: window [240210, 240240). *)
Example factorial_block_240210_240240_check : zzBoolT (check_fixed_block 240210 30).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0969, donor FactorialData08.lean line 13: window [240240, 240490). *)
Example factorial_block_240240_240490_check : zzBoolT (check_fixed_block 240240 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0970, donor FactorialData08.lean line 25: window [240490, 240740). *)
Example factorial_block_240490_240740_check : zzBoolT (check_fixed_block 240490 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0971, donor FactorialData08.lean line 37: window [240740, 240990). *)
Example factorial_block_240740_240990_check : zzBoolT (check_fixed_block 240740 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0972, donor FactorialData08.lean line 49: window [240990, 241240). *)
Example factorial_block_240990_241240_check : zzBoolT (check_fixed_block 240990 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0973, donor FactorialData08.lean line 61: window [241240, 241490). *)
Example factorial_block_241240_241490_check : zzBoolT (check_fixed_block 241240 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0974, donor FactorialData08.lean line 73: window [241490, 241740). *)
Example factorial_block_241490_241740_check : zzBoolT (check_fixed_block 241490 250).
Proof. vm_compute. exact tt. Qed.

(* Block b1-0975, donor FactorialData08.lean line 85: window [241740, 241990). *)
Example factorial_block_241740_241990_check : zzBoolT (check_fixed_block 241740 250).
Proof. vm_compute. exact tt. Qed.
