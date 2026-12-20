(* Mission.  Skirt certificate face (b34).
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

(* Block b1-0851, donor FactorialData07.lean line 49: window [210960, 211210). *)
Example factorial_block_210960_211210_check : zzBoolT (check_fixed_block 210960 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0852, donor FactorialData07.lean line 61: window [211210, 211460). *)
Example factorial_block_211210_211460_check : zzBoolT (check_fixed_block 211210 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0853, donor FactorialData07.lean line 73: window [211460, 211710). *)
Example factorial_block_211460_211710_check : zzBoolT (check_fixed_block 211460 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0854, donor FactorialData07.lean line 85: window [211710, 211960). *)
Example factorial_block_211710_211960_check : zzBoolT (check_fixed_block 211710 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0855, donor FactorialData07.lean line 97: window [211960, 212210). *)
Example factorial_block_211960_212210_check : zzBoolT (check_fixed_block 211960 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0856, donor FactorialData07.lean line 109: window [212210, 212460). *)
Example factorial_block_212210_212460_check : zzBoolT (check_fixed_block 212210 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0857, donor FactorialData07.lean line 121: window [212460, 212710). *)
Example factorial_block_212460_212710_check : zzBoolT (check_fixed_block 212460 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0858, donor FactorialData07.lean line 133: window [212710, 212960). *)
Example factorial_block_212710_212960_check : zzBoolT (check_fixed_block 212710 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0859, donor FactorialData07.lean line 145: window [212960, 213210). *)
Example factorial_block_212960_213210_check : zzBoolT (check_fixed_block 212960 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0860, donor FactorialData07.lean line 157: window [213210, 213460). *)
Example factorial_block_213210_213460_check : zzBoolT (check_fixed_block 213210 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0861, donor FactorialData07.lean line 169: window [213460, 213710). *)
Example factorial_block_213460_213710_check : zzBoolT (check_fixed_block 213460 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0862, donor FactorialData07.lean line 181: window [213710, 213960). *)
Example factorial_block_213710_213960_check : zzBoolT (check_fixed_block 213710 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0863, donor FactorialData07.lean line 193: window [213960, 214210). *)
Example factorial_block_213960_214210_check : zzBoolT (check_fixed_block 213960 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0864, donor FactorialData07.lean line 205: window [214210, 214460). *)
Example factorial_block_214210_214460_check : zzBoolT (check_fixed_block 214210 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0865, donor FactorialData07.lean line 217: window [214460, 214710). *)
Example factorial_block_214460_214710_check : zzBoolT (check_fixed_block 214460 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0866, donor FactorialData07.lean line 229: window [214710, 214960). *)
Example factorial_block_214710_214960_check : zzBoolT (check_fixed_block 214710 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0867, donor FactorialData07.lean line 241: window [214960, 215210). *)
Example factorial_block_214960_215210_check : zzBoolT (check_fixed_block 214960 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0868, donor FactorialData07.lean line 253: window [215210, 215460). *)
Example factorial_block_215210_215460_check : zzBoolT (check_fixed_block 215210 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0869, donor FactorialData07.lean line 265: window [215460, 215710). *)
Example factorial_block_215460_215710_check : zzBoolT (check_fixed_block 215460 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0870, donor FactorialData07.lean line 277: window [215710, 215960). *)
Example factorial_block_215710_215960_check : zzBoolT (check_fixed_block 215710 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0871, donor FactorialData07.lean line 289: window [215960, 216210). *)
Example factorial_block_215960_216210_check : zzBoolT (check_fixed_block 215960 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0872, donor FactorialData07.lean line 301: window [216210, 216460). *)
Example factorial_block_216210_216460_check : zzBoolT (check_fixed_block 216210 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0873, donor FactorialData07.lean line 313: window [216460, 216710). *)
Example factorial_block_216460_216710_check : zzBoolT (check_fixed_block 216460 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0874, donor FactorialData07.lean line 325: window [216710, 216960). *)
Example factorial_block_216710_216960_check : zzBoolT (check_fixed_block 216710 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Block b1-0875, donor FactorialData07.lean line 337: window [216960, 217210). *)
Example factorial_block_216960_217210_check : zzBoolT (check_fixed_block 216960 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.
