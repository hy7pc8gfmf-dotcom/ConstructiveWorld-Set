(* Mission.  Skirt certificate face (b39).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's documentation).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith.

(* ==================== Section 1. Set-carried identity ==================== *)

(* Statement faces are carried by Set through this identity type *)
(* (S02 convention), never by a statement-level Prop. *)

Inductive Id {A : Type} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ==================== Section 2. weight tables ==================== *)

(* Positive floor-sum table of the factorial weights, the donor chain of *)
(* positiveFixed in donor order, led by the 1000000 * (n / 1) term. *)
Definition posw : list (N * N) :=
  (1, 1000000)%N ::
  (6, 1000000)%N ::
  (10, 1000000)%N ::
  (14, 1000000)%N ::
  (15, 1000000)%N ::
  (21, 1000000)%N ::
  (22, 1000000)%N ::
  (26, 1000000)%N ::
  (35, 1000000)%N ::
  (36, 1000000)%N ::
  (39, 205578)%N ::
  (40, 794422)%N ::
  (55, 1000000)%N ::
  (65, 1000000)%N ::
  (88, 483312)%N ::
  (90, 1000000)%N ::
  (91, 2000000)%N ::
  (99, 1000000)%N ::
  (117, 311110)%N ::
  (120, 1091269)%N ::
  (126, 3000000)%N ::
  (140, 386522)%N ::
  (143, 1613478)%N ::
  (168, 1277734)%N ::
  (210, 5205578)%N ::
  (220, 3402378)%N ::
  (260, 1000000)%N ::
  (264, 516688)%N ::
  (280, 193009)%N ::
  (308, 219841)%N ::
  (312, 1369003)%N ::
  (315, 1205578)%N ::
  (330, 2607957)%N ::
  (390, 732601)%N ::
  (396, 191622)%N ::
  (462, 2588360)%N ::
  (468, 1000000)%N ::
  (504, 487053)%N ::
  (520, 1000000)%N ::
  (546, 4234004)%N ::
  (572, 373953)%N ::
  (585, 155368)%N ::
  (693, 1000000)%N ::
  (728, 1794422)%N ::
  (770, 1066094)%N ::
  (780, 1236301)%N ::
  (792, 619635)%N ::
  (819, 894468)%N ::
  (910, 1101056)%N ::
  (924, 264640)%N ::
  (1155, 633527)%N ::
  (1260, 1502425)%N ::
  (1287, 1063371)%N ::
  (1320, 929259)%N ::
  (1365, 1805477)%N ::
  (1386, 45745)%N ::
  (1430, 848487)%N ::
  (1980, 73427)%N ::
  (2002, 3207271)%N ::
  (2520, 218627)%N ::
  (2574, 91909)%N ::
  (3080, 1167780)%N ::
  (3465, 427269)%N ::
  (8008, 177542)%N ::
  (10920, 2466174)%N :: nil.

(* Negative floor-sum table of the factorial weights, the donor chain of *)
(* negativeFixed in donor order. *)
Definition negw : list (N * N) :=
  (2, 1000000)%N ::
  (3, 1000000)%N ::
  (5, 1000000)%N ::
  (7, 1000000)%N ::
  (11, 1000000)%N ::
  (13, 1000000)%N ::
  (18, 1000000)%N ::
  (20, 1000000)%N ::
  (24, 1000000)%N ::
  (30, 2000000)%N ::
  (42, 2000000)%N ::
  (44, 1000000)%N ::
  (63, 1000000)%N ::
  (70, 2000000)%N ::
  (78, 205578)%N ::
  (84, 277734)%N ::
  (104, 794422)%N ::
  (105, 2205578)%N ::
  (110, 2402378)%N ::
  (130, 2000000)%N ::
  (154, 219841)%N ::
  (156, 574581)%N ::
  (165, 1000000)%N ::
  (180, 483312)%N ::
  (182, 2000000)%N ::
  (195, 394321)%N ::
  (198, 1811257)%N ::
  (231, 2000000)%N ::
  (234, 196800)%N ::
  (252, 2722266)%N ::
  (273, 2205578)%N ::
  (286, 987431)%N ::
  (360, 1402378)%N ::
  (385, 718645)%N ::
  (420, 108788)%N ::
  (429, 819056)%N ::
  (440, 3277734)%N ::
  (455, 2000000)%N ::
  (495, 75412)%N ::
  (616, 1466477)%N ::
  (630, 4296847)%N ::
  (660, 2519652)%N ::
  (840, 2562012)%N ::
  (1001, 3172687)%N ::
  (1092, 1939152)%N ::
  (1540, 2707420)%N ::
  (1560, 1955096)%N ::
  (1638, 523470)%N ::
  (2145, 701158)%N ::
  (2310, 597013)%N ::
  (2730, 3063059)%N ::
  (2772, 43821)%N ::
  (3640, 2616536)%N ::
  (3960, 1589734)%N ::
  (4095, 298593)%N ::
  (4290, 1006349)%N ::
  (6006, 1836980)%N ::
  (6435, 234346)%N ::
  (6552, 434282)%N ::
  (12870, 428428)%N ::
  (18018, 870478)%N ::
  (20020, 587950)%N ::
  (27720, 1220010)%N ::
  (40040, 1327486)%N ::
  (45045, 1373945)%N ::
  (72072, 1595971)%N ::
  (120120, 1522774)%N ::
  (180180, 1088091)%N ::
  (360360, 3387801)%N :: nil.

(* ==================== Section 3. pointwise check ==================== *)

(* coefficient times floor(n / d), summed over a table *)
Fixpoint wsum (n : N) (l : list (N * N)) : N :=
  match l with
  | nil => 0%N
  | cons (d, c) t => c * N.div n d + wsum n t
  end.

(* the small-window uplift of the donor check: 1000000 while 0 < n < 60 *)
Definition uplift (n : N) : N :=
  if andb (N.ltb 0%N n) (N.ltb n 60%N) then 1000000%N else 0%N.

(* the two expanded floor sums of the donor fixed leaf *)
Definition possum (n : N) : N := wsum n posw.
Definition negsum (n : N) : N := wsum n negw.

(* the point condition: negative side plus uplift below positive side *)
Definition point_ok (n : N) : bool :=
  N.leb (negsum n + uplift n) (possum n).

(* scan of one window of count consecutive inputs, one comparison per point *)
Fixpoint block_loop (s : N) (count : nat) : bool :=
  match count with
  | 0%nat => true
  | S c => andb (point_ok s) (block_loop (N.succ s) c)
  end.

(* the donor block check at a nat start over count inputs, donor form *)
Definition check_fixed_block (start count : nat) : bool :=
  block_loop (N.of_nat start) count.

(* ==================== Section 4. the 25 b39 faces ==================== *)

(* donor b1-0976: FactorialData08.lean:97 *)
Example factorial_block_241990_242240_check : Id (check_fixed_block 241990%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0977: FactorialData08.lean:109 *)
Example factorial_block_242240_242490_check : Id (check_fixed_block 242240%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0978: FactorialData08.lean:121 *)
Example factorial_block_242490_242740_check : Id (check_fixed_block 242490%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0979: FactorialData08.lean:133 *)
Example factorial_block_242740_242990_check : Id (check_fixed_block 242740%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0980: FactorialData08.lean:145 *)
Example factorial_block_242990_243240_check : Id (check_fixed_block 242990%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0981: FactorialData08.lean:157 *)
Example factorial_block_243240_243490_check : Id (check_fixed_block 243240%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0982: FactorialData08.lean:169 *)
Example factorial_block_243490_243740_check : Id (check_fixed_block 243490%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0983: FactorialData08.lean:181 *)
Example factorial_block_243740_243990_check : Id (check_fixed_block 243740%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0984: FactorialData08.lean:193 *)
Example factorial_block_243990_244240_check : Id (check_fixed_block 243990%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0985: FactorialData08.lean:205 *)
Example factorial_block_244240_244490_check : Id (check_fixed_block 244240%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0986: FactorialData08.lean:217 *)
Example factorial_block_244490_244740_check : Id (check_fixed_block 244490%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0987: FactorialData08.lean:229 *)
Example factorial_block_244740_244990_check : Id (check_fixed_block 244740%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0988: FactorialData08.lean:241 *)
Example factorial_block_244990_245240_check : Id (check_fixed_block 244990%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0989: FactorialData08.lean:253 *)
Example factorial_block_245240_245490_check : Id (check_fixed_block 245240%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0990: FactorialData08.lean:265 *)
Example factorial_block_245490_245740_check : Id (check_fixed_block 245490%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0991: FactorialData08.lean:277 *)
Example factorial_block_245740_245990_check : Id (check_fixed_block 245740%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0992: FactorialData08.lean:289 *)
Example factorial_block_245990_246240_check : Id (check_fixed_block 245990%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0993: FactorialData08.lean:301 *)
Example factorial_block_246240_246490_check : Id (check_fixed_block 246240%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0994: FactorialData08.lean:313 *)
Example factorial_block_246490_246740_check : Id (check_fixed_block 246490%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0995: FactorialData08.lean:325 *)
Example factorial_block_246740_246990_check : Id (check_fixed_block 246740%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0996: FactorialData08.lean:337 *)
Example factorial_block_246990_247240_check : Id (check_fixed_block 246990%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0997: FactorialData08.lean:349 *)
Example factorial_block_247240_247490_check : Id (check_fixed_block 247240%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0998: FactorialData08.lean:361 *)
Example factorial_block_247490_247740_check : Id (check_fixed_block 247490%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-0999: FactorialData08.lean:373 *)
Example factorial_block_247740_247990_check : Id (check_fixed_block 247740%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-1000: FactorialData08.lean:385 *)
Example factorial_block_247990_248240_check : Id (check_fixed_block 247990%nat 250%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.
