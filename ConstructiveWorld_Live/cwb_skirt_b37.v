(* Mission.  Skirt certificate face (b37).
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

(* Positive floor-sum table of the factorial weights, the donor chain *)
(* after the leading 1000000 * (n / 1) term (kept explicit below). *)
Definition posw : list (N * N) :=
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

(* Negative floor-sum table of the factorial weights. *)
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
Definition possum (n : N) : N := 1000000%N * N.div n 1%N + wsum n posw.
Definition negsum (n : N) : N := wsum n negw.

(* the point condition: negative side plus uplift below positive side *)
Definition point_ok (n : N) : bool :=
  N.leb (negsum n + uplift n) (possum n).

(* scan of one 250-wide window, one comparison per point *)
Fixpoint block_loop (s : N) (count : nat) : bool :=
  match count with
  | 0%nat => true
  | S c => andb (point_ok s) (block_loop (N.succ s) c)
  end.

(* the block check at a nat start, 250 points, donor form *)
Definition check_fixed_block (lo : nat) : bool :=
  block_loop (N.of_nat lo) 250%nat.

(* ==================== Section 4. the 25 b37 faces ==================== *)

(* donor b1-926: FactorialData07.lean:949 *)
Example factorial_block_229710_229960_check : Id (check_fixed_block 229710%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-927: FactorialData07.lean:961 *)
Example factorial_block_229960_230210_check : Id (check_fixed_block 229960%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-928: FactorialData07.lean:973 *)
Example factorial_block_230210_230460_check : Id (check_fixed_block 230210%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-929: FactorialData07.lean:985 *)
Example factorial_block_230460_230710_check : Id (check_fixed_block 230460%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-930: FactorialData07.lean:997 *)
Example factorial_block_230710_230960_check : Id (check_fixed_block 230710%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-931: FactorialData07.lean:1009 *)
Example factorial_block_230960_231210_check : Id (check_fixed_block 230960%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-932: FactorialData07.lean:1021 *)
Example factorial_block_231210_231460_check : Id (check_fixed_block 231210%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-933: FactorialData07.lean:1033 *)
Example factorial_block_231460_231710_check : Id (check_fixed_block 231460%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-934: FactorialData07.lean:1045 *)
Example factorial_block_231710_231960_check : Id (check_fixed_block 231710%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-935: FactorialData07.lean:1057 *)
Example factorial_block_231960_232210_check : Id (check_fixed_block 231960%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-936: FactorialData07.lean:1069 *)
Example factorial_block_232210_232460_check : Id (check_fixed_block 232210%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-937: FactorialData07.lean:1081 *)
Example factorial_block_232460_232710_check : Id (check_fixed_block 232460%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-938: FactorialData07.lean:1093 *)
Example factorial_block_232710_232960_check : Id (check_fixed_block 232710%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-939: FactorialData07.lean:1105 *)
Example factorial_block_232960_233210_check : Id (check_fixed_block 232960%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-940: FactorialData07.lean:1117 *)
Example factorial_block_233210_233460_check : Id (check_fixed_block 233210%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-941: FactorialData07.lean:1129 *)
Example factorial_block_233460_233710_check : Id (check_fixed_block 233460%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-942: FactorialData07.lean:1141 *)
Example factorial_block_233710_233960_check : Id (check_fixed_block 233710%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-943: FactorialData07.lean:1153 *)
Example factorial_block_233960_234210_check : Id (check_fixed_block 233960%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-944: FactorialData07.lean:1165 *)
Example factorial_block_234210_234460_check : Id (check_fixed_block 234210%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-945: FactorialData07.lean:1177 *)
Example factorial_block_234460_234710_check : Id (check_fixed_block 234460%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-946: FactorialData07.lean:1189 *)
Example factorial_block_234710_234960_check : Id (check_fixed_block 234710%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-947: FactorialData07.lean:1201 *)
Example factorial_block_234960_235210_check : Id (check_fixed_block 234960%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-948: FactorialData07.lean:1213 *)
Example factorial_block_235210_235460_check : Id (check_fixed_block 235210%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-949: FactorialData07.lean:1225 *)
Example factorial_block_235460_235710_check : Id (check_fixed_block 235460%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* donor b1-950: FactorialData07.lean:1237 *)
Example factorial_block_235710_235960_check : Id (check_fixed_block 235710%nat) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.
