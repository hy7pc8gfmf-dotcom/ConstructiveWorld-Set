(* Mission.  Skirt certificate face (b27).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List BinNat Bool.
Import ListNotations.

(* ==================== Section 1. Set-carried truth carrier ==================== *)

(* Boolean-carried truth value: truth branch unit, falsehood branch        *)
(* Empty_set.  An inhabitant of zzBoolT b exists exactly when b is true,   *)
(* so a face stated over it is carried by Set. *)
Definition zzBoolT (b : bool) : Set :=
  match b with true => unit | false => Empty_set end.

(* ==================== Section 2. Weight tables and the floor-sum engine ==================== *)

(* Integer weights of the period-360360 factorial certificate at scale      *)
(* 10^6, split by sign: positive_terms holds the summands of positiveFixed, *)
(* negative_terms holds the absolute values of the summands of              *)
(* negativeFixed. Division floor n d and the whole engine run on the        *)
(* binary naturals N; every function is pure and Stdlib-derived. *)
Open Scope N_scope.

Definition positive_terms : list (N * N) :=
  [(1, 1000000);
   (6, 1000000);
   (10, 1000000);
   (14, 1000000);
   (15, 1000000);
   (21, 1000000);
   (22, 1000000);
   (26, 1000000);
   (35, 1000000);
   (36, 1000000);
   (39, 205578);
   (40, 794422);
   (55, 1000000);
   (65, 1000000);
   (88, 483312);
   (90, 1000000);
   (91, 2000000);
   (99, 1000000);
   (117, 311110);
   (120, 1091269);
   (126, 3000000);
   (140, 386522);
   (143, 1613478);
   (168, 1277734);
   (210, 5205578);
   (220, 3402378);
   (260, 1000000);
   (264, 516688);
   (280, 193009);
   (308, 219841);
   (312, 1369003);
   (315, 1205578);
   (330, 2607957);
   (390, 732601);
   (396, 191622);
   (462, 2588360);
   (468, 1000000);
   (504, 487053);
   (520, 1000000);
   (546, 4234004);
   (572, 373953);
   (585, 155368);
   (693, 1000000);
   (728, 1794422);
   (770, 1066094);
   (780, 1236301);
   (792, 619635);
   (819, 894468);
   (910, 1101056);
   (924, 264640);
   (1155, 633527);
   (1260, 1502425);
   (1287, 1063371);
   (1320, 929259);
   (1365, 1805477);
   (1386, 45745);
   (1430, 848487);
   (1980, 73427);
   (2002, 3207271);
   (2520, 218627);
   (2574, 91909);
   (3080, 1167780);
   (3465, 427269);
   (8008, 177542);
   (10920, 2466174)].

Definition negative_terms : list (N * N) :=
  [(2, 1000000);
   (3, 1000000);
   (5, 1000000);
   (7, 1000000);
   (11, 1000000);
   (13, 1000000);
   (18, 1000000);
   (20, 1000000);
   (24, 1000000);
   (30, 2000000);
   (42, 2000000);
   (44, 1000000);
   (63, 1000000);
   (70, 2000000);
   (78, 205578);
   (84, 277734);
   (104, 794422);
   (105, 2205578);
   (110, 2402378);
   (130, 2000000);
   (154, 219841);
   (156, 574581);
   (165, 1000000);
   (180, 483312);
   (182, 2000000);
   (195, 394321);
   (198, 1811257);
   (231, 2000000);
   (234, 196800);
   (252, 2722266);
   (273, 2205578);
   (286, 987431);
   (360, 1402378);
   (385, 718645);
   (420, 108788);
   (429, 819056);
   (440, 3277734);
   (455, 2000000);
   (495, 75412);
   (616, 1466477);
   (630, 4296847);
   (660, 2519652);
   (840, 2562012);
   (1001, 3172687);
   (1092, 1939152);
   (1540, 2707420);
   (1560, 1955096);
   (1638, 523470);
   (2145, 701158);
   (2310, 597013);
   (2730, 3063059);
   (2772, 43821);
   (3640, 2616536);
   (3960, 1589734);
   (4095, 298593);
   (4290, 1006349);
   (6006, 1836980);
   (6435, 234346);
   (6552, 434282);
   (12870, 428428);
   (18018, 870478);
   (20020, 587950);
   (27720, 1220010);
   (40040, 1327486);
   (45045, 1373945);
   (72072, 1595971);
   (120120, 1522774);
   (180180, 1088091);
   (360360, 3387801)].

Definition sum_terms (cs : list (N * N)) (n : N) : N :=
  fold_right (fun dw acc => N.add (N.mul (snd dw) (N.div n (fst dw))) acc) 0 cs.

Definition posFixedN (n : N) : N := sum_terms positive_terms n.

Definition negFixedN (n : N) : N := sum_terms negative_terms n.

(* One block input: negativeFixed m plus the small-input correction,        *)
(* bounded by positiveFixed m. *)
Definition check_pointN (m : N) : bool :=
  N.leb (N.add (negFixedN m)
               (if andb (N.ltb 0 m) (N.ltb m 60) then 1000000 else 0))
        (posFixedN m).

(* The block scan over count consecutive inputs. *)
Fixpoint checkFixedBlockN (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S c => andb (check_pointN start) (checkFixedBlockN (N.succ start) c)
  end.

Close Scope N_scope.

(* ==================== Section 3. nat-carried interface ==================== *)

(* The same quantities on the nat carrier of the faces; conversion in and   *)
(* out of the binary representation is pure and Stdlib-derived. *)
Definition positiveFixed (n : nat) : nat := N.to_nat (posFixedN (N.of_nat n)).

Definition negativeFixed (n : nat) : nat := N.to_nat (negFixedN (N.of_nat n)).

Definition check_point (m : nat) : bool :=
  Nat.leb (Nat.add (negativeFixed m)
                   (if andb (Nat.ltb 0 m) (Nat.ltb m 60) then 1000000 else 0))
          (positiveFixed m).

Definition checkFixedBlock (start count : nat) : bool :=
  checkFixedBlockN (N.of_nat start) count.

(* ==================== Section 4. Faces ==================== *)

(* Each face is one block certificate in Set-carried form; vm_compute       *)
(* evaluates the 250-input block and the kernel replays the same            *)
(* computation when the face is closed. *)

(* Inputs [167650, 167900). *)
Example factorial_block_167650_167900_check : zzBoolT (checkFixedBlock 167650 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [167900, 168150). *)
Example factorial_block_167900_168150_check : zzBoolT (checkFixedBlock 167900 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [168150, 168400). *)
Example factorial_block_168150_168400_check : zzBoolT (checkFixedBlock 168150 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [168400, 168650). *)
Example factorial_block_168400_168650_check : zzBoolT (checkFixedBlock 168400 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [168650, 168900). *)
Example factorial_block_168650_168900_check : zzBoolT (checkFixedBlock 168650 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [168900, 169150). *)
Example factorial_block_168900_169150_check : zzBoolT (checkFixedBlock 168900 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [169150, 169400). *)
Example factorial_block_169150_169400_check : zzBoolT (checkFixedBlock 169150 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [169400, 169650). *)
Example factorial_block_169400_169650_check : zzBoolT (checkFixedBlock 169400 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [169650, 169900). *)
Example factorial_block_169650_169900_check : zzBoolT (checkFixedBlock 169650 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [169900, 170150). *)
Example factorial_block_169900_170150_check : zzBoolT (checkFixedBlock 169900 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [170150, 170400). *)
Example factorial_block_170150_170400_check : zzBoolT (checkFixedBlock 170150 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [170400, 170650). *)
Example factorial_block_170400_170650_check : zzBoolT (checkFixedBlock 170400 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [170650, 170900). *)
Example factorial_block_170650_170900_check : zzBoolT (checkFixedBlock 170650 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [170900, 171150). *)
Example factorial_block_170900_171150_check : zzBoolT (checkFixedBlock 170900 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [171150, 171400). *)
Example factorial_block_171150_171400_check : zzBoolT (checkFixedBlock 171150 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [171400, 171650). *)
Example factorial_block_171400_171650_check : zzBoolT (checkFixedBlock 171400 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [171650, 171900). *)
Example factorial_block_171650_171900_check : zzBoolT (checkFixedBlock 171650 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [171900, 172150). *)
Example factorial_block_171900_172150_check : zzBoolT (checkFixedBlock 171900 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [172150, 172400). *)
Example factorial_block_172150_172400_check : zzBoolT (checkFixedBlock 172150 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [172400, 172650). *)
Example factorial_block_172400_172650_check : zzBoolT (checkFixedBlock 172400 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [172650, 172900). *)
Example factorial_block_172650_172900_check : zzBoolT (checkFixedBlock 172650 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [172900, 173150). *)
Example factorial_block_172900_173150_check : zzBoolT (checkFixedBlock 172900 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [173150, 173400). *)
Example factorial_block_173150_173400_check : zzBoolT (checkFixedBlock 173150 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [173400, 173650). *)
Example factorial_block_173400_173650_check : zzBoolT (checkFixedBlock 173400 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

(* Inputs [173650, 173900). *)
Example factorial_block_173650_173900_check : zzBoolT (checkFixedBlock 173650 250).
Proof. vm_compute. exact tt. (* GRADE: C *) Qed.

