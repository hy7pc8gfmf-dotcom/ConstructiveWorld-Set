(* Mission.  Skirt certificate face (b5).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List BinNat.

Import ListNotations.

(* ==== Section 1. Identity type in Set ==== *)

(* Identity type with a fixed left index on a type in Set.  Id b true is
   inhabited exactly when b is the value true, and it is a type in Set, so a
   face stated as Id b true is carried by Set. *)
Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ==== Section 2. The two sums ==== *)

(* The (coefficient, divisor) pairs of the positive terms, in source order.
   A pair (c, d) contributes c * (n / d) with floor division. *)
Definition posTerms : list (N * N) :=
  [(1000000%N, 1%N); (1000000%N, 6%N); (1000000%N, 10%N);
  (1000000%N, 14%N); (1000000%N, 15%N); (1000000%N, 21%N);
  (1000000%N, 22%N); (1000000%N, 26%N); (1000000%N, 35%N);
  (1000000%N, 36%N); (205578%N, 39%N); (794422%N, 40%N);
  (1000000%N, 55%N); (1000000%N, 65%N); (483312%N, 88%N);
  (1000000%N, 90%N); (2000000%N, 91%N); (1000000%N, 99%N);
  (311110%N, 117%N); (1091269%N, 120%N); (3000000%N, 126%N);
  (386522%N, 140%N); (1613478%N, 143%N); (1277734%N, 168%N);
  (5205578%N, 210%N); (3402378%N, 220%N); (1000000%N, 260%N);
  (516688%N, 264%N); (193009%N, 280%N); (219841%N, 308%N);
  (1369003%N, 312%N); (1205578%N, 315%N); (2607957%N, 330%N);
  (732601%N, 390%N); (191622%N, 396%N); (2588360%N, 462%N);
  (1000000%N, 468%N); (487053%N, 504%N); (1000000%N, 520%N);
  (4234004%N, 546%N); (373953%N, 572%N); (155368%N, 585%N);
  (1000000%N, 693%N); (1794422%N, 728%N); (1066094%N, 770%N);
  (1236301%N, 780%N); (619635%N, 792%N); (894468%N, 819%N);
  (1101056%N, 910%N); (264640%N, 924%N); (633527%N, 1155%N);
  (1502425%N, 1260%N); (1063371%N, 1287%N); (929259%N, 1320%N);
  (1805477%N, 1365%N); (45745%N, 1386%N); (848487%N, 1430%N);
  (73427%N, 1980%N); (3207271%N, 2002%N); (218627%N, 2520%N);
  (91909%N, 2574%N); (1167780%N, 3080%N); (427269%N, 3465%N);
  (177542%N, 8008%N); (2466174%N, 10920%N)].

(* The (coefficient, divisor) pairs of the negative terms, in source order. *)
Definition negTerms : list (N * N) :=
  [(1000000%N, 2%N); (1000000%N, 3%N); (1000000%N, 5%N);
  (1000000%N, 7%N); (1000000%N, 11%N); (1000000%N, 13%N);
  (1000000%N, 18%N); (1000000%N, 20%N); (1000000%N, 24%N);
  (2000000%N, 30%N); (2000000%N, 42%N); (1000000%N, 44%N);
  (1000000%N, 63%N); (2000000%N, 70%N); (205578%N, 78%N);
  (277734%N, 84%N); (794422%N, 104%N); (2205578%N, 105%N);
  (2402378%N, 110%N); (2000000%N, 130%N); (219841%N, 154%N);
  (574581%N, 156%N); (1000000%N, 165%N); (483312%N, 180%N);
  (2000000%N, 182%N); (394321%N, 195%N); (1811257%N, 198%N);
  (2000000%N, 231%N); (196800%N, 234%N); (2722266%N, 252%N);
  (2205578%N, 273%N); (987431%N, 286%N); (1402378%N, 360%N);
  (718645%N, 385%N); (108788%N, 420%N); (819056%N, 429%N);
  (3277734%N, 440%N); (2000000%N, 455%N); (75412%N, 495%N);
  (1466477%N, 616%N); (4296847%N, 630%N); (2519652%N, 660%N);
  (2562012%N, 840%N); (3172687%N, 1001%N); (1939152%N, 1092%N);
  (2707420%N, 1540%N); (1955096%N, 1560%N); (523470%N, 1638%N);
  (701158%N, 2145%N); (597013%N, 2310%N); (3063059%N, 2730%N);
  (43821%N, 2772%N); (2616536%N, 3640%N); (1589734%N, 3960%N);
  (298593%N, 4095%N); (1006349%N, 4290%N); (1836980%N, 6006%N);
  (234346%N, 6435%N); (434282%N, 6552%N); (428428%N, 12870%N);
  (870478%N, 18018%N); (587950%N, 20020%N); (1220010%N, 27720%N);
  (1327486%N, 40040%N); (1373945%N, 45045%N); (1595971%N, 72072%N);
  (1522774%N, 120120%N); (1088091%N, 180180%N); (3387801%N, 360360%N)].

(* ==== Section 3. The checker ==== *)

(* The sum over a term list, added from the right as in the source
   expressions positiveFixed and negativeFixed. *)
Definition weightedSum (cs : list (N * N)) (n : N) : N :=
  fold_right (fun c acc => N.add (N.mul (fst c) (N.div n (snd c))) acc) 0%N cs.

Definition positiveFixed (n : N) : N := weightedSum posTerms n.

Definition negativeFixed (n : N) : N := weightedSum negTerms n.

(* The term c of the source checker: 1000000 for 0 < n < 60, and 0
   otherwise. *)
Definition smallBonus (n : N) : N :=
  if andb (N.ltb 0%N n) (N.ltb n 60%N) then 1000000%N else 0%N.

(* The source block checker: at each of the count inputs start, start + 1,
   ..., it requires negativeFixed n + smallBonus n <= positiveFixed n, and
   it conjoins the count results. *)
Fixpoint checkFixedBlockN (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S count' =>
      andb (N.leb (N.add (negativeFixed start) (smallBonus start))
                   (positiveFixed start))
           (checkFixedBlockN (N.succ start) count')
  end.

(* The same checker with both arguments on nat, the form the faces use: the
   block start is converted once, and the count is already nat. *)
Definition checkFixedBlock (start count : nat) : bool :=
  checkFixedBlockN (N.of_nat start) count.

(* ==== Section 4. The 25 faces ==== *)

(* One Example per source block check, named exactly as the source theorem,
   over the source judgment checkFixedBlock <start> 250 = true in Set-carried
   form.  vm_compute evaluates the 250-input block, and the kernel checks
   the conversion again when the Example is closed. *)

(* Face for the inputs [31030, 31280), FactorialData01.lean:61. *)
Example factorial_block_31030_31280_check : Id (checkFixedBlock 31030 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [31280, 31530), FactorialData01.lean:73. *)
Example factorial_block_31280_31530_check : Id (checkFixedBlock 31280 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [31530, 31780), FactorialData01.lean:85. *)
Example factorial_block_31530_31780_check : Id (checkFixedBlock 31530 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [31780, 32030), FactorialData01.lean:97. *)
Example factorial_block_31780_32030_check : Id (checkFixedBlock 31780 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [32030, 32280), FactorialData01.lean:109. *)
Example factorial_block_32030_32280_check : Id (checkFixedBlock 32030 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [32280, 32530), FactorialData01.lean:121. *)
Example factorial_block_32280_32530_check : Id (checkFixedBlock 32280 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [32530, 32780), FactorialData01.lean:133. *)
Example factorial_block_32530_32780_check : Id (checkFixedBlock 32530 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [32780, 33030), FactorialData01.lean:145. *)
Example factorial_block_32780_33030_check : Id (checkFixedBlock 32780 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [33030, 33280), FactorialData01.lean:157. *)
Example factorial_block_33030_33280_check : Id (checkFixedBlock 33030 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [33280, 33530), FactorialData01.lean:169. *)
Example factorial_block_33280_33530_check : Id (checkFixedBlock 33280 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [33530, 33780), FactorialData01.lean:181. *)
Example factorial_block_33530_33780_check : Id (checkFixedBlock 33530 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [33780, 34030), FactorialData01.lean:193. *)
Example factorial_block_33780_34030_check : Id (checkFixedBlock 33780 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [34030, 34280), FactorialData01.lean:205. *)
Example factorial_block_34030_34280_check : Id (checkFixedBlock 34030 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [34280, 34530), FactorialData01.lean:217. *)
Example factorial_block_34280_34530_check : Id (checkFixedBlock 34280 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [34530, 34780), FactorialData01.lean:229. *)
Example factorial_block_34530_34780_check : Id (checkFixedBlock 34530 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [34780, 35030), FactorialData01.lean:241. *)
Example factorial_block_34780_35030_check : Id (checkFixedBlock 34780 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [35030, 35280), FactorialData01.lean:253. *)
Example factorial_block_35030_35280_check : Id (checkFixedBlock 35030 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [35280, 35530), FactorialData01.lean:265. *)
Example factorial_block_35280_35530_check : Id (checkFixedBlock 35280 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [35530, 35780), FactorialData01.lean:277. *)
Example factorial_block_35530_35780_check : Id (checkFixedBlock 35530 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [35780, 36030), FactorialData01.lean:289. *)
Example factorial_block_35780_36030_check : Id (checkFixedBlock 35780 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [36030, 36280), FactorialData01.lean:301. *)
Example factorial_block_36030_36280_check : Id (checkFixedBlock 36030 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [36280, 36530), FactorialData01.lean:313. *)
Example factorial_block_36280_36530_check : Id (checkFixedBlock 36280 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [36530, 36780), FactorialData01.lean:325. *)
Example factorial_block_36530_36780_check : Id (checkFixedBlock 36530 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [36780, 37030), FactorialData01.lean:337. *)
Example factorial_block_36780_37030_check : Id (checkFixedBlock 36780 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [37030, 37280), FactorialData01.lean:349. *)
Example factorial_block_37030_37280_check : Id (checkFixedBlock 37030 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.
