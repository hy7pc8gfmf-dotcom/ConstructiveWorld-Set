(* Mission.  Skirt certificate face (b11).
   Purpose.  the 25 leaf faces of batch 11: 25 factorial blocks of
     250 consecutive n each, spanning 68310 to 74560, one Id-carried
     boolean judgment per block.
   Interface.  the function faces posTerms, negTerms, weightedSum,
     positiveFixed, negativeFixed, smallBonus, checkFixedBlockN, and
     checkFixedBlock (start count : nat) : bool; the 25 Example faces
     factorial_block_<start>_<end>_check, each
     Id (checkFixedBlock start 250) true.
   Dependencies.  the standard library.
   References.  the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Evidence.  every block judgment closes by vm_compute kernel
     conversion and the id_refl face of the Set-carried Id witness.
   Constructivity.  every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Exit-codes.  none of its own; the leaf defines no process exit
     code, and every command it cites keeps the codes declared by its
     owning tool.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List BinNat.
Import ListNotations.

(* ==================== Set-carried boolean truth witness ==================== *)

(* The Id witness of the S02_CauchyComplete tree convention: a face of
   type Id b true carries the judgment b = true over Set, with no
   statement-level Prop declaration. *)
Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ==================== pure function layer ==================== *)

(* The (coefficient, divisor) pairs of the expanded certificate
   numerator, in donor order; each term is coeff * (n / d), exactly the
   donor term shape, over the constructive binary surface. *)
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

Definition weightedSum (cs : list (N * N)) (n : N) : N :=
  fold_right (fun c acc => N.add (N.mul (fst c) (N.div n (snd c))) acc) 0%N cs.

Definition positiveFixed (n : N) : N := weightedSum posTerms n.

Definition negativeFixed (n : N) : N := weightedSum negTerms n.

(* The donor small-value bonus: 1000000 exactly on 0 < n < 60, else 0.
   Every block start of this batch exceeds 60, so the bonus vanishes on
   all faces carried here. *)
Definition smallBonus (n : N) : N :=
  if andb (N.ltb 0%N n) (N.ltb n 60%N) then 1000000%N else 0%N.

(* The donor block checker on the binary surface: one nat-leb judgment
   per n of the block, walking the block by binary succession. *)
Fixpoint checkFixedBlockN (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S count' =>
      andb (N.leb (N.add (negativeFixed start) (smallBonus start))
                   (positiveFixed start))
           (checkFixedBlockN (N.succ start) count')
  end.

(* The face surface: nat literals in, boolean judgment out, with one
   binary conversion of the block start at the entry. *)
Definition checkFixedBlock (start count : nat) : bool :=
  checkFixedBlockN (N.of_nat start) count.

(* ==================== the 25 leaf faces of batch 11 ==================== *)

Example factorial_block_68310_68560_check :
  Id (checkFixedBlock 68310 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_68560_68810_check :
  Id (checkFixedBlock 68560 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_68810_69060_check :
  Id (checkFixedBlock 68810 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_69060_69310_check :
  Id (checkFixedBlock 69060 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_69310_69560_check :
  Id (checkFixedBlock 69310 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_69560_69810_check :
  Id (checkFixedBlock 69560 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_69810_70060_check :
  Id (checkFixedBlock 69810 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_70060_70310_check :
  Id (checkFixedBlock 70060 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_70310_70560_check :
  Id (checkFixedBlock 70310 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_70560_70810_check :
  Id (checkFixedBlock 70560 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_70810_71060_check :
  Id (checkFixedBlock 70810 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_71060_71310_check :
  Id (checkFixedBlock 71060 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_71310_71560_check :
  Id (checkFixedBlock 71310 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_71560_71810_check :
  Id (checkFixedBlock 71560 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_71810_72060_check :
  Id (checkFixedBlock 71810 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_72060_72310_check :
  Id (checkFixedBlock 72060 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_72310_72560_check :
  Id (checkFixedBlock 72310 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_72560_72810_check :
  Id (checkFixedBlock 72560 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_72810_73060_check :
  Id (checkFixedBlock 72810 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_73060_73310_check :
  Id (checkFixedBlock 73060 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_73310_73560_check :
  Id (checkFixedBlock 73310 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_73560_73810_check :
  Id (checkFixedBlock 73560 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_73810_74060_check :
  Id (checkFixedBlock 73810 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_74060_74310_check :
  Id (checkFixedBlock 74060 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Example factorial_block_74310_74560_check :
  Id (checkFixedBlock 74310 250) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.
