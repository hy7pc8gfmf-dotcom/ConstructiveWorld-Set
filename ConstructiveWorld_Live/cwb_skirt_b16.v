(* cwb_skirt_b16.v -- skirt certificate face (b16).
   Purpose.  Twenty-five block checks of the factorial digit certificate:
     each face carries one boolean block judgment over a 250-input window
     and closes by kernel-checked conversion.
   Interface.  imports Stdlib List and BinNat (with list notations); exports
     the certificate tables, the block checker and the twenty-five
     block-check statements listed below.
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in the
     docs and ledger faces of this repository).
   Evidence.  every statement closes by kernel-checked conversion and the
     module carries no assumption commands.
   Exit-codes.  coqc must exit 0 on this module; any other exit code is red.
   Mission.  Skirt certificate face (b16).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List BinNat.

Import ListNotations.

(* ==================== Section 1: Set-carried boolean identity ==================== *)

(* Identity type on a Set carrier with a fixed left index.  Id b true is
   inhabited exactly when b is true, and it lives in Set, so a face stated
   as Id b true is carried by Set. *)
Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ==================== Section 2: the certificate sums ==================== *)

(* The (coefficient, divisor) pairs of the positive summands, in source
   order.  A pair (c, d) contributes c * (n / d) with floor division. *)
Definition posTerms : list (N * N) :=[
  (1000000%N, 1%N); (1000000%N, 6%N); (1000000%N, 10%N);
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

(* The (coefficient, divisor) pairs of the absolute values of the negative
   summands, in source order. *)
Definition negTerms : list (N * N) :=[
  (1000000%N, 2%N); (1000000%N, 3%N); (1000000%N, 5%N);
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

(* The sum over a term list, added from the right as in the source
   expressions positiveFixed and negativeFixed. *)
Definition weightedSum (cs : list (N * N)) (n : N) : N :=
  fold_right (fun c acc => N.add (N.mul (fst c) (N.div n (snd c))) acc) 0%N cs.

Definition positiveFixed (n : N) : N := weightedSum posTerms n.

Definition negativeFixed (n : N) : N := weightedSum negTerms n.

(* The correction c: 1000000 for 0 < n < 60, and 0 otherwise. *)
Definition smallBonus (n : N) : N :=
  if andb (N.ltb 0%N n) (N.ltb n 60%N) then 1000000%N else 0%N.

(* The source block checker: at each of the count inputs start, start + 1,
   ..., require negativeFixed n + smallBonus n <= positiveFixed n, and
   conjoin the count results. *)
Fixpoint checkFixedBlockN (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S count' =>
      andb (N.leb (N.add (negativeFixed start) (smallBonus start))
                   (positiveFixed start))
           (checkFixedBlockN (N.succ start) count')
  end.

(* The same checker on the nat surface of the faces: the block start is
   converted once, and the count is already nat. *)
Definition checkFixedBlock (start count : nat) : bool :=
  checkFixedBlockN (N.of_nat start) count.

(* ==================== Section 3: the 25 faces ==================== *)

(* One statement per block below, over the judgment
   checkFixedBlock <start> 250 = true in Set-carried form.  vm_compute
   evaluates the 250-input block, and the kernel checks the conversion
   again when the statement is closed. *)

(* Face for the inputs [99340, 99590). *)
Example factorial_block_99340_99590_check : Id (checkFixedBlock 99340 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [99590, 99840). *)
Example factorial_block_99590_99840_check : Id (checkFixedBlock 99590 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [99840, 100090). *)
Example factorial_block_99840_100090_check : Id (checkFixedBlock 99840 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [100090, 100340). *)
Example factorial_block_100090_100340_check : Id (checkFixedBlock 100090 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [100340, 100590). *)
Example factorial_block_100340_100590_check : Id (checkFixedBlock 100340 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [100590, 100840). *)
Example factorial_block_100590_100840_check : Id (checkFixedBlock 100590 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [100840, 101090). *)
Example factorial_block_100840_101090_check : Id (checkFixedBlock 100840 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [101090, 101340). *)
Example factorial_block_101090_101340_check : Id (checkFixedBlock 101090 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [101340, 101590). *)
Example factorial_block_101340_101590_check : Id (checkFixedBlock 101340 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [101590, 101840). *)
Example factorial_block_101590_101840_check : Id (checkFixedBlock 101590 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [101840, 102090). *)
Example factorial_block_101840_102090_check : Id (checkFixedBlock 101840 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [102090, 102340). *)
Example factorial_block_102090_102340_check : Id (checkFixedBlock 102090 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [102340, 102590). *)
Example factorial_block_102340_102590_check : Id (checkFixedBlock 102340 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [102590, 102840). *)
Example factorial_block_102590_102840_check : Id (checkFixedBlock 102590 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [102840, 103090). *)
Example factorial_block_102840_103090_check : Id (checkFixedBlock 102840 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [103090, 103340). *)
Example factorial_block_103090_103340_check : Id (checkFixedBlock 103090 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [103340, 103590). *)
Example factorial_block_103340_103590_check : Id (checkFixedBlock 103340 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [103590, 103840). *)
Example factorial_block_103590_103840_check : Id (checkFixedBlock 103590 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [103840, 104090). *)
Example factorial_block_103840_104090_check : Id (checkFixedBlock 103840 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [104090, 104340). *)
Example factorial_block_104090_104340_check : Id (checkFixedBlock 104090 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [104340, 104590). *)
Example factorial_block_104340_104590_check : Id (checkFixedBlock 104340 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [104590, 104840). *)
Example factorial_block_104590_104840_check : Id (checkFixedBlock 104590 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [104840, 105090). *)
Example factorial_block_104840_105090_check : Id (checkFixedBlock 104840 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [105090, 105340). *)
Example factorial_block_105090_105340_check : Id (checkFixedBlock 105090 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face for the inputs [105340, 105590). *)
Example factorial_block_105340_105590_check : Id (checkFixedBlock 105340 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.
