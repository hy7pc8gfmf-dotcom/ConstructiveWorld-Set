(* Mission.  Skirt certificate face (b52).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith.

Local Open Scope N_scope.
Local Open Scope list_scope.

(* ==== Section 1. Set-carried bool identity ==== *)

(* The statement carrier of every face below is Set, after the sandbox
   kit practice of cp89_lcm_kit_leaf_ln: an identity type on bool with
   the truth value as the index.  This module declares no
   statement-level Prop. *)

Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ==== Section 2. Factorial certificate carriers (donor Weights.lean 8-149
   and FixedCheck.lean 5-16) ==== *)

(* The donor signed table factorialWeights of Weights.lean lines 8
   through 142 splits on the sign of the weight into the two pair tables
   below, divisor first and coefficient second; the split reproduces the
   donor's own expanded tables positiveFixed of FixedCheck.lean line 6
   and negativeFixed of line 8 pair for pair and in the same order, with
   65 positive and 69 negative entries. *)

Definition factorialPosWeights : list (N * N) :=
  (1, 1000000) :: (6, 1000000) :: (10, 1000000) :: (14, 1000000) ::
  (15, 1000000) :: (21, 1000000) :: (22, 1000000) :: (26, 1000000) ::
  (35, 1000000) :: (36, 1000000) :: (39, 205578) :: (40, 794422) ::
  (55, 1000000) :: (65, 1000000) :: (88, 483312) :: (90, 1000000) ::
  (91, 2000000) :: (99, 1000000) :: (117, 311110) :: (120, 1091269) ::
  (126, 3000000) :: (140, 386522) :: (143, 1613478) :: (168, 1277734) ::
  (210, 5205578) :: (220, 3402378) :: (260, 1000000) :: (264, 516688) ::
  (280, 193009) :: (308, 219841) :: (312, 1369003) :: (315, 1205578) ::
  (330, 2607957) :: (390, 732601) :: (396, 191622) :: (462, 2588360) ::
  (468, 1000000) :: (504, 487053) :: (520, 1000000) :: (546, 4234004) ::
  (572, 373953) :: (585, 155368) :: (693, 1000000) :: (728, 1794422) ::
  (770, 1066094) :: (780, 1236301) :: (792, 619635) :: (819, 894468) ::
  (910, 1101056) :: (924, 264640) :: (1155, 633527) :: (1260, 1502425) ::
  (1287, 1063371) :: (1320, 929259) :: (1365, 1805477) :: (1386, 45745) ::
  (1430, 848487) :: (1980, 73427) :: (2002, 3207271) :: (2520, 218627) ::
  (2574, 91909) :: (3080, 1167780) :: (3465, 427269) :: (8008, 177542) ::
  (10920, 2466174) :: nil.

Definition factorialNegWeights : list (N * N) :=
  (2, 1000000) :: (3, 1000000) :: (5, 1000000) :: (7, 1000000) ::
  (11, 1000000) :: (13, 1000000) :: (18, 1000000) :: (20, 1000000) ::
  (24, 1000000) :: (30, 2000000) :: (42, 2000000) :: (44, 1000000) ::
  (63, 1000000) :: (70, 2000000) :: (78, 205578) :: (84, 277734) ::
  (104, 794422) :: (105, 2205578) :: (110, 2402378) :: (130, 2000000) ::
  (154, 219841) :: (156, 574581) :: (165, 1000000) :: (180, 483312) ::
  (182, 2000000) :: (195, 394321) :: (198, 1811257) :: (231, 2000000) ::
  (234, 196800) :: (252, 2722266) :: (273, 2205578) :: (286, 987431) ::
  (360, 1402378) :: (385, 718645) :: (420, 108788) :: (429, 819056) ::
  (440, 3277734) :: (455, 2000000) :: (495, 75412) :: (616, 1466477) ::
  (630, 4296847) :: (660, 2519652) :: (840, 2562012) :: (1001, 3172687) ::
  (1092, 1939152) :: (1540, 2707420) :: (1560, 1955096) :: (1638, 523470) ::
  (2145, 701158) :: (2310, 597013) :: (2730, 3063059) :: (2772, 43821) ::
  (3640, 2616536) :: (3960, 1589734) :: (4095, 298593) :: (4290, 1006349) ::
  (6006, 1836980) :: (6435, 234346) :: (6552, 434282) :: (12870, 428428) ::
  (18018, 870478) :: (20020, 587950) :: (27720, 1220010) :: (40040, 1327486) ::
  (45045, 1373945) :: (72072, 1595971) :: (120120, 1522774) ::
  (180180, 1088091) :: (360360, 3387801) :: nil.

(* floorParts, the unsigned half of the donor floorNumerator of
   Weights.lean lines 144 through 145: the accumulated coefficient times
   n divided by the divisor, one table entry at a time. *)

Fixpoint floorParts (cs : list (N * N)) (n : N) : N :=
  match cs with
  | nil => 0
  | (d, b) :: cs' => b * (n / d) + floorParts cs' n
  end.

(* positiveFixed and negativeFixed, the donor expansions of
   FixedCheck.lean lines 6 and 8: the signed floor sum equals
   positiveFixed n - negativeFixed n, so the donor inequality is a
   comparison of these two unsigned ledgers. *)

Definition positiveFixed (n : N) : N := floorParts factorialPosWeights n.

Definition negativeFixed (n : N) : N := floorParts factorialNegWeights n.

(* checkFixedBlock, the donor block checker of FixedCheck.lean lines 11
   through 16 with the identical N interior: at each input require
   negativeFixed start + bonus <= positiveFixed start, where the bonus is
   1000000 for 0 < start < 60 and 0 otherwise, then advance the input and
   spend one unit of the count; the spent count closes the block with
   true.  The count is a nat, recursed structurally exactly as the donor
   count of line 11. *)

Fixpoint checkFixedBlock (start : N) (count : nat) : bool :=
  match count with
  | 0%nat => true
  | S c =>
      andb (N.leb (negativeFixed start
                     + (if andb (N.ltb 0 start) (N.ltb start 60)
                        then 1000000
                        else 0))
                  (positiveFixed start))
           (checkFixedBlock (N.succ start) c)
  end.

(* ==== Section 3. Batch 52 skirt faces ==== *)

(* One Example per donor leaf, named exactly as the donor faceName, over
   the exact donor judgment checkFixedBlock <start> 250.  Each proof is
   vm_compute on the judgment followed by the identity constructor; the
   kernel rechecks the computation at Qed. *)

(* Face b1-1301 (donor FactorialData10.lean line 1093), inputs 322800 <= n < 323050. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_322800_323050_check : Id (checkFixedBlock 322800 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1302 (donor FactorialData10.lean line 1105), inputs 323050 <= n < 323300. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_323050_323300_check : Id (checkFixedBlock 323050 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1303 (donor FactorialData10.lean line 1117), inputs 323300 <= n < 323550. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_323300_323550_check : Id (checkFixedBlock 323300 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1304 (donor FactorialData10.lean line 1129), inputs 323550 <= n < 323800. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_323550_323800_check : Id (checkFixedBlock 323550 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1305 (donor FactorialData10.lean line 1141), inputs 323800 <= n < 324050. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_323800_324050_check : Id (checkFixedBlock 323800 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1306 (donor FactorialData10.lean line 1153), inputs 324050 <= n < 324300. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_324050_324300_check : Id (checkFixedBlock 324050 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1307 (donor FactorialData10.lean line 1165), inputs 324300 <= n < 324550. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_324300_324550_check : Id (checkFixedBlock 324300 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1308 (donor FactorialData10.lean line 1177), inputs 324550 <= n < 324800. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_324550_324800_check : Id (checkFixedBlock 324550 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1309 (donor FactorialData10.lean line 1189), inputs 324800 <= n < 325050. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_324800_325050_check : Id (checkFixedBlock 324800 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1310 (donor FactorialData10.lean line 1201), inputs 325050 <= n < 325300. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_325050_325300_check : Id (checkFixedBlock 325050 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1311 (donor FactorialData10.lean line 1213), inputs 325300 <= n < 325550. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_325300_325550_check : Id (checkFixedBlock 325300 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1312 (donor FactorialData10.lean line 1225), inputs 325550 <= n < 325800. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_325550_325800_check : Id (checkFixedBlock 325550 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1313 (donor FactorialData10.lean line 1237), inputs 325800 <= n < 326050. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_325800_326050_check : Id (checkFixedBlock 325800 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1314 (donor FactorialData10.lean line 1249), inputs 326050 <= n < 326300. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_326050_326300_check : Id (checkFixedBlock 326050 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1315 (donor FactorialData10.lean line 1261), inputs 326300 <= n < 326550. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_326300_326550_check : Id (checkFixedBlock 326300 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1316 (donor FactorialData10.lean line 1273), inputs 326550 <= n < 326800. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_326550_326800_check : Id (checkFixedBlock 326550 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1317 (donor FactorialData10.lean line 1285), inputs 326800 <= n < 327050. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_326800_327050_check : Id (checkFixedBlock 326800 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1318 (donor FactorialData10.lean line 1297), inputs 327050 <= n < 327300. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_327050_327300_check : Id (checkFixedBlock 327050 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1319 (donor FactorialData10.lean line 1309), inputs 327300 <= n < 327550. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_327300_327550_check : Id (checkFixedBlock 327300 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1320 (donor FactorialData10.lean line 1321), inputs 327550 <= n < 327800. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_327550_327800_check : Id (checkFixedBlock 327550 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1321 (donor FactorialData10.lean line 1333), inputs 327800 <= n < 328050. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_327800_328050_check : Id (checkFixedBlock 327800 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1322 (donor FactorialData10.lean line 1345), inputs 328050 <= n < 328300. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_328050_328300_check : Id (checkFixedBlock 328050 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1323 (donor FactorialData10.lean line 1357), inputs 328300 <= n < 328550. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_328300_328550_check : Id (checkFixedBlock 328300 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1324 (donor FactorialData10.lean line 1369), inputs 328550 <= n < 328800. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_328550_328800_check : Id (checkFixedBlock 328550 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Face b1-1325 (donor FactorialData10.lean line 1381), inputs 328800 <= n < 329050. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_328800_329050_check : Id (checkFixedBlock 328800 250) true.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

