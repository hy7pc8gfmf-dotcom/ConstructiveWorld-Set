(* ConstructiveWorld-Set -- the tex-pinned Lambda judgment face of the 15 UNDECIDED
   rows (wave-mu-074 s1), machine-emitted from the run of record. Dependencies. Stdlib Arith.PeanoNat, List, QArith.QArith, QArith.Qminmax, ZArith.ZArith; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)

(** * piu_zzc_undec_lambda_pin: statement-only judgment face of the wave-mu-074
      tex-pinned Lambda re-judgment batch (SETCI-RSI-MU-074).

    Mission.  Closed nat/Q/Z arithmetic faces of the 15 UNDECIDED rows of the
      V-VSWEEP batches 1 and 2, re-judged on the Giraudin tex Lambda face
      (szzb_family.tex md5 c9adb2a2a04d700649d162e14504ddde, ancillary
      verify_szzb.py md5 64148e34dc0b4a5b4972 4636ae7c5865) under the prereg
      s1/prereg-mu074-lambda-pin.md (md5 2ce23f96f7f1284652abf2aa58d43c42):
        - per-row minus-branch geometry: Machin residual zero, primitive gcd 1,
          grouping N > M (the |w|/P > 1 face);
        - per-row 2-adic weight faces: half-of-v2 counts of the norms of P+w and
          P-w (count2 n = the number of halving steps of n down to odd);
        - per-row content faces: the two gcds of (P+-u, v) whose odd prime parts
          carry the e_q exponents of the c_q term;
        - per-row c2 faces in both the greedy assembly and the tex regime form,
          agreeing on every row (all rows carry both weights >= 1);
        - the run of record verdict labels as a data list (all SURVIVOR-CERT on
          the preregistered band criteria with the pinned Lambda) with its count;
        - the two tex calibration rows (5,1+2i) and (29,1+12i): their c2 values
          5/2 and 7/2 reproduce the tex calibration prints verbatim.

    Scope honesty (E-a anchor).  This file proves nat/Q/Z closed arithmetic
      faces only.  It claims NOTHING about mu, Lambda as a number, S, s, ln, W,
      pi, or about any irrationality-measure improvement.  The battery's
      SURVIVOR-CERT verdict labels are data of the run of record (battery md5
      %s, three shots byte-identical); their measure semantics ride the
      preregistered band convention and carry [PILOT-READING] in the wave
      volume.  No Reals, no transcendental content, no classical logic, no
      axiom, no 承认式, no Hypothesis, no Section variable. *)

Require Import QArith.QArith.
Require Import QArith.Qminmax.
Require Import ZArith.ZArith.
Require Import Arith.PeanoNat.
Require Import List.
Import ListNotations.
Open Scope Q_scope.

(* number of halving steps of n down to odd: half of v2, the 2-adic weight *)
Fixpoint halve (n : nat) : nat :=
  match n with
  | O => O
  | S O => O
  | S (S m) => S (halve m)
  end.

Fixpoint even2 (n : nat) : bool :=
  match n with
  | O => true
  | S O => false
  | S (S m) => even2 m
  end.

Fixpoint count2f (fuel : nat) (n : nat) : nat :=
  match fuel with
  | O => O
  | S f =>
      match n with
      | O => O
      | S k' =>
          match even2 k' with
          | true => O
          | false => S (count2f f (halve (S k')))
          end
      end
  end.

Definition count2 (n : nat) : nat := count2f n n.

Open Scope Z_scope.
Definition undec_rows : list (Z * Z * Z) :=
  [     (5, 7, 4);
        (5, 7, 6);
        (5, 1, 12);
        (13, 17, 6);
        (13, 17, 20);
        (13, 7, 30);
        (17, 23, 10);
        (17, 23, 24);
        (17, 7, 40);
        (25, 31, 42);
        (37, 47, 60);
        (41, 49, 72);
        (61, 71, 110);
        (85, 113, 126);
        (89, 119, 130) ].
Close Scope Z_scope.

Definition run_verdicts : list bool :=
  [ true;
    true;
    true;
    true;
    true;
    true;
    true;
    true;
    true;
    true;
    true;
    true;
    true;
    true;
    true ].

(* count and data-list faces *)
Theorem undec_row_count : (length undec_rows = 15)%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem run_verdicts_all_true : Forall (fun b => b = true) run_verdicts.
Proof. vm_compute. repeat constructor. Qed.

(* the two tex calibration rows: lambda weights and c2 values *)
Theorem lam_cal_5_1_2 : count2 ((5+1)*(5+1)+2*2) = 3%nat /\ count2 ((5-1)*(5-1)+2*2) = 2%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_cal_5_1_2 : Qeq (4*((3#2)+(2#2)) - 3 - 3*(Qmax (3#2) (2#2))) (5#2).
Proof. vm_compute. reflexivity. Qed.

Theorem lam_cal_29_1_12 : count2 ((29+1)*(29+1)+12*12) = 2%nat /\ count2 ((29-1)*(29-1)+12*12) = 5%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_cal_29_1_12 : Qeq (4*((2#2)+(5#2)) - 3 - 3*(Qmax (2#2) (5#2))) (7#2).
Proof. vm_compute. reflexivity. Qed.

(* R = 4 and cP = 0 at (2,2,3): closed faces *)
Theorem RcP_face_223 : (Nat.max 3 4 = 4 /\ Nat.max 0 0 = 0)%nat.
Proof. vm_compute. split; reflexivity. Qed.

(* per-row faces (machine-emitted from the run of record) *)
(* row (5,7,4): norms P+w=160, P-w=20; lambda 5/2/1; c2 7/2; contents e_q none;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_5_7_4 : ((5*5 - (7*7+4*4) + 2*5*4) = 0)%Z /\ (Z.gcd 7 4 = 1)%Z /\ ((7*7+4*4) > (5*5))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_5_7_4 : count2 ((5+7)*(5+7)+4*4) = 5%nat /\ count2 ((7-5)*(7-5)+4*4) = 2%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_5_7_4 : (Z.gcd (5+7) 4 = 4 /\ Z.gcd (5-7) 4 = 2)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_5_7_4 : Qeq (4*((5#2)+(1#1)) - 3 - 3*(Qmax (5#2) (1#1))) (7#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_5_7_4 : Qeq (4*((5#2)+(1#1)) - 3 - 3*(Qmax (5#2) (1#1)))
      ((2*((5#2)+(1#1))*2) - (1 + Qmax (Qmax (5#2) (1#1)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (5,7,6): norms P+w=180, P-w=40; lambda 1/3/2; c2 5/2; contents e_q 3:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_5_7_6 : ((5*5 - (7*7+6*6) + 2*5*6) = 0)%Z /\ (Z.gcd 7 6 = 1)%Z /\ ((7*7+6*6) > (5*5))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_5_7_6 : count2 ((5+7)*(5+7)+6*6) = 2%nat /\ count2 ((7-5)*(7-5)+6*6) = 3%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_5_7_6 : (Z.gcd (5+7) 6 = 6 /\ Z.gcd (5-7) 6 = 2)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_5_7_6 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2))) (5#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_5_7_6 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2)))
      ((2*((1#1)+(3#2))*2) - (1 + Qmax (Qmax (1#1) (3#2)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (5,1,12): norms P+w=180, P-w=160; lambda 1/5/2; c2 7/2; contents e_q 3:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_5_1_12 : ((5*5 - (1*1+12*12) + 2*5*12) = 0)%Z /\ (Z.gcd 1 12 = 1)%Z /\ ((1*1+12*12) > (5*5))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_5_1_12 : count2 ((5+1)*(5+1)+12*12) = 2%nat /\ count2 ((5-1)*(5-1)+12*12) = 5%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_5_1_12 : (Z.gcd (5+1) 12 = 6 /\ Z.gcd (5-1) 12 = 4)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_5_1_12 : Qeq (4*((1#1)+(5#2)) - 3 - 3*(Qmax (1#1) (5#2))) (7#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_5_1_12 : Qeq (4*((1#1)+(5#2)) - 3 - 3*(Qmax (1#1) (5#2)))
      ((2*((1#1)+(5#2))*2) - (1 + Qmax (Qmax (1#1) (5#2)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (13,17,6): norms P+w=936, P-w=52; lambda 3/2/1; c2 5/2; contents e_q 3:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_13_17_6 : ((13*13 - (17*17+6*6) + 2*13*6) = 0)%Z /\ (Z.gcd 17 6 = 1)%Z /\ ((17*17+6*6) > (13*13))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_13_17_6 : count2 ((13+17)*(13+17)+6*6) = 3%nat /\ count2 ((17-13)*(17-13)+6*6) = 2%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_13_17_6 : (Z.gcd (13+17) 6 = 6 /\ Z.gcd (13-17) 6 = 2)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_13_17_6 : Qeq (4*((3#2)+(1#1)) - 3 - 3*(Qmax (3#2) (1#1))) (5#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_13_17_6 : Qeq (4*((3#2)+(1#1)) - 3 - 3*(Qmax (3#2) (1#1)))
      ((2*((3#2)+(1#1))*2) - (1 + Qmax (Qmax (3#2) (1#1)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (13,17,20): norms P+w=1300, P-w=416; lambda 1/5/2; c2 7/2; contents e_q 5:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_13_17_20 : ((13*13 - (17*17+20*20) + 2*13*20) = 0)%Z /\ (Z.gcd 17 20 = 1)%Z /\ ((17*17+20*20) > (13*13))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_13_17_20 : count2 ((13+17)*(13+17)+20*20) = 2%nat /\ count2 ((17-13)*(17-13)+20*20) = 5%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_13_17_20 : (Z.gcd (13+17) 20 = 10 /\ Z.gcd (13-17) 20 = 4)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_13_17_20 : Qeq (4*((1#1)+(5#2)) - 3 - 3*(Qmax (1#1) (5#2))) (7#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_13_17_20 : Qeq (4*((1#1)+(5#2)) - 3 - 3*(Qmax (1#1) (5#2)))
      ((2*((1#1)+(5#2))*2) - (1 + Qmax (Qmax (1#1) (5#2)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (13,7,30): norms P+w=1300, P-w=936; lambda 1/3/2; c2 5/2; contents e_q 3:1, 5:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_13_7_30 : ((13*13 - (7*7+30*30) + 2*13*30) = 0)%Z /\ (Z.gcd 7 30 = 1)%Z /\ ((7*7+30*30) > (13*13))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_13_7_30 : count2 ((13+7)*(13+7)+30*30) = 2%nat /\ count2 ((13-7)*(13-7)+30*30) = 3%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_13_7_30 : (Z.gcd (13+7) 30 = 10 /\ Z.gcd (13-7) 30 = 6)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_13_7_30 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2))) (5#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_13_7_30 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2)))
      ((2*((1#1)+(3#2))*2) - (1 + Qmax (Qmax (1#1) (3#2)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (17,23,10): norms P+w=1700, P-w=136; lambda 1/3/2; c2 5/2; contents e_q 5:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_17_23_10 : ((17*17 - (23*23+10*10) + 2*17*10) = 0)%Z /\ (Z.gcd 23 10 = 1)%Z /\ ((23*23+10*10) > (17*17))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_17_23_10 : count2 ((17+23)*(17+23)+10*10) = 2%nat /\ count2 ((23-17)*(23-17)+10*10) = 3%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_17_23_10 : (Z.gcd (17+23) 10 = 10 /\ Z.gcd (17-23) 10 = 2)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_17_23_10 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2))) (5#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_17_23_10 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2)))
      ((2*((1#1)+(3#2))*2) - (1 + Qmax (Qmax (1#1) (3#2)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (17,23,24): norms P+w=2176, P-w=612; lambda 7/2/1; c2 9/2; contents e_q 3:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_17_23_24 : ((17*17 - (23*23+24*24) + 2*17*24) = 0)%Z /\ (Z.gcd 23 24 = 1)%Z /\ ((23*23+24*24) > (17*17))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_17_23_24 : count2 ((17+23)*(17+23)+24*24) = 7%nat /\ count2 ((23-17)*(23-17)+24*24) = 2%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_17_23_24 : (Z.gcd (17+23) 24 = 8 /\ Z.gcd (17-23) 24 = 6)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_17_23_24 : Qeq (4*((7#2)+(1#1)) - 3 - 3*(Qmax (7#2) (1#1))) (9#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_17_23_24 : Qeq (4*((7#2)+(1#1)) - 3 - 3*(Qmax (7#2) (1#1)))
      ((2*((7#2)+(1#1))*2) - (1 + Qmax (Qmax (7#2) (1#1)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (17,7,40): norms P+w=2176, P-w=1700; lambda 7/2/1; c2 9/2; contents e_q 5:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_17_7_40 : ((17*17 - (7*7+40*40) + 2*17*40) = 0)%Z /\ (Z.gcd 7 40 = 1)%Z /\ ((7*7+40*40) > (17*17))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_17_7_40 : count2 ((17+7)*(17+7)+40*40) = 7%nat /\ count2 ((17-7)*(17-7)+40*40) = 2%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_17_7_40 : (Z.gcd (17+7) 40 = 8 /\ Z.gcd (17-7) 40 = 10)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_17_7_40 : Qeq (4*((7#2)+(1#1)) - 3 - 3*(Qmax (7#2) (1#1))) (9#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_17_7_40 : Qeq (4*((7#2)+(1#1)) - 3 - 3*(Qmax (7#2) (1#1)))
      ((2*((7#2)+(1#1))*2) - (1 + Qmax (Qmax (7#2) (1#1)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (25,31,42): norms P+w=4900, P-w=1800; lambda 1/3/2; c2 5/2; contents e_q 3:1, 7:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_25_31_42 : ((25*25 - (31*31+42*42) + 2*25*42) = 0)%Z /\ (Z.gcd 31 42 = 1)%Z /\ ((31*31+42*42) > (25*25))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_25_31_42 : count2 ((25+31)*(25+31)+42*42) = 2%nat /\ count2 ((31-25)*(31-25)+42*42) = 3%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_25_31_42 : (Z.gcd (25+31) 42 = 14 /\ Z.gcd (25-31) 42 = 6)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_25_31_42 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2))) (5#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_25_31_42 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2)))
      ((2*((1#1)+(3#2))*2) - (1 + Qmax (Qmax (1#1) (3#2)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (37,47,60): norms P+w=10656, P-w=3700; lambda 5/2/1; c2 7/2; contents e_q 3:1, 5:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_37_47_60 : ((37*37 - (47*47+60*60) + 2*37*60) = 0)%Z /\ (Z.gcd 47 60 = 1)%Z /\ ((47*47+60*60) > (37*37))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_37_47_60 : count2 ((37+47)*(37+47)+60*60) = 5%nat /\ count2 ((47-37)*(47-37)+60*60) = 2%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_37_47_60 : (Z.gcd (37+47) 60 = 12 /\ Z.gcd (37-47) 60 = 10)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_37_47_60 : Qeq (4*((5#2)+(1#1)) - 3 - 3*(Qmax (5#2) (1#1))) (7#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_37_47_60 : Qeq (4*((5#2)+(1#1)) - 3 - 3*(Qmax (5#2) (1#1)))
      ((2*((5#2)+(1#1))*2) - (1 + Qmax (Qmax (5#2) (1#1)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (41,49,72): norms P+w=13284, P-w=5248; lambda 1/7/2; c2 9/2; contents e_q 3:2;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_41_49_72 : ((41*41 - (49*49+72*72) + 2*41*72) = 0)%Z /\ (Z.gcd 49 72 = 1)%Z /\ ((49*49+72*72) > (41*41))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_41_49_72 : count2 ((41+49)*(41+49)+72*72) = 2%nat /\ count2 ((49-41)*(49-41)+72*72) = 7%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_41_49_72 : (Z.gcd (41+49) 72 = 18 /\ Z.gcd (41-49) 72 = 8)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_41_49_72 : Qeq (4*((1#1)+(7#2)) - 3 - 3*(Qmax (1#1) (7#2))) (9#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_41_49_72 : Qeq (4*((1#1)+(7#2)) - 3 - 3*(Qmax (1#1) (7#2)))
      ((2*((1#1)+(7#2))*2) - (1 + Qmax (Qmax (1#1) (7#2)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (61,71,110): norms P+w=29524, P-w=12200; lambda 1/3/2; c2 5/2; contents e_q 11:1, 5:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_61_71_110 : ((61*61 - (71*71+110*110) + 2*61*110) = 0)%Z /\ (Z.gcd 71 110 = 1)%Z /\ ((71*71+110*110) > (61*61))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_61_71_110 : count2 ((61+71)*(61+71)+110*110) = 2%nat /\ count2 ((71-61)*(71-61)+110*110) = 3%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_61_71_110 : (Z.gcd (61+71) 110 = 22 /\ Z.gcd (61-71) 110 = 10)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_61_71_110 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2))) (5#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_61_71_110 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2)))
      ((2*((1#1)+(3#2))*2) - (1 + Qmax (Qmax (1#1) (3#2)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (85,113,126): norms P+w=55080, P-w=16660; lambda 3/2/1; c2 5/2; contents e_q 3:2, 7:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_85_113_126 : ((85*85 - (113*113+126*126) + 2*85*126) = 0)%Z /\ (Z.gcd 113 126 = 1)%Z /\ ((113*113+126*126) > (85*85))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_85_113_126 : count2 ((85+113)*(85+113)+126*126) = 3%nat /\ count2 ((113-85)*(113-85)+126*126) = 2%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_85_113_126 : (Z.gcd (85+113) 126 = 18 /\ Z.gcd (85-113) 126 = 14)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_85_113_126 : Qeq (4*((3#2)+(1#1)) - 3 - 3*(Qmax (3#2) (1#1))) (5#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_85_113_126 : Qeq (4*((3#2)+(1#1)) - 3 - 3*(Qmax (3#2) (1#1)))
      ((2*((3#2)+(1#1))*2) - (1 + Qmax (Qmax (3#2) (1#1)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* row (89,119,130): norms P+w=60164, P-w=17800; lambda 1/3/2; c2 5/2; contents e_q 13:1, 5:1;
   verdict of the run of record: SURVIVOR-CERT *)
Theorem geom_row_89_119_130 : ((89*89 - (119*119+130*130) + 2*89*130) = 0)%Z /\ (Z.gcd 119 130 = 1)%Z /\ ((119*119+130*130) > (89*89))%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem lam_row_89_119_130 : count2 ((89+119)*(89+119)+130*130) = 2%nat /\ count2 ((119-89)*(119-89)+130*130) = 3%nat.
Proof. vm_compute. split; reflexivity. Qed.

Theorem contents_row_89_119_130 : (Z.gcd (89+119) 130 = 26 /\ Z.gcd (89-119) 130 = 10)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem c2_row_89_119_130 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2))) (5#2).
Proof. vm_compute. reflexivity. Qed.

Theorem c2_agree_row_89_119_130 : Qeq (4*((1#1)+(3#2)) - 3 - 3*(Qmax (1#1) (3#2)))
      ((2*((1#1)+(3#2))*2) - (1 + Qmax (Qmax (1#1) (3#2)) 1)*3).
Proof. vm_compute. reflexivity. Qed.

(* piu_zzc_undec_lambda_pin ends: 15 rows, judgment face, zero semantic claims *)

(* Print Assumptions on every theorem: the four-proof fourth leg *)
Print Assumptions undec_row_count.
Print Assumptions run_verdicts_all_true.
Print Assumptions lam_cal_5_1_2.
Print Assumptions c2_cal_5_1_2.
Print Assumptions lam_cal_29_1_12.
Print Assumptions c2_cal_29_1_12.
Print Assumptions RcP_face_223.
Print Assumptions geom_row_5_7_4.
Print Assumptions lam_row_5_7_4.
Print Assumptions contents_row_5_7_4.
Print Assumptions c2_row_5_7_4.
Print Assumptions c2_agree_row_5_7_4.
Print Assumptions geom_row_5_7_6.
Print Assumptions lam_row_5_7_6.
Print Assumptions contents_row_5_7_6.
Print Assumptions c2_row_5_7_6.
Print Assumptions c2_agree_row_5_7_6.
Print Assumptions geom_row_5_1_12.
Print Assumptions lam_row_5_1_12.
Print Assumptions contents_row_5_1_12.
Print Assumptions c2_row_5_1_12.
Print Assumptions c2_agree_row_5_1_12.
Print Assumptions geom_row_13_17_6.
Print Assumptions lam_row_13_17_6.
Print Assumptions contents_row_13_17_6.
Print Assumptions c2_row_13_17_6.
Print Assumptions c2_agree_row_13_17_6.
Print Assumptions geom_row_13_17_20.
Print Assumptions lam_row_13_17_20.
Print Assumptions contents_row_13_17_20.
Print Assumptions c2_row_13_17_20.
Print Assumptions c2_agree_row_13_17_20.
Print Assumptions geom_row_13_7_30.
Print Assumptions lam_row_13_7_30.
Print Assumptions contents_row_13_7_30.
Print Assumptions c2_row_13_7_30.
Print Assumptions c2_agree_row_13_7_30.
Print Assumptions geom_row_17_23_10.
Print Assumptions lam_row_17_23_10.
Print Assumptions contents_row_17_23_10.
Print Assumptions c2_row_17_23_10.
Print Assumptions c2_agree_row_17_23_10.
Print Assumptions geom_row_17_23_24.
Print Assumptions lam_row_17_23_24.
Print Assumptions contents_row_17_23_24.
Print Assumptions c2_row_17_23_24.
Print Assumptions c2_agree_row_17_23_24.
Print Assumptions geom_row_17_7_40.
Print Assumptions lam_row_17_7_40.
Print Assumptions contents_row_17_7_40.
Print Assumptions c2_row_17_7_40.
Print Assumptions c2_agree_row_17_7_40.
Print Assumptions geom_row_25_31_42.
Print Assumptions lam_row_25_31_42.
Print Assumptions contents_row_25_31_42.
Print Assumptions c2_row_25_31_42.
Print Assumptions c2_agree_row_25_31_42.
Print Assumptions geom_row_37_47_60.
Print Assumptions lam_row_37_47_60.
Print Assumptions contents_row_37_47_60.
Print Assumptions c2_row_37_47_60.
Print Assumptions c2_agree_row_37_47_60.
Print Assumptions geom_row_41_49_72.
Print Assumptions lam_row_41_49_72.
Print Assumptions contents_row_41_49_72.
Print Assumptions c2_row_41_49_72.
Print Assumptions c2_agree_row_41_49_72.
Print Assumptions geom_row_61_71_110.
Print Assumptions lam_row_61_71_110.
Print Assumptions contents_row_61_71_110.
Print Assumptions c2_row_61_71_110.
Print Assumptions c2_agree_row_61_71_110.
Print Assumptions geom_row_85_113_126.
Print Assumptions lam_row_85_113_126.
Print Assumptions contents_row_85_113_126.
Print Assumptions c2_row_85_113_126.
Print Assumptions c2_agree_row_85_113_126.
Print Assumptions geom_row_89_119_130.
Print Assumptions lam_row_89_119_130.
Print Assumptions contents_row_89_119_130.
Print Assumptions c2_row_89_119_130.
Print Assumptions c2_agree_row_89_119_130.
