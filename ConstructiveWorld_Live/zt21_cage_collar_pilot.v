(* zt21_cage_collar_pilot.v - BITES-landing-batch-01 collar-shift seat: bite B. *)
(* Mission. Pilot face of the truth-four collar quotation: the collar constant- *)
(*   shift reading-level quote notch 1/5 at the target x40 = B(40)/A(40), integerized *)
(*   row test |A(n)*B(40) - B(n)*A(40)| * 5^n <= A(40), bitten true for all n = 1..39 *)
(*   (39 machine bites on the zt21_hesc_narrowed frozen channel tables). Honest scope *)
(*   declarations: (1) this is a PILOT face of the truth-four quotation only (a *)
(*   reading-level collar constant-shift quote at notch 1/5@x40); (2) this is NOT the *)
(*   registered SLOT-C (13/400-notch) closure: the 13/400-notch full-table emptiness *)
(*   is already adjudicated elsewhere, and this file neither *)
(*   claims nor re-opens it. Data-integrity discipline: the 39-row truth was *)
(*   re-verified in exact arithmetic on this machine by the seat script collar_seat_b_verify.py *)
(*   before casting; a single false row would be a GAP and would forbid casting (no *)
(*   false green). All rows ride the shared computation zt21_collar_rows: one Definition, *)
(*   one evaluation point; bites read it let-bound (aggregate/segments) or nth-indexed (rows). *)
(* Dependencies. Stdlib ZArith.ZArith/List/Extraction; closure face zt21_hesc_narrowed *)
(*   (the frozen channel tables zt21_g1_A_tab and zt21_g1_B_tab at :112-113/:122-123 *)
(*   and the Set-sorted Id carrier zt21_Id at :77-78; the Form B single-root closure *)
(*   .vo set was pre-copied into the sandbox src, the copied .v md5-matched). *)
(* References. Truth-four quotation sheet (collar constant-shift reading-level quote *)
(*   1/5@x40), batch BITES-landing-batch-01; machine-bite style precedent zt21_hesc_narrowed.v *)
(*   Section 8; recipe R1WIRE recipe batch RECIPE.md (vo magic pin 436f7121000160bc, *)
(*   rc captured via redirect never tee, single-root coqchk). *)
(* Constructivity. Statement faces are Set-sorted (zt21_Id bool ...): zero axioms, *)
(*   zero hypotheses, zero unfinished proofs, nothing sorts into Prop; every bite *)
(*   is vm_compute over a decidable bool face and every certificate is Qed-sealed; *)
(*   Print Assumptions is expected to report "Closed under the global context" for *)
(*   every named face below. *)
(* Build. coqc -q -Q <sandbox>/src "" zt21_cage_collar_pilot.v (Rocq 9.3.0, *)
(*   Form B single root, closure pre-laid, cpu_guard v3 -CoreN 3 wrap, single-shot *)
(*   cap 1500s; validator: coqchk -silent -Q <sandbox>/src "" zt21_cage_collar_pilot). *)

From Stdlib Require Import ZArith.ZArith List.
From Stdlib Require Import Extraction.
Require Import zt21_hesc_narrowed.

(* Target readout: x40 = B(40)/A(40) as the exact integer pair taken    *)
(*   from the frozen channel tables (row 40 of zt21_g1_A/zt21_g1_B).    *)
Definition zt21_collar_x40_num : Z := zt21_g1_B 40%nat.
Definition zt21_collar_x40_den : Z := zt21_g1_A 40%nat.

(* Integerized collar row test at the 1/5 notch (the bitten form):      *)
(*   |A(n)*B(40) - B(n)*A(40)| * 5^n <=? A(40).                         *)
(* Reading aid (exact identity, machine-checked by the seat script):    *)
(*   equivalent to |B(n)/A(n) - B(40)/A(40)| <= 1/(5^n * A(n)).         *)
Definition zt21_collar_lhs (n : nat) : Z :=
  (Z.abs (zt21_g1_A n * zt21_collar_x40_num
          - zt21_g1_B n * zt21_collar_x40_den)
   * (5 ^ Z.of_nat n))%Z.

Definition zt21_collar_row_ok (n : nat) : bool :=
  Z.leb (zt21_collar_lhs n) zt21_collar_x40_den.

(* The single shared computation: the 39-element row witness; index     *)
(*   k-1 holds row k = 1..39. One Definition, one evaluation point.     *)
Definition zt21_collar_rows : list bool :=
  map zt21_collar_row_ok (seq 1%nat 39%nat).

(* Aggregate bite: all rows true AND the witness really has length 39   *)
(*   (no truncation), let single-shared bound.                          *)
Example zt21_collar_rows_all_true :
  zt21_Id bool
    (let c := zt21_collar_rows in
     andb (fold_right andb true c) (Z.eqb (Z.of_nat (length c)) 39%Z))
    true.
Proof. vm_compute. constructor. Qed.

(* Segmentation bites: the three segments 1..13 / 14..26 / 27..39.      *)
Example zt21_collar_seg_01_13 :
  zt21_Id bool
    (let s := firstn 13%nat zt21_collar_rows in
     fold_right andb true s)
    true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_seg_14_26 :
  zt21_Id bool
    (let s := firstn 13%nat (skipn 13%nat zt21_collar_rows) in
     fold_right andb true s)
    true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_seg_27_39 :
  zt21_Id bool
    (let s := skipn 26%nat zt21_collar_rows in
     fold_right andb true s)
    true.
Proof. vm_compute. constructor. Qed.

(* The 39 row bites, n = 1..39: nth (k-1) on the shared witness.  A     *)
(*   short or mis-built list would surface as false and fail loud.      *)
Example zt21_collar_n01 : zt21_Id bool (nth 0%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n02 : zt21_Id bool (nth 1%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n03 : zt21_Id bool (nth 2%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n04 : zt21_Id bool (nth 3%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n05 : zt21_Id bool (nth 4%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n06 : zt21_Id bool (nth 5%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n07 : zt21_Id bool (nth 6%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n08 : zt21_Id bool (nth 7%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n09 : zt21_Id bool (nth 8%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n10 : zt21_Id bool (nth 9%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n11 : zt21_Id bool (nth 10%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n12 : zt21_Id bool (nth 11%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n13 : zt21_Id bool (nth 12%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n14 : zt21_Id bool (nth 13%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n15 : zt21_Id bool (nth 14%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n16 : zt21_Id bool (nth 15%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n17 : zt21_Id bool (nth 16%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n18 : zt21_Id bool (nth 17%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n19 : zt21_Id bool (nth 18%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n20 : zt21_Id bool (nth 19%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n21 : zt21_Id bool (nth 20%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n22 : zt21_Id bool (nth 21%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n23 : zt21_Id bool (nth 22%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n24 : zt21_Id bool (nth 23%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n25 : zt21_Id bool (nth 24%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n26 : zt21_Id bool (nth 25%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n27 : zt21_Id bool (nth 26%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n28 : zt21_Id bool (nth 27%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n29 : zt21_Id bool (nth 28%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n30 : zt21_Id bool (nth 29%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n31 : zt21_Id bool (nth 30%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n32 : zt21_Id bool (nth 31%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n33 : zt21_Id bool (nth 32%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n34 : zt21_Id bool (nth 33%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n35 : zt21_Id bool (nth 34%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n36 : zt21_Id bool (nth 35%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n37 : zt21_Id bool (nth 36%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n38 : zt21_Id bool (nth 37%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

Example zt21_collar_n39 : zt21_Id bool (nth 38%nat zt21_collar_rows false) true.
Proof. vm_compute. constructor. Qed.

(* Tightest-row margin readout: the strict inequality holds even at     *)
(*   n = 39 (seat script exact ratio lhs/A(40) about 1.033181e-09).     *)
Example zt21_collar_n39_strict :
  zt21_Id bool (Z.ltb (zt21_collar_lhs 39%nat) zt21_collar_x40_den) true.
Proof. vm_compute. constructor. Qed.

(* PA probe: every named face must report Closed under the global       *)
(*   context (49 lines).                                                *)
Print Assumptions zt21_collar_x40_num.
Print Assumptions zt21_collar_x40_den.
Print Assumptions zt21_collar_lhs.
Print Assumptions zt21_collar_row_ok.
Print Assumptions zt21_collar_rows.
Print Assumptions zt21_collar_rows_all_true.
Print Assumptions zt21_collar_seg_01_13.
Print Assumptions zt21_collar_seg_14_26.
Print Assumptions zt21_collar_seg_27_39.
Print Assumptions zt21_collar_n01.
Print Assumptions zt21_collar_n02.
Print Assumptions zt21_collar_n03.
Print Assumptions zt21_collar_n04.
Print Assumptions zt21_collar_n05.
Print Assumptions zt21_collar_n06.
Print Assumptions zt21_collar_n07.
Print Assumptions zt21_collar_n08.
Print Assumptions zt21_collar_n09.
Print Assumptions zt21_collar_n10.
Print Assumptions zt21_collar_n11.
Print Assumptions zt21_collar_n12.
Print Assumptions zt21_collar_n13.
Print Assumptions zt21_collar_n14.
Print Assumptions zt21_collar_n15.
Print Assumptions zt21_collar_n16.
Print Assumptions zt21_collar_n17.
Print Assumptions zt21_collar_n18.
Print Assumptions zt21_collar_n19.
Print Assumptions zt21_collar_n20.
Print Assumptions zt21_collar_n21.
Print Assumptions zt21_collar_n22.
Print Assumptions zt21_collar_n23.
Print Assumptions zt21_collar_n24.
Print Assumptions zt21_collar_n25.
Print Assumptions zt21_collar_n26.
Print Assumptions zt21_collar_n27.
Print Assumptions zt21_collar_n28.
Print Assumptions zt21_collar_n29.
Print Assumptions zt21_collar_n30.
Print Assumptions zt21_collar_n31.
Print Assumptions zt21_collar_n32.
Print Assumptions zt21_collar_n33.
Print Assumptions zt21_collar_n34.
Print Assumptions zt21_collar_n35.
Print Assumptions zt21_collar_n36.
Print Assumptions zt21_collar_n37.
Print Assumptions zt21_collar_n38.
Print Assumptions zt21_collar_n39.
Print Assumptions zt21_collar_n39_strict.

(* Extraction witness: the data face runs (extraction-default warning   *)
(*   expected, carrier precedent).                                      *)
Separate Extraction zt21_collar_row_ok zt21_collar_rows.
