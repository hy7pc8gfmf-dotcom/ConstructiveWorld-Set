(* Mission. atg_sawin_battery module: numeric test battery for the
   Sawin rank lemma atg_sawin_lemma (pi-norm context), batch
   SETCI-RSI-W2-001.
   Dependencies. the standard library; local: atg_sawin_lemma.
   References. pi-norm companion modules, batch SETCI-RSI-W2-001;
   MO 519908 head answer.
   Constructivity. admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* Provenance block from the source project; wording normalized. *)
(* ==================================================================== *)
(* Title  : ATG-1 application battery for atg_sawin_lemma               *)
(* Status : numeric checks, vm_compute, fail-loud at compile time       *)
(* Layer  : proven core = MO 519908 head answer; no claim-layer entry   *)
(* Route  : wave-atg001/cast/atg_sawin_lemma.v; zero push               *)
(* Scope  : 2x2 and 3x3 numeric cases, 2 negative controls, 1 lemma     *)
(*          application (positive control), all pure Z/N                *)
(* ==================================================================== *)

Require Import ZArith List Lia.
Require Import atg_sawin_lemma.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Positive cases: 2x2 Sawin application, lemma applied end to end    *)
(* ------------------------------------------------------------------ *)

Definition Bp : matrix := [[2;0];[0;2]].
Definition Ap : matrix := [[127;0];[0;2]].

Example battery_sq_Ap : square_m Ap.
Proof. apply rect_check_true. vm_compute. reflexivity. Qed.

Example battery_sq_Bp : square_m Bp.
Proof. apply rect_check_true. vm_compute. reflexivity. Qed.

Example battery_len : length Ap = length Bp.
Proof. vm_compute. reflexivity. Qed.

Example battery_m5 : (5 ^ 3)%Z <> 0%Z.
Proof. vm_compute. intro Hc. discriminate Hc. Qed.

Example battery_congr : congr_check (5 ^ 3) Ap Bp = true.
Proof. vm_compute. reflexivity. Qed.

Example battery_cond : (fact 2 * 2 ^ Z.of_nat 2 <? 5 ^ 3)%Z = true.
Proof. vm_compute. reflexivity. Qed.

Example battery_detBp : det Bp <> 0%Z.
Proof. vm_compute. intro Hc. discriminate Hc. Qed.

Example battery_rank_Bp_2 : rank_ge Bp 2.
Proof.
  apply (has_rank_true_rank_ge Bp 2). vm_compute. reflexivity.
Qed.

Example battery_pos_sawin : rank_ge Ap 2.
Proof.
  apply (sawin_rank_lower Ap Bp 5 3 2 2); try lia.
  - exact battery_sq_Ap.
  - exact battery_sq_Bp.
  - exact battery_len.
  - exact (congr_check_true (5 ^ 3) Ap Bp
             battery_sq_Ap battery_sq_Bp battery_len
             battery_m5 battery_congr).
  - intros i j.
    destruct i as [|[|[|i]]]; destruct j as [|[|[|j]]]; cbn; lia.
  - exact battery_rank_Bp_2.
  - exact battery_cond.
Qed.

(* ------------------------------------------------------------------ *)
(* Negative control 1: the bound condition fails (fact 2 * 2^2 = 8    *)
(* is not < 2^1) and the conclusion genuinely fails: A congruent to   *)
(* B mod 2, yet the rank drops from 2 to 1.                           *)
(* ------------------------------------------------------------------ *)

Definition Bn1 : matrix := [[2;0];[0;1]].
Definition An1 : matrix := [[0;0];[0;1]].

Example battery_neg1_cond_false : (fact 2 * 2 ^ Z.of_nat 2 <? 2 ^ 1)%Z = false.
Proof. vm_compute. reflexivity. Qed.

Example battery_neg1_rank_drop : has_rank An1 2 = false.
Proof. vm_compute. reflexivity. Qed.

Example battery_neg1_congr : congr_check 2 An1 Bn1 = true.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Negative control 2: B has no 2x2 minor (rank B = 1), so the rank   *)
(* assumption on B fails while congruence holds: A congruent to       *)
(* B mod 5 with rank A = 1.                                           *)
(* ------------------------------------------------------------------ *)

Definition Bn2 : matrix := [[1;1];[1;1]].
Definition An2 : matrix := [[6;6];[6;6]].

Example battery_neg2_congr : congr_check 5 An2 Bn2 = true.
Proof. vm_compute. reflexivity. Qed.

Example battery_neg2_rank2 : has_rank An2 2 = false.
Proof. vm_compute. reflexivity. Qed.

Example battery_neg2_rank1 : has_rank An2 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example battery_neg2_det : det An2 = 0%Z.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 3x3 numeric cases: congruent lift of a diagonal matrix, full rank  *)
(* preserved, counting chain rank 3 -> 2 witnessed.                    *)
(* ------------------------------------------------------------------ *)

Definition B3 : matrix := [[3;0;0];[0;2;0];[0;0;1]].
Definition A3 : matrix := [[128;0;0];[0;127;0];[0;0;126]].

Example battery_cond3 : (fact 3 * 3 ^ Z.of_nat 3 <? 5 ^ 4)%Z = true.
Proof. vm_compute. reflexivity. Qed.

Example battery_detA3 : det A3 = 2048256%Z.
Proof. vm_compute. reflexivity. Qed.

Example battery_rank_A3_3 : has_rank A3 3 = true.
Proof. vm_compute. reflexivity. Qed.

Example battery_rank_A3_2 : has_rank A3 2 = true.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Witness-symbol numeric cases: diag count, mat_mul, vpow_count.     *)
(* ------------------------------------------------------------------ *)

Example battery_diag : diag [[3;0];[0;2]] = [3;2].
Proof. vm_compute. reflexivity. Qed.

Example battery_nzdiag : nz_diag_count [[3;0];[0;2]] = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Example battery_matmul :
  mat_mul [[1;2];[3;4]] [[5;6];[7;8]] = [[19;22];[43;50]].
Proof. vm_compute. reflexivity. Qed.

Example battery_vpow : vpow_count 5 25 10 = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Example battery_vpow_zero : vpow_count 5 1 10 = 0%nat.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions battery_pos_sawin.
