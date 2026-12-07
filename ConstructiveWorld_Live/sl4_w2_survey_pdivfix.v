(* ========================================================================= *)
(* Module        : sl4_w2_survey_pdivfix                                     *)
(* Mission.      : Corrected rational polynomial division matching the       *)
(*                 canonical low-degree-first divider in three points:       *)
(*                 zero padding in shift slots, per-step drop of the         *)
(*                 cancelled leading slot, and canonical coefficient order   *)
(*                 with trailing-zero trim. Machine-checked over n = 1..6    *)
(*                 (original defect and corrected agreement) and n = 1..3    *)
(*                 (polynomial-part readout agreement and the constant       *)
(*                 factor-4 normalization gap of the accumulator).           *)
(* Dependencies. : Stdlib (QArith, ZArith, List); planb4_g1_witness;         *)
(*                 planb4_g1_laur_extract; zzm2_qpoly; zzm1_gauss (zzId);    *)
(*                 zzm1b_linform_bridge (zz_phat).                           *)
(* References.   : Canonical rational polynomial division (zzm2_qpoly) and   *)
(*                 Laurent-route polynomial-part extraction                  *)
(*                 (planb4_g1_laur_extract).                                 *)
(* Constructivity. All definitions and statements are Set-carried (zzId)     *)
(*                 and transparent (Defined); zero axioms, zero classical    *)
(*                 logic, zero admits; vm_compute confined to concrete       *)
(*                 numerical pins at n = 1..6.                               *)
(* Build.        : coqc -native-compiler no -q -Q <tree root> ""             *)
(*                 sl4_w2_survey_pdivfix.v.                                  *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith List.
Import ListNotations.
Require Import planb4_g1_witness.
Require Import planb4_g1_laur_extract.
Require Import zzm2_qpoly.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.

(* ========================================================================= *)
(* Section 1. Corrected polynomial division.                                 *)
(* Three structural repairs over the original division loop: zero padding    *)
(* in the shift slots, dropping the cancelled leading slot at each step so   *)
(* the loop advances, and canonical low-degree-first order with trailing     *)
(* zero trimming.                                                            *)
(* ========================================================================= *)

Definition planb4_w2_shift_fix (c : Q) (k : nat) (a : list Q) : list Q :=
  repeat 0%Q k ++ map (fun x => c * x)%Q a.

Definition planb4_w2_pdroplast (p : list Q) : list Q := rev (tl (rev p)).

Fixpoint planb4_w2_pdiv_loop_fix (a b : list Q) (fuel : nat) : list Q :=
  match fuel with
  | O => []
  | S f =>
      if Nat.ltb (length a) (length b)
      then []
      else
        let c := (planb4_list_last a / planb4_list_last b)%Q in
        let shifted := planb4_w2_shift_fix c ((length a - length b)%nat) b in
        let a' := planb4_w2_pdroplast (planb4_psub_aligned a shifted) in
        c :: planb4_w2_pdiv_loop_fix a' b f
  end.

(* Corrected quotient in canonical low-degree-first order with trailing      *)
(* zeros trimmed.                                                            *)
Definition planb4_w2_pdiv_fix (a b : list Q) : list Q :=
  ptrim (rev (planb4_w2_pdiv_loop_fix a b (length a))).

(* Corrected polynomial part on the numerator and denominator channels.      *)
Definition planb4_w2_P_fix (n : nat) : list Q :=
  planb4_w2_pdiv_fix (planb4_N n) (planb4_D n).

(* Corrected polynomial-part integral using the accumulator over P_fix.      *)
Definition planb4_w2_tn_fix (n : nat) : Q :=
  fst (planb4_tn_acc (planb4_w2_P_fix n) 0).

(* ========================================================================= *)
(* Section 2. Original division defect for n = 1..6:                         *)
(* the uncorrected quotient disagrees with planb4_g1_pq at every index.      *)
(* ========================================================================= *)

Lemma planb4_w2_pdiv_defect_1 :
  zzId (plq_eqb (planb4_P 1%nat) (planb4_g1_pq 1%nat)) false.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_defect_2 :
  zzId (plq_eqb (planb4_P 2%nat) (planb4_g1_pq 2%nat)) false.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_defect_3 :
  zzId (plq_eqb (planb4_P 3%nat) (planb4_g1_pq 3%nat)) false.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_defect_4 :
  zzId (plq_eqb (planb4_P 4%nat) (planb4_g1_pq 4%nat)) false.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_defect_5 :
  zzId (plq_eqb (planb4_P 5%nat) (planb4_g1_pq 5%nat)) false.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_defect_6 :
  zzId (plq_eqb (planb4_P 6%nat) (planb4_g1_pq 6%nat)) false.
Proof. vm_compute. exact zzIdR. Defined.

(* ========================================================================= *)
(* Section 3. Corrected division agreement for n = 1..6:                     *)
(* planb4_w2_P_fix agrees with planb4_g1_pq pointwise over n = 1..6.         *)
(* ========================================================================= *)

Lemma planb4_w2_pdiv_fix_agree_1 :
  zzId (plq_eqb (planb4_w2_P_fix 1%nat) (planb4_g1_pq 1%nat)) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_fix_agree_2 :
  zzId (plq_eqb (planb4_w2_P_fix 2%nat) (planb4_g1_pq 2%nat)) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_fix_agree_3 :
  zzId (plq_eqb (planb4_w2_P_fix 3%nat) (planb4_g1_pq 3%nat)) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_fix_agree_4 :
  zzId (plq_eqb (planb4_w2_P_fix 4%nat) (planb4_g1_pq 4%nat)) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_fix_agree_5 :
  zzId (plq_eqb (planb4_w2_P_fix 5%nat) (planb4_g1_pq 5%nat)) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_pdiv_fix_agree_6 :
  zzId (plq_eqb (planb4_w2_P_fix 6%nat) (planb4_g1_pq 6%nat)) true.
Proof. vm_compute. exact zzIdR. Defined.

(* ========================================================================= *)
(* Section 4. Readout agreement and accumulator normalization for n = 1..3.  *)
(* Under zz_phat, the corrected quotient agrees with planb4_g1_pq at         *)
(* n = 1..3; the accumulator planb4_w2_tn_fix differs from zz_phat by a      *)
(* constant factor of 4.                                                     *)
(* ========================================================================= *)

Definition planb4_w2_phat_fix (n : nat) : Q :=
  zz_phat (planb4_w2_P_fix n).

Lemma planb4_w2_phat_fix_agree_1 :
  zzId (Qeq_bool (planb4_w2_phat_fix 1%nat) (zz_phat (planb4_g1_pq 1%nat))) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_phat_fix_agree_2 :
  zzId (Qeq_bool (planb4_w2_phat_fix 2%nat) (zz_phat (planb4_g1_pq 2%nat))) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_phat_fix_agree_3 :
  zzId (Qeq_bool (planb4_w2_phat_fix 3%nat) (zz_phat (planb4_g1_pq 3%nat))) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_tn_norm_gap_1 :
  zzId (Qeq_bool (planb4_w2_tn_fix 1%nat)
                 (((4 # 1)%Q * zz_phat (planb4_g1_pq 1%nat))%Q)) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_tn_norm_gap_2 :
  zzId (Qeq_bool (planb4_w2_tn_fix 2%nat)
                 (((4 # 1)%Q * zz_phat (planb4_g1_pq 2%nat))%Q)) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_w2_tn_norm_gap_3 :
  zzId (Qeq_bool (planb4_w2_tn_fix 3%nat)
                 (((4 # 1)%Q * zz_phat (planb4_g1_pq 3%nat))%Q)) true.
Proof. vm_compute. exact zzIdR. Defined.

(* ========================================================================= *)
(* Section 5. Assumption audit.                                              *)
(* ========================================================================= *)

Print Assumptions planb4_w2_pdiv_defect_1.
Print Assumptions planb4_w2_pdiv_fix_agree_1.
Print Assumptions planb4_w2_pdiv_defect_2.
Print Assumptions planb4_w2_pdiv_fix_agree_2.
Print Assumptions planb4_w2_pdiv_defect_3.
Print Assumptions planb4_w2_pdiv_fix_agree_3.
Print Assumptions planb4_w2_pdiv_defect_4.
Print Assumptions planb4_w2_pdiv_fix_agree_4.
Print Assumptions planb4_w2_pdiv_defect_5.
Print Assumptions planb4_w2_pdiv_fix_agree_5.
Print Assumptions planb4_w2_pdiv_defect_6.
Print Assumptions planb4_w2_pdiv_fix_agree_6.
Print Assumptions planb4_w2_phat_fix_agree_1.
Print Assumptions planb4_w2_tn_norm_gap_1.
Print Assumptions planb4_w2_phat_fix_agree_2.
Print Assumptions planb4_w2_tn_norm_gap_2.
Print Assumptions planb4_w2_phat_fix_agree_3.
Print Assumptions planb4_w2_tn_norm_gap_3.
