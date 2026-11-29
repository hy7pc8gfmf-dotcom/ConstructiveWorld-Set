(* ========================================================================= *)
(* Module   : sl4_w2_survey_pdivfix                                         *)
(* Mission. A corrected polynomial division over list Q for the planb4      *)
(*            numerator/denominator sequences, mirroring the authoritative  *)
(*            Laurent-route quotient planb4_g1_pq: zeros in the pad slots   *)
(*            (the stock loop's defect), per-step drop of the cancelled     *)
(*            leading slot, and the canonical low-first order with the      *)
(*            trailing-zero trim.  Pins: stock planb4_P vs planb4_g1_pq    *)
(*            disagree at n = 1..6; the corrected quotient agrees at        *)
(*            n = 1..6; the corrected zz_phat readout agrees at n = 1..3;  *)
(*            the corrected part-sum is four times the readout at          *)
(*            n = 1..3 (a normalization convention).                       *)
(* Dependencies. planb4_g1_witness (planb4_N/D/P, planb4_list_last,         *)
(*            planb4_psub_aligned, planb4_tn_acc); planb4_g1_laur_extract  *)
(*            (planb4_g1_pq); zzm2_qpoly (plq_eqb, ptrim); zzm1_gauss      *)
(*            (Set identity carrier zzId); zzm1b_linform_bridge (zz_phat); *)
(*            Stdlib QArith/ZArith/List.                                   *)
(* References. The pdiv_go division of zzm2_qpoly (mirrored shape); the    *)
(*            anchors zz3_pq_1..6 of planb4_g1_laur_extract.               *)
(* Constructivity. Every statement face is Set-carried: zzId on the        *)
(*            decidable comparators plq_eqb/Qeq_bool; zero Prop statements, *)
(*            zero Qlt-in-sigT positions, zero axioms.  All definitions    *)
(*            are transparent Definitions; every lemma is a concrete-index *)
(*            pin discharged by vm_compute and closed with Defined         *)
(*            (Set-carried conclusions stay extractable); no Qed is used,  *)
(*            since no pure Prop proof bridge remains.                     *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> ""                *)
(*            sl4_w2_survey_pdivfix.v (Rocq 9.3, workdir = the piece's     *)
(*            own directory).                                             *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith List.
Import ListNotations.
Require Import planb4_g1_witness.
Require Import planb4_g1_laur_extract.
Require Import zzm2_qpoly.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.

(* ================================================================ *)
(* Section 1. The corrected division.  Three repairs over the stock  *)
(*            loop, each mirroring the authoritative divider shape   *)
(*            (pdiv_go of zzm2_qpoly): zeros in the pad slots, the   *)
(*            cancelled leading slot dropped per step so the         *)
(*            division advances, and the canonical coefficient       *)
(*            order with the trailing-zero trim.                     *)
(* ================================================================ *)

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

(* The corrected quotient in the authoritative canonical shape: the  *)
(* loop emits high-to-low; the authoritative face is low-first with  *)
(* the trailing-zero trim.                                           *)
Definition planb4_w2_pdiv_fix (a b : list Q) : list Q :=
  ptrim (rev (planb4_w2_pdiv_loop_fix a b (length a))).

(* The corrected polynomial part on the numerator/denominator        *)
(* sequences planb4_N and planb4_D.                                  *)
Definition planb4_w2_P_fix (n : nat) : list Q :=
  planb4_w2_pdiv_fix (planb4_N n) (planb4_D n).

(* The corrected polynomial-part sum (the planb4_tn_acc shape over   *)
(* the corrected quotient).                                          *)
Definition planb4_w2_tn_fix (n : nat) : Q :=
  fst (planb4_tn_acc (planb4_w2_P_fix n) 0).

(* ================================================================ *)
(* Section 2. Disagreement pins over n = 1..6: the stock loop        *)
(*            quotient planb4_P differs from the authoritative       *)
(*            Laurent-route quotient planb4_g1_pq at every index.    *)
(* ================================================================ *)

Lemma planb4_w2_pdiv_defect_1 :
  zzId (plq_eqb (planb4_P 1%nat) (planb4_g1_pq 1%nat)) false.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_defect_2 :
  zzId (plq_eqb (planb4_P 2%nat) (planb4_g1_pq 2%nat)) false.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_defect_3 :
  zzId (plq_eqb (planb4_P 3%nat) (planb4_g1_pq 3%nat)) false.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_defect_4 :
  zzId (plq_eqb (planb4_P 4%nat) (planb4_g1_pq 4%nat)) false.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_defect_5 :
  zzId (plq_eqb (planb4_P 5%nat) (planb4_g1_pq 5%nat)) false.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_defect_6 :
  zzId (plq_eqb (planb4_P 6%nat) (planb4_g1_pq 6%nat)) false.
Proof. vm_compute. reflexivity. Defined.

(* ================================================================ *)
(* Section 3. Agreement pins over n = 1..6: the corrected division   *)
(*            agrees with the authoritative quotient pointwise.      *)
(* ================================================================ *)

Lemma planb4_w2_pdiv_fix_agree_1 :
  zzId (plq_eqb (planb4_w2_P_fix 1%nat) (planb4_g1_pq 1%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_fix_agree_2 :
  zzId (plq_eqb (planb4_w2_P_fix 2%nat) (planb4_g1_pq 2%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_fix_agree_3 :
  zzId (plq_eqb (planb4_w2_P_fix 3%nat) (planb4_g1_pq 3%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_fix_agree_4 :
  zzId (plq_eqb (planb4_w2_P_fix 4%nat) (planb4_g1_pq 4%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_fix_agree_5 :
  zzId (plq_eqb (planb4_w2_P_fix 5%nat) (planb4_g1_pq 5%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_pdiv_fix_agree_6 :
  zzId (plq_eqb (planb4_w2_P_fix 6%nat) (planb4_g1_pq 6%nat)) true.
Proof. vm_compute. reflexivity. Defined.

(* ================================================================ *)
(* Section 4. Readout pins at n = 1..3: the corrected quotient under *)
(*            the authoritative polynomial-part readout zz_phat      *)
(*            agrees with the authoritative pipeline; the            *)
(*            planb4_tn_acc weighting (2 * int_k) pins as the        *)
(*            constant factor 4 against the authoritative readout,   *)
(*            a normalization convention independent of the          *)
(*            division repair.                                       *)
(* ================================================================ *)

(* The corrected quotient under the authoritative polynomial-part    *)
(* readout.                                                          *)
Definition planb4_w2_phat_fix (n : nat) : Q :=
  zz_phat (planb4_w2_P_fix n).

Lemma planb4_w2_phat_fix_agree_1 :
  zzId (Qeq_bool (planb4_w2_phat_fix 1%nat) (zz_phat (planb4_g1_pq 1%nat))) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_phat_fix_agree_2 :
  zzId (Qeq_bool (planb4_w2_phat_fix 2%nat) (zz_phat (planb4_g1_pq 2%nat))) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_phat_fix_agree_3 :
  zzId (Qeq_bool (planb4_w2_phat_fix 3%nat) (zz_phat (planb4_g1_pq 3%nat))) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_tn_norm_gap_1 :
  zzId (Qeq_bool (planb4_w2_tn_fix 1%nat)
                  (((4 # 1)%Q * zz_phat (planb4_g1_pq 1%nat))%Q)) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_tn_norm_gap_2 :
  zzId (Qeq_bool (planb4_w2_tn_fix 2%nat)
                  (((4 # 1)%Q * zz_phat (planb4_g1_pq 2%nat))%Q)) true.
Proof. vm_compute. reflexivity. Defined.

Lemma planb4_w2_tn_norm_gap_3 :
  zzId (Qeq_bool (planb4_w2_tn_fix 3%nat)
                  (((4 # 1)%Q * zz_phat (planb4_g1_pq 3%nat))%Q)) true.
Proof. vm_compute. reflexivity. Defined.

(* ================================================================ *)
(* Section 5. Assumption audit (kernel verdicts, one per theorem).   *)
(* ================================================================ *)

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

(* ================= end of the corrected division faces ============ *)
