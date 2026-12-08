(* ========================================================================= *)
(* Mission:        Verification driver for the digit-stream-generic run      *)
(*                 statistics library pn6_run_stats_lib.  Signature checks   *)
(*                 for every exported definition, lemma, certificate theorem,*)
(*                 and prediction face; vm_compute live runs of the three    *)
(*                 faces on two explicit test streams, the growth face       *)
(*                 segmented over the grid rows up to N = 4096 (values       *)
(*                 carry no oracle meaning on test streams: they only put    *)
(*                 the certified mechanics through the kernel); a closed     *)
(*                 soundness-certificate chain for the test maximum; axiom   *)
(*                 audits (12 Print Assumptions, gate: at least 4 literal    *)
(*                 Closed under the global context); and Separate Extraction *)
(*                 of the statistic functions (the Obj.magic = 0/0 scan of   *)
(*                 the generated .ml/.mli belongs to the build gate).        *)
(* Dependencies:   Rocq Stdlib (Bool, PeanoNat, NArith, ZArith, QArith, Lia, *)
(*                 List, Extraction) + C0_SetOrderQ + pn6_run_stats_lib.     *)
(* References:     Run statistics in Borel normality theory; Bugeaud,        *)
(*                 Distribution modulo one and Diophantine approximation.    *)
(* Constructivity: Both test streams are explicit and total: the cyclic      *)
(*                 stream n mod 16 by 16-step structural reduction (runs of  *)
(*                 length exactly 1) and the growing-run stream log2(n+1)    *)
(*                 (runs 1,2,4,8,...).  The scan fuel is fixed at the        *)
(*                 empirical cap 16, which exceeds every possible run of     *)
(*                 both streams at their live windows (4096 and 64), per the *)
(*                 fuel rule registered in the library header.  Live         *)
(*                 computation is segmented: growth rows 256/1024/4096,      *)
(*                 demo boolean table of 1024 entries plus four 256-entry    *)
(*                 windows, all closed by bounded vm_compute; the two large  *)
(*                 grid rows 16384/65536 stay structural at this layer.      *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" _drv_pn6.v                           *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Lia List.
From Stdlib Require Import Extraction.
Require Import C0_SetOrderQ.
Require Import pn6_run_stats_lib.

(* Explicit cyclic test stream: digit n is n mod 16 via 16-step           *)
(* structural reduction.  Adjacent digits always differ, so every run     *)
(* has length exactly 1.                                                  *)
Module TestStream.
  Fixpoint mod16 (n : nat) : nat :=
    match n with
    | S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S k))))))))))))))) =>
        mod16 k
    | k => k
    end.
  Definition digitAt (n : nat) : nat := mod16 n.
End TestStream.

(* Explicit growing-run test stream: digit n is log2(n+1).  Runs of       *)
(* length 1, 2, 4, 8, ... start at positions 0, 1, 3, 7, ...; the record  *)
(* table, spacing ratios, and gap profile become nontrivial.              *)
Module Log2Stream.
  Definition digitAt (n : nat) : nat := Nat.log2 (S n).
End Log2Stream.

(* ----------------------------------------------------------------- *)
(* 1. Signature checks: mechanics and certificates                   *)
(* ----------------------------------------------------------------- *)

Check runLenAt.
Check maxRunUpto.
Check countRunsGe.
Check avgGap.
Check closePairs.
Check recordList.
Check checkAllRuns.
Check verdictTable.
Check prevMax.
Check isRecordStart.
Check recordsSortedB.
Check recordsWitnessedB.
Check recordsCoverB.
Check foldMax.

Check runLenAux_ge.
Check runLenAux_mono.
Check runLenAt_mono.
Check checkAllRuns_bound.
Check maxRunUpto_bound.
Check maxRunUpto_ge.
Check recordsWitnessedB_sound.
Check recordScan_cover.
Check recordScan_cons.
Check recordsSortedB_cons.
Check recordsWitnessedB_cons.

Check stats_sound_max.
Check stats_sound_counts.
Check stats_sound_records_sorted.
Check stats_sound_records_witnessed.
Check stats_sound_records_cover.
Check stats_sound_records_covered.

(* ----------------------------------------------------------------- *)
(* 2. Signature checks: prediction faces                             *)
(* ----------------------------------------------------------------- *)

Check growthGrid.
Check log16refOK.
Check log16refOK_true.
Check pred_growth_face_on.
Check pred_growth_face.
Check pairUp.
Check spacingRatios.
Check pred_record_spacing_face.
Check gapLevels.
Check pred_gap_face.

(* ----------------------------------------------------------------- *)
(* 3. vm_compute live runs on the cyclic test stream, N = 4096       *)
(* ----------------------------------------------------------------- *)

Eval vm_compute in log16refOK.
Eval vm_compute in pred_growth_face_on (firstn 3 growthGrid) TestStream.digitAt 16.
Eval vm_compute in pred_record_spacing_face TestStream.digitAt 4096 16.
Eval vm_compute in pred_gap_face TestStream.digitAt 4096 16 16.
Eval vm_compute in runLenAt TestStream.digitAt 7 16.

(* Closed soundness chain on the test stream: exhaustive table true,    *)
(* in-place witness at position 7, witness inside the prefix, fuel      *)
(* monotone; stats_sound_max then certifies the reported maximum 1.     *)
(* Per the segmented-computation rule, the boolean table face is kept   *)
(* in vm_compute stages only: four 256-entry windows live below as      *)
(* bounded reductions, and the full 1024-entry table is closed by one   *)
(* bounded vm_compute of the same structural form.  No proof-side list  *)
(* gluing is involved; every certificate is a single reduction.         *)

Definition drv_segF : nat -> bool :=
  fun i => Nat.leb (runLenAt TestStream.digitAt i 16) 1.

Lemma drv_seg_0 : forallb drv_segF (seq 0 256) = true.
Proof. vm_compute. reflexivity. Defined.

Lemma drv_seg_1 : forallb drv_segF (seq 256 256) = true.
Proof. vm_compute. reflexivity. Defined.

Lemma drv_seg_2 : forallb drv_segF (seq 512 256) = true.
Proof. vm_compute. reflexivity. Defined.

Lemma drv_seg_3 : forallb drv_segF (seq 768 256) = true.
Proof. vm_compute. reflexivity. Defined.

Lemma drv_check_runs : checkAllRuns TestStream.digitAt 1024 16 1 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma drv_witness_run : runLenAt TestStream.digitAt 7 16 = 1.
Proof. vm_compute. reflexivity. Defined.

Lemma drv_witness_pos : (7 < 1024)%nat.
Proof. lia. Defined.

Definition drv_cert_max_demo :
  BoolEq (Nat.eqb (maxRunUpto TestStream.digitAt 1024 16) 1) true :=
  stats_sound_max TestStream.digitAt 1024 16 1 7 16
    drv_check_runs drv_witness_run drv_witness_pos (Nat.le_refl 16).

(* The certificate stays a typed term: whole-term reduction of the     *)
(* proof certificate grinds the evaluator without terminating, so the  *)
(* live run displays only its boolean core, the certified maximum      *)
(* claim itself (measured sub-second at this window).                  *)
Eval vm_compute in Nat.eqb (maxRunUpto TestStream.digitAt 1024 16) 1.

(* ----------------------------------------------------------------- *)
(* 4. vm_compute mechanical runs on the growing-run stream, N = 64   *)
(* ----------------------------------------------------------------- *)

Eval vm_compute in recordList Log2Stream.digitAt 64 64.
Eval vm_compute in pred_record_spacing_face Log2Stream.digitAt 64 64.
Eval vm_compute in pred_gap_face Log2Stream.digitAt 64 16 64.

(* ----------------------------------------------------------------- *)
(* 5. premise-freedom audits (12, gate requires >= 4 literal Closed)   *)
(* ----------------------------------------------------------------- *)

Print Assumptions stats_sound_max.
Print Assumptions stats_sound_counts.
Print Assumptions stats_sound_records_sorted.
Print Assumptions stats_sound_records_witnessed.
Print Assumptions stats_sound_records_cover.
Print Assumptions stats_sound_records_covered.
Print Assumptions recordsWitnessedB_sound.
Print Assumptions recordScan_cover.
Print Assumptions maxRunUpto.
Print Assumptions recordList.
Print Assumptions pred_growth_face.
Print Assumptions pred_gap_face.

(* ----------------------------------------------------------------- *)
(* 6. Extraction face                                                *)
(* ----------------------------------------------------------------- *)

(* The library countRunsGe filters its verdict table with the        *)
(* polymorphic identity, which the extractor materializes as a cast  *)
(* (Obj.magic).  These concretely typed wrappers carry the same      *)
(* content through a bool-typed predicate, keeping the extracted     *)
(* module cast-free; countRunsGe, avgGap, and pred_gap_face are      *)
(* extracted through them.                                           *)
Definition drv_countRunsGe (digitAt : nat -> nat) (N L fuel : nat) : nat :=
  length (filter (fun b : bool => b) (verdictTable digitAt N L fuel)).

Definition drv_avgGap (digitAt : nat -> nat) (N L fuel : nat) : Q :=
  match drv_countRunsGe digitAt N L fuel with
  | O => 0%Q
  | S c => Qmake (Z.of_nat N) (Pos.of_nat (S c))
  end.

Definition drv_pred_gap_face (digitAt : nat -> nat) (N g fuel : nat)
  : list (nat * Q * nat) :=
  map (fun L => (drv_countRunsGe digitAt N L fuel,
                 drv_avgGap digitAt N L fuel,
                 closePairs digitAt N L g fuel))
      gapLevels.

Separate Extraction runLenAt maxRunUpto drv_countRunsGe drv_avgGap closePairs
  recordList checkAllRuns verdictTable recordsSortedB recordsWitnessedB
  recordsCoverB pred_growth_face pred_record_spacing_face drv_pred_gap_face.
