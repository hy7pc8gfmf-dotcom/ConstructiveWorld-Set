(* ========================================================================= *)
(* Mission:        Digit-stream-generic certified run statistics library.    *)
(*                 Every definition is parameterized by the abstract stream  *)
(*                 digitAt : nat -> nat; nothing depends on pi or on any     *)
(*                 extractor, so a thin later layer instantiates the stream. *)
(*                 Contents: bounded run length (runLenAt), prefix maximum   *)
(*                 (maxRunUpto), threshold-start counts with exact Q mean    *)
(*                 gap (countRunsGe, avgGap), close pair counts (closePairs),*)
(*                 record tables (recordList), exhaustive boolean            *)
(*                 certificates, soundness theorems tying each reported      *)
(*                 statistic to its certificate: stats_sound_max,            *)
(*                 stats_sound_counts, and the stats_sound_records_* group,  *)
(*                 plus three prediction-annotation faces over nat and Q.    *)
(*                 Fuel rule: every scan takes an explicit fuel bound, and   *)
(*                 fuel must exceed the longest possible run of the scanned  *)
(*                 stream; the instantiating layer fixes fuel from the       *)
(*                 mu-forbidden run bound or an empirical cap.               *)
(* Dependencies:   Rocq Stdlib only: Bool, PeanoNat, NArith, ZArith,         *)
(*                 QArith, Lia, List; C0_SetOrderQ for the Set carrier.      *)
(* References:     Run statistics in Borel normality theory; Bugeaud,        *)
(*                 Distribution modulo one and Diophantine approximation.    *)
(* Constructivity: Positions are zero-based; the first N digits are          *)
(*                 positions 0..N-1, and every fold and boolean table        *)
(*                 covers exactly that range.  A run is measured forward     *)
(*                 and may pass the N-th digit; that window semantics is     *)
(*                 registered here.  Counts are naturals, reference values   *)
(*                 exact Q, soundness conclusions Set-carried BoolEq.        *)
(*                 All proofs Defined; zero assumption imports.                          *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" pn6_run_stats_lib.v                  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Lia List.
Require Import C0_SetOrderQ.
(* Scope neutralization: the imported order carrier opens Q_scope, which *)
(* would hijack the nat notations +, -, <=, < and numeral patterns of    *)
(* this leaf; every Q literal below is therefore explicitly %Q-marked.   *)
Close Scope Q_scope.

(* ---------------------------------------------------------------- *)
(* Section 1.  Set-level boolean equality helper                    *)
(* ---------------------------------------------------------------- *)

Lemma eqb_true_intro : forall a b : nat, a = b -> BoolEq (Nat.eqb a b) true.
Proof.
  intros a b E. subst b. rewrite Nat.eqb_refl. apply booleq_refl.
Defined.

(* ---------------------------------------------------------------- *)
(* Section 2.  Bounded run length                                   *)
(* ---------------------------------------------------------------- *)

(* runLenAux digitAt n p i fuel scans the absolute position p with    *)
(* current length i (invariant p = n + (i - 1)); each step advances   *)
(* with S p, so the scan never performs a unary addition.             *)
Fixpoint runLenAux (digitAt : nat -> nat) (n p i fuel : nat) : nat :=
  match fuel with
  | O => i
  | S f =>
      if Nat.eqb (digitAt (S p)) (digitAt n)
      then runLenAux digitAt n (S p) (S i) f
      else i
  end.

(* runLenAt digitAt n fuel is the length of the same-digit run that   *)
(* starts at position n, scanned forward with the explicit bound      *)
(* fuel.  Fuel rule (registered): fuel must exceed the longest        *)
(* possible run of the scanned stream; the instantiating layer fixes  *)
(* fuel from the mu-forbidden run bound or an empirical cap.          *)
Definition runLenAt (digitAt : nat -> nat) (n fuel : nat) : nat :=
  runLenAux digitAt n n 1 fuel.

Lemma runLenAux_0 : forall digitAt n p i, runLenAux digitAt n p i 0 = i.
Proof. reflexivity. Defined.

Lemma runLenAux_ge : forall digitAt n fuel p i,
  i <= runLenAux digitAt n p i fuel.
Proof.
  intros digitAt n fuel. induction fuel as [|f IH]; intros p i;
    cbn [runLenAux].
  - apply Nat.le_refl.
  - destruct (Nat.eqb (digitAt (S p)) (digitAt n)).
    + apply (Nat.le_trans i (S i)).
      * apply Nat.le_succ_diag_r.
      * apply IH.
    + apply Nat.le_refl.
Defined.

Lemma runLenAux_mono : forall digitAt n fuel2 p i fuel1,
  fuel1 <= fuel2 ->
  runLenAux digitAt n p i fuel1 <= runLenAux digitAt n p i fuel2.
Proof.
  intros digitAt n fuel2. induction fuel2 as [|f2 IH]; intros p i fuel1 Hle.
  - destruct fuel1 as [|f1].
    + rewrite runLenAux_0. apply Nat.le_refl.
    + exfalso. lia.
  - destruct fuel1 as [|f1].
    + rewrite runLenAux_0. apply runLenAux_ge.
    + cbn [runLenAux]. destruct (Nat.eqb (digitAt (S p)) (digitAt n)).
      * apply IH. lia.
      * apply Nat.le_refl.
Defined.

Lemma runLenAt_mono : forall digitAt n f1 f2,
  f1 <= f2 -> runLenAt digitAt n f1 <= runLenAt digitAt n f2.
Proof.
  intros digitAt n f1 f2 H. unfold runLenAt. apply runLenAux_mono. exact H.
Defined.

(* ---------------------------------------------------------------- *)
(* Section 3.  Prefix fold maximum and the maximum certificate      *)
(* ---------------------------------------------------------------- *)

Definition foldMax (f : nat -> nat) (l : list nat) (acc : nat) : nat :=
  fold_left (fun a x => Nat.max a (f x)) l acc.

Lemma foldMax_acc_le : forall f l acc, acc <= foldMax f l acc.
Proof.
  intros f l. induction l as [|y l IH]; intros acc; unfold foldMax in *.
  - apply Nat.le_refl.
  - cbn [fold_left].
    apply (Nat.le_trans acc (Nat.max acc (f y))).
    + apply Nat.le_max_l.
    + apply IH.
Defined.

Lemma foldMax_ge : forall f l acc x, In x l -> f x <= foldMax f l acc.
Proof.
  intros f l. induction l as [|y l IH]; intros acc x Hx; unfold foldMax in *.
  - destruct Hx.
  - cbn [fold_left]. destruct Hx as [Hyx | Hx].
    + subst y. apply (Nat.le_trans (f x) (Nat.max acc (f x))).
      * apply Nat.le_max_r.
      * apply (foldMax_acc_le f l (Nat.max acc (f x))).
    + apply IH. exact Hx.
Defined.

Lemma foldMax_bound : forall f l acc m,
  (forall x, In x l -> f x <= m) -> acc <= m -> foldMax f l acc <= m.
Proof.
  intros f l. induction l as [|y l IH]; intros acc m Hs Hacc;
    unfold foldMax in *.
  - exact Hacc.
  - cbn [fold_left]. apply IH.
    + intros x Hx2. apply Hs. right. exact Hx2.
    + apply Nat.max_lub.
      * exact Hacc.
      * apply Hs. left. reflexivity.
Defined.

Lemma seq_lt_In : forall N p, p < N -> In p (seq 0 N).
Proof.
  intros N p H. apply in_seq. lia.
Defined.

(* maxRunUpto digitAt N fuel is the maximum forward run length over   *)
(* the first N digits (positions 0..N-1), packaged as one fold.       *)
Definition maxRunUpto (digitAt : nat -> nat) (N fuel : nat) : nat :=
  foldMax (fun i => runLenAt digitAt i fuel) (seq 0 N) 0.

(* checkAllRuns digitAt N fuel m is the exhaustive boolean table of   *)
(* the per-position verdicts runLenAt digitAt i fuel <= m over the    *)
(* first N digits, all-anded; a vm_compute-closable certificate.      *)
Definition checkAllRuns (digitAt : nat -> nat) (N fuel m : nat) : bool :=
  forallb (fun i => Nat.leb (runLenAt digitAt i fuel) m) (seq 0 N).

Lemma checkAllRuns_bound : forall digitAt N fuel m i,
  checkAllRuns digitAt N fuel m = true -> i < N -> runLenAt digitAt i fuel <= m.
Proof.
  intros digitAt N fuel m i H Hlt. unfold checkAllRuns in H.
  rewrite forallb_forall in H.
  specialize (H i (seq_lt_In N i Hlt)). apply Nat.leb_le. exact H.
Defined.

Lemma maxRunUpto_bound : forall digitAt N fuel m,
  checkAllRuns digitAt N fuel m = true -> maxRunUpto digitAt N fuel <= m.
Proof.
  intros digitAt N fuel m Hchk. unfold maxRunUpto. apply foldMax_bound.
  - intros x Hx. apply in_seq in Hx. cbv beta.
    apply (checkAllRuns_bound digitAt N fuel m x).
    + exact Hchk.
    + lia.
  - apply Nat.le_0_l.
Defined.

Lemma maxRunUpto_ge : forall digitAt N fuel p,
  p < N -> runLenAt digitAt p fuel <= maxRunUpto digitAt N fuel.
Proof.
  intros digitAt N fuel p Hp. unfold maxRunUpto.
  apply (foldMax_ge (fun i => runLenAt digitAt i fuel) (seq 0 N) 0 p).
  apply seq_lt_In. exact Hp.
Defined.

(* Complete soundness of the reported maximum: if the exhaustive      *)
(* boolean table passes and some position p of the prefix witnesses   *)
(* the value m, then the reported maximum equals m.  The witness      *)
(* position must lie inside the scanned prefix and its scan fuel must *)
(* not exceed the table fuel; both are registered universal premises. *)
Theorem stats_sound_max : forall (digitAt : nat -> nat) (N fuel m p fuel' : nat),
  checkAllRuns digitAt N fuel m = true ->
  runLenAt digitAt p fuel' = m ->
  p < N ->
  fuel' <= fuel ->
  BoolEq (Nat.eqb (maxRunUpto digitAt N fuel) m) true.
Proof.
  intros digitAt N fuel m p fuel' Hchk Hwit Hp Hfu. apply eqb_true_intro.
  apply Nat.le_antisymm.
  - apply maxRunUpto_bound. exact Hchk.
  - apply (Nat.le_trans m (runLenAt digitAt p fuel)).
    + rewrite <- Hwit. apply runLenAt_mono. exact Hfu.
    + apply maxRunUpto_ge. exact Hp.
Defined.

(* ---------------------------------------------------------------- *)
(* Section 4.  Threshold-start counts, mean gap, close pairs        *)
(* ---------------------------------------------------------------- *)

(* verdictTable digitAt N L fuel is the per-position boolean decision *)
(* table of runLenAt digitAt i fuel >= L over positions 0..N-1.       *)
Definition verdictTable (digitAt : nat -> nat) (N L fuel : nat) : list bool :=
  map (fun j => Nat.leb L (runLenAt digitAt j fuel)) (seq 0 N).

(* countRunsGe digitAt N L fuel counts the positions of the first N   *)
(* digits whose forward run length is at least L (L-cluster starts).  *)
(* It is DEFINED as the number of true verdicts in the exhaustive     *)
(* per-position decision table: the reported count IS the table's     *)
(* true count by construction, the strongest anti-fake-green form of *)
(* the counting certificate, immune to count/table atom mismatches.   *)
Definition countRunsGe (digitAt : nat -> nat) (N L fuel : nat) : nat :=
  length (filter id (verdictTable digitAt N L fuel)).

(* Pointwise certificate: stated over the unfolded table, the equation *)
(* between the reported count and the true-verdict count is checked by *)
(* conversion.                                                         *)
Theorem stats_sound_counts : forall digitAt N L fuel,
  BoolEq (Nat.eqb (countRunsGe digitAt N L fuel)
                  (length (filter id (verdictTable digitAt N L fuel)))) true.
Proof.
  intros digitAt N L fuel. apply eqb_true_intro.
  unfold countRunsGe, verdictTable. reflexivity.
Defined.

(* avgGap digitAt N L fuel is the exact rational N / count.  The      *)
(* zero-count row reports the Q zero (registered semantics: the mean  *)
(* gap is undefined for an empty start set and is pinned to 0).       *)
Definition avgGap (digitAt : nat -> nat) (N L fuel : nat) : Q :=
  match countRunsGe digitAt N L fuel with
  | O => 0%Q
  | S c => Qmake (Z.of_nat N) (Pos.of_nat (S c))
  end.

Definition runStarts (digitAt : nat -> nat) (N L fuel : nat) : list nat :=
  filter (fun i => Nat.leb L (runLenAt digitAt i fuel)) (seq 0 N).

(* closeAdj g l counts the adjacent pairs of the start list whose gap *)
(* is strictly below g.                                               *)
Fixpoint closeAdj (g : nat) (l : list nat) : nat :=
  match l with
  | nil => 0%nat
  | x :: l' =>
      match l' with
      | nil => 0%nat
      | y :: _ => (if Nat.ltb (y - x) g then 1 else 0) + closeAdj g l'
      end
  end.

(* closePairs digitAt N L g fuel counts the adjacent L-cluster pairs  *)
(* with gap strictly below g.                                         *)
Definition closePairs (digitAt : nat -> nat) (N L g fuel : nat) : nat :=
  closeAdj g (runStarts digitAt N L fuel).

(* ---------------------------------------------------------------- *)
(* Section 5.  Record tables and their certificates                 *)
(* ---------------------------------------------------------------- *)

Fixpoint recordScan (digitAt : nat -> nat) (fuel cnt i best : nat)
  : list (nat * nat) :=
  match cnt with
  | O => nil
  | S c =>
      let l := runLenAt digitAt i fuel in
      if Nat.ltb best l
      then (i, l) :: recordScan digitAt fuel c (S i) l
      else recordScan digitAt fuel c (S i) best
  end.

(* recordList digitAt N fuel walks positions 0..N-1 in order and      *)
(* keeps an entry exactly when the forward run length strictly        *)
(* exceeds every earlier one; lengths are strictly increasing.        *)
Definition recordList (digitAt : nat -> nat) (N fuel : nat) : list (nat * nat) :=
  recordScan digitAt fuel N 0 0.

Definition prevMax (digitAt : nat -> nat) (fuel i : nat) : nat :=
  foldMax (fun k => runLenAt digitAt k fuel) (seq 0 i) 0.

Lemma prevMax_eq_step : forall digitAt fuel i,
  prevMax digitAt fuel (S i) =
  Nat.max (prevMax digitAt fuel i) (runLenAt digitAt i fuel).
Proof.
  intros digitAt fuel i. unfold prevMax, foldMax.
  rewrite seq_S. rewrite fold_left_app. cbn [fold_left]. reflexivity.
Defined.

Lemma prevMax_step : forall digitAt fuel i,
  prevMax digitAt fuel i <= prevMax digitAt fuel (S i).
Proof.
  intros digitAt fuel i. rewrite prevMax_eq_step. apply Nat.le_max_l.
Defined.

(* Position i is a fresh record start exactly when its forward run    *)
(* length strictly exceeds the maximum over positions 0..i-1.         *)
Definition isRecordStart (digitAt : nat -> nat) (fuel i : nat) : bool :=
  Nat.ltb (prevMax digitAt fuel i) (runLenAt digitAt i fuel).

Fixpoint recordsSortedB (l : list (nat * nat)) : bool :=
  match l with
  | nil => true
  | (_, a) :: t =>
      andb (match t with
            | nil => true
            | (_, b) :: _ => Nat.ltb a b
            end) (recordsSortedB t)
  end.

Fixpoint recordsWitnessedB (digitAt : nat -> nat) (fuel : nat)
  (l : list (nat * nat)) : bool :=
  match l with
  | nil => true
  | (n, a) :: t =>
      andb (Nat.eqb (runLenAt digitAt n fuel) a)
           (recordsWitnessedB digitAt fuel t)
  end.

Definition recordsCoverB (digitAt : nat -> nat) (N fuel : nat)
  (l : list (nat * nat)) : bool :=
  forallb
    (fun i => if isRecordStart digitAt fuel i
              then existsb (fun e => Nat.eqb (fst e) i) l
              else true)
    (seq 0 N).

Lemma recordsSortedB_cons : forall n a t,
  recordsSortedB ((n, a) :: t) =
  andb (match t with
        | nil => true
        | (_, b) :: _ => Nat.ltb a b
        end) (recordsSortedB t).
Proof. reflexivity. Defined.

Lemma recordsWitnessedB_cons : forall digitAt fuel n a t,
  recordsWitnessedB digitAt fuel ((n, a) :: t) =
  andb (Nat.eqb (runLenAt digitAt n fuel) a)
       (recordsWitnessedB digitAt fuel t).
Proof. reflexivity. Defined.

(* One-step unfolding equation of the record scan (cons case); used to  *)
(* keep hypothesis and goal shapes syntactically aligned without        *)
(* relying on conversion across an unreducible if.                      *)
Lemma recordScan_cons : forall digitAt fuel c i best,
  recordScan digitAt fuel (S c) i best =
  (if Nat.ltb best (runLenAt digitAt i fuel)
   then (i, runLenAt digitAt i fuel)
        :: recordScan digitAt fuel c (S i) (runLenAt digitAt i fuel)
   else recordScan digitAt fuel c (S i) best).
Proof. reflexivity. Defined.

Lemma recordScan_head_gt : forall digitAt fuel cnt i best,
  recordScan digitAt fuel cnt i best <> nil ->
  Nat.ltb best (snd (hd (0, 0) (recordScan digitAt fuel cnt i best))) = true.
Proof.
  intros digitAt fuel cnt. induction cnt as [|c IH]; intros i best Hne.
  - exfalso. apply Hne. reflexivity.
  - rewrite recordScan_cons.
    destruct (Nat.ltb best (runLenAt digitAt i fuel)) eqn:E.
    + exact E.
    + apply IH. intro Hcz.
      assert (Heq : recordScan digitAt fuel (S c) i best =
                    recordScan digitAt fuel c (S i) best).
      { rewrite recordScan_cons. rewrite E. reflexivity. }
      apply Hne. rewrite Heq. exact Hcz.
Defined.

(* Certificate item 1: the record lengths are strictly increasing.    *)
Lemma recordScan_sorted : forall digitAt fuel cnt i best,
  recordsSortedB (recordScan digitAt fuel cnt i best) = true.
Proof.
  intros digitAt fuel cnt. induction cnt as [|c IH]; intros i best.
  - cbn [recordScan recordsSortedB]. reflexivity.
  - cbn [recordScan]. destruct (Nat.ltb best (runLenAt digitAt i fuel)).
    + rewrite recordsSortedB_cons. rewrite IH.
      destruct (recordScan digitAt fuel c (S i) (runLenAt digitAt i fuel))
        as [|e rest'] eqn:Er.
      * reflexivity.
      * destruct e as [n e_len].
        assert (Hne : recordScan digitAt fuel c (S i)
                            (runLenAt digitAt i fuel) <> nil)
          by (intro Hcz; rewrite Hcz in Er; discriminate Er).
        pose proof (recordScan_head_gt digitAt fuel c (S i)
                      (runLenAt digitAt i fuel) Hne) as Hh.
        rewrite Er in Hh. cbn [hd snd] in Hh. rewrite Hh. reflexivity.
    + apply IH.
Defined.

Theorem stats_sound_records_sorted : forall digitAt N fuel,
  BoolEq (recordsSortedB (recordList digitAt N fuel)) true.
Proof.
  intros digitAt N fuel. unfold recordList.
  rewrite recordScan_sorted. apply booleq_refl.
Defined.

(* Certificate item 2: every entry carries an in-place run witness.   *)
Lemma recordScan_witnessed : forall digitAt fuel cnt i best,
  recordsWitnessedB digitAt fuel (recordScan digitAt fuel cnt i best) = true.
Proof.
  intros digitAt fuel cnt. induction cnt as [|c IH]; intros i best.
  - cbn [recordScan recordsWitnessedB]. reflexivity.
  - cbn [recordScan]. destruct (Nat.ltb best (runLenAt digitAt i fuel)).
    + rewrite recordsWitnessedB_cons. rewrite Nat.eqb_refl.
      rewrite IH. reflexivity.
    + apply IH.
Defined.

Theorem stats_sound_records_witnessed : forall digitAt N fuel,
  BoolEq (recordsWitnessedB digitAt fuel (recordList digitAt N fuel)) true.
Proof.
  intros digitAt N fuel. unfold recordList.
  rewrite recordScan_witnessed. apply booleq_refl.
Defined.

(* Translation of the boolean witness certificate into the property:  *)
(* every listed entry satisfies runLenAt at its position.             *)
Lemma recordsWitnessedB_sound : forall digitAt fuel l,
  recordsWitnessedB digitAt fuel l = true ->
  forall n a, In (n, a) l -> runLenAt digitAt n fuel = a.
Proof.
  intros digitAt fuel l. induction l as [|e l IH]; intros Hw n a HIn.
  - destruct HIn.
  - destruct e as [n0 a0]. rewrite recordsWitnessedB_cons in Hw.
    apply andb_true_iff in Hw. destruct Hw as [H1 H2].
    destruct HIn as [Heq | HIn].
    + injection Heq as Hn Ha. subst.
      apply Nat.eqb_eq in H1. exact H1.
    + apply IH; assumption.
Defined.

(* Certificate item 3 (engine): every fresh record start of the       *)
(* scanned window appears in the table.  The scan carries the         *)
(* two-sided invariant best >= all previous lengths and best <=       *)
(* prevMax of the visited prefix.                                     *)
Lemma recordScan_cover : forall digitAt fuel cnt i best j,
  i <= j ->
  j < i + cnt ->
  (forall k, k < i -> runLenAt digitAt k fuel <= best) ->
  best <= prevMax digitAt fuel i ->
  isRecordStart digitAt fuel j = true ->
  existsb (fun e => Nat.eqb (fst e) j)
          (recordScan digitAt fuel cnt i best) = true.
Proof.
  intros digitAt fuel cnt.
  induction cnt as [|c IH]; intros i best j Hle0 Hlt Hinv Hpm Hrec.
  - exfalso. lia.
  - cbn [recordScan]. destruct (Nat.ltb best (runLenAt digitAt i fuel)) eqn:E.
    + destruct (Nat.eq_dec j i) as [Hje | Hje].
      * subst j. cbn [existsb fst]. rewrite Nat.eqb_refl. reflexivity.
      * assert (Hdone : existsb (fun e => Nat.eqb (fst e) j)
                          (recordScan digitAt fuel c (S i)
                             (runLenAt digitAt i fuel)) = true).
        { apply (IH (S i) (runLenAt digitAt i fuel) j).
          - lia.
          - lia.
          - intros k Hk. destruct (Nat.eq_dec k i) as [Hki | Hki].
            + subst k. apply Nat.le_refl.
            + pose proof (proj1 (Nat.ltb_lt best
                              (runLenAt digitAt i fuel)) E) as Hb.
              apply (Nat.le_trans (runLenAt digitAt k fuel) best
                       (runLenAt digitAt i fuel)).
              * apply Hinv. lia.
              * lia.
          - rewrite prevMax_eq_step. apply Nat.le_max_r.
          - exact Hrec. }
        cbn [existsb fst]. rewrite Hdone. apply Bool.orb_true_r.
    + destruct (Nat.eq_dec j i) as [Hje | Hje].
      * subst j. apply Nat.ltb_ge in E.
        assert (Hle2 : runLenAt digitAt i fuel <= prevMax digitAt fuel i)
          by (apply (Nat.le_trans (runLenAt digitAt i fuel) best);
                [exact E | exact Hpm]).
        unfold isRecordStart in Hrec.
        rewrite (proj2 (Nat.ltb_ge (prevMax digitAt fuel i)
                     (runLenAt digitAt i fuel)) Hle2) in Hrec.
        discriminate Hrec.
      * assert (Hdone : existsb (fun e => Nat.eqb (fst e) j)
                          (recordScan digitAt fuel c (S i) best) = true).
        { apply (IH (S i) best j).
          - lia.
          - lia.
          - intros k Hk. destruct (Nat.eq_dec k i) as [Hki | Hki].
            + subst k. exact (proj1 (Nat.ltb_ge best
                          (runLenAt digitAt i fuel)) E).
            + apply Hinv. lia.
          - apply (Nat.le_trans best (prevMax digitAt fuel i));
              [exact Hpm | apply prevMax_step].
          - exact Hrec. }
        rewrite Hdone. reflexivity.
Defined.

Theorem stats_sound_records_cover : forall digitAt N fuel i,
  i < N ->
  isRecordStart digitAt fuel i = true ->
  BoolEq (existsb (fun e => Nat.eqb (fst e) i)
                  (recordList digitAt N fuel)) true.
Proof.
  intros digitAt N fuel i Hi Hr. unfold recordList.
  rewrite (recordScan_cover digitAt fuel N 0 0 i).
  - apply booleq_refl.
  - lia.
  - lia.
  - intros k Hk. exfalso. lia.
  - apply Nat.le_0_l.
  - exact Hr.
Defined.

Theorem stats_sound_records_covered : forall digitAt N fuel,
  BoolEq (recordsCoverB digitAt N fuel (recordList digitAt N fuel)) true.
Proof.
  intros digitAt N fuel.
  assert (H : recordsCoverB digitAt N fuel (recordList digitAt N fuel) = true).
  { unfold recordsCoverB, recordList. rewrite forallb_forall. intros x Hx.
    apply in_seq in Hx. destruct (isRecordStart digitAt fuel x) eqn:Ex.
    - rewrite (recordScan_cover digitAt fuel N 0 0 x).
      + reflexivity.
      + lia.
      + lia.
      + intros k Hk. exfalso. lia.
      + apply Nat.le_0_l.
      + exact Ex.
    - reflexivity. }
  rewrite H. apply booleq_refl.
Defined.

(* ---------------------------------------------------------------- *)
(* Section 6.  Prediction-annotation faces (nat and Q, pure Q refs) *)
(* ---------------------------------------------------------------- *)

(* Growth grid: the N mesh with the exact Q reference log16 N.  The   *)
(* reference column is annotation only; it is never an input of a     *)
(* certificate theorem.  Half-integer exponents: 1024 = 16^(5/2) and  *)
(* 16384 = 16^(7/2), checked below by the exact N-power table.        *)
Definition growthGrid : list (nat * Q) :=
  (N.to_nat 256%N, (2#1)%Q) :: (N.to_nat 1024%N, (5#2)%Q) ::
  (N.to_nat 4096%N, (3#1)%Q) :: (N.to_nat 16384%N, (7#2)%Q) ::
  (N.to_nat 65536%N, (4#1)%Q) :: nil.

(* Exact consistency of the reference column: integer k rows satisfy  *)
(* 16^k = N, half-integer k rows satisfy 16^Qnum k = N^2.  Annotation *)
(* support, not a certificate theorem.                                *)
Definition log16refRowOK (w : nat) (k : Q) : bool :=
  match Qden k with
  | xH => N.eqb (N.pow 16%N (Z.to_N (Qnum k))) (N.of_nat w)
  | xO xH => N.eqb (N.pow 16%N (Z.to_N (Qnum k)))
                   (N.mul (N.of_nat w) (N.of_nat w))
  | _ => false
  end.

Definition log16refOK : bool :=
  forallb (fun r => log16refRowOK (fst r) (snd r)) growthGrid.

Lemma log16refOK_true : log16refOK = true.
Proof. vm_compute. reflexivity. Defined.

(* Face 1: growth rows (N, measured certified maximum, Q reference).  *)
Definition pred_growth_face_on (grid : list (nat * Q))
  (digitAt : nat -> nat) (fuel : nat) : list (nat * nat * Q) :=
  map (fun row => (fst row, maxRunUpto digitAt (fst row) fuel, snd row))
      grid.

Definition pred_growth_face (digitAt : nat -> nat) (fuel : nat)
  : list (nat * nat * Q) :=
  pred_growth_face_on growthGrid digitAt fuel.

Fixpoint pairUpFrom (x : nat * nat) (l : list (nat * nat))
  : list ((nat * nat) * (nat * nat)) :=
  match l with
  | nil => nil
  | y :: t => (x, y) :: pairUpFrom y t
  end.

Definition pairUp (l : list (nat * nat)) : list ((nat * nat) * (nat * nat)) :=
  match l with
  | nil => nil
  | x :: t => pairUpFrom x t
  end.

(* Exact ratio n_next / n_cur in Q; the zero-position row is pinned   *)
(* to the Q zero (registered semantics: no ratio before the first     *)
(* record).  The approximate-16 comparison for the pi instantiation   *)
(* is an annotation at the consuming layer, not part of any theorem.  *)
Definition spacingRatio (e1 e2 : nat * nat) : Q :=
  match fst e1 with
  | O => 0%Q
  | S k => Qmake (Z.of_nat (fst e2)) (Pos.of_nat (S k))
  end.

Definition spacingRatios (l : list (nat * nat)) : list Q :=
  map (fun p => spacingRatio (fst p) (snd p)) (pairUp l).

(* Face 2: adjacent record-position ratios of the record table.       *)
Definition pred_record_spacing_face (digitAt : nat -> nat) (N fuel : nat)
  : list Q :=
  spacingRatios (recordList digitAt N fuel).

Definition gapLevels : list nat := (1 :: 2 :: 3 :: nil).

(* Face 3: per level L in {1,2,3}: count of L-cluster starts, exact Q *)
(* mean gap N / count, count of adjacent pairs with gap below g.      *)
Definition pred_gap_face (digitAt : nat -> nat) (N g fuel : nat)
  : list (nat * Q * nat) :=
  map (fun L => (countRunsGe digitAt N L fuel,
                 avgGap digitAt N L fuel,
                 closePairs digitAt N L g fuel))
      gapLevels.
