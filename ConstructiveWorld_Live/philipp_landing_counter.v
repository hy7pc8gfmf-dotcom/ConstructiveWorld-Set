(* Mission. orbit hit-counter module (Zeng-side pi-normality batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: hya_ln2_orbit.
   References. pi-normality return packs (batch SETCI-RSI-MINT2-PI-ZENG);     
     provenance: batch SETCI-RSI-RED32-004 tree of record.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* This module - piece B of batch SETCI-RSI-RED32-004 (the                           *)
(* pi-normality batch tree RED32-004); one member component of the batch.    *)
(*                                                                           *)
(* Mission.  The hit counter for the E_delta orbit-access face,              *)
(* unconditional. Three pieces: (1) the decidable counter definition: the    *)
(* delta-grid cell window [k/m, (k+1)/m), k = 0..m-1, the 1/m-mesh           *)
(* instance of the E_delta grid face of record; per-point membership is a    *)
(* Qle_bool computation (the Qdec face); the per-step hit decision uses      *)
(* the x_n sequence consumed from hya_ln2_orbit (Required, not copied),      *)
(* and the counter is the filter length over the window n < Ncap;            *)
(* (2) the count bounds and the measured battery: the unconditional upper    *)
(* bound count <= Ncap, monotonicity in the window cap, the witness leg      *)
(* (a positive count yields a concrete hit index), the full-grid             *)
(* saturation face, and the vm_compute battery over delta in {1/64, 1/256}   *)
(* x Ncap in {256, 1024} with three byte-identical runs and three            *)
(* vm_compute-anchored negative-control guards; a compile-level              *)
(* designed-failing twin module (this stem plus suffix _negctl_mustred.v)    *)
(* must stay rc=1 with no .vo; (3) the count-clear pair statement: under     *)
(* the clear-family Hypothesis (the registered Section premise carrier) the  *)
(* counter reads zero for every window cap, carried as a CONDITIONAL face.   *)
(*                                                                           *)
(* Source faces (read, cited by line; nothing below copies a definition      *)
(* that can be Required instead).                                            *)
(*   Orbit face consumed: RED32-001/hya_ln2_orbit.v:82-85 (qfrac,            *)
(*   Z.rem form), :87-88 (ln2_step_term, addend 1/n at term n), :91-95       *)
(*   (ln2_orbit: x_0 = 0, x_{S m} = frac(2 * x_m + 1/(S m))), :142-152       *)
(*   (ln2_orbit_nonneg), :118-140 (qmul_nonneg, qadd_nonneg). The orbit is   *)
(*   the standalone nat-indexed QArith twin of the disk analog orbit at      *)
(*   ConstructiveWorld_Live/pn3_bailey_crandall.v:85-87. Its four-evidence   *)
(*   receipt is on file (RED32-001/verdict.md:25: .vo md5                    *)
(*   ec5a0845e61eb6842928b14ff29ba68e, PA Closed x10, coqchk                 *)
(*   assumptions: <none>).                                                        *)
(*   Bad-set face of record: RED32-001/hya_badset_face.v:56-57               *)
(*   (in_band, the half-open [lo, hi) Qle_bool decision), :65-67             *)
(*   (grid_lo/grid_hi, cell k = [k*delta, k*delta+delta)), :78-79            *)
(*   (in_Edelta_at), :71-74 (GridFam record, gf_pos plus gf_hit selector),   *)
(*   :84-95 (EdeltaHit witness face and EdeltaQdec decision face),           *)
(*   :112-140 (Section BadsetAvoid, the clear-family Hypothesis and the      *)
(*   induced avoidance face; the premise-carrier pattern mirrored by the     *)
(*   CountClearPair section below), :156-159 (the sample single-cell hit     *)
(*   family, the shape of the battery selector hit0).                        *)
(*   Interval-counting house style: RED32-002/qi_x16.v:46-48 (imports        *)
(*   and scope line), :137-149 (floor characterization over Z with           *)
(*   Z.div_mod + Z.mod_pos_bound + single-application Z.mul monotonicity,    *)
(*   then lia).                                                              *)
(*   Stdlib faces read: QArith_base (Qmake/Qnum/Qden, Qeq_bool, Qle_bool,    *)
(*   Qle; no Qlt_bool in Rocq 9.3, the strict face is built locally),        *)
(*   ZArith BinInt (Z.rem_bound_pos, Z.div_mod, Z.mod_pos_bound,             *)
(*   Z.div_pos, Z.div_le_upper_bound, Z.mul_lt_mono_pos_l/_r, Z2Nat.id,      *)
(*   Pos2Z.pos_is_pos, Nat2Z.inj_succ), List (seq, seq_length, seq_S,        *)
(*   seq_app, filter, filter_app, filter_In, filter_length face rebuilt      *)
(*   locally, in_seq, existsb, existsb_exists), Bool (andb_true_intro),      *)
(*   Lia.                                                                    *)
(*                                                                           *)
(* Label ledger (label-accounting discipline; open-problem layer             *)
(* and receipt layer are kept in separate accounts).                         *)
(*   [unconditional] every definition, the orbit-range lemmas, the cell      *)
(*   window coverage lemma, the full-grid saturation theorem, the upper      *)
(*   bound and monotonicity theorems, the witness leg, the count-zero        *)
(*   enumeration lemma, every obs_* battery row and every nc*_is_false       *)
(*   guard. Each carries the four-evidence receipt of this batch (coqc       *)
(*   rc0, .vo header bytes 436f7121000160bc, coqchk rc0 with                 *)
(*   assumptions: <none>, Print Assumptions Closed).                              *)
(*   [CONDITIONAL] the count-clear pair theorem only: the conclusion holds   *)
(*   under the clear-family Hypothesis carried by Section CountClearPair.    *)
(*   After End the Hypothesis generalizes into an explicit argument, so      *)
(*   the constant stays closed under the global context; the premise is      *)
(*   never discharged for any concrete family in this module.               *)
(*   [CONJECTURE] comment text only, never a Coq claim here: that some       *)
(*   nontrivial clear family holds for the ln2 orbit beyond the trivial      *)
(*   range faces (the Diophantine core shape of the program),                *)
(*   and that cell-hit statistics in finite windows carry equidistribution   *)
(*   meaning. No normality of any constant is claimed anywhere in this       *)
(*   module.                                                                 *)
(*                                                                           *)
(* Honest anchors.                                                           *)
(*   - The battery counts are nonzero (the two zero terms x_0 = x_1 = 0      *)
(*   fall into cell 0), so the k=0 sample family is NOT a clear family for   *)
(*   this orbit; the conditional statement's premise fails on it. This is    *)
(*   a reading-level observation, registered, not hidden.                    *)
(*   - The counter is defined on the 1/m-mesh family (the battery family).   *)
(*   The general-delta GridFam face lives in hya_badset_face.v:71-74; the    *)
(*   m-mesh instantiation keeps every battery row a closed vm_compute        *)
(*   obligation with no delta-positivity side condition. The cell window     *)
(*   [0, m) tiles [0, 1) exactly for m >= 1 (cell_window_covers below),     *)
(*   so the full-grid count saturates the upper bound.                       *)
(*   - Zero axioms, zero admits, zero Parameters: the only Hypothesis is     *)
(*   the Section premise carrier above, the registered exception; the       *)
(*   Print Assumptions lines at the end of this module print Closed under   *)
(*   the global context in the compile log.                                 *)
(*                                                                           *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live ""                                 *)
(*                 -Q <batch SETCI-RSI-MINT2 dependency tree>/RED32-001      *)
(*                 "" -Q . ""                                                *)
(*                 <this file>.                                                      *)
(*                                                                           *)
(*                                                                           *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Lia List Setoid.

(* The x_n sequence is consumed, not copied: the orbit face of record        *)
(* (batch RED32-001, four-evidence receipt on file, verdict.md:25).          *)
Require Import hya_ln2_orbit.

Import ListNotations.
Open Scope Q_scope.

(* -- *)
(* 1. The cell-window E_delta face: decidable membership and the counter     *)
(* -- *)

(* The mesh of the family: delta = 1/m. Cells are [k/m, (k+1)/m), i.e. the   *)
(* grid_lo/grid_hi form of hya_badset_face.v:65-67 at delta = 1/m.           *)
Definition delta_of (m : nat) : Q := (1 # Pos.of_nat m)%Q.

(* Cell window: cell k of the 1/m mesh is the half-open band [k/m, (k+1)/m). *)
Definition cell_lo (m k : nat) : Q := (Z.of_nat k # Pos.of_nat m)%Q.
Definition cell_hi (m k : nat) : Q := (Z.of_nat (S k) # Pos.of_nat m)%Q.

(* Half-open band membership, decidable by Qle_bool computation: x in        *)
(* [lo, hi) iff lo <= x and not (hi <= x). This is the in_band face of       *)
(* hya_badset_face.v:56-57 instantiated at the 1/m mesh endpoints.           *)
Definition in_cell (m k : nat) (x : Q) : bool :=
  andb (Qle_bool (cell_lo m k) x) (negb (Qle_bool (cell_hi m k) x)).

(* The selected-cell subfamily: hit is the selector (the gf_hit face of      *)
(* hya_badset_face.v:71-74, nat-indexed to match the nat-indexed orbit).     *)
(* Membership of x in the selected part of the window [0, m): a finite       *)
(* existsb over the m cells, decidable per index, no excluded middle.        *)
(* The selector test uses an if, not an andb: under the vm's call-by-value   *)
(* an andb evaluates both arguments eagerly, which would compute in_cell for *)
(* every unselected cell of every step; the if keeps the cell test behind    *)
(* the selector decision.                                                   *)
Definition in_Edelta (m : nat) (hit : nat -> bool) (x : Q) : bool :=
  existsb (fun k => if hit k then in_cell m k x else false) (seq 0 m).

(* The orbit-access predicate at step n: the x_n sequence is consumed from   *)
(* hya_ln2_orbit (Require below), not redefined here.                        *)
Definition lands (m : nat) (hit : nat -> bool) (n : nat) : bool :=
  in_Edelta m hit (ln2_orbit n).

(* The hit counter: number of steps n in the window [0, Ncap) whose          *)
(* orbit term falls in the selected cells.                                   *)
Definition landing_count (m : nat) (hit : nat -> bool) (Ncap : nat) : nat :=
  length (filter (lands m hit) (seq 0 Ncap)).

(* The battery selector: the single-cell hit family, cell 0 only. Shape of   *)
(* the sample family of hya_badset_face.v:156-159 (N.eqb k 0 there, N.eqb    *)
(* k 0 here).                                                                *)
Definition hit0 : nat -> bool := fun k => Nat.eqb k 0.

(* The full-grid selector: every cell of the window selected.                *)
Definition hitAll : nat -> bool := fun _ => true.

(* -- *)
(* 2. Orbit range faces: the orbit stays in [0, 1)                          *)
(* -- *)

(* [unconditional] Qle_bool computation mirrors Qle.                         *)
Lemma Qle_bool_of_le : forall x y : Q, x <= y -> Qle_bool x y = true.
Proof.
  intros x y H. unfold Qle_bool, Qle in *. apply Z.leb_le. exact H.
Qed.

(* The strict-order bool face: Rocq 9.3 stdlib carries Qeq_bool and          *)
(* Qle_bool (QArith_base.v:183-184, per the hya_ln2_orbit.v:23-26 citation)  *)
(* but no Qlt_bool, so the strict face is built here from negb (Qle_bool y   *)
(* x), the definitional shape of the retired name.                           *)
Definition qlt_bool (x y : Q) : bool := negb (Qle_bool y x).

(* [unconditional] The strict bool face implies the strict order.            *)
Lemma qlt_bool__lt : forall x y : Q, qlt_bool x y = true -> x < y.
Proof.
  intros x y H. destruct x as [ xnum xden ]. destruct y as [ ynum yden ].
  assert (Hdx : (0 < Zpos xden)%Z) by apply Pos2Z.pos_is_pos.
  assert (Hdy : (0 < Zpos yden)%Z) by apply Pos2Z.pos_is_pos.
  unfold qlt_bool, Qle_bool in H. cbn [Qnum Qden] in H.
  apply negb_true_iff in H. apply Z.leb_gt in H.
  unfold Qlt. cbn [Qnum Qden]. lia.
Qed.

(* [unconditional] The failed strict face gives the non-strict order.        *)
Lemma qlt_bool_false__le : forall x y : Q, qlt_bool x y = false -> y <= x.
Proof.
  intros x y H. unfold qlt_bool in H. apply negb_false_iff in H.
  apply Qle_bool_iff. exact H.
Qed.

(* [unconditional] The truncated-remainder frac is nonnegative on the        *)
(* nonnegative inputs (honest condition face of hya_ln2_orbit.v:57-65,       *)
(* bool form).                                                               *)
Lemma qfrac_geq0_bool : forall x : Q, 0 <= x -> Qle_bool 0%Q (qfrac x) = true.
Proof.
  intros [num den] Hx. unfold Qle in Hx. simpl in Hx. rewrite Z.mul_1_r in Hx.
  unfold qfrac, Qle_bool. cbn [Qnum Qden]. rewrite Z.mul_1_r, Z.mul_0_l.
  apply Z.leb_le.
  apply (proj1 (Z.rem_bound_pos num (Zpos den) Hx (Pos2Z.pos_is_pos den))).
Qed.

(* [unconditional] The truncated-remainder frac is below 1 on nonnegative    *)
(* inputs: rem < den always, and the half-open upper endpoint is strict.     *)
Lemma qfrac_lt_one_bool : forall x : Q, 0 <= x -> qlt_bool (qfrac x) 1%Q = true.
Proof.
  intros [num den] Hx. unfold Qle in Hx. simpl in Hx. rewrite Z.mul_1_r in Hx.
  unfold qfrac, qlt_bool, Qle_bool. cbn [Qnum Qden].
  rewrite Z.mul_1_l, Z.mul_1_r.
  destruct (Z.leb (Zpos den) (Z.rem num (Zpos den))) eqn:Hle.
  - exfalso. apply Z.leb_le in Hle.
    pose proof (Z.rem_bound_pos num (Zpos den) Hx (Pos2Z.pos_is_pos den)) as Hb.
    lia.
  - reflexivity.
Qed.

(* [unconditional] The per-step addend 1/(S m) is nonnegative.               *)
Lemma ln2_step_term_nonneg : forall m : nat, 0 <= ln2_step_term m.
Proof.
  intro m. unfold ln2_step_term, Qle. simpl.
  pose proof (Pos2Z.pos_is_pos (Pos.of_nat (S m))). lia.
Qed.

(* [unconditional] Every orbit term is nonnegative: consumes                 *)
(* ln2_orbit_nonneg of hya_ln2_orbit.v:142-152.                              *)
Lemma ln2_orbit_geq0_bool : forall n : nat, Qle_bool 0%Q (ln2_orbit n) = true.
Proof.
  intro n. apply Qle_bool_of_le. exact (ln2_orbit_nonneg n).
Qed.

(* [unconditional] Every orbit term is below 1: the range face [0, 1).       *)
(* The lower leg consumes ln2_orbit_nonneg via the qfrac bounds above; the   *)
(* upper leg is qfrac_lt_one_bool applied to the nonnegative orbit step.     *)
Lemma ln2_orbit_lt_one_bool : forall n : nat, qlt_bool (ln2_orbit n) 1%Q = true.
Proof.
  induction n as [| m IH].
  - reflexivity.
  - unfold ln2_orbit. apply qfrac_lt_one_bool. apply qadd_nonneg.
    + apply qmul_nonneg.
      * unfold Qle. simpl. lia.
      * exact (ln2_orbit_nonneg m).
    + exact (ln2_step_term_nonneg m).
Qed.

(* [unconditional] The Z image of the positive-typed mesh denominator:      *)
(* Zpos (Pos.of_nat (S m)) = Z.of_nat (S m) (the of_nat/of_succ_nat         *)
(* definitional chain, cf. BinPos.v:1663 Pos.of_nat_succ and Znat.v:1075    *)
(* Zpos_P_of_succ_nat).                                                     *)
Lemma zpos_pos_of_nat_S : forall m : nat, Zpos (Pos.of_nat (S m)) = Z.of_nat (S m).
Proof.
  intro m. rewrite <- (Pos.of_nat_succ m). rewrite Zpos_P_of_succ_nat.
  rewrite Nat2Z.inj_succ. reflexivity.
Qed.

(* -- *)
(* 3. Cell-window coverage: [0, m) tiles [0, 1) exactly                     *)
(* -- *)

(* [unconditional] Every point of [0, 1) lies in some cell k < m of the      *)
(* 1/m window: the witness is the Z-floor of m * x. This is the coverage     *)
(* face that makes the full-grid count a genuine E_delta visit counter over  *)
(* the orbit's whole range, and makes the upper bound tight.                 *)
Lemma cell_window_covers : forall (m : nat) (x : Q),
  (0 < m)%nat -> Qle_bool 0%Q x = true -> qlt_bool x 1%Q = true ->
  existsb (fun k => in_cell m k x) (seq 0 m) = true.
Proof.
  intros m x Hm H0 H1.
  destruct x as [a b].
  unfold qlt_bool in H1. unfold Qle_bool in H0, H1.
  cbn [Qnum Qden] in H0, H1.
  rewrite Z.mul_1_r in H0, H1. rewrite Z.mul_1_l in H1. rewrite Z.mul_0_l in H0.
  apply Z.leb_le in H0.
  apply negb_true_iff in H1.
  apply Z.leb_gt in H1.
  (* H0 : (0 <= a)%Z   H1 : (a < Zpos b)%Z *)
  assert (Hmb : (0 < Z.of_nat m)%Z) by lia.
  assert (Hposb : (0 < Zpos b)%Z) by apply Pos2Z.pos_is_pos.
  assert (Hpm : Zpos (Pos.of_nat m) = Z.of_nat m).
  { destruct m as [| m'].
    - lia.
    - rewrite <- (Pos.of_nat_succ m'). rewrite Zpos_P_of_succ_nat.
      rewrite Nat2Z.inj_succ. reflexivity. }
  assert (HMa0 : (0 <= Z.of_nat m)%Z) by lia.
  assert (Hge : (0 <= Z.of_nat m * a)%Z) by
    (apply Z.mul_nonneg_nonneg; assumption).
  pose proof (Z.div_pos (Z.of_nat m * a) (Zpos b) Hge Hposb) as Hq0.
  pose proof (Z.mod_pos_bound (Z.of_nat m * a) (Zpos b) Hposb) as Hmodb.
  assert (Hb0 : (Zpos b <> 0)%Z) by lia.
  pose proof (Z.div_mod (Z.of_nat m * a) (Zpos b) Hb0) as Hdm.
  (* Floor identity: (a'/Zb) * Zb <= a', derived from the div/mod equation   *)
  (* plus the nonnegative remainder (replaces Z.div_le_upper_bound, whose   *)
  (* actual shape bounds the division itself, not the floored product).     *)
  assert (Hup : (Z.of_nat m * a / Zpos b * Zpos b <= Z.of_nat m * a)%Z) by lia.
  assert (Hii : (Z.of_nat m * a < Z.of_nat m * Zpos b)%Z).
  { apply (proj1 (Z.mul_lt_mono_pos_l (Z.of_nat m) a (Zpos b) Hmb)). exact H1. }
  assert (Hchain : (Z.of_nat m * a / Zpos b * Zpos b < Z.of_nat m * Zpos b)%Z).
  { apply Z.le_lt_trans with (m := (Z.of_nat m * a)%Z). exact Hup. exact Hii. }
  assert (Hqlt : (Z.of_nat m * a / Zpos b < Z.of_nat m)%Z).
  { apply (proj2 (Z.mul_lt_mono_pos_r (Zpos b) (Z.of_nat m * a / Zpos b)%Z
                   (Z.of_nat m) Hposb)). exact Hchain. }
  apply existsb_exists.
  exists (Z.to_nat (Z.of_nat m * a / Zpos b)%Z).
  assert (Hkq : Z.of_nat (Z.to_nat (Z.of_nat m * a / Zpos b)%Z)
                = (Z.of_nat m * a / Zpos b)%Z) by (apply Z2Nat.id; exact Hq0).
  split.
  - apply in_seq. pose proof Hqlt as Hq2. rewrite <- Hkq in Hq2.
    apply (proj2 (Nat2Z.inj_lt _ _)) in Hq2. lia.
  - unfold in_cell, cell_lo, cell_hi, Qle_bool. rewrite Hkq.
    cbn [Qnum Qden]. rewrite Hpm.
    rewrite Nat2Z.inj_succ. rewrite Hkq.
    apply andb_true_intro. split.
    + apply Z.leb_le. rewrite (Z.mul_comm a (Z.of_nat m)). exact Hup.
    + apply negb_true_iff. apply Z.leb_gt. lia.
Qed.

(* [unconditional] With the full-grid selector, every point of [0, 1) hits   *)
(* the selected family: the andb true b reduction is a conversion.           *)
Lemma lands_all_true : forall (m : nat) (x : Q),
  (0 < m)%nat -> Qle_bool 0%Q x = true -> qlt_bool x 1%Q = true ->
  in_Edelta m hitAll x = true.
Proof.
  intros m x Hm H0 H1. unfold in_Edelta.
  assert (Hcov : existsb (fun k => in_cell m k x) (seq 0 m) = true)
    by (apply cell_window_covers; assumption).
  exact Hcov.
Qed.

(* [unconditional] A filter whose predicate holds on every element returns   *)
(* the list itself.                                                          *)
Lemma filter_all_true : forall (A : Type) (f : A -> bool) (l : list A),
  (forall x, In x l -> f x = true) -> filter f l = l.
Proof.
  intros A f l. induction l as [| a l IH]; intros H; simpl.
  - reflexivity.
  - rewrite H by (simpl; left; reflexivity).
    f_equal. apply IH. intros x Hx. apply H. simpl. right. exact Hx.
Qed.

(* [unconditional] Full-grid saturation: with every cell selected, the       *)
(* hit counter reads the full window cap Ncap (the upper bound below is      *)
(* tight).                                                                   *)
Theorem landing_count_full : forall (m Ncap : nat),
  (0 < m)%nat -> landing_count m hitAll Ncap = Ncap.
Proof.
  intros m Ncap Hm. unfold landing_count.
  rewrite filter_all_true.
  - apply length_seq.
  - intros n Hn. unfold lands. apply lands_all_true; try assumption.
    + apply ln2_orbit_geq0_bool.
    + apply ln2_orbit_lt_one_bool.
Qed.

(* -- *)
(* 4. Count bounds and the witness leg                                       *)
(* -- *)

(* [unconditional] Filter length is bounded by list length.                  *)
Lemma filter_len_le : forall (A : Type) (f : A -> bool) (l : list A),
  (length (filter f l) <= length l)%nat.
Proof.
  intros A f l. induction l as [| a l IH].
  - simpl. lia.
  - simpl. destruct (f a); simpl; lia.
Qed.

(* [unconditional] The count upper bound: at most one hit per step, so       *)
(* the counter never exceeds the window cap.                                 *)
Theorem landing_count_le : forall (m : nat) (hit : nat -> bool) (Ncap : nat),
  (landing_count m hit Ncap <= Ncap)%nat.
Proof.
  intros m hit Ncap. unfold landing_count.
  pose proof (filter_len_le nat (lands m hit) (seq 0 Ncap)) as H.
  rewrite length_seq in H. exact H.
Qed.

(* [unconditional] The counter is monotone in the window cap.                *)
Theorem landing_count_mono : forall (m : nat) (hit : nat -> bool)
  (N1 N2 : nat), (N1 <= N2)%nat ->
  (landing_count m hit N1 <= landing_count m hit N2)%nat.
Proof.
  intros m hit N1 N2 H. unfold landing_count.
  replace N2 with (N1 + (N2 - N1))%nat by lia.
  rewrite seq_app, filter_app, length_app. lia.
Qed.

(* [unconditional] The witness leg: a positive count yields a concrete       *)
(* hit index inside the window. This is the second leg of the                *)
(* count-clear pair: the counter is a witness-producing detector, not a      *)
(* bare number.                                                              *)
Lemma count_pos_gives_landing : forall (m : nat) (hit : nat -> bool)
  (Ncap : nat), (0 < landing_count m hit Ncap)%nat ->
  exists n : nat, (n < Ncap)%nat /\ lands m hit n = true.
Proof.
  intros m hit Ncap H. unfold landing_count in H.
  destruct (filter (lands m hit) (seq 0 Ncap)) as [| x l] eqn:E.
  - simpl in H. lia.
  - assert (Hmem : In x (filter (lands m hit) (seq 0 Ncap))).
    { rewrite E. simpl. left. reflexivity. }
    apply filter_In in Hmem. destruct Hmem as [Hseq Hland].
    exists x. split.
    + apply in_seq in Hseq. lia.
    + exact Hland.
Qed.

(* -- *)
(* 5. The count-clear pair statement                                         *)
(* -- *)

(* [unconditional] Enumeration leg: a window whose predicate is false        *)
(* everywhere has an empty filter.                                           *)
Lemma filter_seq_all_false : forall (f : nat -> bool) (Ncap start : nat),
  (forall n, (start <= n < start + Ncap)%nat -> f n = false) ->
  filter f (seq start Ncap) = nil.
Proof.
  intros f Ncap. induction Ncap as [| Ncap IH]; intros start H.
  - reflexivity.
  - simpl. rewrite (H start) by lia. apply IH. intros n Hn. apply H. lia.
Qed.

(* [unconditional] Count-zero enumeration face over the [0, Ncap) window.    *)
Lemma count_zero_of_window_all_false : forall (f : nat -> bool) (Ncap : nat),
  (forall n, (n < Ncap)%nat -> f n = false) ->
  length (filter f (seq 0%nat Ncap)) = 0%nat.
Proof.
  intros f Ncap H. rewrite (filter_seq_all_false f Ncap 0%nat).
  - reflexivity.
  - intros n Hn. apply H. lia.
Qed.

Section CountClearPair.

Variable m : nat.
Variable hit : nat -> bool.

(* Hypothesis (premise carrier; the registered Section-Hypothesis exception  *)
(* of the zero-assumption discipline, mirroring Section BadsetAvoid of       *)
(* hya_badset_face.v:112-140). [CONDITIONAL] The clear family: the orbit     *)
(* never falls in the selected cells of the E_delta window. The premise is   *)
(* carried, not discharged; whether any nontrivial clear family holds for   *)
(* a concrete orbit is open-problem-layer material, registered in the label   *)
(* ledger, never claimed here.                                              *)
Hypothesis Hclear : forall n : nat, lands m hit n = false.

(* [CONDITIONAL] The count-clear pair, leg 1: under the clear-family        *)
(* premise the hit counter reads zero for every window cap. After End       *)
(* the Hypothesis generalizes into an explicit argument, so the constant    *)
(* stays closed under the global context (Print Assumptions below).         *)
Theorem clear__landing_count_zero : forall Ncap : nat,
  landing_count m hit Ncap = 0%nat.
Proof.
  intros Ncap. apply count_zero_of_window_all_false.
  intros n Hn. apply Hclear.
Qed.

End CountClearPair.

(* -- *)
(* 6. The fast walk face: same recurrence, linear-cost fractional part      *)
(*    The canonical counter above is the definitional face; evaluating it   *)
(*    by vm_compute re-derives the orbit recursively per index (quadratic   *)
(*    total cost), and qfrac's truncated remainder costs O(bits^2) per      *)
(*    step, which at Ncap = 1024 exceeds the project's 8-minute single      *)
(*    compile gate. The fast walk keeps the identical recurrence and value  *)
(*    sequence, computes the fractional part by two linear-cost comparisons *)
(*    (the step argument always lies in [0, 3), so the floor is 0, 1 or 2), *)
(*    and builds the whole prefix once with an accumulator, so the battery  *)
(*    evaluation is O(N) walk steps. Value faithfulness is proved, not      *)
(*    assumed: fast_orbit_eq (Qeq to the consumed ln2_orbit) and            *)
(*    the fast-vs-canonical count equality lemma below, both unconditional. *)
(* -- *)

(* The three-window fractional part: on y in [0, 3) the floor is 0, 1 or 2,  *)
(* decided by two linear-cost comparisons; each branch subtracts the floor  *)
(* and keeps the denominator, exactly the representative qfrac produces.    *)
Definition frac3 (y : Q) : Q :=
  if qlt_bool y (1 # 1)%Q then y
  else if qlt_bool y (2 # 1)%Q then y - (1 # 1)%Q
  else y - (2 # 1)%Q.

(* [unconditional] The truncated remainder equals the k-fold subtraction    *)
(* for the three floor values of the [0, 3) window. Built from              *)
(* Z.quot_rem' (BinInt.v:840, the defining equation) plus                   *)
(* Z.rem_bound_pos (BinInt.v:849) and single-application Z.mul monotonicity *)
(* steps; the quotient of the window is pinned to 0, 1 or 2.                *)
Lemma rem_by_floor : forall num den k : Z, (0 < den)%Z -> (0 <= num)%Z ->
  (num < 3 * den)%Z ->
  ((k = 0 /\ num < den) \/
   (k = 1 /\ den <= num /\ num < 2 * den) \/
   (k = 2 /\ 2 * den <= num))%Z ->
  Z.rem num den = (num - k * den)%Z.
Proof.
  intros num den k Hden Hnum0 Htop Hcase.
  pose proof (Z.quot_rem' num den) as Hq.
  pose proof (Z.rem_bound_pos num den Hnum0 Hden) as Hb.
  assert (Hq0 : (0 <= num ÷ den)%Z).
  { destruct (Z.le_gt_cases (num ÷ den) (-1)) as [ Hle | Hgt ].
    - exfalso. apply (proj1 (Z.mul_le_mono_pos_l (num ÷ den) (-1) den Hden)) in Hle. lia.
    - lia. }
  destruct Hcase as [ [ Hk0 Hnum1 ] | [ [ Hk1 [ Hnum2 Hnum3 ] ] | [ Hk2 Hnum4 ] ] ];
    rewrite Hk0 || rewrite Hk1 || rewrite Hk2.
  - assert (Hq1 : ((num ÷ den) * den < 1 * den)%Z) by lia.
    apply (proj2 (Z.mul_lt_mono_pos_r den (num ÷ den) 1 Hden)) in Hq1.
    assert (Hqz : (num ÷ den = 0)%Z) by lia.
    rewrite Hqz in Hq. lia.
  - assert (Hqlo : (1 <= num ÷ den)%Z).
    { destruct (Z.le_gt_cases (num ÷ den) 0) as [ Hle | Hgt ].
      - exfalso. apply (proj1 (Z.mul_le_mono_pos_l (num ÷ den) 0 den Hden)) in Hle. lia.
      - lia. }
    assert (Hq2 : ((num ÷ den) * den < 2 * den)%Z) by lia.
    apply (proj2 (Z.mul_lt_mono_pos_r den (num ÷ den) 2 Hden)) in Hq2.
    assert (Hqz : (num ÷ den = 1)%Z) by lia.
    rewrite Hqz in Hq. lia.
  - assert (Hqlo : (2 <= num ÷ den)%Z).
    { destruct (Z.le_gt_cases (num ÷ den) 1) as [ Hle | Hgt ].
      - exfalso. apply (proj1 (Z.mul_le_mono_pos_l (num ÷ den) 1 den Hden)) in Hle. lia.
      - lia. }
    assert (Hq3 : ((num ÷ den) * den < 3 * den)%Z) by lia.
    apply (proj2 (Z.mul_lt_mono_pos_r den (num ÷ den) 3 Hden)) in Hq3.
    assert (Hqz : (num ÷ den = 2)%Z) by lia.
    rewrite Hqz in Hq. lia.
Qed.

(* [unconditional] frac3 agrees with qfrac in value on the step window      *)
(* [0, 3): the two Qlt_bool decisions pin the floor to 0, 1 or 2, and       *)
(* rem_by_floor above identifies the representatives.                       *)
Lemma frac3_qfrac : forall y : Q, 0 <= y -> y < (3 # 1)%Q -> frac3 y == qfrac y.
Proof.
  intros y Hy0 Hy3. destruct y as [ num den ].
  assert (Hden : (0 < Zpos den)%Z) by apply Pos2Z.pos_is_pos.
  assert (Hnum0 : (0 <= num)%Z) by
    (unfold Qle in Hy0; cbn [Qnum Qden] in Hy0; lia).
  assert (Htop : (num < 3 * Zpos den)%Z) by
    (unfold Qlt in Hy3; cbn [Qnum Qden] in Hy3; lia).
  unfold frac3, qfrac, Qeq, Qminus, Qplus, Qopp.
  destruct (qlt_bool (num # den) (1 # 1)) eqn:H1.
  - cbn [Qnum Qden].
    apply (qlt_bool__lt (num # den) (1 # 1)) in H1.
    unfold Qlt in H1. cbn [Qnum Qden] in H1.
    assert (Hrem : Z.rem num (Zpos den) = (num - 0 * Zpos den)%Z).
    { apply (rem_by_floor num (Zpos den) 0 Hden Hnum0 Htop).
      left. split; [ reflexivity | lia ]. }
    rewrite Hrem. lia.
  - destruct (qlt_bool (num # den) (2 # 1)) eqn:H2.
    + cbn [Qnum Qden].
      apply (qlt_bool_false__le (num # den) (1 # 1)) in H1.
      unfold Qle in H1. cbn [Qnum Qden] in H1.
      apply (qlt_bool__lt (num # den) (2 # 1)) in H2.
      unfold Qlt in H2. cbn [Qnum Qden] in H2.
      assert (Hrem : Z.rem num (Zpos den) = (num - 1 * Zpos den)%Z).
      { apply (rem_by_floor num (Zpos den) 1 Hden Hnum0 Htop).
        right; left. split; [ reflexivity | split; lia ]. }
      rewrite Hrem. lia.
    + cbn [Qnum Qden].
      apply (qlt_bool_false__le (num # den) (2 # 1)) in H2.
      unfold Qle in H2. cbn [Qnum Qden] in H2.
      assert (Hrem : Z.rem num (Zpos den) = (num - 2 * Zpos den)%Z).
      { apply (rem_by_floor num (Zpos den) 2 Hden Hnum0 Htop).
        right; right. split; [ reflexivity | lia ]. }
      rewrite Hrem. lia.
Qed.

(* [unconditional] frac3 stays nonnegative on nonnegative input.            *)
Lemma frac3_nonneg : forall y : Q, 0 <= y -> 0 <= frac3 y.
Proof.
  intros y Hy. destruct y as [ num den ].
  assert (Hden : (0 < Zpos den)%Z) by apply Pos2Z.pos_is_pos.
  assert (Hnum0 : (0 <= num)%Z) by
    (unfold Qle in Hy; cbn [Qnum Qden] in Hy; lia).
  unfold frac3.
  destruct (qlt_bool (num # den) (1 # 1)) eqn:H1.
  - exact Hy.
  - destruct (qlt_bool (num # den) (2 # 1)) eqn:H2.
    + apply (qlt_bool_false__le (num # den) (1 # 1)) in H1.
      unfold Qle in H1. cbn [Qnum Qden] in H1.
      unfold Qle, Qminus, Qplus, Qopp. cbn [Qnum Qden].
      rewrite Pos.mul_1_r. lia.
    + apply (qlt_bool_false__le (num # den) (2 # 1)) in H2.
      unfold Qle in H2. cbn [Qnum Qden] in H2.
      unfold Qle, Qminus, Qplus, Qopp. cbn [Qnum Qden].
      rewrite Pos.mul_1_r. lia.
Qed.

(* [unconditional] frac3 falls below 1 on the step window [0, 3).           *)
Lemma frac3_lt_one : forall y : Q, y < (3 # 1)%Q -> frac3 y < (1 # 1)%Q.
Proof.
  intros y Hy3. destruct y as [ num den ].
  assert (Hden : (0 < Zpos den)%Z) by apply Pos2Z.pos_is_pos.
  assert (Htop : (num < 3 * Zpos den)%Z) by
    (unfold Qlt in Hy3; cbn [Qnum Qden] in Hy3; lia).
  unfold frac3.
  destruct (qlt_bool (num # den) (1 # 1)) eqn:H1.
  - exact (qlt_bool__lt _ _ H1).
  - destruct (qlt_bool (num # den) (2 # 1)) eqn:H2.
    + apply (qlt_bool_false__le (num # den) (1 # 1)) in H1.
      apply (qlt_bool__lt (num # den) (2 # 1)) in H2.
      unfold Qle in H1. cbn [Qnum Qden] in H1.
      unfold Qlt in H2. cbn [Qnum Qden] in H2.
      unfold Qminus, Qplus, Qopp, Qlt. cbn [Qnum Qden].
      rewrite Pos.mul_1_r. lia.
    + apply (qlt_bool_false__le (num # den) (2 # 1)) in H2.
      unfold Qle in H2. cbn [Qnum Qden] in H2.
      unfold Qminus, Qplus, Qopp, Qlt. cbn [Qnum Qden].
      rewrite Pos.mul_1_r. lia.
Qed.

(* [unconditional] frac3 respects Qeq: the two window decisions are made    *)
(* by Qle_bool, which respects Qeq by the registered instance               *)
(* Qleb_comp (QArith_base.v:574), so x == y forces the same branch, and     *)
(* the branches are Qminus applications, respected by Qminus_comp           *)
(* (QArith_base.v:493).                                                     *)
Lemma frac3_Qeq : forall x y : Q, x == y -> frac3 x == frac3 y.
Proof.
  intros x y Hxy. unfold frac3.
  pose proof (Qleb_comp (1 # 1)%Q (1 # 1)%Q (Qeq_refl (1 # 1)%Q) x y Hxy) as HB1.
  destruct (qlt_bool x (1 # 1)%Q) eqn:E1; destruct (qlt_bool y (1 # 1)%Q) eqn:E2.
  - exact Hxy.
  - exfalso.
    unfold qlt_bool in E1, E2.
    apply negb_true_iff in E1. apply negb_false_iff in E2.
    rewrite <- HB1 in E2. congruence.
  - exfalso.
    unfold qlt_bool in E1, E2.
    apply negb_true_iff in E1. apply negb_false_iff in E2.
    rewrite <- HB1 in E2. congruence.
  - pose proof (Qleb_comp (2 # 1)%Q (2 # 1)%Q (Qeq_refl (2 # 1)%Q) x y Hxy) as HB2.
    destruct (qlt_bool x (2 # 1)%Q) eqn:E3; destruct (qlt_bool y (2 # 1)%Q) eqn:E4.
    + apply Qminus_comp; [ exact Hxy | apply Qeq_refl ].
    + exfalso.
      unfold qlt_bool in E3, E4.
      apply negb_true_iff in E3. apply negb_false_iff in E4.
      rewrite <- HB2 in E4. congruence.
    + exfalso.
      unfold qlt_bool in E3, E4.
      apply negb_true_iff in E3. apply negb_false_iff in E4.
      rewrite <- HB2 in E4. congruence.
    + apply Qminus_comp; [ exact Hxy | apply Qeq_refl ].
Qed.

(* [unconditional] Left Qmult strict monotonicity (stdlib QArith_base       *)
(* proves the right-sided form at :1247 via the same Qmult_comm setoid      *)
(* rewrites).                                                               *)
Lemma Qmult_lt_compat_l : forall z x y : Q, 0 < z -> x < y -> z * x < z * y.
Proof.
  intros z x y Hz Hxy.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply (Qmult_lt_compat_r x y z Hz Hxy).
Qed.

(* The fast walk: x_0 = 0, x_{S m} = frac3(2 * x_m + 1/(S m)) -- the exact   *)
(* recurrence of hya_ln2_orbit.v:91-95 with frac3 in the frac position.     *)
Fixpoint fast_orbit (n : nat) : Q :=
  match n with
  | O => 0 # 1
  | S m => frac3 ((2 # 1) * fast_orbit m + ln2_step_term m)
  end.

(* [unconditional] The fast walk stays nonnegative.                         *)
Lemma fast_orbit_nonneg : forall n : nat, 0 <= fast_orbit n.
Proof.
  induction n as [| m IH ].
  - cbn [fast_orbit]. unfold Qle. cbn [Qnum Qden]. lia.
  - cbn [fast_orbit]. apply frac3_nonneg. apply qadd_nonneg.
    + apply qmul_nonneg.
      { unfold Qle. simpl. lia. }
      { exact IH. }
    + apply ln2_step_term_nonneg.
Qed.

(* [unconditional] The fast walk stays below 1.                             *)
Lemma fast_orbit_lt_one : forall n : nat, fast_orbit n < 1%Q.
Proof.
  induction n as [| m IH ].
  - cbn [fast_orbit]. unfold Qlt. cbn [Qnum Qden]. lia.
  - cbn [fast_orbit]. apply frac3_lt_one.
    apply (Qplus_lt_le_compat ((2 # 1) * fast_orbit m) ((2 # 1) * (1 # 1))
                              (ln2_step_term m) (1 # 1)).
    + apply (Qmult_lt_compat_l (2 # 1) (fast_orbit m) (1 # 1)).
      * unfold Qlt. cbn [Qnum Qden]. lia.
      * exact IH.
    + unfold ln2_step_term, Qle. cbn [Qnum Qden].
      rewrite Z.mul_1_l, zpos_pos_of_nat_S. lia.
Qed.

(* [unconditional] The fast walk is the consumed orbit, in value.           *)
Lemma fast_orbit_eq : forall n : nat, fast_orbit n == ln2_orbit n.
Proof.
  induction n as [| m IH ].
  - reflexivity.
  - cbn [fast_orbit ln2_orbit].
    apply Qeq_trans with (y := frac3 ((2 # 1) * ln2_orbit m + ln2_step_term m)).
    + apply frac3_Qeq. apply Qplus_comp.
      * apply Qmult_comp.
        { apply Qeq_refl. }
        { exact IH. }
      * apply Qeq_refl.
    + apply frac3_qfrac.
      * apply qadd_nonneg.
        { apply qmul_nonneg.
          { unfold Qle. simpl. lia. }
          { exact (ln2_orbit_nonneg m). } }
        { apply ln2_step_term_nonneg. }
      * rewrite (Qmult_comm (2 # 1) (ln2_orbit m)).
        apply (Qplus_lt_le_compat (ln2_orbit m * (2 # 1)) ((2 # 1))
                                  (ln2_step_term m) (1 # 1)).
        { apply (Qmult_lt_compat_r (ln2_orbit m) (1 # 1) (2 # 1)).
          { unfold Qlt. cbn [Qnum Qden]. lia. }
          { exact (qlt_bool__lt _ _ (ln2_orbit_lt_one_bool m)). } }
        { unfold ln2_step_term, Qle. cbn [Qnum Qden].
          rewrite Z.mul_1_l, zpos_pos_of_nat_S. lia. }
Qed.

(* The shared-prefix accumulator: [x_n, ..., x_{n+k-1}], one step per term. *)
Fixpoint fast_seq (n : nat) (x : Q) (k : nat) : list Q :=
  match k with
  | O => []
  | S k' => x :: fast_seq (S n) (frac3 ((2 # 1) * x + ln2_step_term n)) k'
  end.

Definition fast_prefix (N : nat) : list Q := fast_seq 0%nat (0 # 1)%Q N.

(* The fast-face counter: same membership test, over the shared prefix.     *)
Definition landing_count_fast (m : nat) (hit : nat -> bool) (Ncap : nat) : nat :=
  length (filter (fun x => in_Edelta m hit x) (fast_prefix Ncap)).

(* [unconditional] existsb respects pointwise-equal predicates.             *)
Lemma existsb_ext_eq : forall (A : Type) (f g : A -> bool) (l : list A),
  (forall x, In x l -> f x = g x) -> existsb f l = existsb g l.
Proof.
  intros A f g l. induction l as [| a l IH ]; intros H; simpl.
  - reflexivity.
  - rewrite (H a (or_introl eq_refl)).
    rewrite (IH (fun (x0 : A) (Hx0 : In x0 l) => H x0 (or_intror Hx0))).
    reflexivity.
Qed.

(* [unconditional] Membership in the selected family respects Qeq.          *)
Lemma in_Edelta_Qeq : forall (m : nat) (hit : nat -> bool) (x y : Q),
  x == y -> in_Edelta m hit x = in_Edelta m hit y.
Proof.
  intros m hit x y Hxy. unfold in_Edelta. apply (existsb_ext_eq nat).
  intros k Hk. cbv beta. unfold in_cell.
  destruct (hit k) eqn:Hhit; [ | reflexivity ].
  pose proof (Qleb_comp (cell_lo m k) (cell_lo m k) (Qeq_refl (cell_lo m k)) x y Hxy) as Hb1.
  pose proof (Qleb_comp (cell_hi m k) (cell_hi m k) (Qeq_refl (cell_hi m k)) x y Hxy) as Hb2.
  rewrite Hb1, Hb2. reflexivity.
Qed.

(* [unconditional] Filter length over a mapped list with a pointwise        *)
(* predicate agreement.                                                     *)
Lemma filter_map_length : forall (A B : Type) (f : B -> bool) (g : A -> B)
  (h : A -> bool) (l : list A),
  (forall x, In x l -> f (g x) = h x) ->
  (length (filter f (map g l)) = length (filter h l))%nat.
Proof.
  intros A B f g h l. induction l as [| a l IH ]; intros H; simpl.
  - reflexivity.
  - assert (fga : f (g a) = h a) by (apply H; simpl; left; reflexivity).
    rewrite fga. destruct (h a); simpl.
    + f_equal. apply IH. intros x Hx. apply H. simpl. right. exact Hx.
    + apply IH. intros x Hx. apply H. simpl. right. exact Hx.
Qed.

(* [unconditional] The accumulator face computes the fast walk prefix.      *)
Lemma fast_seq_correct : forall (k n : nat) (x : Q),
  x = fast_orbit n -> fast_seq n x k = map fast_orbit (seq n k).
Proof.
  intros k. induction k as [| k IH ]; intros n x Hx; simpl.
  - reflexivity.
  - rewrite Hx. f_equal.
    apply (IH (S n) (frac3 ((2 # 1) * fast_orbit n + ln2_step_term n))).
    reflexivity.
Qed.

Lemma fast_prefix_eq : forall N : nat, fast_prefix N = map fast_orbit (seq 0%nat N).
Proof.
  intro N. unfold fast_prefix.
  apply (fast_seq_correct N 0%nat (0 # 1)%Q). reflexivity.
Qed.

(* [unconditional] The two counters agree: the fast face is an evaluation   *)
(* channel, not a different object.                                         *)
Lemma landing_count_fast_eq : forall (m : nat) (hit : nat -> bool) (Ncap : nat),
  landing_count_fast m hit Ncap = landing_count m hit Ncap.
Proof.
  intros m hit Ncap. unfold landing_count_fast, landing_count.
  rewrite fast_prefix_eq.
  rewrite (filter_map_length nat Q (fun x => in_Edelta m hit x) fast_orbit
             (lands m hit) (seq 0%nat Ncap)).
  - reflexivity.
  - intros n Hn. unfold lands. apply in_Edelta_Qeq. apply fast_orbit_eq.
Qed.

(* -- *)
(* 7. Measured battery: delta in {1/64, 1/256} x Ncap in {256, 1024},       *)
(*    vm_compute face, three byte-identical compile runs, values            *)
(*    preverified in Python Fraction (preverify script under work/, three   *)
(*    byte-identical runs, md5 c7bc154d1a437ad52924dcb742aadf11 x3)         *)
(* -- *)

(* Non-vacuousness anchor: the counter detects the two zero terms.          *)
Example obs_two_zero_terms : landing_count 64 hit0 2 = 2%nat.
Proof. rewrite <- landing_count_fast_eq. vm_compute. reflexivity. Qed.

(* [unconditional] Battery row delta = 1/64, Ncap = 256: count = 4.         *)
Example obs_count_d64_N256 : landing_count 64 hit0 256 = 4%nat.
Proof. rewrite <- landing_count_fast_eq. vm_compute. reflexivity. Qed.

(* [unconditional] Battery row delta = 1/64, Ncap = 1024: count = 10.       *)
Example obs_count_d64_N1024 : landing_count 64 hit0 1024 = 10%nat.
Proof. rewrite <- landing_count_fast_eq. vm_compute. reflexivity. Qed.

(* [unconditional] Battery row delta = 1/256, Ncap = 256: count = 2.        *)
Example obs_count_d256_N256 : landing_count 256 hit0 256 = 2%nat.
Proof. rewrite <- landing_count_fast_eq. vm_compute. reflexivity. Qed.

(* [unconditional] Battery row delta = 1/256, Ncap = 1024: count = 2.       *)
Example obs_count_d256_N1024 : landing_count 256 hit0 1024 = 2%nat.
Proof. rewrite <- landing_count_fast_eq. vm_compute. reflexivity. Qed.

(* [unconditional] Full-grid saturation row at delta = 1/64, Ncap = 256:    *)
(* the count saturates the upper bound (every step falls in some cell).     *)
Example obs_count_full_d64_N256 : landing_count 64 hitAll 256 = 256%nat.
Proof. rewrite <- landing_count_fast_eq. vm_compute. reflexivity. Qed.

(* [unconditional] The witness leg on the concrete battery face: the        *)
(* nonzero count d64_N256 produces a concrete hit index below 256.          *)
Example obs_landing_witness_d64 : exists n : nat, (n < 256)%nat /\ lands 64 hit0 n = true.
Proof.
  pose proof (count_pos_gives_landing 64 hit0 256) as HP.
  assert (Hpos : (0 < landing_count 64 hit0 256)%nat).
  { rewrite obs_count_d64_N256. lia. }
  exact (HP Hpos).
Qed.

(* -- *)
(* 8. Negative-control guards (claims false by design, compiled as          *)
(*    false-assertion anchors; a compile-level designed-failing twin        *)
(*    module (this stem plus suffix _negctl_mustred.v) must stay rc=1 with no .vo) *)
(* -- *)

(* NC1: the zero-count claim for the battery cell is false.                 *)
Example nc1_count_zero_is_false : (landing_count 64 hit0 256 =? 0)%nat = false.
Proof. rewrite <- landing_count_fast_eq. vm_compute. reflexivity. Qed.

(* NC2: the flipped band-membership claim (1/2 inside cell 0 of the 1/64    *)
(* mesh) is false.                                                          *)
Example nc2_cell0_half_is_false : in_cell 64 0 (1 # 2)%Q = false.
Proof. vm_compute. reflexivity. Qed.

(* NC3: the cross-delta count-equality claim (the 1/64 and 1/256 counters   *)
(* agree at Ncap = 1024) is false.                                          *)
Example nc3_cross_delta_is_false :
  (landing_count 64 hit0 1024 =? landing_count 256 hit0 1024)%nat = false.
Proof. rewrite <- !landing_count_fast_eq. vm_compute. reflexivity. Qed.

(* -- *)
(* 9. Zero-assumption receipts (compile-log face)                            *)
(* -- *)

Print Assumptions ln2_orbit_geq0_bool.
Print Assumptions ln2_orbit_lt_one_bool.
Print Assumptions zpos_pos_of_nat_S.
Print Assumptions cell_window_covers.
Print Assumptions lands_all_true.
Print Assumptions landing_count_full.
Print Assumptions landing_count_le.
Print Assumptions landing_count_mono.
Print Assumptions count_pos_gives_landing.
Print Assumptions count_zero_of_window_all_false.
Print Assumptions clear__landing_count_zero.
Print Assumptions rem_by_floor.
Print Assumptions frac3_qfrac.
Print Assumptions frac3_nonneg.
Print Assumptions frac3_lt_one.
Print Assumptions frac3_Qeq.
Print Assumptions Qmult_lt_compat_l.
Print Assumptions fast_orbit_nonneg.
Print Assumptions fast_orbit_lt_one.
Print Assumptions fast_orbit_eq.
Print Assumptions in_Edelta_Qeq.
Print Assumptions landing_count_fast_eq.
Print Assumptions obs_two_zero_terms.
Print Assumptions obs_count_d64_N256.
Print Assumptions obs_count_d64_N1024.
Print Assumptions obs_count_d256_N256.
Print Assumptions obs_count_d256_N1024.
Print Assumptions obs_count_full_d64_N256.
Print Assumptions obs_landing_witness_d64.
Print Assumptions nc1_count_zero_is_false.
Print Assumptions nc2_cell0_half_is_false.
Print Assumptions nc3_cross_delta_is_false.
