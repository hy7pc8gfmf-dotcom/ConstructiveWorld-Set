(* ========================================================================== Dependencies. Stdlib Bool Nat List QArith Lia ZifyBool; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer with explicit witnesses.
*)
(* piu_v2_discriminator.v                                                    *)
(*                                                                            *)
(* Mission.  Vote-2 linear-discriminant table decider, theorem face.          *)
(*           A decidable Boolean criterion over nat reading tables            *)
(*           (adjacent increments monotone and each >= +1, two steps),        *)
(*           a three-way verdict (LinearUpgrade / PlateauInVolume /           *)
(*           Pending), case-splitting vm_compute theorems on the two          *)
(*           假设面 sequence constants, and the s=0.03 Q-face            *)
(*           corollary theorems: 0.03 < 0.05 criterion threshold, and        *)
(*           mu_red = 7.1032 - 0.03*k band theorems (breaks 7.05 while       *)
(*           not breaking 7.00), as strict and not-equal pairs.              *)
(*                                                                            *)
(* Sources (paths-not-contents; single reading source, no second source).    *)
(*   VOL = D:/ComplexAnalysis/sandbox-落岸批/heibanbao/heibanbao/ (pinyin of the vol dir name)               *)
(*         LIBRE3-VERDICTS-落岸批.md                                       *)
(*   L513-517  XREDLAD seat section 6.4: v2 trajectory reading-level anchor  *)
(*             [PILOT-READING-LEVEL]: 12@200 -> 13 flat @225..400 (175-row dead      *)
(*             plateau) -> 15@450 -> 16@500; 330-row v2=18 isolated bump.    *)
(*   L540      XREDLAD section 8 death mode 2: if 13->15->16 is the head of  *)
(*             a linear ladder, s=0.03 fails to break 7.00 but breaks 7.05.  *)
(*   L554      XREDLAD section 9 ticket 2, criterion verbatim: adjacent      *)
(*             increments monotone >= +1 for two steps => linear 假设面  *)
(*             escalates; otherwise the plateau law enters the volume.       *)
(*   L549-552  ticket 1 sampling rows {550,600,650,700}; ticket 2 ladder     *)
(*             prediction 17/18/19/20 (s=0.03, mu->7.027); saturation        *)
(*             prediction <=17 oscillation.                                  *)
(*   L674      XAZGEN seat R4 row: exact recurrence verification of the      *)
(*             ZZ2020/SALIKHOV family (provenance anchor for the 7.1032      *)
(*             irrationality-measure bound consumed below).                  *)
(*   L618-622, L974  ZZ2020 rates 11.613890045331 / 1.90291648559998 and    *)
(*             bound 7.1032053341370017275... (published readings).          *)
(*                                                                            *)
(* Honesty anchors (binding).                                                *)
(*   E-a: the v2 trajectory is a LIBRE3 reading-level anchor and carries the *)
(*        [PILOT-READING-LEVEL] tag everywhere it appears; it is never upgraded to  *)
(*        a proven fact and no second reading source enters this file.      *)
(*   Liberation-state labeling: the v2 saturation law and the linear-ladder *)
(*        假设面 are both 未证主张-layer items [未证主张-layer]; 未证主张   *)
(*        layer and receipt layer are kept in separate accounts and never   *)
(*        merged. Every theorem below is a statement about the decider      *)
(*        applied to given tables, never about the truth of either          *)
(*        假设面 over the real sequence.                               *)
(*   Zero-recalculation law: v2 at rows 550..700 is the LIBRE3 P3-run       *)
(*        machine-count ticket, untouchable in this wave; this file        *)
(*        recomputes nothing, it consumes only the section-6.4 published   *)
(*        readings, and both 假设面 sequence constants are             *)
(*        volume-published 未证主张-layer predictions, not computations. *)
(*   Eight-zero pure construction: zero axiom, zero 承认式, zero Assumption, *)
(*        zero Section Hypothesis carrier; every theorem is annotated       *)
(*        unconditional (no CONDITIONAL face exists in this file).         *)
(*   Zero floating point: all literals are nat or Q; no Coq.Reals import;   *)
(*        no classical logic import.                                       *)
(*                                                                            *)
(* Build.  coqc -native-compiler no -bytecode-compiler yes                   *)
(*             -Q D:/ComplexAnalysis/ConstructiveWorld-Set/                  *)
(*             ConstructiveWorld_Live ""  piu_v2_discriminator.v             *)
(*         (cwd = wave-mu-066/s2/; .vo lands at wave-mu-066/ via -o)         *)
(* ========================================================================== *)

From Stdlib Require Import Bool Nat List QArith Lia ZifyBool.
Import ListNotations.

(* QArith opens Q_scope at import; close it again so the nat reading       *)
(* tables parse as nat. Every Q expression below re-opens it locally via   *)
(* the %Q annotation.                                                      *)
Close Scope Q_scope.

(* -- *)
(* 1. Reading-table carrier and the two 假设面 sequence constants.      *)
(* -- *)

(* A reading pair is (row, v2); the decider consumes the value column.      *)
Definition v2_reading := (nat * nat)%type.

(* Ticket-1 sampling row axis (VOL L550): {550, 600, 650, 700}.             *)
Definition rows_mu066 : list nat := [550; 600; 650; 700].

(* Conjecture-layer constant [CONJECTURE-layer: linear-ladder 假设面]: VOL L554 ladder         *)
(* prediction 17/18/19/20 at rows 550/600/650/700 (s=0.03, mu -> 7.027).    *)
(* This is a published prediction, NOT a computation of v2 at 550..700.     *)
Definition lin_seq : list nat := [17; 18; 19; 20].

(* Conjecture-layer constant [CONJECTURE: v2 saturation law] sample: VOL L515 saturation  *)
(* prediction is <=17 oscillation; the sample below is one concrete         *)
(* oscillating <=17 witness shape used only to exercise the decider.        *)
Definition sat_seq : list nat := [16; 15; 17; 16].

(* Reading-level constant [PILOT-READING-LEVEL (VOL L515 s6.4)]: the published *)
(* tail-window readings 13@400, 15@450, 16@500 (single reading source).     *)
Definition published_tail : list nat := [13; 15; 16].

(* The linear-假设面 reading table at the ticket-1 row axis.            *)
Definition lin_table : list v2_reading := combine rows_mu066 lin_seq.

(* -- *)
(* 2. The criterion: decidable Booleans on nat.                             *)
(*    Verbatim criterion (VOL L554): adjacent increments monotone >= +1     *)
(*    for two steps => linear 假设面 escalates; otherwise plateau law.  *)
(* -- *)

(* One step with increment >= +1: v2(next) >= v2(prev) + 1, i.e. prev < next. *)
Definition step_ge1 (a b : nat) : bool := Nat.ltb a b.

(* Increment monotonicity without nat subtraction truncation:               *)
(*   d(a,b) <= d(b,c)  with d(x,y) = y - x over the integers                *)
(* is equivalent to 2*b <= a + c (add a + b to both sides; no truncation).  *)
Definition step_mono (a b c : nat) : bool := Nat.leb (2 * b) (a + c).

(* One two-step window: both steps >= +1 and the two increments monotone.   *)
Definition two_step_ok (a b c : nat) : bool :=
  step_ge1 a b && step_ge1 b c && step_mono a b c.

(* Sliding-window chain over the whole table; tables shorter than three     *)
(* points carry no window and reduce to true at this layer; the length      *)
(* gate in the decider owns the insufficient-data case.                     *)
Fixpoint chain_ok (l : list nat) : bool :=
  match l with
  | [] => true
  | _ :: rest =>
      match rest with
      | [] => true
      | _ :: rest' =>
          match rest' with
          | [] => true
          | c :: rest'' =>
              (* a, b bound by the outer matches; window (a, b, c) and
                 recursion on the syntactic subterm rest'. *)
              match l with
              | a :: b :: _ => two_step_ok a b c && chain_ok rest'
              | _ => true
              end
          end
      end
  end.

(* Saturation cap face [CONJECTURE: v2 saturation law (VOL L515/L554)]: every reading      *)
(* stays <= 17. A Boolean witness shape check, not a theorem about v2.      *)
Fixpoint cap17 (l : list nat) : bool :=
  match l with
  | [] => true
  | x :: r => Nat.leb x 17 && cap17 r
  end.

Lemma step_ge1_spec : forall a b : nat, step_ge1 a b = true <-> a < b.
Proof.
  intros a b. unfold step_ge1. lia.
Qed.

Lemma step_mono_spec : forall a b c : nat, step_mono a b c = true <-> 2 * b <= a + c.
Proof.
  intros a b c. unfold step_mono. lia.
Qed.

(* -- *)
(* 3. The decider: three-way verdict with a reading-absence gate.           *)
(* -- *)

Inductive verdict : Type :=
  | LinearUpgrade     (* linear-假设面 upgrade [未证主张-layer escalation tag, not truth]   *)
  | PlateauInVolume   (* plateau law enters the volume                                        *)
  | Pending.          (* reading-absent (pending) form                                        *)

(* The ticket-2 table carries four readings (rows 550/600/650/700).         *)
(* Fewer than four published readings = readings absent => Pending.         *)
Definition min_readings : nat := 4.

Definition discriminator (tbl : list nat) : verdict :=
  if Nat.ltb (length tbl) min_readings
  then Pending
  else if chain_ok tbl then LinearUpgrade else PlateauInVolume.

(* -- *)
(* 4. Discriminant theorem face (case-splitting vm_compute theorems).       *)
(*    All theorems in this section are unconditional: they are exact        *)
(*    statements about the decider on the given constant tables.            *)
(* -- *)

(* Total three-way completeness of the decider. [unconditional]             *)
Theorem thm_disc_total : forall tbl : list nat,
  discriminator tbl = LinearUpgrade \/
  discriminator tbl = PlateauInVolume \/
  discriminator tbl = Pending.
Proof.
  intros tbl. destruct (discriminator tbl).
  - left. reflexivity.
  - right. left. reflexivity.
  - right. right. reflexivity.
Qed.

(* Reading-absence face: empty table. [unconditional]                       *)
Theorem thm_disc_pending_empty : discriminator [] = Pending.
Proof. vm_compute. reflexivity. Qed.

(* Reading-absence face: two readings cannot seat a two-step window at      *)
(* four-point ticket scale. [unconditional]                                 *)
Theorem thm_disc_pending_short : discriminator [17; 18] = Pending.
Proof. vm_compute. reflexivity. Qed.

(* Current published readings [PILOT-READING-LEVEL (VOL L515)]: the tail window       *)
(* 13@400, 15@450, 16@500 has only three points, so the decider returns     *)
(* the pending shape; the 550..700 readings are the untouchable P3-run      *)
(* ticket (zero-recalculation law). [unconditional]                         *)
Theorem thm_disc_published_pending : discriminator published_tail = Pending.
Proof. vm_compute. reflexivity. Qed.

(* Honest sub-face: the published tail increments +2/+1 are already not     *)
(* monotone (2 then 1), so the criterion Boolean reads false on the         *)
(* current data; escalation is 未证主张-layer only. [unconditional]       *)
Theorem thm_chain_published_false : chain_ok published_tail = false.
Proof. vm_compute. reflexivity. Qed.

(* Linear-ladder 假设面 constant [未证主张-layer input]: the decider upgrades.  *)
(* Statement is about the decider on the 未证主张-layer table, never      *)
(* about the real v2 sequence. [unconditional]                              *)
Theorem thm_disc_lin_ladder : discriminator lin_seq = LinearUpgrade.
Proof. vm_compute. reflexivity. Qed.

(* Saturation 假设面 constant [未证主张-layer input]: the decider rules the     *)
(* plateau law into the volume. [unconditional]                             *)
Theorem thm_disc_sat_seq : discriminator sat_seq = PlateauInVolume.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 5. Negative controls (battery discipline: >= 2, each fails loud).        *)
(*    Each control is designed so a wrong LinearUpgrade answer would make   *)
(*    the vm_compute theorem unprovable and the compile red.                *)
(* -- *)

(* NC1: increments 2,1,2 are each >= +1 but not monotone. [unconditional]   *)
Theorem thm_nc_nonmono : discriminator [18; 20; 21; 23] = PlateauInVolume.
Proof. vm_compute. reflexivity. Qed.

(* NC2: first increment is 0, below the +1 floor. [unconditional]           *)
Theorem thm_nc_zero_step : discriminator [16; 16; 18; 20] = PlateauInVolume.
Proof. vm_compute. reflexivity. Qed.

(* NC3: the section-6.4 dead-plateau shape, flat at 13. [unconditional]     *)
Theorem thm_nc_flat : discriminator [13; 13; 13; 13] = PlateauInVolume.
Proof. vm_compute. reflexivity. Qed.

(* Separation theorems: the saturation cap face separates the two           *)
(* 假设面 constants. [unconditional]                                    *)
Theorem thm_cap17_satseq : cap17 sat_seq = true.
Proof. vm_compute. reflexivity. Qed.

Theorem thm_cap17_linseq_false : cap17 lin_seq = false.
Proof. vm_compute. reflexivity. Qed.

(* Table wellformedness at the ticket-1 row axis. [unconditional]           *)
Theorem thm_table_wf : length lin_table = 4 /\ map snd lin_table = lin_seq.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* -- *)
(* 6. The s=0.03 Q-face corollary theorems.                                 *)
(*    Zero floating point: every value below is an exact Q literal.         *)
(* -- *)

(* Criterion threshold 0.05 bits/row (VOL L554 ticket 2 criterion line and  *)
(* L551 ticket 1 amended criterion).                                        *)
Definition thr_criterion : Q := (5 # 100)%Q.

(* The s=0.03 reading-level slope [PILOT-READING-LEVEL (VOL L515/L540)]: the +0.03    *)
(* bits/row figure the volume publishes for the ladder 未证主张.          *)
Definition s_lin : Q := (3 # 100)%Q.

(* mu base 7.1032 (VOL L533/L552 four-decimal volume figure; provenance:    *)
(* ZZ2020 bound 7.103205334137... at L974, family recurrence certified by   *)
(* the XAZGEN R4 row at L674).                                              *)
Definition mu_base : Q := (35516 # 5000)%Q.

(* Break threshold 7.05 and integer gate 7.00 (VOL L515/L540/L552).         *)
Definition thr_break : Q := (141 # 20)%Q.
Definition thr_int : Q := (7 # 1)%Q.

(* The ask-named linear form: mu_red(k) = 7.1032 - 0.03*k, k = row gap.     *)
Definition mu_red (k : Q) : Q := (mu_base - s_lin * k)%Q.

(* Strict-Q comparison Boolean: x < y as a decidable Boolean.               *)
Definition ltq (x y : Q) : bool := negb (Qle_bool y x).

(* Not-equal transfer: purely computational, no stdlib lemma names.         *)
Lemma qne_of_bool_pair : forall x y : Q,
  Qeq_bool x y = false -> Qeq_bool x x = true -> x <> y.
Proof.
  intros x y Hf Ht Heq.
  rewrite <- Heq in Hf.
  rewrite Ht in Hf.
  discriminate Hf.
Qed.

(* 0.03 < 0.05: the ladder slope sits below the criterion threshold.        *)
(* [unconditional]                                                          *)
Theorem thm_q_s_lt_thr : ltq s_lin thr_criterion = true.
Proof. vm_compute. reflexivity. Qed.

(* mu_red(1) = 7.0732 stays above the break threshold: one 50-row step      *)
(* alone does not yet break 7.05. [unconditional]                           *)
Theorem thm_mu_red_k1_above_break : ltq thr_break (mu_red (1 # 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Band theorems at the in-window step counts k = 2, 3 (the 550..700       *)
(* table spans three 50-row gaps): mu_red(k) breaks 7.05 strictly and      *)
(* does not break 7.00 strictly, at both step counts. [unconditional]      *)
Theorem thm_mu_red_steps_band :
  ltq (mu_red (2 # 1)) thr_break = true /\ ltq thr_int (mu_red (2 # 1)) = true /\
  ltq (mu_red (3 # 1)) thr_break = true /\ ltq thr_int (mu_red (3 # 1)) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Exact value faces. [unconditional]                                       *)
Theorem thm_mu_red_k2_value : Qeq_bool (mu_red (2 # 1)) (35216 # 5000) = true.
Proof. vm_compute. reflexivity. Qed.

(* Double not-equal face at k = 2: mu_red(2) differs from 7.05 and from     *)
(* 7.00 as a decidable Q equality, hence as Prop inequality.                *)
(* [unconditional]                                                          *)
Theorem thm_mu_red_k2_ne_break : mu_red (2 # 1) <> thr_break.
Proof.
  apply qne_of_bool_pair; vm_compute; reflexivity.
Qed.

Theorem thm_mu_red_k2_ne_int : mu_red (2 # 1) <> thr_int.
Proof.
  apply qne_of_bool_pair; vm_compute; reflexivity.
Qed.

(* The volume's mu -> 7.027 face (VOL L515/L554): it is the k = 127/50      *)
(* member of the linear family, since 7.1032 - 0.03*(127/50) = 7.027        *)
(* exactly. [unconditional]                                                 *)
Theorem thm_mu_7027_value : Qeq_bool (mu_red (127 # 50)) (7027 # 1000) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem thm_mu_7027_band :
  ltq (mu_red (127 # 50)) thr_break = true /\ ltq thr_int (mu_red (127 # 50)) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem thm_mu_7027_ne_break : mu_red (127 # 50) <> thr_break.
Proof.
  apply qne_of_bool_pair; vm_compute; reflexivity.
Qed.

Theorem thm_mu_7027_ne_int : mu_red (127 # 50) <> thr_int.
Proof.
  apply qne_of_bool_pair; vm_compute; reflexivity.
Qed.

(* -- *)
(* 7. Cross-form check [supplementary cross-form check]: the exact-ZZ-form mu at s = 0.03.     *)
(*    sigma/tau literals from VOL L618-622 and L974 (published readings;    *)
(*    family provenance: XAZGEN R4 row L674). This face is a volume-       *)
(*    internal consistency probe, clearly separated from the ask-named      *)
(*    linear form above.                                                    *)
(* -- *)

Definition sigma_zz : Q := (11613890045331 # 1000000000000)%Q.
Definition tau_zz : Q := (190291648559998 # 100000000000000)%Q.

Definition mu_zz (s : Q) : Q := (1 + (sigma_zz - s) / (tau_zz + s))%Q.

(* Base anchor, restated after exact recomputation: with the 12-dp sigma    *)
(* literal and the 14-dp tau literal, mu_zz(0) = 7.103205334136983...,      *)
(* which sits one dp12 ulp BELOW the published dp12 print 7.103205334137    *)
(* (truncation drift of about 2e-13, sigma-side dominated; the published    *)
(* print assumes untruncated rates). The honest bracket is                  *)
(* (7103205334136, 7103205334137)/10^12. Divergence recorded in the seat    *)
(* receipt gap notes. [unconditional]                                       *)
Theorem thm_mu_zz_base_bracket :
  ltq (7103205334136 # 1000000000000) (mu_zz (0 # 1)) = true /\
  ltq (mu_zz (0 # 1)) (7103205334137 # 1000000000000) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The four-decimal volume figure 7.1032 sits strictly below the 12-decimal *)
(* published value. [unconditional]                                         *)
Theorem thm_mu_base_below_zz :
  ltq mu_base (7103205334137 # 1000000000000) = true.
Proof. vm_compute. reflexivity. Qed.

(* Divergence finding, proven not asserted: at s = 0.03 the exact-ZZ form   *)
(* gives about 6.9930, which breaks 7.05 AND breaks the 7.00 integer gate.  *)
(* The double not-equal band (breaks 7.05, spares 7.00) therefore holds on  *)
(* the ask-named linear form only; the volume's internal 7.027 figure and   *)
(* the exact form disagree at s = 0.03. Recorded as a gap row in the seat   *)
(* receipt. [unconditional]                                                 *)
Theorem thm_mu_zz_s03_breaks_both :
  ltq (mu_zz (3 # 100)) thr_break = true /\ ltq (mu_zz (3 # 100)) thr_int = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* -- *)
(* 8. Assumption audit (four-proof face, leg 4).                            *)
(* -- *)

Print Assumptions step_ge1_spec.
Print Assumptions step_mono_spec.
Print Assumptions qne_of_bool_pair.
Print Assumptions thm_disc_total.
Print Assumptions thm_disc_pending_empty.
Print Assumptions thm_disc_pending_short.
Print Assumptions thm_disc_published_pending.
Print Assumptions thm_chain_published_false.
Print Assumptions thm_disc_lin_ladder.
Print Assumptions thm_disc_sat_seq.
Print Assumptions thm_nc_nonmono.
Print Assumptions thm_nc_zero_step.
Print Assumptions thm_nc_flat.
Print Assumptions thm_cap17_satseq.
Print Assumptions thm_cap17_linseq_false.
Print Assumptions thm_table_wf.
Print Assumptions thm_q_s_lt_thr.
Print Assumptions thm_mu_red_k1_above_break.
Print Assumptions thm_mu_red_steps_band.
Print Assumptions thm_mu_red_k2_value.
Print Assumptions thm_mu_red_k2_ne_break.
Print Assumptions thm_mu_red_k2_ne_int.
Print Assumptions thm_mu_7027_value.
Print Assumptions thm_mu_7027_band.
Print Assumptions thm_mu_7027_ne_break.
Print Assumptions thm_mu_7027_ne_int.
Print Assumptions thm_mu_zz_base_bracket.
Print Assumptions thm_mu_base_below_zz.
Print Assumptions thm_mu_zz_s03_breaks_both.
