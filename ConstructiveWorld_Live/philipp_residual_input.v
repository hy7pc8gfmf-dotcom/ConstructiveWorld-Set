(* ========================================================================= Mission. philipp_residual_input: the res_q16pow_pos face of this batch.
 Dependencies. Stdlib Bool PeanoNat ZArith QArith Lqa Lia List, qi_x16; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer with explicit witnesses.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)
(* philipp_residual_input.v - Component C of wave SETCI-RSI-RED32-004        *)
(* (pi-norm campaign, wave-red32-004, pipeline seat 3).                      *)
(*                                                                           *)
(* Residual-set abstract input face for the Philipp pipeline.  The module    *)
(* gives:                                                                    *)
(*   (1) a residual-set thin-set predicate with the dual 参数面 face      *)
(*       (measure 参数面 mu per residual layer, density 参数面 delta   *)
(*       along layers, with density slack c),                                *)
(*   (2) the lemma face: residual set thin implies the pipeline upper bound  *)
(*       can absorb the residual contribution; stated as a CONDITIONAL       *)
(*       closed implication; the data binding (which concrete residual       *)
(*       family satisfies the thin predicate) is NOT provided here, it is    *)
(*       owned by the RED32-003 verdict volume,                              *)
(*   (3) the explicit combination lemma of the QI constants (the 16^k scale  *)
(*       and the +2 boundary correction, imported from the qi_x16 brick of   *)
(*       wave SETCI-RSI-RED32-002) with the residual parameters; the         *)
(*       algebraic part is proven unconditionally.                           *)
(*                                                                           *)
(* Honesty notes (E-a anchor and layer account):                             *)
(*   - Pi normality is not claimed anywhere in this file.  The conditional   *)
(*     pipeline face does not make the pipeline converge, equidistribute,    *)
(*     or prove any digit normality; it only says what the residual mass    *)
(*     contributes to an upper-bound window once the binding premises hold. *)
(*   - No measure theory is used: the measure 参数面 mu is a rational     *)
(*     per-layer window cap and the density 参数面 delta is a rational    *)
(*     layer-frequency cap with additive slack c.  This is a discrete       *)
(*     interface face, not a Lebesgue-measure statement.                    *)
(*   - CONDITIONAL here means: the statement is a closed implication whose   *)
(*     premises include the thin predicate; the file carries no Section,    *)
(*     no Hypothesis carrier, no 公理, no 承认式.  The thin predicate    *)
(*     is the data-binding interface left to the RED32-003 verdict volume.  *)
(*   - Zero floats, zero axioms; pure QArith over the imported qi_x16 face. *)
(*                                                                           *)
(* Build (convention of pn3_bbp_formula.v lines 36-38, qi_x16.v lines        *)
(* 40-43):                                                                   *)
(*   coqc -native-compiler no -bytecode-compiler yes -q                      *)
(*     -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live "" *)
(*     -Q D:/ComplexAnalysis/_zeng_setci_mint2_20261221/pi-norm-campaign/    *)
(*        wave-red32-002 ""                                                  *)
(*     philipp_residual_input.v                                              *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Lqa Lia List.
Require Import qi_x16.
Open Scope Q_scope.

(* -- *)
(* Section A.  Reused QI constant faces from the brick (unconditional).     *)
(* -- *)

(* [unconditional] The QI scale constant 16^k is a strictly positive        *)
(* rational.  This is the monotonicity carrier of every absorption step.    *)
Lemma res_q16pow_pos : forall k : nat, (0 < q16pow k)%Q.
Proof.
  induction k as [|k IH].
  - cbn. unfold Qlt. cbn. lia.
  - cbn [q16pow]. apply (Qmult_lt_0_compat (16#1) (q16pow k)).
    + unfold Qlt. cbn. lia.
    + exact IH.
Qed.

(* [unconditional] Nonneg form of the QI scale constant. *)
Lemma res_q16pow_nonneg : forall k : nat, (0 <= q16pow k)%Q.
Proof. intros k. pose proof (res_q16pow_pos k). lra. Qed.

(* [unconditional] nat-to-Q injection faces (over the brick qof_nat).       *)
Lemma res_qof_nat_succ : forall n : nat, qof_nat (S n) = qof_nat n + (1#1)%Q.
Proof.
  intros n. unfold qof_nat, inject_Z, Qplus. cbn [Qnum Qden Z.mul Pos.mul].
  f_equal; try lia.
  all: reflexivity.
Qed.

Lemma res_qof_nat_plus1 : forall k : nat, qof_nat (k + 1) = qof_nat k + (1#1)%Q.
Proof. intros k. rewrite Nat.add_1_r. apply res_qof_nat_succ. Qed.

Lemma res_qof_nat_0 : qof_nat 0 == (0#1)%Q.
Proof. reflexivity. Qed.

Lemma res_qof_nat_mono : forall n m : nat, (n <= m)%nat -> (qof_nat n <= qof_nat m)%Q.
Proof. intros n m H. unfold qof_nat, Qle. cbn. lia. Qed.

Lemma res_qof_nat_nonneg : forall n : nat, (0 <= qof_nat n)%Q.
Proof. intros n. unfold qof_nat, Qle. cbn. lia. Qed.

(* [unconditional] Products and sums of nonneg rationals stay nonneg.       *)
Lemma res_zmul_nonneg : forall a b : Z, (0 <= a)%Z -> (0 <= b)%Z -> (0 <= a * b)%Z.
Proof. intros. nia. Qed.

Lemma res_qmul_nonneg : forall a b : Q, (0 <= a)%Q -> (0 <= b)%Q -> (0 <= a * b)%Q.
Proof.
  intros [an ad] [bn bd] Ha Hb.
  assert (Han : (0 <= an)%Z) by (unfold Qle in Ha; cbn in Ha; lia).
  assert (Hbn : (0 <= bn)%Z) by (unfold Qle in Hb; cbn in Hb; lia).
  unfold Qle. cbn.
  pose proof (res_zmul_nonneg an bn Han Hbn). lia.
Qed.

(* [unconditional] Left multiplication by a nonneg Q is monotone (stdlib    *)
(* Qmult_le_compat_r speaks on the right argument; this is the left form).  *)
Lemma res_qmult_le_compat_l : forall (p x y : Q),
  (0 <= p)%Q -> (x <= y)%Q -> (p * x <= p * y)%Q.
Proof.
  intros p x y Hp Hxy.
  rewrite (Qmult_comm p x), (Qmult_comm p y).
  apply (Qmult_le_compat_r _ _ _ Hxy Hp).
Qed.

(* Honest interface note.  The Q equality relation Qeq (==) is value        *)
(* equality over non-canonical records: 1/2 and 2/4 are Qeq-equal but are   *)
(* distinct Q records, so == does not imply Leibniz equality.  The sum      *)
(* faces below are therefore stated with Qeq, which is the relation the    *)
(* pipeline window algebra consumes; the window and slack faces are        *)
(* consumed through Qeq-compatible rewriting and monotonicity lemmas, not  *)
(* through record injection.                                               *)

(* -- *)
(* Section B.  Residual-set abstraction: layer predicate, density counter,  *)
(* and the thin-set predicate with the measure/density dual 参数面.      *)
(* -- *)

(* A residual family is a boolean predicate on pipeline layers: layer m is  *)
(* residual (bad) exactly when bad m = true.  res_density counts the        *)
(* residual layers among the first N layers.                                *)
Fixpoint res_density (bad : nat -> bool) (N : nat) : nat :=
  match N with
  | O => 0%nat
  | S m => res_density bad m + (if bad m then 1 else 0)%nat
  end.

(* [unconditional] Density successor face. *)
Lemma res_density_succ : forall (bad : nat -> bool) (m : nat),
  res_density bad (S m) = (res_density bad m + (if bad m then 1 else 0)%nat)%nat.
Proof. reflexivity. Qed.

(* [unconditional] Density is monotone along the layer index. *)
Lemma res_density_mono : forall (bad : nat -> bool) (m n : nat),
  (m <= n)%nat -> (res_density bad m <= res_density bad n)%nat.
Proof.
  intros bad m n H. induction n as [|n IH].
  - assert (Hz : m = 0%nat) by lia. subst. cbn. lia.
  - destruct (Nat.eq_dec m (S n)) as [Heq|Hne].
    + subst. lia.
    + assert (Hm : (m <= n)%nat) by lia.
      pose proof (IH Hm) as IHm.
      rewrite (res_density_succ bad n).
      destruct (bad n) eqn:Hb; lia.
Qed.

(* The thin-set predicate.  Dual 参数面 face:                            *)
(*   delta : density 参数面, the residual-layer frequency cap with       *)
(*          additive slack c;                                               *)
(*   mu    : measure 参数面, the per-residual-layer window cap.          *)
(* The density conjunct is machine-checked content: for every prefix        *)
(* length N the residual count is at most delta * N + c.  The measure       *)
(* conjunct binds every residual layer to a window of length at most mu.    *)
(* Parameter ranges (delta, mu in [0,1], c >= 0) are part of the predicate: *)
(* the negative control res_nc2 shows the delta range is load-bearing.      *)
(* Honest reading: this is a discrete frequency/window cap, not a Lebesgue  *)
(* measure statement; no measure theory object is constructed here.         *)
Definition residual_thin (bad : nat -> bool) (A B : nat -> Q)
                         (delta c mu : Q) : Prop :=
  (0 <= delta)%Q /\ (delta <= 1)%Q /\ (0 <= c)%Q
    /\ (0 <= mu)%Q /\ (mu <= 1)%Q
    /\ (forall N, qof_nat (res_density bad N) <= qof_nat N * delta + c)%Q
    /\ (forall m, bad m = true -> (B m - A m <= mu))%Q.

(* -- *)
(* Section C.  Q-level sum machinery (unconditional).                       *)
(* -- *)

Fixpoint sumq (f : nat -> Q) (N : nat) : Q :=
  match N with
  | O => (0#1)
  | S m => sumq f m + f m
  end.

(* [unconditional] Pointwise domination lifts to sums. *)
Lemma sumq_le : forall (f g : nat -> Q) (N : nat),
  (forall m, (m < N)%nat -> (f m <= g m)%Q) -> (sumq f N <= sumq g N)%Q.
Proof.
  intros f g N. induction N as [|n IH]; intros H.
  - cbn. unfold Qle. cbn. lia.
  - cbn [sumq]. apply Qplus_le_compat.
    + apply IH. intros m Hm. apply H. lia.
    + apply H. lia.
Qed.

(* [unconditional] Pointwise equality lifts to sums (Qeq face). *)
Lemma sumq_ext : forall (f g : nat -> Q) (N : nat),
  (forall m, (m < N)%nat -> (f m == g m)%Q) -> (sumq f N == sumq g N)%Q.
Proof.
  intros f g N. induction N as [|n IH]; intros H.
  - reflexivity.
  - cbn [sumq]. rewrite IH by (intros m Hm; apply H; lia).
    rewrite (H n (Nat.lt_succ_diag_r n)). reflexivity.
Qed.

(* [unconditional] Sums distribute over pointwise addition (Qeq face). *)
Lemma sumq_plus : forall (f g : nat -> Q) (N : nat),
  sumq (fun m => f m + g m) N == sumq f N + sumq g N.
Proof.
  intros f g N. induction N as [|n IH].
  - reflexivity.
  - cbn [sumq]. rewrite IH. lra.
Qed.

(* [unconditional] Sums commute with scaling (Qeq face). *)
Lemma sumq_scale : forall (q : Q) (f : nat -> Q) (N : nat),
  sumq (fun m => q * f m) N == q * sumq f N.
Proof.
  intros q f N. induction N as [|n IH].
  - cbn [sumq]. lra.
  - cbn [sumq]. rewrite IH. lra.
Qed.

(* [unconditional] Sums of constants (Qeq face). *)
Lemma sumq_const : forall (q : Q) (N : nat), sumq (fun _ => q) N == qof_nat N * q.
Proof.
  intros q N. induction N as [|n IH].
  - reflexivity.
  - cbn [sumq]. rewrite IH, res_qof_nat_succ. lra.
Qed.

(* [unconditional] Residual-layer sum cap: if every residual layer carries  *)
(* at most B, the residual sum is at most (density) * B.  This lemma is the *)
(* combinatorial core that turns the density cap into a mass cap.           *)
Lemma sumq_res_cap : forall (bad : nat -> bool) (f : nat -> Q) (B : Q) (N : nat),
  (forall m, bad m = true -> (f m <= B)%Q) ->
  (sumq (fun m => if bad m then f m else (0#1)) N
     <= qof_nat (res_density bad N) * B)%Q.
Proof.
  intros bad f B N. induction N as [|n IH]; intros Hcap.
  - cbn [sumq res_density]. rewrite res_qof_nat_0, Qmult_0_l. lra.
  - cbn [sumq res_density]. destruct (bad n) eqn:Hs.
    + pose proof (IH Hcap) as IHn.
      pose proof (Hcap n Hs) as Hfn.
      rewrite res_qof_nat_plus1. lra.
    + rewrite Nat.add_0_r.
      pose proof (IH Hcap) as IHn.
      rewrite (Qplus_0_r (sumq (fun m => if bad m then f m else (0#1)) n)).
      exact IHn.
Qed.

(* -- *)
(* Section D.  Explicit combination of the QI constants with the residual   *)
(* parameters (algebraic part, unconditional).                              *)
(* -- *)

(* The residual slack: the mass the thin residual family can contribute,    *)
(* as the QI-shaped quantity (N * delta + c) * (16^k * mu + 2).  Both QI    *)
(* constants enter explicitly: the 16^k scale (q16pow k) and the +2         *)
(* boundary correction carried per residual layer.                          *)
Definition res_slack (k : nat) (N : nat) (delta c mu : Q) : Q :=
  (qof_nat N * delta + c) * (q16pow k * mu + (2#1)).

(* [unconditional] Explicit expansion: the slack is exactly the 16^k-scaled *)
(* product term plus the +2-scaled frequency term.  Pure ring identity.     *)
Lemma res_slack_expansion : forall (k : nat) (N : nat) (delta c mu : Q),
  res_slack k N delta c mu
  == q16pow k * (qof_nat N * (delta * mu) + c * mu)
       + (2#1) * (qof_nat N * delta + c).
Proof. intros. unfold res_slack. ring. Qed.

(* [unconditional] Absorption face: when the measure*density product fits   *)
(* the budget eps, the slack fits the eps-window with the same +2 face.     *)
Lemma res_slack_absorb : forall (k : nat) (N : nat) (delta c mu eps : Q),
  (delta * mu <= eps)%Q ->
  (0 <= delta)%Q -> (0 <= c)%Q -> (0 <= mu)%Q ->
  (res_slack k N delta c mu
     <= q16pow k * (qof_nat N * eps + c * mu)
        + (2#1) * (qof_nat N * delta + c))%Q.
Proof.
  intros k N delta c mu eps Hdm Hd Hc Hm.
  rewrite (res_slack_expansion k N delta c mu).
  apply (Qplus_le_compat _ _ (2 * (qof_nat N * delta + c))%Q
                           (2 * (qof_nat N * delta + c))%Q).
  - apply res_qmult_le_compat_l; [ apply res_q16pow_nonneg | ].
    apply Qplus_le_compat.
    + apply res_qmult_le_compat_l; [ apply res_qof_nat_nonneg | exact Hdm ].
    + lra.
  - lra.
Qed.

(* The pipeline window: the upper-bound face for an N-layer pipeline with   *)
(* total window length lenN, residual parameters (delta, c, mu), and        *)
(* absorption budget eps.                                                   *)
Definition pipeline_window (k : nat) (lenN : Q) (delta c mu eps : Q) (N : nat) : Q :=
  q16pow k * (lenN + qof_nat N * eps + c * mu)
    + (2#1) * (qof_nat N + qof_nat N * delta + c).

(* [unconditional] Window decomposition at the exact budget eps = delta*mu: *)
(* window = main QI face (16^k * lenN) + residual face (res_slack) + the    *)
(* boundary face (2 * N).  This is the explicit combination identity of the *)
(* QI constants with the residual parameters.                               *)
Lemma pipeline_window_decompose : forall (k : nat) (lenN : Q) (delta c mu : Q) (N : nat),
  pipeline_window k lenN delta c mu (delta * mu) N
  == q16pow k * lenN + res_slack k N delta c mu + (2#1) * qof_nat N.
Proof.
  intros k lenN delta c mu N.
  unfold pipeline_window, res_slack.
  ring.
Qed.

(* -- *)
(* Section E.  The pipeline face: per-layer QI counts and the total.        *)
(* -- *)

(* Total inverse-image count of an N-layer pipeline at level k: layer m     *)
(* contributes the k-layer cell count of its window [A m, B m).             *)
Definition pipeline_total (k : nat) (A B : nat -> Q) (N : nat) : Q :=
  sumq (fun m => qof_nat (qi16_count k (A m) (B m))) N.

(* -- *)
(* Section F.  The CONDITIONAL lemma face: thin residual implies the        *)
(* pipeline upper bound absorbs the residual contribution.                  *)
(* -- *)

(* [CONDITIONAL] Residual-set thin implies the pipeline upper bound can     *)
(* absorb the residual contribution.  Premises carried (all explicit, no    *)
(* Section/Hypothesis/axiom):                                               *)
(*   - residual_thin: the thin-set predicate (density face + measure face + *)
(*     参数面 ranges); its instantiation is the data-binding interface   *)
(*     owned by the RED32-003 verdict volume,                               *)
(*   - per-layer window well-formedness 0 <= A m <= B m <= 1,               *)
(*   - budget dominance delta * mu <= eps.                                  *)
(* Conclusion: the pipeline count total fits the window                     *)
(*   16^k * (total length + N * eps + c * mu) + 2 * (N + N * delta + c),    *)
(* that is, the residual contribution is absorbed into the eps-slack of the *)
(* QI-shaped window, with the QI constants (16^k scale, +2 boundary)        *)
(* carried through unchanged.  This is a bound-transfer face only: no       *)
(* convergence, equidistribution, or normality claim is made or implied.    *)
Theorem residual_thin_absorb_pipeline :
  forall (k N : nat) (bad : nat -> bool) (A B : nat -> Q) (delta c mu eps : Q),
    residual_thin bad A B delta c mu ->
    (forall m, (m < N)%nat -> (0 <= A m)%Q /\ (A m <= B m)%Q /\ (B m <= 1)%Q) ->
    (delta * mu <= eps)%Q ->
    (pipeline_total k A B N
       <= pipeline_window k (sumq (fun m => B m - A m) N) delta c mu eps N)%Q.
Proof.
  intros k N bad A B delta c mu eps Hthin Hwf Hbudget.
  destruct Hthin as [Hd0 [Hd1 [Hc0 [Hm0 [Hm1 [Hdens Hmeas]]]]]].
  unfold pipeline_total.
  (* Step 1: pointwise cap.  Every layer obeys the QI upper window         *)
  (* qi16_upper; residual layers obey the tighter mu-window.               *)
  assert (Hpoint : forall m, (m < N)%nat ->
    (qof_nat (qi16_count k (A m) (B m))
       <= if bad m then (q16pow k * mu + (2#1))
          else (q16pow k * (B m - A m) + (2#1)))%Q).
  { intros m Hm. destruct (Hwf m Hm) as [Ha [Hab Hb]].
    pose proof (qi16_upper k (A m) (B m) Ha Hab Hb) as Hqi.
    destruct (bad m) eqn:Hs.
    - (* residual layer: B m - A m <= mu, so 16^k * (B m - A m) <= 16^k * mu *)
      pose proof (Hmeas m Hs) as Hlen.
      pose proof (res_qmult_le_compat_l (q16pow k) (B m - A m) mu
                    (res_q16pow_nonneg k) Hlen) as Hpl.
      lra.
    - lra. }
  (* Step 2: split the total into residual and good parts. *)
  assert (Hsplit : (sumq (fun m => qof_nat (qi16_count k (A m) (B m))) N
    <= sumq (fun m => if bad m then (q16pow k * mu + (2#1)) else (0#1)) N
    + sumq (fun m => if bad m then (0#1)
                         else (q16pow k * (B m - A m) + (2#1))) N)%Q).
  { rewrite <- (sumq_plus (fun m => if bad m then (q16pow k * mu + (2#1)) else (0#1))
                          (fun m => if bad m then (0#1)
                                      else (q16pow k * (B m - A m) + (2#1))) N).
    apply sumq_le. intros m Hm.
    pose proof (Hpoint m Hm) as Hp.
    destruct (bad m); lra. }
  (* Step 3: residual part bounded by the density cap times the mu-window. *)
  assert (Hres : (sumq (fun m => if bad m then (q16pow k * mu + (2#1)) else (0#1)) N
     <= (qof_nat N * delta + c) * (q16pow k * mu + (2#1)))%Q).
  { assert (Hcap1 : (sumq (fun m => if bad m then (q16pow k * mu + (2#1)) else (0#1)) N
       <= qof_nat (res_density bad N) * (q16pow k * mu + (2#1)))%Q).
    { apply (sumq_res_cap bad (fun _ => q16pow k * mu + (2#1))
                            (q16pow k * mu + (2#1)) N).
      intros m _. lra. }
    eapply Qle_trans; [ exact Hcap1 | ].
    eapply Qmult_le_compat_r; [ apply (Hdens N) | ].
    pose proof (res_qmul_nonneg (q16pow k) mu (res_q16pow_nonneg k) Hm0).
    lra. }
  (* Step 4: good part bounded by the length sum plus the +2 face. *)
  assert (Hg : (sumq (fun m => if bad m then (0#1) else (2#1)) N
     <= qof_nat N * (2#1))%Q).
  { rewrite <- (sumq_const (2#1) N).
    apply sumq_le. intros m _. destruct (bad m); lra. }
  assert (Hgood : (sumq (fun m => if bad m then (0#1)
                         else (q16pow k * (B m - A m) + (2#1))) N
     <= q16pow k * sumq (fun m => B m - A m) N + (2#1) * qof_nat N)%Q).
  { rewrite (sumq_ext (fun m => if bad m then (0#1)
                                else (q16pow k * (B m - A m) + (2#1)))
                      (fun m => (if bad m then (0#1) else q16pow k * (B m - A m))
                              + (if bad m then (0#1) else (2#1))) N).
    2: { intros m _. destruct (bad m); lra. }
    rewrite (sumq_plus (fun m => if bad m then (0#1) else q16pow k * (B m - A m))
                       (fun m => if bad m then (0#1) else (2#1)) N).
    rewrite (sumq_ext (fun m => if bad m then (0#1) else q16pow k * (B m - A m))
                      (fun m => q16pow k * (if bad m then (0#1) else (B m - A m))) N).
    2: { intros m _. destruct (bad m); lra. }
    rewrite (sumq_scale (q16pow k) (fun m => if bad m then (0#1) else (B m - A m)) N).
    apply Qplus_le_compat.
    - apply res_qmult_le_compat_l; [ apply res_q16pow_nonneg | ].
      apply sumq_le. intros m Hm. destruct (bad m).
      + destruct (Hwf m Hm) as [Ha [Hab Hb]]. lra.
      + lra.
    - pose proof Hg. lra. }
  (* Step 5: residual slack absorbed into the eps-budget face. *)
  assert (Hres2 : (sumq (fun m => if bad m then (q16pow k * mu + (2#1)) else (0#1)) N
     <= q16pow k * (qof_nat N * eps + c * mu)
        + (2#1) * (qof_nat N * delta + c))%Q).
  { eapply Qle_trans; [ exact Hres | ].
    exact (res_slack_absorb k N delta c mu eps Hbudget Hd0 Hc0 Hm0). }
  (* Step 6: assembly. *)
  pose proof Hsplit as Hsp.
  unfold pipeline_window.
  lra.
Qed.

(* -- *)
(* Section G.  Battery: sample pipelines and negative controls.             *)
(* -- *)

(* Sample row 1: all-good pipeline, delta = 0, c = 0, mu = 0, eps = 0.      *)
Definition res_A1 : nat -> Q := fun _ => (0#1).
Definition res_B1 : nat -> Q := fun _ => (1#8).
Definition res_S1 : nat -> bool := fun _ => false.

(* Sample rows 2 and 4: alternating residual layers (0, 2, 4 of 5).         *)
Definition res_A2 : nat -> Q := fun m => if Nat.even m then (1#8) else (1#2).
Definition res_B2 : nat -> Q := fun m => if Nat.even m then (1#4) else (3#4).
Definition res_S2 : nat -> bool := fun m => Nat.even m.

(* Sample row 3: first two of four layers residual, level k = 2.            *)
Definition res_A3 : nat -> Q := fun _ => (0#1).
Definition res_B3 : nat -> Q := fun m => if Nat.ltb m 2 then (1#2) else (1#32).
Definition res_S3 : nat -> bool := fun m => Nat.ltb m 2.

(* Off-grid control windows [0, 1/3) for the two negative controls.         *)
Definition res_A4 : nat -> Q := fun _ => (0#1).
Definition res_B4 : nat -> Q := fun _ => (1#3).

Definition res_row1 : bool :=
  Qle_bool (pipeline_total 1 res_A1 res_B1 5)
           (pipeline_window 1 (sumq (fun m => res_B1 m - res_A1 m) 5)
              (0#1) (0#1) (0#1) (0#1) 5).

(* Row 2 runs at the exact budget eps = delta * mu = 1/8. *)
Definition res_row2 : bool :=
  Qle_bool (pipeline_total 1 res_A2 res_B2 5)
           (pipeline_window 1 (sumq (fun m => res_B2 m - res_A2 m) 5)
              (1#2) (1#2) (1#4) (1#8) 5).

Definition res_row3 : bool :=
  Qle_bool (pipeline_total 2 res_A3 res_B3 4)
           (pipeline_window 2 (sumq (fun m => res_B3 m - res_A3 m) 4)
              (1#2) (0#1) (1#2) (1#4) 4).

(* Row 4 shrinks the budget to eps = 0 (below delta * mu = 1/8): the        *)
(* density slack c still absorbs the residual face. *)
Definition res_row4 : bool :=
  Qle_bool (pipeline_total 1 res_A2 res_B2 5)
           (pipeline_window 1 (sumq (fun m => res_B2 m - res_A2 m) 5)
              (1#2) (1#2) (1#4) (0#1) 5).

(* Negative control 1: the QI +2 boundary term is necessary.  The tightened *)
(* window keeps only the 16^k * total-length face and must FAIL on four     *)
(* off-grid windows [0, 1/3) at k = 1 (count 6 per layer against 16/3).     *)
(* Expected false.                                                          *)
Definition res_nc1 : bool :=
  Qle_bool (pipeline_total 1 res_A4 res_B4 4)
           (q16pow 1 * sumq (fun m => res_B4 m - res_A4 m) 4).

(* Negative control 2: the delta range (0 <= delta <= 1) is necessary.      *)
(* With delta = -1 the window loses the residual budget face outright and   *)
(* must FAIL on the same off-grid pipeline.  Expected false.                *)
Definition res_nc2 : bool :=
  Qle_bool (pipeline_total 1 res_A4 res_B4 4)
           (pipeline_window 1 (sumq (fun m => res_B4 m - res_A4 m) 4)
              (-1#1) (0#1) (1#2) (0#1) 4).

(* [unconditional] The battery is green and both negative controls red.     *)
Definition res_battery : bool :=
  andb (andb res_row1 res_row2)
       (andb (andb res_row3 res_row4)
             (andb (negb res_nc1) (negb res_nc2))).

Theorem res_battery_ok : res_battery = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* Four-evidence close: axiom audit of the named faces.                     *)
(* -- *)

Print Assumptions residual_thin_absorb_pipeline.
Print Assumptions res_slack_expansion.
Print Assumptions res_slack_absorb.
Print Assumptions pipeline_window_decompose.
Print Assumptions sumq_res_cap.
Print Assumptions res_battery_ok.
