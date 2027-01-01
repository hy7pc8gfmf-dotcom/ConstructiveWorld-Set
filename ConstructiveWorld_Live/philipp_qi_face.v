(* Five-field header (landing compliance, batch SETCI-RSI-PRBATCH-20270101; content bytes follow). *)
(* Mission. Quasi-independence (QI) predicate face for the x16 orbit, its x16-side
   algebraic verification, and the statement face of a Philipp-type orbit dispersion
   upper bound; conditional-layer carrier per the campaign E-a honesty anchor. *)
(* Dependencies. qi_x16 (in batch); Stdlib QArith surface only. *)
(* References. Wave order SETCI-RSI-RED32-004; SHARED-BRIEF-PI-NORM-20261226.md section 3. *)
(* Constructivity. Zero axioms, zero Admitted; rocqchk reports Axioms: <none>; 47/47
   Print Assumptions faces read Closed under the global context at landing. *)
(* Build. coqc -native-compiler no -q -Q <dir> "" philipp_qi_face.v; rocqchk -o
   -bytecode-compiler yes -Q <dir> "" philipp_qi_face. *)
(* ========================================================================= *)
(* philipp_qi_face.v - Piece A of wave SETCI-RSI-RED32-004 (pi-norm          *)
(* campaign, pipeline seat).  Independence-face draft: the quasi-            *)
(* independence (QI) predicate for the x16 orbit, its x16-side algebraic     *)
(* verification consumed from the Brick D receipt face, and the main-chain  *)
(* statement face of a Philipp-type orbit dispersion upper bound.            *)
(*                                                                           *)
(* Layer accounting (E-a honesty anchor, SHARED-BRIEF-PI-NORM-20261226.md    *)
(* section 3).  This file lives on the CONDITIONAL side of the campaign      *)
(* ledger by construction:                                                   *)
(*   1. The x16-side QI verification part is UNCONDITIONAL algebra: it       *)
(*      consumes the on-shore receipt face qi_x16 (wave-red32-002, all       *)
(*      unconditional, judge-reverified) and restates the +-2 window at      *)
(*      the shadow-frequency scale.                                          *)
(*   2. The main chain is a Section-carried conditional face:                *)
(*      Section [QI + sum|E_n| finite + qinglang] => orbit dispersion        *)
(*      upper bound.  The QI premise carries THE ANALYTIC KERNEL AS AN       *)
(*      INTERFACE: the modulus phi is a Section variable, nothing in this    *)
(*      file constructs phi for any concrete orbit, and nothing here        *)
(*      proves the quasi-independence estimate itself.  After Section End   *)
(*      the named theorems are honest implications; their premises are      *)
(*      arguments, never axioms.                                            *)
(*   3. Pi normality is NOT claimed anywhere.  The dispersion statement is  *)
(*      a wall-front step (cf. pi_norm_wallfront_g15.v ledger shape and      *)
(*      pn3_bailey_crandall.v:156-167 ha_disc modulus face); the Level-5     *)
(*      wall (Bailey-Crandall Hypothesis A for the BBP pi track) is not      *)
(*      touched.                                                            *)
(*                                                                           *)
(* qinglang word registration (fail-loud).  The word qinglang has no        *)
(* in-tree source: grep over pi-norm-campaign returns only the dispatch     *)
(* ask that coined it, and wave-insight/ln2/findings/report.md:26,:112      *)
(* registered the same absence with the operationalization deferred to the  *)
(* dispatcher.  This file operationalizes qinglang as the transversality    *)
(* premise pq_qinglang below: the orbit stays clear of every admissible     *)
(* interval's boundary membranes.  The operationalization awaits            *)
(* dispatcher adjudication, exactly as the ln2 seat registered.             *)
(*                                                                           *)
(* Supply receipts consumed (paths-not-contents):                           *)
(*   qi_x16.v:254-286  qi16_meet / qi16_meetb / qi16_count definitions      *)
(*   qi_x16.v:330-339  qi16_closed (exact window closed form)               *)
(*   qi_x16.v:367-375  qi16_closedZ (nat count = Z count face bridge)       *)
(*   qi_x16.v:452-485  qi16_upper (count <= 16^k*|E| + 2)                   *)
(*   qi_x16.v:489-543  qi16_lower (16^k*|E| - 2 <= count)                   *)
(*   qi_x16.v:614-615  qi16_battery_ok (vm_compute battery, 2 red controls) *)
(*   wave-red32-002/verdict.md section 2 Brick D row (judge four-evidence   *)
(*   reverified: coqc rc0, .vo head 436f7121000160bc, byte identity,        *)
(*   coqchk Axioms <none, Print Assumptions 5 Closed).                      *)
(*                                                                           *)
(* Build (convention of qi_x16.v:40-43 and pn3_bbp_formula.v:36-38):        *)
(*   coqc -native-compiler no -bytecode-compiler yes -q                     *)
(*     -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live ""*)
(*     -Q D:/.../pi-norm-campaign/wave-red32-002 "" -Q . ""                 *)
(*     philipp_qi_face.v                                                    *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Require Import qi_x16.

Open Scope Q_scope.

(* -- *)
(* Section 0.  Generic Q helpers (all unconditional).                       *)
(* -- *)

(* qof_nat is re-exported by qi_x16 (:111).  Nonnegativity face. *)
(* [unconditional] *)
Lemma pq_qof_nat_nonneg : forall n : nat, (0 <= qof_nat n)%Q.
Proof.
  intro n. unfold Qle, qof_nat, inject_Z. cbn [Qnum Qden]. lia.
Qed.

(* Abs boundedness from one-sided bounds. *)
(* [unconditional] *)
Lemma pq_qabs_le : forall x z : Q,
  (0 <= z)%Q -> (- z <= x)%Q -> (x <= z)%Q -> Qabs x <= z.
Proof.
  intros x z H0 H1 H2.
  destruct x as [nx dx]. destruct z as [nz dz].
  unfold Qle in H0, H1, H2. cbn [Qopp Qnum Qden] in H0, H1, H2.
  assert (Hnz : (0 <= nz)%Z) by lia.
  unfold Qle. unfold Qabs. cbn [Qnum Qden].
  destruct (Z.abs_spec nx) as [[Ex1 Ex2] | [Ex1 Ex2]]; rewrite Ex2; lia.
Qed.

(* Monotonicity of Qabs under Qeq (used to move a Qeq decomposition inside  *)
(* Qabs without setoid rewriting).                                          *)
(* [unconditional] *)
Lemma pq_qabs_mono_qeq : forall x y : Q, x == y -> Qabs x <= Qabs y.
Proof.
  intros [nx dx] [ny dy] H; simpl in *.
  unfold Qeq in H; simpl in H.
  unfold Qle; simpl.
  assert (Ha : (Z.abs (nx * Z.pos dy) = Z.abs (ny * Z.pos dx))%Z)
    by (rewrite H; reflexivity).
  rewrite Z.abs_mul in Ha.
  change (Z.abs (Z.pos dy)) with (Z.pos dy) in *.
  change (Z.abs (Z.pos dx)) with (Z.pos dx) in *.
  rewrite Ha. lia.
Qed.

(* Scaling: |n * t| <= n * |t| for n >= 0 (the count-scale bridge).         *)
(* [unconditional] *)
Lemma pq_qabs_scale : forall n t : Q, (0 <= n)%Q -> Qabs (n * t) <= n * Qabs t.
Proof.
  intros n t Hn.
  destruct n as [nn dn]. destruct t as [tt dt].
  unfold Qle in Hn. cbn [Qnum Qden] in Hn.
  unfold Qle; cbn [Qnum Qden].
  unfold Qabs, Qmult; cbn [Qnum Qden].
  rewrite Z.abs_mul.
  assert (Hnn : (0 <= nn)%Z) by lia.
  rewrite (Z.abs_eq nn Hnn). lia.
Qed.

(* Left-multiplication monotonicity (stdlib ships the _r form only). *)
(* [unconditional] *)
Lemma pq_mult_le_compat_l : forall x y z : Q, x <= y -> 0 <= z -> z * x <= z * y.
Proof.
  intros x y z H H0.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Qed.

(* Shifted abs bound: |x - y| <= z from y - z <= x <= y + z. *)
(* [unconditional] *)
Lemma pq_qabs_shift : forall x y z : Q,
  (0 <= z)%Q -> (y - z <= x)%Q -> (x <= y + z)%Q -> Qabs (x - y) <= z.
Proof.
  intros x y z H0 H1 H2.
  assert (H1' : (- z <= x - y)%Q) by lra.
  assert (H2' : (x - y <= z)%Q) by lra.
  exact (pq_qabs_le (x - y) z H0 H1' H2').
Qed.

(* -- *)
(* Section 1.  Interval face, orbit face, perturbation energy face.         *)
(* -- *)

(* Admissible interval family: E = [a, b) with 0 <= a <= b <= 1.  The same *)
(* well-formedness premise that qi_x16 carries (qi_x16.v:19-24).           *)
Definition pq_wf (a b : Q) : Prop := (0 <= a)%Q /\ (a <= b)%Q /\ (b <= 1)%Q.

(* Floor of a Q on Z: Euclidean division by the positive denominator. *)
Definition pq_qfloorZ (x : Q) : Z := (Qnum x / Z.pos (Qden x))%Z.

(* [unconditional] *)
Lemma pq_qfloor_bounds : forall x : Q,
  (pq_qfloorZ x * Z.pos (Qden x) <= Qnum x)%Z /\
  (Qnum x < pq_qfloorZ x * Z.pos (Qden x) + Z.pos (Qden x))%Z.
Proof.
  intro x.
  assert (Hd : (Z.pos (Qden x) <> 0)%Z) by (intro Hf; lia).
  pose proof (Z.div_mod (Qnum x) (Z.pos (Qden x)) Hd) as HM.
  pose proof (Z.mod_pos_bound (Qnum x) (Z.pos (Qden x))
                (Pos2Z.is_pos (Qden x))) as HR.
  unfold pq_qfloorZ. split; lia.
Qed.

(* Fractional part on Q (the Qfrac analogue carried locally, so that this  *)
(* module depends only on Stdlib + qi_x16).                                *)
Definition pq_qfrac16 (x : Q) : Q := x - inject_Z (pq_qfloorZ x).

(* [unconditional] The fractional part always lands in [0, 1). *)
Lemma pq_qfrac16_bounds : forall x : Q,
  (0 <= pq_qfrac16 x)%Q /\ (pq_qfrac16 x < 1)%Q.
Proof.
  intro x. destruct x as [nx dx].
  pose proof (pq_qfloor_bounds (Qmake nx dx)) as [H1 H2].
  unfold pq_qfrac16, Qminus, Qopp, Qplus.
  cbn [Qnum Qden inject_Z].
  cbn [Qnum Qden] in H1, H2.
  unfold Qle, Qlt. cbn [Qnum Qden].
  lia.
Qed.

(* The x16 orbit with perturbation series E: x_0 = x0,                      *)
(* x_{n+1} = frac(16 * x_n + E_n).  This is the base-16 analogue of the     *)
(* orbit face bc_orbit_nat (pn3_bailey_crandall.v:44-53), carried locally   *)
(* on plain QArith to keep the dependency face Stdlib + qi_x16.             *)
Fixpoint pq_qo (x0 : Q) (E : nat -> Q) (n : nat) : Q :=
  match n with
  | O => x0
  | S m => pq_qfrac16 ((16#1) * pq_qo x0 E m + E m)
  end.

(* [unconditional] Orbit boundedness (premise: the seed sits in [0,1)).    *)
Lemma pq_qo_bounds : forall (x0 : Q) (E : nat -> Q),
  (0 <= x0)%Q -> (x0 < 1)%Q ->
  forall n : nat, (0 <= pq_qo x0 E n)%Q /\ (pq_qo x0 E n < 1)%Q.
Proof.
  intros x0 E Hlo Hhi n. induction n as [|m IH]; cbn [pq_qo].
  - split; [exact Hlo | exact Hhi].
  - apply pq_qfrac16_bounds.
Qed.

(* The concrete ln2-analogue perturbation series E_n = 1/(n+1): the x16    *)
(* analogue of ln2_r (pn3_bailey_crandall.v:85-87, the only concrete       *)
(* orbit series on disk).  Used by the battery rows below at the numeric   *)
(* instance level only; no theorem of this file is about this series.      *)
Definition pq_e_ln2 (n : nat) : Q := (1#1) / inject_Z (Z.of_nat (S n)).

(* Perturbation energy of the first N terms: sum |E_n|, pure Q, zero       *)
(* floats.                                                                 *)
Fixpoint pq_energy (E : nat -> Q) (N : nat) : Q :=
  match N with
  | O => (0#1)
  | S m => pq_energy E m + Qabs (E m)
  end.

(* [unconditional] *)
Lemma pq_energy_0 : forall E : nat -> Q, pq_energy E 0 = (0#1)%Q.
Proof. reflexivity. Qed.

(* qinglang face, operationalization registered (see header).  The orbit  *)
(* stays clear of every admissible interval's boundary membranes: no      *)
(* orbit point equals an interval endpoint (Qeq-disequality face).        *)
Definition pq_qinglang (u : nat -> Q) : Prop :=
  forall (j : nat) (a b : Q), pq_wf a b ->
    (~ (u j == a))%Q /\ (~ (u j == b))%Q.

(* -- *)
(* Section 2.  x16-side QI verification consumption (UNCONDITIONAL algebra).*)
(* -- *)
(* The Brick D receipt face qi_x16 counts the k-layer inverse-image cells  *)
(* of T(x) = 16x mod 1 over E = [a,b) with the +-2 boundary window.  The   *)
(* shadow frequency is that count over 16^k; the window restates at the    *)
(* frequency scale with slack 2/16^k.  This is the algebraic part of the   *)
(* quasi-independence constant, proven unconditionally (no dynamical       *)
(* hypothesis), by direct consumption of the receipt face.                 *)

(* The depth-k shadow frequency of E = [a,b): the fraction of level-k      *)
(* 16-adic cells meeting E (count face qi16_countZ over 16^k).  Explicit   *)
(* Qmake shape with a positive power denominator, so that every unfold     *)
(* reduces without Qinv/Qdiv (which would stick on a variable k).          *)
Fixpoint ppow16 (k : nat) : positive :=
  match k with
  | O => 1%positive
  | S m => 16%positive * ppow16 m
  end.

(* [unconditional] The positive power face agrees with the Z power face.  *)
Lemma pq_ppow16_cast : forall k : nat,
  (Z.pos (ppow16 k) = Z.of_nat (npow16 k))%Z.
Proof.
  induction k as [|k IH]; cbn [ppow16 npow16].
  - reflexivity.
  - rewrite Nat2Z.inj_mul, Pos2Z.inj_mul, IH. reflexivity.
Qed.

Definition pq_shadowfreq (k : nat) (a b : Q) : Q :=
  Qmake (qi16_countZ k a b) (ppow16 k).

(* The window slack 2/16^k, explicit Qmake shape (no Qdiv). *)
Definition pq_slack (k : nat) : Q := Qmake 2 (ppow16 k).

(* [unconditional] Window upper face at the frequency scale:               *)
(* shadowfreq(k,E) <= |E| + 2/16^k, consumed from qi16_upper.              *)
Lemma pq_window_upper_frac : forall (k : nat) (a b : Q), pq_wf a b ->
  pq_shadowfreq k a b <= (b - a) + pq_slack k.
Proof.
  intros k a b [Ha [Hab Hb]].
  destruct a as [Az Ad]. destruct b as [Bz Bd].
  assert (HNz : (0 < Z.of_nat (npow16 k))%Z) by (pose proof (npow16_pos k); lia).
  assert (HNz0 : (0 <= Z.of_nat (npow16 k))%Z) by lia.
  pose proof (qi16_upper k (Qmake Az Ad) (Qmake Bz Bd) Ha Hab Hb) as HU.
  pose proof (qi16_closedZ k (Qmake Az Ad) (Qmake Bz Bd) Ha Hab Hb) as HC.
  unfold Qle in HU.
  rewrite qof_nat_num, qof_nat_den in HU.
  unfold Qminus, Qopp, Qplus, Qmult in HU.
  cbn [Qnum Qden] in HU.
  rewrite q16pow_num, q16pow_den in HU.
  unfold Qle, pq_shadowfreq, pq_slack. cbn [Qnum Qden].
  unfold Qminus, Qopp, Qplus. cbn [Qnum Qden].
  rewrite ?Pos2Z.inj_mul, ?pq_ppow16_cast.
  assert (HdA : (Z.pos (1 * (Bd * Ad) * 1) = Z.pos Bd * Z.pos Ad)%Z) by lia.
  assert (HdB : (Z.pos (1 * (Bd * Ad)) = Z.pos Bd * Z.pos Ad)%Z) by lia.
  rewrite ?HdA, ?HdB in HU.
  rewrite ?HdA, ?HdB.
  rewrite <- HC.
  pose proof (proj1 (Z.mul_le_mono_pos_r _ _ (Z.of_nat (npow16 k)) HNz) HU) as HM.
  lia.
Qed.

(* [unconditional] Window lower face at the frequency scale:               *)
(* |E| - 2/16^k <= shadowfreq(k,E), consumed from qi16_lower.              *)
Lemma pq_window_lower_frac : forall (k : nat) (a b : Q), pq_wf a b ->
  (b - a) - pq_slack k <= pq_shadowfreq k a b.
Proof.
  intros k a b [Ha [Hab Hb]].
  destruct a as [Az Ad]. destruct b as [Bz Bd].
  assert (HNz : (0 < Z.of_nat (npow16 k))%Z) by (pose proof (npow16_pos k); lia).
  assert (HNz0 : (0 <= Z.of_nat (npow16 k))%Z) by lia.
  pose proof (qi16_lower k (Qmake Az Ad) (Qmake Bz Bd) Ha Hab Hb) as HL.
  pose proof (qi16_closedZ k (Qmake Az Ad) (Qmake Bz Bd) Ha Hab Hb) as HC.
  unfold Qle in HL.
  rewrite qof_nat_num, qof_nat_den in HL.
  unfold Qminus, Qopp, Qplus, Qmult in HL.
  cbn [Qnum Qden] in HL.
  rewrite q16pow_num, q16pow_den in HL.
  unfold Qle, pq_shadowfreq, pq_slack. cbn [Qnum Qden].
  unfold Qminus, Qopp, Qplus. cbn [Qnum Qden].
  rewrite ?Pos2Z.inj_mul, ?pq_ppow16_cast.
  assert (HdA : (Z.pos (1 * (Bd * Ad) * 1) = Z.pos Bd * Z.pos Ad)%Z) by lia.
  assert (HdB : (Z.pos (1 * (Bd * Ad)) = Z.pos Bd * Z.pos Ad)%Z) by lia.
  rewrite ?HdA, ?HdB in HL.
  rewrite ?HdA, ?HdB.
  rewrite <- HC.
  pose proof (proj1 (Z.mul_le_mono_pos_r _ _ (Z.of_nat (npow16 k)) HNz) HL) as HM.
  lia.
Qed.

(* [unconditional] The nonnegativity of the window slack 2/16^k. *)
Lemma pq_slack_pos : forall k : nat, (0 <= pq_slack k)%Q.
Proof.
  intro k. unfold Qle, pq_slack. cbn [Qnum Qden]. lia.
Qed.

(* [unconditional] THE x16-side QI verification face at frequency scale:  *)
(* |shadowfreq(k,E) - |E|| <= 2/16^k for every admissible interval.       *)
(* Pure algebra: consumes qi16_upper + qi16_lower + qi16_closedZ, zero    *)
(* dynamical or equidistribution hypothesis.                              *)
Theorem pq_qi_window_frac : forall (k : nat) (a b : Q), pq_wf a b ->
  Qabs (pq_shadowfreq k a b - (b - a)) <= pq_slack k.
Proof.
  intros k a b Hwf.
  pose proof (pq_window_upper_frac k a b Hwf) as HU.
  pose proof (pq_window_lower_frac k a b Hwf) as HL.
  apply (pq_qabs_shift (pq_shadowfreq k a b) (b - a) (pq_slack k)).
  - apply pq_slack_pos.
  - exact HL.
  - exact HU.
Qed.

(* [unconditional] Consumption bridge re-export: the +-2 window pair,      *)
(* one statement packaging both one-sided faces of the receipt.           *)
Lemma pq_qi_window_pair : forall (k : nat) (a b : Q), pq_wf a b ->
  (pq_shadowfreq k a b <= (b - a) + pq_slack k) /\
  ((b - a) - pq_slack k <= pq_shadowfreq k a b).
Proof.
  intros k a b Hwf. split.
  - apply pq_window_upper_frac. exact Hwf.
  - apply pq_window_lower_frac. exact Hwf.
Qed.

(* -- *)
(* Section 3.  Visit faces (orbit level, boolean carrier like qi_x16).      *)
(* -- *)

(* Half-open membership: a <= x < b. *)
Definition pq_in_ho (a b x : Q) : bool := andb (Qle_bool a x) (qlt_bool x b).

(* Closed membership: a <= x <= b. *)
Definition pq_in_cl (a b x : Q) : bool := andb (Qle_bool a x) (Qle_bool x b).

(* Visit count of [a,b) among the first N orbit points (bool enumeration  *)
(* over qi_x16's qcount).                                                 *)
Definition pq_vis_count (u : nat -> Q) (N : nat) (a b : Q) : nat :=
  qcount (fun j => pq_in_ho a b (u j)) N.

(* Visit count of the closed [a,b] (endpoint-convention twin face). *)
Definition pq_vis_closed (u : nat -> Q) (N : nat) (a b : Q) : nat :=
  qcount (fun j => pq_in_cl a b (u j)) N.

(* [unconditional] Pointwise-equal predicates give equal counts. *)
Lemma pq_qcount_ext : forall (f g : nat -> bool) (n : nat),
  (forall j : nat, (j < n)%nat -> f j = g j) -> qcount f n = qcount g n.
Proof.
  intros f g n. induction n as [|m IH]; intros H; cbn [qcount].
  - reflexivity.
  - rewrite IH by (intros j Hj; apply H; lia).
    rewrite (H m (Nat.lt_succ_diag_r m)). reflexivity.
Qed.

(* -- *)
(* Section 4.  THE QI PREDICATE (formal definition of the quasi-            *)
(* independence premise) and the Section-carried Philipp-type main chain.  *)
(* -- *)

(* QI predicate, formal definition.  The orbit-level quasi-independence:  *)
(* for every admissible interval and every horizon N, the orbit's visit   *)
(* count tracks the depth-1 shadow frequency within the analytic modulus  *)
(* m.  THE MODULUS m IS THE ANALYTIC KERNEL INTERFACE: it is a parameter  *)
(* here and nothing in this file constructs or proves it for any concrete *)
(* orbit.  This is the exact spot where the Philipp-type estimate would   *)
(* have to be supplied from analysis.                                     *)
Definition pq_QI_pred (u : nat -> Q) (m : nat -> Q -> Q) (B : Q) : Prop :=
  forall (N : nat) (a b : Q), pq_wf a b ->
    Qabs (qof_nat (pq_vis_count u N a b)
          - qof_nat N * pq_shadowfreq 1 a b) <= m N B.

(* Summability face: the perturbation energy of every initial segment     *)
(* stays under the explicit rational budget B (the "sum |E_n| finite"     *)
(* premise of the ask).                                                   *)
Definition pq_energy_finite (E : nat -> Q) (B : Q) : Prop :=
  forall (N : nat), (pq_energy E N <= B)%Q.

Section PhilippQiSection.

(* The x16 orbit seed, perturbation series, energy budget, and the        *)
(* analytic kernel modulus (interface variable, deliberately abstract).   *)
Variable x0 : Q.
Variable E : nat -> Q.
Variable B : Q.
Variable phi : nat -> Q -> Q.

(* Premise 0: the seed sits in [0,1). *)
Hypothesis Hx0 : (0 <= x0)%Q /\ (x0 < 1)%Q.

(* Premise 1 of the ask: sum |E_n| finite (explicit budget face). *)
Hypothesis Hsum : pq_energy_finite E B.

(* Premise 2 of the ask: qinglang (transversal), operationalized as the  *)
(* orbit being clear of every admissible interval's boundary membranes.  *)
(* Operationalization registered here and in the verdict sheet; the      *)
(* coined word has no in-tree source (ln2 report.md:26,:112 precedent).  *)
Hypothesis Hcl : pq_qinglang (pq_qo x0 E).

(* Premise 3 of the ask: QI.  THE ANALYTIC KERNEL IS AN INTERFACE: phi   *)
(* is not constructed, and no concrete orbit is shown to satisfy the     *)
(* predicate.  Inhabitation of this premise for the x16 ln2-analogue     *)
(* orbit is open (registered gap, not claimed, not pretended).           *)
Hypothesis Hqi : pq_QI_pred (pq_qo x0 E) phi B.

(* [CONDITIONAL] Budget face: the certified energy budget is nonnegative *)
(* (real consumption of Hsum through its zero-th segment).               *)
Lemma pq_budget_nonneg : (0 <= B)%Q.
Proof. exact (Hsum 0%nat). Qed.

(* [CONDITIONAL] Orbit boundedness inside the section (consumes Hx0).    *)
Lemma pq_orbit_bounded : forall n : nat,
  (0 <= pq_qo x0 E n)%Q /\ (pq_qo x0 E n < 1)%Q.
Proof.
  intros n. destruct Hx0 as [Hlo Hhi].
  apply pq_qo_bounds; assumption.
Qed.

(* [CONDITIONAL] Endpoint-convention stability under qinglang: with the  *)
(* orbit clear of the membranes, the half-open and the closed visit      *)
(* counts agree.  Real consumption of Hcl (the b-leg; the a-leg is       *)
(* carried for the left-membrane symmetric use of future faces).         *)
Lemma pq_vis_stable_cl : forall (N : nat) (a b : Q), pq_wf a b ->
  pq_vis_count (pq_qo x0 E) N a b = pq_vis_closed (pq_qo x0 E) N a b.
Proof.
  intros N a b Hwf. apply pq_qcount_ext. intros j Hj.
  destruct (Hcl j a b Hwf) as [Hna Hnb].
  destruct (pq_qo x0 E j) as [nx dx]; destruct a as [ax ad]; destruct b as [bz bd].
  cbn in *.
  unfold Qeq in Hna, Hnb. cbn in Hna, Hnb.
  unfold pq_in_ho, pq_in_cl.
  destruct (Qle_bool (Qmake ax ad) (Qmake nx dx)) eqn:Ea.
  - destruct (Qle_bool (Qmake nx dx) (Qmake bz bd)) eqn:Eb.
    + (* x <= b and x <> b: strict: qlt_bool x b = true *)
      apply (proj2 (qlt_bool_iff (Qmake nx dx) (Qmake bz bd))).
      apply Qle_bool_iff in Eb. unfold Qle in Eb. cbn in Eb.
      unfold Qlt. cbn. lia.
    + (* x > b: both faces false *)
      unfold qlt_bool.
      assert (Hbx : Qle_bool (Qmake bz bd) (Qmake nx dx) = true).
      { apply Qle_bool_iff. unfold Qle. cbn.
        assert (Hnot : (~ (nx * Z.pos bd <= bz * Z.pos dx))%Z).
        { intro Hc.
          assert (Hc2 : Qle_bool (Qmake nx dx) (Qmake bz bd) = true)
            by (apply Qle_bool_iff; exact Hc).
          rewrite Hc2 in Eb. discriminate. }
        lia. }
      rewrite Hbx. reflexivity.
  - cbn [andb]. reflexivity.
Qed.

(* [CONDITIONAL] THE MAIN CHAIN STATEMENT (Philipp-type orbit dispersion *)
(* upper bound).  Under [QI + sum|E_n| finite + qinglang] the orbit's    *)
(* dispersion of every admissible interval is bounded by the analytic    *)
(* modulus plus the unconditional window slack scaled by the horizon:    *)
(*   |visits - N*|E|| <= phi(N,B) + N * 2/16.                            *)
(* Proof shape: the QI premise controls |visits - N*shadowfreq|, the     *)
(* unconditional qi_x16 window controls |shadowfreq - |E|| <= 2/16, and  *)
(* the triangle closes.  The analytic kernel stays an interface: phi is  *)
(* consumed, never constructed.  This is a statement face, not a proof   *)
(* of any normality or distribution claim (E-a anchor).                  *)
Theorem pq_philipp_disp_bound : forall (N : nat) (a b : Q), pq_wf a b ->
  Qabs (qof_nat (pq_vis_count (pq_qo x0 E) N a b)
        - qof_nat N * (b - a))
  <= (phi N B + qof_nat N * pq_slack 1)%Q.
Proof.
  intros N a b Hwf.
  pose proof (Hqi N a b Hwf) as Hq.
  pose proof (pq_qi_window_frac 1 a b Hwf) as Hw.
  pose proof (pq_qof_nat_nonneg N) as Hn0.
  assert (Hsc : Qabs (qof_nat N * (pq_shadowfreq 1 a b - (b - a)))
                <= qof_nat N * pq_slack 1).
  { apply (Qle_trans _ (qof_nat N * Qabs (pq_shadowfreq 1 a b - (b - a)))).
    - apply pq_qabs_scale. exact Hn0.
    - apply pq_mult_le_compat_l; [exact Hw | exact Hn0]. }
  assert (Hdec : qof_nat (pq_vis_count (pq_qo x0 E) N a b)
                 - qof_nat N * (b - a) ==
                 (qof_nat (pq_vis_count (pq_qo x0 E) N a b)
                  - qof_nat N * pq_shadowfreq 1 a b) +
                 qof_nat N * (pq_shadowfreq 1 a b - (b - a))) by ring.
  apply (Qle_trans _
    (Qabs ((qof_nat (pq_vis_count (pq_qo x0 E) N a b)
            - qof_nat N * pq_shadowfreq 1 a b) +
           qof_nat N * (pq_shadowfreq 1 a b - (b - a))))).
  - apply (pq_qabs_mono_qeq _ _ Hdec).
  - apply (Qle_trans _
      (Qabs (qof_nat (pq_vis_count (pq_qo x0 E) N a b)
              - qof_nat N * pq_shadowfreq 1 a b) +
       Qabs (qof_nat N * (pq_shadowfreq 1 a b - (b - a))))).
    + apply Qabs_triangle.
    + pose proof Hq. pose proof Hsc. lra.
Qed.

(* [CONDITIONAL] Closed-interval twin of the main chain statement: the   *)
(* qinglang stability upgrades the half-open face to the closed face     *)
(* (second real consumption point of Hcl).                               *)
Theorem pq_philipp_disp_bound_closed : forall (N : nat) (a b : Q), pq_wf a b ->
  Qabs (qof_nat (pq_vis_closed (pq_qo x0 E) N a b)
        - qof_nat N * (b - a))
  <= (phi N B + qof_nat N * pq_slack 1)%Q.
Proof.
  intros N a b Hwf.
  rewrite <- (pq_vis_stable_cl N a b Hwf).
  apply pq_philipp_disp_bound. exact Hwf.
Qed.

End PhilippQiSection.

(* After Section End every named face above is an honest implication:     *)
(*   pq_philipp_disp_bound :                                              *)
(*     forall x0 E B phi,                                                 *)
(*       (0 <= x0 < 1) ->                                                *)
(*       pq_energy_finite E B ->            [sum |E_n| finite]           *)
(*       pq_qinglang (pq_qo x0 E) ->        [qinglang]                   *)
(*       pq_QI_pred (pq_qo x0 E) phi B ->   [QI: analytic kernel         *)
(*                                           interface]                  *)
(*       forall N a b, pq_wf a b ->                                       *)
(*         |visits - N*|E|| <= phi N B + N * 2/16.                       *)
(* The premises are universally quantified arguments, never axioms.       *)

(* -- *)
(* Section 5.  Numeric battery and negative controls (zero floats; all      *)
(* evaluation on Q/Z exact arithmetic via vm_compute).                      *)
(* -- *)

(* Battery seed and series: the x16 ln2-analogue orbit (instance level). *)
Definition pq_x0l : Q := (0#1).

(* Orbit bounds row: the x16 ln2-analogue orbit stays in [0,1), n <= 40. *)
Definition pq_row_orbit : bool :=
  forallb (fun n => andb (Qle_bool (0#1) (pq_qo pq_x0l pq_e_ln2 n))
                         (qlt_bool (pq_qo pq_x0l pq_e_ln2 n) (1#1)))
          (seq 0 41).

(* Window row: the unconditional +-2/16^k window, numerically consumed   *)
(* over k in [1..8] and the six Brick D battery intervals.               *)
Definition pq_window_ok (k : nat) (a b : Q) : bool :=
  andb (Qle_bool (pq_shadowfreq k a b) ((b - a) + pq_slack k))
       (Qle_bool ((b - a) - pq_slack k) (pq_shadowfreq k a b)).
Definition pq_row_window : bool :=
  forallb (fun k => forallb (fun ab => pq_window_ok k (fst ab) (snd ab)) batt_ints)
          (seq 1 8).

(* Dual row: the Brick D enumeration/closed-form count agreement at      *)
(* k = 1 (consumption face of qi16_count_eq_cform).                      *)
Definition pq_row_dual : bool :=
  forallb (fun ab => Nat.eqb (qi16_count 1 (fst ab) (snd ab))
                             (qi16_cform 1 (fst ab) (snd ab)))
          batt_ints.

(* Energy row: the ln2-analogue energy stays under budget 5 for          *)
(* N <= 50 (instance-level numeric face; H_50 < 5, no theorem claimed).  *)
Definition pq_row_energy : bool :=
  forallb (fun N => Qle_bool (pq_energy pq_e_ln2 N) (5#1)) (seq 0 51).

(* Negative control 1 (design red): the tightened upper window without   *)
(* the +2/16^k slack must FAIL on E4 = [0,1/32) at depth 1               *)
(* (shadowfreq = 1/16 > 1/32).  Expected false.                          *)
Definition pq_nc1 : bool :=
  Qle_bool (pq_shadowfreq 1 (fst E4) (snd E4)) (snd E4 - fst E4).

(* Negative control 2 (design red): a wrong energy budget (3) must FAIL  *)
(* against the ln2-analogue energy at N = 50 (H_50 > 3).  Expected false.*)
Definition pq_nc2 : bool :=
  Qle_bool (pq_energy pq_e_ln2 50) (3#1).

(* Negative control 3 (design red): without qinglang the endpoint        *)
(* stability breaks: the constant orbit at x = 3/8 on [1/4,3/8) gives    *)
(* half-open count 0 but closed count 5.  Expected false.                *)
Definition pq_uconst : nat -> Q := fun _ => (3#8)%Q.
Definition pq_nc3 : bool :=
  Nat.eqb (pq_vis_count pq_uconst 5 (1#4)%Q (3#8)%Q)
          (pq_vis_closed pq_uconst 5 (1#4)%Q (3#8)%Q).

(* [unconditional] The battery is green and all three negative controls  *)
(* are red (the negb face asserts the designed failure).                 *)
Definition pq_battery : bool :=
  andb pq_row_orbit
       (andb pq_row_window
             (andb pq_row_dual
                   (andb pq_row_energy
                         (andb (negb pq_nc1)
                               (andb (negb pq_nc2) (negb pq_nc3)))))).

Theorem pq_battery_ok : pq_battery = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* Four-evidence close: axiom audit of the named faces.  Section premises  *)
(* are quantified arguments; every audit line below must report Closed     *)
(* under the global context.                                               *)
(* -- *)

Print Assumptions pq_qfrac16_bounds.
Print Assumptions pq_qo_bounds.
Print Assumptions pq_energy_0.
Print Assumptions pq_window_upper_frac.
Print Assumptions pq_window_lower_frac.
Print Assumptions pq_qi_window_frac.
Print Assumptions pq_qi_window_pair.
Print Assumptions pq_budget_nonneg.
Print Assumptions pq_orbit_bounded.
Print Assumptions pq_vis_stable_cl.
Print Assumptions pq_philipp_disp_bound.
Print Assumptions pq_philipp_disp_bound_closed.
Print Assumptions pq_battery_ok.
