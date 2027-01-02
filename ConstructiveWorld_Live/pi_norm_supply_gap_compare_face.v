(* Mission. Statement-face shell of the common "geometric sparse
   supply lemma family" proposed by LIBRE-1 item 7 (intuition: the
   three supply-gap debts are one supply-density object seen through
   three windows; self-prescribed next step: a three-face statement
   shape compare table).  The shell carries the three live shapes as
   explicit-premise Set faces over one shared vocabulary:
   Face A (wall line) = sl12_w3_phi_face_reduced
     (sl12_w3_sl1_certs.v:188-193): a prime-window product over
     (3n/2, 2n] carried against the rate (34/25)^n as a named tail
     premise, discharged through window containment into the power
     lower-bound face sl1_phi_pow_lower_from 15 (34/25)
     (sl1_phase_faces.v:77-81, sl1_N0 = 15 :90).
   Face B (ln2->pi vacuum segment, LIBRE3 pulse-6) = the ln2 side
     closes the supply->escape arrow ln2b_escape_of_supply
     (Ln2Bridge.v:676-677) while the five-layer sigT supply carrier
     ln2i_pade_supply (Ln2Bridge.v:89) has no theorem-type inhabitant,
     and the pi side has no carrier at all: vacuum = object
     heterogeneity, the only bridge being a change of denominator
     structure (LIBRE2:3835; the statement-only ticket, action #6,
     is still open, LIBRE2:3880).  The shell records this face as the
     generic arrow shape with the carrier slot abstract - no
     inhabitant is claimed, none exists on the pi side.
   Face C (certificate line, GAP-R1-2) = the SL2 decay face
     (sl2_anchor_carrier.v:72-75): mirror polarity - the
     approximation-quality term sl12_dval_pi (A n) (B n) is bounded
     BY the geometric rate crho^n - assembled from the SL1 shared
     object by the registered topology arrow
     sl12_I_decay_from_LZn_face (:81-83) whose quality factor is
     NOT supplied here (:76-80); the supply face stays open
     (CODEBASE-STATE.md:203, GAP-R1-2).
   Shape-level arrows proven here (all premise-carrier, nothing
   frozen): the window-to-carrier lifting (the reduction engine of
   face A, mirroring sl12_w3_sl1_certs.v:196-205 through
   winprodf <= Phi :104-109), the geometric-rate monotonicity helper
   (the shape-level content of the band-end bridge of face C, whose
   live helper is sl12_Qpower_le_mono_nonneg sl2_anchor_carrier.v
   :88-91), and the decay-face widening arrow.  Battery rows pin this
   seat's own re-derivation readings at n = 15/20/30/60/120: exact
   window products and rate-domination rows over a locally defined
   gated window product that mirrors the sl12_w3_winprodf fold shape
   (sl12_w3_sl1_certs.v:56-70) with a local trial-division primality
   standing in for zz_primeb - a battery-side mirror, not the live
   gate; the rows are reading-level duplicates of face A's head-check
   family at this seat's sample points, not new supply.  A
   rate-overshoot control row shows the supply shape is not vacuous.
   Open shapes stay open: the tail premise of face A stays a premise,
   face B's pi-side carrier slot stays empty, face C's quality factor
   stays unsupplied.
   Liberation protocol: out-of-chain seat output, separate accounting
   from the receipt layer (LIBRE-1 item 7 swallowing reason: the
   three debts live on the wall / mu / certificate ledgers; a shared
   shape shell must not upgrade into a cross-ledger theorem).
   Label regime (LIBRE-1 four-label regime, annotated per section):
   [Program] -> the family shell sections; [Pilot · Reading-level]
   -> all battery rows.  [Conjecture] / [Intuition] -> not used in
   this file.
   Zero normality language (E-a anchor).  Zero claim inflation: the
   three live faces are cited with file:line and are not re-verified,
   re-imported, or upgraded here.
   Dependencies. Stdlib QArith/ZArith/Arith/Lia/Qpower +
     S02_CauchyComplete (the QleT'/QeqT Set-equality face shared by
     all three live shapes; closure copy /tmp/pr1_reverify).
   References. blackboard SET-REPO-MAP.md ch.15 LIBRE-1 item 7
     (three-supply-faces intuition and its prescribed next step);
     sl12_w3_sl1_certs.v:43-49/:56-70/:104-109/:188-193;
     sl1_phase_faces.v:77-90; sl2_anchor_carrier.v:68-83;
     Ln2Bridge.v:89/:676-677; CODEBASE-STATE.md:203 (GAP-R1-2:
     .vo present, decay supply body still not supplied); LIBRE2
     -VERDICTS :3835/:3880 (vacuum segment readings and open ticket).
   Constructivity. scan-clean: no Axiom, no postulated proof, no
     sorry, no vm_cast_no_check, no Reals; every conditional carries
     its premises as explicit arrows; open shapes are carried as Set
     definitions, never as claimed theorems; battery rows close by
     vm_compute on computable Q faces.
   Build. rocq compile -Q /tmp/pr1_reverify ""
     pi_norm_supply_gap_compare_face.v (under taskpolicy -c utility
     nice -n 10) ; rocqchk -o -Q /tmp/pr1_reverify ""
     pi_norm_supply_gap_compare_face. *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Qpower.
Require Import S02_CauchyComplete.

Open Scope Q_scope.

(* ===== Section 1. The common family shapes (statement faces, all
   Set-carried).  Label: [Program].  One vocabulary for the three
   live shapes: carrier W : nat -> Z, rate c : Q, start N : nat.
   geo_supply_face / pow_lower_face share the body on purpose: face
   A's premise (the window product dominating the rate on the tail)
   and its conclusion (the full carrier dominating the rate) are two
   instances of one shape - the debt is the unproven premise
   instance, not the shape.  decay_face is the mirror polarity
   (quality bounded BY the rate).  supply_escape_arrow is face B's
   generic arrow with the carrier slot abstract. ===== *)

Definition geo_supply_face (W : nat -> Z) (c : Q) (N : nat) : Set :=
  forall n : nat, (N <= n)%nat ->
    QleT' (Qpower c (Z.of_nat n)) (inject_Z (W n)).

Definition pow_lower_face (Phi : nat -> Z) (c : Q) (N : nat) : Set :=
  forall n : nat, (N <= n)%nat ->
    QleT' (Qpower c (Z.of_nat n)) (inject_Z (Phi n)).

Definition decay_face (T : nat -> Q) (crho : Q) : Set :=
  forall n : nat, QleT' (T n) (Qpower crho (Z.of_nat n)).

Definition supply_escape_arrow (Supply Escape : Set) : Set :=
  Supply -> Escape.

(* ===== Section 2. Shape-level arrows (premise-carrier, proven).
   Label: [Program].  2.1 Z-to-QleT' lift (mirror of
   sl12_w3_sl1_certs.v:43-49, proof route identical).  2.2
   window-to-carrier lifting: face A's reduction engine at family
   level.  2.3 geometric-rate monotonicity: face C's band-end-bridge
   helper at family level.  2.4 decay-face widening: the mirror
   family arrow. ===== *)

Lemma qleT'_of_Zle : forall a b : Z, (a <= b)%Z ->
  QleT' (inject_Z a) (inject_Z b).
Proof.
  intros a b Hab.
  apply Qle_to_QleT'.
  unfold Qle, inject_Z. cbn [Qnum Qden].
  rewrite !Z.mul_1_r. exact Hab.
Qed.

Lemma winprod_lift : forall (Wl Wc : nat -> Z) (c : Q) (N : nat),
  (forall n : nat, (N <= n)%nat -> (Wl n <= Wc n)%Z) ->
  geo_supply_face Wl c N ->
  pow_lower_face Wc c N.
Proof.
  intros Wl Wc c N Hcont Hsup n Hn.
  apply qleT'_trans with (inject_Z (Wl n)).
  - apply Hsup. exact Hn.
  - apply qleT'_of_Zle. apply Hcont. exact Hn.
Qed.

Lemma qpower_one : forall x : Q, Qpower x 1 == x.
Proof.
  intro x. unfold Qpower. cbn. reflexivity.
Qed.

Lemma qpow_pos_nonneg : forall (d : Q) (n : nat),
  (0 < d)%Q -> (0 <= Qpower d (Z.of_nat n))%Q.
Proof.
  intros d n Hd.
  assert (Hdne : ~ (d == 0)) by (intro Hdz; exact (Qlt_not_eq 0 d Hd (Qeq_sym d 0 Hdz))).
  assert (Hd0 : (0 <= d)%Q) by exact (Qlt_le_weak 0 d Hd).
  induction n as [|k IHk].
  - replace (Z.of_nat 0) with 0%Z by lia. cbn [Qpower]. unfold Qle.
    cbn [Qcompare Qnum Qden]. intros Hc. discriminate Hc.
  - replace (Z.of_nat (S k)) with (Z.of_nat k + 1)%Z by lia.
    rewrite Qpower_plus by exact Hdne.
    rewrite qpower_one.
    apply Qmult_le_0_compat; assumption.
Qed.

Lemma rate_mono : forall (c d : Q) (n : nat),
  (0 < c)%Q -> (c <= d)%Q ->
  (Qpower c (Z.of_nat n) <= Qpower d (Z.of_nat n))%Q.
Proof.
  intros c d n Hc0 Hcd.
  assert (Hdlt : (0 < d)%Q) by exact (Qlt_le_trans _ _ _ Hc0 Hcd).
  assert (Hcne : ~ (c == 0)) by (intro Hc; exact (Qlt_not_eq 0 c Hc0 (Qeq_sym c 0 Hc))).
  assert (Hdne : ~ (d == 0)) by (intro Hd; exact (Qlt_not_eq 0 d Hdlt (Qeq_sym d 0 Hd))).
  induction n as [|k IHk].
  - replace (Z.of_nat 0) with 0%Z by lia. cbn [Qpower]. apply Qle_refl.
  - replace (Z.of_nat (S k)) with (Z.of_nat k + 1)%Z by lia.
    rewrite (Qpower_plus c (Z.of_nat k) 1) by exact Hcne.
    rewrite (Qpower_plus d (Z.of_nat k) 1) by exact Hdne.
    rewrite !qpower_one.
    apply (Qle_trans _ (Qpower d (Z.of_nat k) * c)%Q).
    + apply Qmult_le_compat_r; [exact IHk | exact (Qlt_le_weak _ _ Hc0)].
    + rewrite <- (Qmult_comm c (Qpower d (Z.of_nat k))).
      rewrite <- (Qmult_comm d (Qpower d (Z.of_nat k))).
      apply Qmult_le_compat_r; [exact Hcd | exact (qpow_pos_nonneg d k Hdlt)].
Qed.

Lemma decay_face_widen : forall (T : nat -> Q) (c d : Q),
  (0 < c)%Q -> (c <= d)%Q ->
  decay_face T c ->
  decay_face T d.
Proof.
  intros T c d Hc0 Hcd HT n.
  apply qleT'_trans with (Qpower c (Z.of_nat n)).
  - apply HT.
  - apply Qle_to_QleT'. apply rate_mono; assumption.
Qed.

(* ===== Section 3. Battery-side window-product mirror (shape mirror
   of sl12_w3_sl1_certs.v:56-70).  Label: [Program] (definitions) +
   [Pilot · Reading-level] (rows).  The local primality is trial
   division over 1..p-2 - a battery-side stand-in for zz_primeb, not
   the live gate; the fold shape is the mirror target, and the rows
   below are this seat's own readings, distinct from the live head
   anchors. ===== *)

Fixpoint no_div_till (d p : nat) : bool :=
  match d with
  | O => true
  | S d' =>
      if Nat.eqb (Nat.modulo p (S (S d'))) 0 then false else no_div_till d' p
  end.

Definition primeb_loc (p : nat) : bool :=
  andb (Nat.ltb 1 p) (no_div_till (p - 2) p).

Definition win_gate_loc (n p : nat) : bool :=
  andb (primeb_loc p)
       (andb (Nat.ltb (3 * n) (2 * p)) (Nat.leb p (2 * n))).

Fixpoint winprodf_loc (n K : nat) : Z :=
  match K with
  | O => 1%Z
  | S K' =>
      if win_gate_loc n (S K')
      then winprodf_loc n K' * Z.of_nat (S K')
      else winprodf_loc n K'
  end.

Definition winprod_loc (n : nat) : Z := winprodf_loc n (2 * n).

Definition rate : Q := 34 # 25.

(* ===== Section 4. Machine battery rows (vm_compute).  Label:
   [Pilot · Reading-level].  4.1 window composition pins (exact
   products over the prime window (3n/2, 2n]; cross-checked by this
   seat's python3 -I battery before pinning).  4.2 supply-face
   instances at the sample points: rate domination holds row-wise.
   4.3 the control row: at rate 2 the supply shape fails at n = 15 -
   the shape is rate-sensitive, not vacuous.  4.4 rate-monotonicity
   instance (face C helper side).  No decay-face instance exists
   here: face C's quality factor is not supplied (GAP-R1-2), and the
   shell does not fabricate one. ===== *)

(* 4.1 window composition pins. *)
Lemma row_win_15 : QeqT (inject_Z (winprod_loc 15)) (667 # 1).
Proof. vm_compute. reflexivity. Qed.

Lemma row_win_20 : QeqT (inject_Z (winprod_loc 20)) (1147 # 1).
Proof. vm_compute. reflexivity. Qed.

Lemma row_win_30 : QeqT (inject_Z (winprod_loc 30)) (146969 # 1).
Proof. vm_compute. reflexivity. Qed.

Lemma row_win_60 : QeqT (inject_Z (winprod_loc 60))
                        (1329900201629 # 1).
Proof. vm_compute. reflexivity. Qed.

Lemma row_win_120 : QeqT (inject_Z (winprod_loc 120))
                          (35627966357284338077429717 # 1).
Proof. vm_compute. reflexivity. Qed.

(* 4.2 supply-face instances (rate domination at the sample points;
   the full tail face stays a premise of face A, not a row here). *)
Lemma row_supply_15 :
  QleT' (Qpower rate (Z.of_nat 15)) (inject_Z (winprod_loc 15)).
Proof. vm_compute. reflexivity. Qed.

Lemma row_supply_20 :
  QleT' (Qpower rate (Z.of_nat 20)) (inject_Z (winprod_loc 20)).
Proof. vm_compute. reflexivity. Qed.

Lemma row_supply_30 :
  QleT' (Qpower rate (Z.of_nat 30)) (inject_Z (winprod_loc 30)).
Proof. vm_compute. reflexivity. Qed.

Lemma row_supply_60 :
  QleT' (Qpower rate (Z.of_nat 60)) (inject_Z (winprod_loc 60)).
Proof. vm_compute. reflexivity. Qed.

Lemma row_supply_120 :
  QleT' (Qpower rate (Z.of_nat 120)) (inject_Z (winprod_loc 120)).
Proof. vm_compute. reflexivity. Qed.

(* 4.3 control row: the same window product does NOT dominate the
   rate 2 at n = 15 (32768 > 667). *)
Lemma row_ctrl_over :
  (Qle_bool (Qpower (2 # 1) (Z.of_nat 15))
            (inject_Z (winprod_loc 15))) = false.
Proof. vm_compute. reflexivity. Qed.

(* 4.4 rate-monotonicity instance (face C helper side, reading
   level): (1/4)^10 <= (1/2)^10. *)
Lemma row_rate_mono_inst :
  Qle_bool (Qpower (1 # 4) (Z.of_nat 10))
           (Qpower (1 # 2) (Z.of_nat 10)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ===== Section 5. Assumption audit.  Every shape-level arrow and
   every battery row is audited closed (Print Assumptions in the
   compile log). ===== *)

Print Assumptions qleT'_of_Zle.
Print Assumptions winprod_lift.
Print Assumptions qpower_one.
Print Assumptions qpow_pos_nonneg.
Print Assumptions rate_mono.
Print Assumptions decay_face_widen.
Print Assumptions row_win_15.
Print Assumptions row_win_20.
Print Assumptions row_win_30.
Print Assumptions row_win_60.
Print Assumptions row_win_120.
Print Assumptions row_supply_15.
Print Assumptions row_supply_20.
Print Assumptions row_supply_30.
Print Assumptions row_supply_60.
Print Assumptions row_supply_120.
Print Assumptions row_ctrl_over.
Print Assumptions row_rate_mono_inst.
