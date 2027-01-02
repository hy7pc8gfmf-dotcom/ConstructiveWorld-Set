(* ===================================================================== *)
(* ConstructiveWorld-Set - W8/LT2: pi_norm_lock_tb2_sigmaeff_upper_face  *)
(* T-LOCK8-B2 escape-row upper bound, statement face, premise-carrier.   *)
(* ===================================================================== *)

(** * pi_norm_lock_tb2_sigmaeff_upper_face: the LOCK-GAP-2 sigma_eff row
      upper bound statement face (premise-carrier).

    Mission.  The T-LOCK8-B2 statement face of the integer-lock route
      (LOCK-8 draft, GAP-[LOCK]-2, the main ticket): on the total row
      carrier [planb4_g1_A / planb4_g1_B] (planb4_g1_ab_def.v:72/:74,
      the Qnum numerators of the ZZ2020 assembly), the escape-row upper
      bound at the door-B compressed threshold

        sigma_eff = sigma - tau/100  (exact:  11.594860880475048...,
        10-dp recorded face 11.5948608805)

      is carried as an explicit premise over the recorded N3_eff cap
      21439.80, and its base-2 reading is DERIVED as the exact nat-slot
      ceiling face: rows <= (2143980/100)^n imply rows <= 2^(15*n),
      the verbatim Hcoef conjunct shape of piu_mu_criterion.v:164-167
      at slot sigma := 15 (the ceiling of the log2 reading
      log2(21439.80) = 14.388004 of the cap).

    ADJUST corrections carried from the W8 scout verdict (all three
      verified in this sandbox before minting):

    (1) Absent-anchor discipline.  The ticket's cited "band capture
      generaln closed" anchors zz_lock_generaln_core.v,
      zz_lock_bandsplit.v, zz_slotb_skeleton.v are ABSENT from this
      shore: 0 hits in /tmp/pr1_reverify (450 files), the whole
      prbatch-20270101 tree, and machine-wide Spotlight; they exist
      only in the un-landed Windows sandbox (LOCK execution volume
      :103-110).  NO Require is issued for them; their forall-n
      capture content (volume :14, zz_slotb_skeleton.v:154/:171 /
      zz_lock_generaln_core.v:320/:327 upstream also only
      Hypothesis-carried) enters HERE as the explicit premise
      [ltb2_escrow_upper_premise].  piu_zz_constants.v was likewise
      absent from /tmp/pr1_reverify and is copied from
      prbatch-20270101/aligned-base/ConstructiveWorld-Set-24fe891d.../
      ConstructiveWorld_Live/ (pure Stdlib, compiles clean RC=0 here).

    (2) No overlap with the landed corridor algebra.  The generic Q
      corridor identity (corridor_num_id: sb-(m-1)*tb == tb*(mu-m),
      piu_mu_corridor_algebra.v:102, R1363, PR #134; corr_identity,
      piu_corr_single_source.v:50, R1367, PR #135; landed at main tip
      440d2a9b) is NOT re-proven here; both files are also absent from
      this sandbox closure (0 hits) hence neither required nor
      duplicated.  This module anchors the T-LOCK8-B2 escape-row upper
      bound premise carrier plus the piu_zz_constants.v:73/:77/:108/
      :110 instantiation faces sigma_eff / N3_eff <= 21439.80 /
      mu_eff 12-dp band - content the corridor files do not carry.

    (3) Base e/2 caliber discipline (the dimension trap).  piu_zz_
      constants.v:73/:77 carry sigma, tau as NATS (Q decimals); the
      criterion machinery (piu_mu_criterion.v:145 piu_mu_epos, Hcoef
      :164-167) consumes 2-POWER (bits) slots with nat exponents, per
      its header :15-17 (the e^(sigma*n) as 2^(sigma*n) discretization).  Plugging the
      nats value 11.5948608805 into a 2-power would give a per-row
      base 2^11.5948608805 = 3093.15... (float reading) strictly below
      the 2^14 = 16384 bit floor of the true row base N3 = 21851.6914
      (piu_zz_constants.v:108; log2 N3 = 14.41546): a mismatched fake
      bound.  The three honest readings are distinguished here:
        - row base, exact:        (2143980 # 100)^n  (the cap face);
        - row exponent, bits:     log2(21439.80) = 14.388004, carried
          exactly by the bracket 2^14 <= cap <= 2^15 (machine faces
          [ltb2_cap_bits_lower]/[ltb2_cap_bits_upper]); the 6-dp
          display value 14.388004 is pinned inside that bracket
          ([ltb2_rowexp_ge_14]/[ltb2_rowexp_le_15]);
        - criterion-level conversion through the piu_zzc_ln2 rational
          bracket (piu_zz_constants.v:102): sigma/ln2 = 16.75530157,
          tau/ln2 = 2.74532818, sigma_eff/ln2 = 16.7278483 - machine
          band faces [ltb2_sigma_bits_band]/[ltb2_tau_bits_band]/
          [ltb2_sigmaeff_bits_band]; the last is the CRITERION-level
          conversion and is NOT the row exponent (14.388004) - the
          difference is the Lambda offset in sigma = S + Lambda
          (piu_zz_constants.v:132-133).

    Honest gap ledger.  Machine faces (vm_compute, zzId boolean
      carriers): all Section 2/3/4/5 pins and bands, exact because
      they are pure Q arithmetic on the anchored constants.  Premise-
      carried (NOT claimed): the forall-n escape-row supply itself
      (SL4 survey "strict linear decay x reduced-denominator growth";
      the SL4 landing shapes are planb4_sl4_skeleton.v:64
      [planb4_sl4_delta] and :78 [planb4_sl4_delta_nz], the latter
      being GAP-[LOCK]-3, the sibling ticket); the
      sigma + tau = ln(N3/|N1|) identity (LOCK-5 S12 reading: exact-Q
      left side pinned by [ltb2_sigtau_pin], the ln right side is
      real-level, float check diff 0.0 at double precision, NOT a Q
      face).  Derived (proven here, mechanical): the nat-ceiling
      criterion-feed face [ltb2_b2_natceiling].  The
      mu <= 7.093205334137 ticket reading is the 12-dp TRUNCATION
      display of mu_eff = 7.0932053341370017...: the provable exact
      faces are the two-sided 12-dp band
      7093205334137/10^12 < mu_eff < 7093205334138/10^12; the strict
      "mu_eff <= 7093205334137/10^12" claim is FALSE (machine-refuted;
      see the negative control _neg sibling, which fails to compile
      exactly at this face).

    Dependencies.  piu_zz_constants (Q constant faces + zzId boolean
      carriers, pure Stdlib); planb4_g1_ab_def (total row carrier);
      planb4_sl4_skeleton (SL4 statement faces the supply rides on);
      piu_mu_criterion (criterion carriers piu_mu_QleT / piu_mu_ZleT /
      piu_mu_and2 / piu_mu_epos).  No module outside this closure is
      required.

    References.  LOCK-整数锁格机理执行卷.md :480-482 (door-B arithmetic:
      Delta mu >= 0.01 <=> sigma_eff <= 11.5948608805 <=> N3^eff <=
      21439.80 <=> R <= 727796.94), :487-492 (T-LOCK8-B2 statement),
      :501/:527-528 (GAP-[LOCK]-2 ticket rows), :512-513 (target
      reading mu <= 7.093205334137, Delta mu = 0.01); ZZ2020
      arXiv:1912.06345v2 (sigma, tau, N3, absN1 faces); G26
      arXiv:2609.37459v2 (closed-form law skeleton).

    Constructivity.  Machine faces are Set-carried through the zzId
      boolean identity faces of piu_zz_constants, each closed by one
      vm_compute step; derivation faces ride the piu_mu_* inductive
      Set carriers with explicit Prop premises; no Axiom, Parameter,
      Hypothesis command, or Admitted anywhere; definitions
      transparent.

    Build.  coqc -native-compiler no -q -Q . ""
      pi_norm_lock_tb2_sigmaeff_upper_face.v  (Rocq 9.3.0, magic
      436f7121 000160bc, single lane under taskpolicy -c utility). *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lia.

Require Import piu_zz_constants.
Require Import planb4_g1_ab_def.
Require Import planb4_sl4_skeleton.
Require Import piu_mu_criterion.

Open Scope Q_scope.

(* ================================================================== *)
(* Section 1. Local power face and bridge lemmas.                     *)
(* ================================================================== *)

(* the transparent nat-indexed power on Q (definitional on the head   *)
(* constructor; avoids Stdlib Qpower lemma gaps).                     *)
Fixpoint ltb2_qpow (x : Q) (n : nat) : Q :=
  match n with
  | O => (1 # 1)
  | S m => x * ltb2_qpow x m
  end.

(* inject_Z is multiplicative (definitional, Leibniz). *)
Lemma ltb2_Qmult_inject : forall a b : Z, inject_Z a * inject_Z b = inject_Z (a * b)%Z.
Proof. intros a b. reflexivity. Qed.

(* powers of an inject_Z base stay inject_Z (Leibniz). *)
Lemma ltb2_qpow_inject_Z : forall (a : Z) (n : nat),
  ltb2_qpow (inject_Z a) n = inject_Z (a ^ Z.of_nat n)%Z.
Proof.
  intros a n. induction n as [|m IH].
  - reflexivity.
  - cbn [ltb2_qpow]. rewrite IH, ltb2_Qmult_inject. f_equal.
    rewrite Nat2Z.inj_succ. symmetry. apply Z.pow_succ_r. lia.
Qed.

(* the door-B bits-reading bridge: (2^15)^n = 2^(15*n), i.e. the      *)
(* qpow at base 2^15 IS the criterion's epos at slot 15*n.            *)
Lemma ltb2_qpow_epos15 : forall n : nat,
  ltb2_qpow (inject_Z (2 ^ 15)%Z) n = inject_Z (2 ^ Z.of_nat (15 * n))%Z.
Proof.
  intros n. rewrite ltb2_qpow_inject_Z. f_equal.
  rewrite <- Z.pow_mul_r by lia. f_equal.
  rewrite Nat2Z.inj_mul. reflexivity.
Qed.

(* monotone powers on the positive domain. *)
Lemma ltb2_qpow_nonneg : forall (x : Q) (n : nat), (0 <= x)%Q -> (0 <= ltb2_qpow x n)%Q.
Proof.
  intros x n Hx. induction n as [|m IH].
  - cbn [ltb2_qpow]. unfold Qle. cbn [Qnum Qden]. lia.
  - cbn [ltb2_qpow]. apply Qmult_le_0_compat; assumption.
Qed.

Lemma ltb2_qpow_mono : forall (x y : Q) (n : nat), (0 <= x)%Q -> (x <= y)%Q ->
  (ltb2_qpow x n <= ltb2_qpow y n)%Q.
Proof.
  intros x y n Hx0 Hxy. induction n as [|m IH].
  - cbn [ltb2_qpow]. apply Qle_refl.
  - cbn [ltb2_qpow].
    assert (Hy0 : (0 <= y)%Q) by (apply (Qle_trans 0 x y Hx0 Hxy)).
    apply (Qle_trans _ (y * ltb2_qpow x m)%Q).
    + apply (Qmult_le_compat_r x y (ltb2_qpow x m) Hxy).
      apply (ltb2_qpow_nonneg x m Hx0).
    + rewrite (Qmult_comm y (ltb2_qpow x m)), (Qmult_comm y (ltb2_qpow y m)).
      apply (Qmult_le_compat_r (ltb2_qpow x m) (ltb2_qpow y m) y IH).
      exact Hy0.
Qed.

(* Z extraction: inject_Z reflects Q order. *)
Lemma ltb2_Qle_inject_Z : forall x y : Z, (inject_Z x <= inject_Z y)%Q -> (x <= y)%Z.
Proof.
  intros x y H. unfold Qle, inject_Z, Qnum, Qden in H. cbn in H. lia.
Qed.

(* ================================================================== *)
(* Section 2. Anchor pins at piu_zz_constants.v:73/:77/:102/:108/:110 *)
(*             (machine faces, zzId boolean carriers).                *)
(* ================================================================== *)

(* N3 = 21851.69139621956 is the door-B row base itself (volume :480: *)
(* "N3^eff <= 21439.80 (N3 down 1.885%)"), taken at the :108 literal. *)
Lemma ltb2_N3_pin : zzQeqT piu_zzc_N3 (2185169139621956 # 100000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_absN1_pin : zzQeqT piu_zzc_absN1 (29458495928116876 # 1000000000000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_ln2_pin : zzQeqT piu_zzc_ln2 (6931471805599453 # 10000000000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

(* decimal display bands of the nats faces (10-dp truncations). *)
Lemma ltb2_sigma_band :
  zzQband (Qabs (piu_zzc_sigma - (116138900453 # 10000000000))) (0 # 1) (1 # 10000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_tau_band :
  zzQband (Qabs (piu_zzc_tau - (19029164856 # 10000000000))) (0 # 1) (1 # 10000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_N3_band :
  zzQband (Qabs (piu_zzc_N3 - (2185169 # 100))) (0 # 1) (1 # 100).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_absN1_band :
  zzQband (Qabs (piu_zzc_absN1 - (294585 # 10000000))) (0 # 1) (1 # 10000000).
Proof. vm_compute. exact zz_id_refl. Qed.

(* the N3/absN1 pin pair adjacency: the exact-Q left side of the      *)
(* LOCK-5 S12 identity sigma + tau = ln(N3/|N1|).  The ln side is     *)
(* real-level: float reading 13.51680653093103, diff 0.0 at double    *)
(* precision against sigma+tau - a READING, not a Q face.             *)
Lemma ltb2_sigtau_pin :
  zzQband (Qabs (piu_zzc_sigma + piu_zzc_tau - (1351680653093103 # 100000000000000)))
          (0 # 1) (1 # 100000000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ================================================================== *)
(* Section 3. The sigma_eff row: door-B backbone (exact) and mu band. *)
(* ================================================================== *)

(* door-B exact form: sigma_eff = sigma - tau/100 (Delta mu = 1/100). *)
Definition ltb2_sigma_eff : Q := piu_zzc_sigma - piu_zzc_tau / (100 # 1).

(* the recorded 10-dp face 11.5948608805 is the ROUNDING of the exact *)
(* value 11.594860880475048... (diff 2.495e-11).                      *)
Lemma ltb2_sigmaeff_lt_display : zzQltT ltb2_sigma_eff (115948608805 # 10000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_sigmaeff_display_band :
  zzQband (Qabs (ltb2_sigma_eff - (115948608805 # 10000000000))) (0 # 1) (1 # 10000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

(* Delta mu = (sigma - sigma_eff)/tau = 1/100 EXACTLY (the door-B     *)
(* backbone; volume :480 "Delta mu >= 0.01").                         *)
Lemma ltb2_delta_mu_exact :
  zzQeqT ((piu_zzc_sigma - ltb2_sigma_eff) / piu_zzc_tau) (1 # 100).
Proof. vm_compute. exact zz_id_refl. Qed.

(* mu_eff = 1 + sigma_eff/tau: the compressed criterion input.        *)
Definition ltb2_mu_eff : Q := (1 # 1) + ltb2_sigma_eff / piu_zzc_tau.

(* the two-sided 12-dp band [7.093205334137, 7.093205334138): the     *)
(* honest exact face behind the ticket reading "mu <= 7.093205334137" *)
(* (that reading is the 12-dp truncation display of mu_eff =          *)
(* 7.0932053341370017...; the strict <= face would be FALSE).         *)
Lemma ltb2_mueff_lower_pin : zzQltT (7093205334137 # 1000000000000) ltb2_mu_eff.
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_mueff_upper_pin : zzQltT ltb2_mu_eff (7093205334138 # 1000000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

(* mu_eff = mu_223 - 1/100 exactly (anchors :126/:129/:130 too).      *)
Lemma ltb2_mueff_is_mu223_shift :
  zzQeqT ltb2_mu_eff (piu_zzc_mu_223 - (1 # 100)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ================================================================== *)
(* Section 4. N3_eff cap faces (the recorded door-B threshold).       *)
(* ================================================================== *)

(* the recorded door-B cap: N3^eff <= 21439.80 (volume :480-481).     *)
Definition ltb2_N3_eff_cap : Q := (2143980 # 100).

(* the improvement direction: the cap sits strictly below the current *)
(* row base piu_zzc_N3 = 21851.69139621956.                           *)
Lemma ltb2_cap_below_rowbase : zzQltT ltb2_N3_eff_cap piu_zzc_N3.
Proof. vm_compute. exact zz_id_refl. Qed.

(* exact margin 411.89139621956. *)
Lemma ltb2_cap_margin :
  zzQeqT (piu_zzc_N3 - ltb2_N3_eff_cap) (41189139621956 # 100000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

(* relative shrink 0.018849405693...: the volume's "N3 down 1.885%"   *)
(* reading band.                                                      *)
Lemma ltb2_cap_shrink_band :
  zzQband (Qabs ((piu_zzc_N3 - ltb2_N3_eff_cap) / piu_zzc_N3 - (188494 # 10000000)))
          (0 # 1) (1 # 1000000).
Proof. vm_compute. exact zz_id_refl. Qed.

(* the bits bracket of the cap: 2^14 = 16384 <= 21439.80 <= 32768 =   *)
(* 2^15 - the exact content of the row-exponent reading log2(cap) =   *)
(* 14.388004 bits/row (real-level display; the strict interval pins   *)
(* the nat ceiling at 15).                                            *)
Lemma ltb2_cap_bits_lower : zzQleT (16384 # 1) ltb2_N3_eff_cap.
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_cap_bits_upper : zzQleT ltb2_N3_eff_cap (32768 # 1).
Proof. vm_compute. exact zz_id_refl. Qed.

(* R = N3/|N1| at the cap: exact 727796.8315937... (volume :481       *)
(* reading "R <= 727796.94" - display-level agreement).               *)
Lemma ltb2_R_eff_pin :
  zzQband (Qabs (ltb2_N3_eff_cap / piu_zzc_absN1 - (72779683 # 100)))
          (0 # 1) (1 # 100).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_R_eff_lt_727797 : zzQltT (ltb2_N3_eff_cap / piu_zzc_absN1) (727797 # 1).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ================================================================== *)
(* Section 5. Caliber discipline: ln2-bracket conversions and the     *)
(*             dimension-trap exhibition (all machine).               *)
(* ================================================================== *)

(* criterion-level conversions through the piu_zzc_ln2 rational       *)
(* bracket (:102): sigma/ln2 = 16.75530157, tau/ln2 = 2.74532818      *)
(* (the piu_mu_criterion.v:145 caliber).                              *)
Lemma ltb2_sigma_bits_band :
  zzQband (Qabs (piu_zzc_sigma / piu_zzc_ln2 - (1675530157 # 100000000)))
          (0 # 1) (1 # 100000000).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_tau_bits_band :
  zzQband (Qabs (piu_zzc_tau / piu_zzc_ln2 - (2745328177 # 1000000000)))
          (0 # 1) (1 # 1000000000).
Proof. vm_compute. exact zz_id_refl. Qed.

(* sigma_eff/ln2 = 16.7278483 is the CRITERION-level conversion of    *)
(* the compressed sigma slot - it is NOT the escape-row exponent      *)
(* (log2(cap) = 14.388004).                                           *)
Lemma ltb2_sigmaeff_bits_band :
  zzQband (Qabs (ltb2_sigma_eff / piu_zzc_ln2 - (167278483 # 10000000)))
          (0 # 1) (1 # 100000000).
Proof. vm_compute. exact zz_id_refl. Qed.

(* the row-exponent reading face: 14.388004 bits/row is the 6-dp      *)
(* display of log2(21439.80); exact content = the Section 4 bits      *)
(* bracket.  The display value is pinned strictly inside the bracket. *)
Definition ltb2_rowexp_display : Q := (14388004 # 1000000).

Lemma ltb2_rowexp_ge_14 : zzQleT (14 # 1) ltb2_rowexp_display.
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_rowexp_le_15 : zzQleT ltb2_rowexp_display (15 # 1).
Proof. vm_compute. exact zz_id_refl. Qed.

(* dimension-trap exhibition: the nats value 11.5948608805 sits       *)
(* strictly below the integer bit floor 12 of the bracket, and        *)
(* 2^12 = 4096 < 2^14 = 16384 <= cap.  So plugging the nats sigma_eff *)
(* into a 2-power yields a per-row base below 4096, hence strictly    *)
(* below the true row base cap^n (real-level monotonicity of 2^x is   *)
(* the documented glue; every Q-side pin here is machine).  The fake  *)
(* bound 2^(11.5948608805*n) would read 3093.15...^n (float reading;  *)
(* the display pin below carries that reading against the cap).       *)
Lemma ltb2_trap_nats_lt_12 : zzQltT (115948608805 # 10000000000) (12 # 1).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_trap_2pow12_below_bracket : zzQltT (4096 # 1) (16384 # 1).
Proof. vm_compute. exact zz_id_refl. Qed.

Lemma ltb2_trap_fake_below_cap : zzQltT (309315 # 100) ltb2_N3_eff_cap.
Proof. vm_compute. exact zz_id_refl. Qed.

(* ================================================================== *)
(* Section 6. T-LOCK8-B2 statement face: the premise carrier and the  *)
(*             nat-ceiling criterion-feed derivation.                 *)
(* ================================================================== *)

(* The B2 premise shape (SL4 survey supply: strict linear decay x    *)
(* reduced-denominator growth, volume :492): on the TOTAL row        *)
(* carrier planb4_g1_A/planb4_g1_B (planb4_g1_ab_def.v:72/:74), every *)
(* row is bounded by the recorded cap base (21439.80)^n.  This is     *)
(* what the ABSENT zz_lock_generaln_core.v:320/:327 /                 *)
(* zz_slotb_skeleton.v:154/:171 band-capture faces would supply       *)
(* (upstream also only Hypothesis-carried, volume :14); absent from   *)
(* this shore (0 hits, ADJUST (1)), it is carried HERE as an explicit *)
(* premise - the premise-carrier face of the ticket.  NOT claimed.    *)
Definition ltb2_escrow_upper_premise : Set :=
  forall n : nat, piu_mu_and2
    (piu_mu_QleT (inject_Z (Z.abs (planb4_g1_A n))) (ltb2_qpow ltb2_N3_eff_cap n))
    (piu_mu_QleT (inject_Z (Z.abs (planb4_g1_B n))) (ltb2_qpow ltb2_N3_eff_cap n)).

(* the cap-base literal inequalities consumed by the derivation       *)
(* (machine via the Qle/compare unfold; probe-verified).              *)
Lemma ltb2_cap_nonneg : (0 <= ltb2_N3_eff_cap)%Q.
Proof. unfold Qle, ltb2_N3_eff_cap, inject_Z. cbn [Qnum Qden Z.pow]. lia. Qed.

Lemma ltb2_cap_le_2e15 : (ltb2_N3_eff_cap <= inject_Z (2 ^ 15))%Q.
Proof. unfold Qle, ltb2_N3_eff_cap, inject_Z. cbn [Qnum Qden Z.pow]. lia. Qed.

(* The T-LOCK8-B2 nat-ceiling derivation (proven, mechanical): the    *)
(* cap-base premise collapses to the verbatim Hcoef conjunct shape of *)
(* piu_mu_criterion.v:164-167 at the bits slot sigma := 15 (the nat   *)
(* ceiling of log2(cap) = 14.388004 via the Section 4 bracket).       *)
(* This is the base-2 caliber made exact: NO nats value ever enters a *)
(* 2-power slot (Section 5 trap).                                     *)
Theorem ltb2_b2_natceiling : forall n : nat,
  ltb2_escrow_upper_premise ->
  piu_mu_and2
    (piu_mu_ZleT (Z.abs (planb4_g1_A n)) (2 ^ Z.of_nat (15 * n))%Z)
    (piu_mu_ZleT (Z.abs (planb4_g1_B n)) (2 ^ Z.of_nat (15 * n))%Z).
Proof.
  intros n Hp. destruct (Hp n) as [HA HB].
  destruct HA as [HA]. destruct HB as [HB].
  split.
  - apply piu_mu_ZleT_i. apply ltb2_Qle_inject_Z.
    rewrite <- (ltb2_qpow_epos15 n).
    apply (Qle_trans _ (ltb2_qpow ltb2_N3_eff_cap n)).
    + exact HA.
    + apply (ltb2_qpow_mono ltb2_N3_eff_cap (inject_Z (2 ^ 15)%Z) n).
      * exact ltb2_cap_nonneg.
      * exact ltb2_cap_le_2e15.
  - apply piu_mu_ZleT_i. apply ltb2_Qle_inject_Z.
    rewrite <- (ltb2_qpow_epos15 n).
    apply (Qle_trans _ (ltb2_qpow ltb2_N3_eff_cap n)).
    + exact HB.
    + apply (ltb2_qpow_mono ltb2_N3_eff_cap (inject_Z (2 ^ 15)%Z) n).
      * exact ltb2_cap_nonneg.
      * exact ltb2_cap_le_2e15.
Qed.

(* composition face: the derived Hcoef shape meets the criterion at   *)
(* slot 15 - the GAP-8 total assembly consumes it through             *)
(* piu_mu_criterion.v:164-167 (Hcoef).  Statement-level Check only;   *)
(* the assembly itself is GAP-[LOCK]-8, a later ticket.  The SL4      *)
(* supply-line shapes (:64/:78/:92) are the premise sources.          *)
Check (ltb2_b2_natceiling).
Check (planb4_sl4_delta : nat -> Z).
Check (planb4_sl4_delta_nz : Set).
Check (planb4_sl4_bgrowth : Set).

(* ================================================================== *)
(* Section 7. Assumption audit: one Check + one Print Assumptions     *)
(*             per named face (all must read Closed under the         *)
(*             global context, matching coqchk Axioms: none).         *)
(* ================================================================== *)

Check ltb2_qpow.
Check ltb2_Qmult_inject.
Check ltb2_qpow_inject_Z.
Check ltb2_qpow_epos15.
Check ltb2_qpow_nonneg.
Check ltb2_qpow_mono.
Check ltb2_Qle_inject_Z.
Check ltb2_N3_pin.
Check ltb2_absN1_pin.
Check ltb2_ln2_pin.
Check ltb2_sigma_band.
Check ltb2_tau_band.
Check ltb2_N3_band.
Check ltb2_absN1_band.
Check ltb2_sigtau_pin.
Check ltb2_sigma_eff.
Check ltb2_sigmaeff_lt_display.
Check ltb2_sigmaeff_display_band.
Check ltb2_delta_mu_exact.
Check ltb2_mu_eff.
Check ltb2_mueff_lower_pin.
Check ltb2_mueff_upper_pin.
Check ltb2_mueff_is_mu223_shift.
Check ltb2_N3_eff_cap.
Check ltb2_cap_below_rowbase.
Check ltb2_cap_margin.
Check ltb2_cap_shrink_band.
Check ltb2_cap_bits_lower.
Check ltb2_cap_bits_upper.
Check ltb2_R_eff_pin.
Check ltb2_R_eff_lt_727797.
Check ltb2_sigma_bits_band.
Check ltb2_tau_bits_band.
Check ltb2_sigmaeff_bits_band.
Check ltb2_rowexp_display.
Check ltb2_rowexp_ge_14.
Check ltb2_rowexp_le_15.
Check ltb2_trap_nats_lt_12.
Check ltb2_trap_2pow12_below_bracket.
Check ltb2_trap_fake_below_cap.
Check ltb2_cap_nonneg.
Check ltb2_cap_le_2e15.
Check ltb2_escrow_upper_premise.
Check ltb2_b2_natceiling.

Print Assumptions ltb2_qpow.
Print Assumptions ltb2_Qmult_inject.
Print Assumptions ltb2_qpow_inject_Z.
Print Assumptions ltb2_qpow_epos15.
Print Assumptions ltb2_qpow_nonneg.
Print Assumptions ltb2_qpow_mono.
Print Assumptions ltb2_Qle_inject_Z.
Print Assumptions ltb2_N3_pin.
Print Assumptions ltb2_absN1_pin.
Print Assumptions ltb2_ln2_pin.
Print Assumptions ltb2_sigma_band.
Print Assumptions ltb2_tau_band.
Print Assumptions ltb2_N3_band.
Print Assumptions ltb2_absN1_band.
Print Assumptions ltb2_sigtau_pin.
Print Assumptions ltb2_sigma_eff.
Print Assumptions ltb2_sigmaeff_lt_display.
Print Assumptions ltb2_sigmaeff_display_band.
Print Assumptions ltb2_delta_mu_exact.
Print Assumptions ltb2_mu_eff.
Print Assumptions ltb2_mueff_lower_pin.
Print Assumptions ltb2_mueff_upper_pin.
Print Assumptions ltb2_mueff_is_mu223_shift.
Print Assumptions ltb2_N3_eff_cap.
Print Assumptions ltb2_cap_below_rowbase.
Print Assumptions ltb2_cap_margin.
Print Assumptions ltb2_cap_shrink_band.
Print Assumptions ltb2_cap_bits_lower.
Print Assumptions ltb2_cap_bits_upper.
Print Assumptions ltb2_R_eff_pin.
Print Assumptions ltb2_R_eff_lt_727797.
Print Assumptions ltb2_sigma_bits_band.
Print Assumptions ltb2_tau_bits_band.
Print Assumptions ltb2_sigmaeff_bits_band.
Print Assumptions ltb2_rowexp_display.
Print Assumptions ltb2_rowexp_ge_14.
Print Assumptions ltb2_rowexp_le_15.
Print Assumptions ltb2_trap_nats_lt_12.
Print Assumptions ltb2_trap_2pow12_below_bracket.
Print Assumptions ltb2_trap_fake_below_cap.
Print Assumptions ltb2_cap_nonneg.
Print Assumptions ltb2_cap_le_2e15.
Print Assumptions ltb2_escrow_upper_premise.
Print Assumptions ltb2_b2_natceiling.
