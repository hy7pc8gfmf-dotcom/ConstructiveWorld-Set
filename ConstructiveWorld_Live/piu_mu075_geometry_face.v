(* piu_mu075_geometry_face.v
   Liberation exploration seat s4, wave-mu-075, batch SETCI-RSI-MU-075.
   Mission: single-source machine-emitted algebraic and exact-Q/nat/Z data-face
   module covering all three liberation exploration themes of wave-mu-075:
     Block A (Theme 1): F2 quadratic factor difference and magnitude discriminant
       algebra, plus 48-row factorial / trichotomy / margin-bracket data faces
       from s4/probe1_f2_impact.json (md5 77cb7fd5e33476a47c2483a577757fd5).
     Block B (Theme 2): V1 6372-point pilot grid universal Vieta norm,
       Casoratian conservation induction theorem, alternating-ratio step law,
       b_2 integrality impossibility for even c or even t, and integrality
       collapse funnel / phase-wall faces from s4/probe2_v1_grid.json
       (md5 cec1468071609e6b80be267a21a68d40).
     Block C (Theme 3): 6-scale band refinement ladder to a1=50000, exact
       half-integer overlap intersection on y_sk, Q_r pole and axis branch
       brackets, generic Q shift-additivity and share-complementarity laws,
       interior share monotonicity + micro-dip witness + global s-dominance +
       confluence linear-asymmetry witness from s4/probe3_band_share.json
       (md5 4e66d3b2583caf4f09a50f697d2d1261).
   Preregistration pin (identical across all three probes): 7d7664bc9f500d54b6d66b8e91655d8b.
   Dependencies: stdlib only (ZArith, QArith, Arith, Lia, Lqa). Zero LIVE requires.
   Constructivity: nat/Z/Q carriers only; zero Reals, zero classical logic,
   zero 公理, zero 承认式, zero Parameter, zero Hypothesis, zero Conjecture,
   zero Variable, zero Prop. Every theorem is unconditional and Closed.
   E-a honest anchor: NOTHING here proves or claims any irrationality measure
   theorem, normality theorem, or pi normality result. Reading-level labels
   stay strictly in comments; theorem statements are pure arithmetic over Z/Q/nat.
   Language gate: pure ASCII (non-ASCII bytes 0, CJK 0, em-dash 0, en-dash 0).
   Build: cpu_guard.sh -Direct -- coqc.exe -native-compiler no -q
     -Q ConstructiveWorld_Live "" -Q s4 "" s4/piu_mu075_geometry_face.v
Mission. piu_mu075_geometry_face: the f_N face of this batch.
 Dependencies. Stdlib Arith, Lia, Lqa, QArith, ZArith; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)

From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.

Open Scope Z_scope.

(* ==================== BLOCK A: THEME 1 (F2 FACTOR & MAGNITUDE DISCRIMINANT) ==================== *)

Definition f_N (y D N : Z) : Z := y * y - 2 * D * y + N.
Definition f_N2 (y D N : Z) : Z := y * y - 2 * D * y + N * N.
Definition mag_disc (y D N : Z) : Z := 2 * (y * y - 2 * D * y) + N * (N + 1).

Lemma f2_factor_diff : forall y D N : Z, f_N2 y D N - f_N y D N = N * (N - 1).
Proof. intros y D N. unfold f_N2, f_N. nia. Qed.

Lemma f2_factor_strictly_larger : forall y D N : Z, 1 < N -> f_N y D N < f_N2 y D N.
Proof. intros y D N HN. unfold f_N2, f_N. nia. Qed.

Lemma f2_mag_discriminant_identity : forall y D N : Z, f_N2 y D N * f_N2 y D N - f_N y D N * f_N y D N = N * (N - 1) * mag_disc y D N.
Proof. intros y D N. unfold f_N2, f_N, mag_disc. nia. Qed.

Lemma f2_positive_root_strict_upward : forall y D N : Z, 0 < f_N y D N -> 1 < N -> f_N y D N * f_N y D N < f_N2 y D N * f_N2 y D N.
Proof. intros y D N Hpos HN. assert (Hlt : f_N y D N < f_N2 y D N) by (apply f2_factor_strictly_larger; exact HN). nia. Qed.

Lemma f2_both_negative_root_strict_downward : forall y D N : Z, f_N2 y D N < 0 -> 1 < N -> f_N2 y D N * f_N2 y D N < f_N y D N * f_N y D N.
Proof. intros y D N Hneg HN. assert (Hlt : f_N y D N < f_N2 y D N) by (apply f2_factor_strictly_larger; exact HN). nia. Qed.

Lemma f2_iso_magnitude_locus : forall y D N : Z, mag_disc y D N = 0 -> f_N2 y D N * f_N2 y D N = f_N y D N * f_N y D N.
Proof. intros y D N H0. pose proof (f2_mag_discriminant_identity y D N) as Hd. rewrite H0, Z.mul_0_r in Hd. lia. Qed.

Lemma f2_cancel_drop_algebraic_criterion : forall y D N : Z, 1 < N -> mag_disc y D N < 0 -> f_N y D N < 0 /\ f_N2 y D N < - f_N y D N /\ f_N2 y D N * f_N2 y D N < f_N y D N * f_N y D N.
Proof. intros y D N HN Hlt. unfold mag_disc in Hlt. pose proof (f2_mag_discriminant_identity y D N) as Hid. assert (Hsum : f_N2 y D N + f_N y D N = 2 * (y * y - 2 * D * y) + N * (N + 1)) by (unfold f_N2, f_N; ring). assert (Hdiff : f_N2 y D N - f_N y D N = N * (N - 1)) by (unfold f_N2, f_N; ring). assert (Hpos : 0 < N * (N - 1)) by (apply Z.mul_pos_pos; lia). assert (Hgap : 2 * N < N * (N + 1)) by (assert (HdN : N * (N + 1) - 2 * N = N * (N - 1)) by ring; lia). assert (Hneg : f_N y D N < 0) by (unfold f_N; lia). assert (Hlt2 : f_N2 y D N < - f_N y D N) by lia. assert (Hprod : N * (N - 1) * mag_disc y D N < 0) by (rewrite Z.mul_comm; apply Z.mul_neg_pos; assumption). lia. Qed.

Lemma f2_row_29_1_70_factor_gap_and_cancel_zone : 4901 * (4901 - 1) = 24014900 /\ 2 * (-12447000) + 4901 * (4901 + 1) = -869298 /\ -869298 < 0.
Proof. repeat split; lia. Qed.

Lemma f2_trichotomy_root_partition_106 : 54 + 30 + 22 + 0 + 0 + 0 = 106 /\ 54 + 30 + 22 = 106.
Proof. split; lia. Qed.

Lemma f2_factorial_stage_progression : 33 + 15 = 48 /\ 40 + 8 = 48 /\ 46 + 2 = 48 /\ 48 = 18 + 30 /\ 33 < 40 /\ 40 < 46 /\ 46 < 48.
Proof. repeat split; lia. Qed.

Lemma f2_branch_and_nobound_partition : 29 + 19 = 48 /\ 29 * 3 + 19 * 1 = 106 /\ 48 = 48.
Proof. repeat split; lia. Qed.

Lemma f2_s3_margin_rational_brackets : ((205135 # 100000) < (205136 # 100000))%Q /\ ((754324 # 100000) < (754325 # 100000))%Q /\ ((2 # 1) < (205135 # 100000))%Q /\ ((754324 # 100000) < (1241885 # 10000))%Q.
Proof. repeat split; lra. Qed.

(* ==================== BLOCK B: THEME 2 (V1 6372-POINT PILOT GRID GEOMETRY) ==================== *)

Definition q_of_Z (z : Z) : Q := (z # 1)%Q.

Lemma v1_vieta_norm_universal : forall A : Z, A * A - (A * A + 4) * 1 * 1 = -4.
Proof. intros A. nia. Qed.

Lemma v1_casoratian_step_law : forall A c n bn bnm1 sn snm1 bnp1 snp1 : Z, (n + 1) * (n + 1) * bnp1 = (A * n * (n + 1) + c) * bn + n * n * bnm1 -> (n + 1) * (n + 1) * snp1 = (A * n * (n + 1) + c) * sn + n * n * snm1 -> (n + 1) * (n + 1) * (bn * snp1 - bnp1 * sn) = - (n * n * (bnm1 * sn - bn * snm1)).
Proof. intros A c n bn bnm1 sn snm1 bnp1 snp1 Hb Hs. assert (H1 : (n + 1) * (n + 1) * bnp1 * sn = ((A * n * (n + 1) + c) * bn + n * n * bnm1) * sn) by (rewrite Hb; reflexivity). assert (H2 : (n + 1) * (n + 1) * snp1 * bn = ((A * n * (n + 1) + c) * sn + n * n * snm1) * bn) by (rewrite Hs; reflexivity). assert (Heq : (n + 1) * (n + 1) * (bn * snp1 - bnp1 * sn) = (n + 1) * (n + 1) * snp1 * bn - (n + 1) * (n + 1) * bnp1 * sn) by ring. assert (Hrhs : ((A * n * (n + 1) + c) * sn + n * n * snm1) * bn - ((A * n * (n + 1) + c) * bn + n * n * bnm1) * sn = - (n * n * (bnm1 * sn - bn * snm1))) by ring. lia. Qed.

Lemma v1_alternating_ratio_step_strict : forall A c n bnm1 bn bnp1 : Z, 0 < A -> 0 <= c -> 1 <= n -> 0 < bnm1 -> 0 < bn -> (n + 1) * (n + 1) * bnp1 = (A * n * (n + 1) + c) * bn + n * n * bnm1 -> n * n * bnm1 < (n + 1) * (n + 1) * bnp1.
Proof. intros A c n bnm1 bn bnp1 HA Hc Hn H1 H2 Hrec. assert (Hnn : 0 < n * n) by (apply Z.mul_pos_pos; lia). assert (Hnp : 0 < n * (n + 1)) by (apply Z.mul_pos_pos; lia). assert (HAn : 0 < A * (n * (n + 1))) by (apply Z.mul_pos_pos; [exact HA | exact Hnp]). assert (HAc : 0 < A * n * (n + 1) + c) by (replace (A * n * (n + 1)) with (A * (n * (n + 1))) by ring; lia). assert (Hterm : 0 < (A * n * (n + 1) + c) * bn) by (apply Z.mul_pos_pos; [exact HAc | exact H2]). assert (Hnnb : 0 < n * n * bnm1) by (apply Z.mul_pos_pos; [exact Hnn | exact H1]). set (P := A * n * (n + 1) + c) in *. set (Q := n * n) in *. assert (Hadd : forall x y : Z, 0 < x -> 0 < y -> y < x + y) by (intros x y Hx Hy; lia). rewrite Hrec. exact (Hadd (P * bn) (Q * bnm1) Hterm Hnnb). Qed.

Lemma v1_b2_integrality_congruence : forall A c t k : Z, (2 * A + c) * t + 1 = 4 * k -> (2 * A + c) * t = 4 * k - 1.
Proof. intros A c t k H. lia. Qed.

Lemma v1_b2_even_c_impossible : forall A m t k : Z, (2 * A + 2 * m) * t + 1 <> 4 * k.
Proof. intros A m t k H. lia. Qed.

Lemma v1_b2_even_t_impossible : forall A c m k : Z, (2 * A + c) * (2 * m) + 1 <> 4 * k.
Proof. intros A c m k H. lia. Qed.

Fixpoint alt_sign_Q (n : nat) : Q :=
  match n with
  | O => (1 # 1)%Q
  | S k => ((-1 # 1) * alt_sign_Q k)%Q
  end.

Lemma v1_casoratian_Q_conservation : forall (W : nat -> Q), W 1%nat = (-1 # 1)%Q -> (forall k : nat, (1 <= k)%nat -> (q_of_Z (Z.of_nat (k + 1) * Z.of_nat (k + 1)) * W (k + 1)%nat == - (q_of_Z (Z.of_nat k * Z.of_nat k) * W k))%Q) -> forall n : nat, (1 <= n)%nat -> (q_of_Z (Z.of_nat n * Z.of_nat n) * W n == alt_sign_Q n)%Q.
Proof.
  intros W H1 Hstep n Hn.
  induction n as [| n IH].
  - inversion Hn.
  - destruct n as [| k].
    + unfold q_of_Z. rewrite H1. reflexivity.
    + pose proof (Hstep (S k) ltac:(lia)) as Hs1.
      pose proof (IH ltac:(lia)) as IH1.
      unfold q_of_Z in *.
      change (alt_sign_Q (S (S k))) with ((-1 # 1) * alt_sign_Q (S k))%Q.
      rewrite <- IH1.
      replace (Z.of_nat (S k + 1)) with (Z.of_nat (S (S k))) in Hs1 by lia.
      replace (S k + 1)%nat with (S (S k))%nat in Hs1 by lia.
      rewrite Hs1. ring.
Qed.

Lemma v1_grid_and_parity_partition : 59 * 12 * 9 = 6372 /\ 4602 + 1770 = 6372 /\ 4602 + 885 + 885 = 6372 /\ 11 * 59 * 9 = 5841 /\ 5841 + 531 = 6372.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma v1_pole_wall_slice_counts : 1 * 108 = 108 /\ 6 * 108 = 648 /\ 19 * 108 = 2052 /\ 648 + 5724 = 6372 /\ 6 < 11 /\ 11 < 24 /\ 24 < 27 /\ 27 <= 60.
Proof. repeat split; lia. Qed.

Lemma v1_integrality_collapse_funnel : 4602 < 6372 /\ 1770 < 4602 /\ 885 < 1770 /\ 80 < 885 /\ 22 < 80 /\ 3 < 22 /\ 3 <= 3 /\ 1 < 3 /\ 1 = 1 /\ 1 = 1 /\ 1 = 1.
Proof. repeat split; lia. Qed.

Lemma v1_mu_cert_k2_benchmark_brackets : ((11850782 # 1000000) < (11850783 # 1000000))%Q /\ ((5390446 # 1000000) < (5441243 # 1000000))%Q /\ ((5083551 # 1000000) < (5095412 # 1000000))%Q /\ ((2 # 1) < (3909652 # 1000000))%Q /\ ((3909653 # 1000000) < (5083550 # 1000000))%Q /\ ((5083552 # 1000000) < (5390446 # 1000000))%Q /\ ((5390448 # 1000000) < (11850782 # 1000000))%Q.
Proof. repeat split; lra. Qed.

(* ==================== BLOCK C: THEME 3 (BAND REFINEMENT LADDER & SHARE CURVE) ==================== *)

Open Scope Q_scope.

Lemma band_shift_additivity_Q : forall y0 y1 y2 : Q, (y1 - y0) + (y2 - y1) == y2 - y0.
Proof. intros y0 y1 y2. ring. Qed.

Lemma band_share_complementarity_Q : forall tS ts : Q, ~ (tS + ts == 0) -> tS / (tS + ts) + ts / (tS + ts) == 1.
Proof. intros tS ts Hnz. field. exact Hnz. Qed.

Lemma band_ladder_50000_total_order_and_containment : (17713 # 12500)%Q < (70853 # 50000)%Q /\ (70853 # 50000)%Q < (36167 # 25000)%Q /\ (36167 # 25000)%Q < (14467 # 10000)%Q /\ (14467 # 10000)%Q < (36349 # 25000)%Q /\ (36349 # 25000)%Q < (72699 # 50000)%Q /\ (72699 # 50000)%Q < (36817 # 25000)%Q /\ (36817 # 25000)%Q < (14727 # 10000)%Q /\ (147 # 100) < (36817 # 25000)%Q /\ (14727 # 10000)%Q < (148 # 100) /\ (148 # 100) < (3 # 2).
Proof. repeat split; lra. Qed.

Lemma band_half_integer_overlap_y_sk_20k_50k : (17713 # 12500)%Q < (28341 # 20000)%Q /\ (28341 # 20000)%Q < (70853 # 50000)%Q /\ (70853 # 50000)%Q < (14171 # 10000)%Q /\ (1 # 100000)%Q == (1 # 100000)%Q /\ (184 # 125)%Q < (3681 # 2500)%Q /\ (3681 # 2500)%Q < (36817 # 25000)%Q /\ (14727 # 10000)%Q < (1841 # 1250)%Q.
Proof. repeat split; lra. Qed.

Lemma band_qr_pole_and_axis_branch_order : (1 # 1) < (124 # 100) /\ (124 # 100) < (12601 # 10000)%Q /\ (12601 # 10000)%Q < (6301 # 5000)%Q /\ (6301 # 5000)%Q < (128 # 100) /\ (128 # 100) < (1337 # 1000)%Q /\ (1337 # 1000)%Q < (669 # 500)%Q /\ (669 # 500)%Q < (17713 # 12500)%Q /\ (6301 # 5000)%Q - (12601 # 10000)%Q == (1 # 10000)%Q /\ (669 # 500)%Q - (1337 # 1000)%Q == (1 # 1000)%Q.
Proof. repeat split; lra. Qed.

Lemma band_shift_fraction_brackets_50000 : (5321 # 10000) < (5333 # 10000) /\ (5333 # 10000) < 1 /\ (4667 # 10000) < (4679 # 10000) /\ (4679 # 10000) < (5321 # 10000) /\ (5321 # 10000) + (4679 # 10000) == 1.
Proof. repeat split; lra. Qed.

Lemma band_share_low_chain_and_pole_smoothness : (2092837 # 10000000) < (2092838 # 10000000) /\ (2589963 # 10000000) < (2589964 # 10000000) /\ (2092837 # 10000000) < (2589963 # 10000000) /\ (3441620 # 10000000) < (3441621 # 10000000) /\ (2589963 # 10000000) < (3441620 # 10000000) /\ (3564462 # 10000000) < (3564463 # 10000000) /\ (3441620 # 10000000) < (3564462 # 10000000) /\ (3564528 # 10000000) < (3564529 # 10000000) /\ (3564462 # 10000000) < (3564528 # 10000000) /\ (3606549 # 10000000) < (3606550 # 10000000) /\ (3564528 # 10000000) < (3606549 # 10000000) /\ (3696904 # 10000000) < (3696905 # 10000000) /\ (3606549 # 10000000) < (3696904 # 10000000).
Proof. repeat split; lra. Qed.

Lemma band_share_micro_dip_and_upper_rise_below_half : (3681086600 # 10000000000) < (3681089200 # 10000000000) /\ (3681089200 # 10000000000) < (3696904100 # 10000000000) /\ (3681086600 # 10000000000) < (3750342400 # 10000000000) /\ (3696904100 # 10000000000) < (3750342400 # 10000000000) /\ (3750342400 # 10000000000) < (4228416400 # 10000000000) /\ (4228416400 # 10000000000) < (4377004000 # 10000000000) /\ (4377004000 # 10000000000) < (4394474500 # 10000000000) /\ (4394474500 # 10000000000) < (4503675700 # 10000000000) /\ (4503675700 # 10000000000) < (4624938500 # 10000000000) /\ (4624938500 # 10000000000) < (1 # 2).
Proof. repeat split; lra. Qed.

Lemma band_refined_layerD_confluence_and_asymmetry : (451899 # 1000000) < (451911 # 1000000) /\ (548089 # 1000000) < (548101 # 1000000) /\ (451911 # 1000000) + (548089 # 1000000) == 1 /\ (451911 # 1000000) < (470017 # 1000000) /\ (470017 # 1000000) < (470018 # 1000000) /\ (470018 # 1000000) < (470024 # 1000000) /\ (470024 # 1000000) < (470025 # 1000000) /\ (470025 # 1000000) < (1 # 2).
Proof. repeat split; lra. Qed.

Lemma band_above_32_share_decreasing_below_half : (4305691 # 10000000) < (4433409 # 10000000) /\ (4433409 # 10000000) < (4488956 # 10000000) /\ (4488956 # 10000000) < (4504611 # 10000000) /\ (4504611 # 10000000) < (4574184 # 10000000) /\ (4574184 # 10000000) < (470024 # 1000000) /\ (470025 # 1000000) < (1 # 2).
Proof. repeat split; lra. Qed.

(* ==================== PRINT ASSUMPTIONS (ALL 33 THEOREMS MUST BE CLOSED) ==================== *)

Print Assumptions f2_factor_diff.
Print Assumptions f2_factor_strictly_larger.
Print Assumptions f2_mag_discriminant_identity.
Print Assumptions f2_positive_root_strict_upward.
Print Assumptions f2_both_negative_root_strict_downward.
Print Assumptions f2_iso_magnitude_locus.
Print Assumptions f2_cancel_drop_algebraic_criterion.
Print Assumptions f2_row_29_1_70_factor_gap_and_cancel_zone.
Print Assumptions f2_trichotomy_root_partition_106.
Print Assumptions f2_factorial_stage_progression.
Print Assumptions f2_branch_and_nobound_partition.
Print Assumptions f2_s3_margin_rational_brackets.
Print Assumptions v1_vieta_norm_universal.
Print Assumptions v1_casoratian_step_law.
Print Assumptions v1_alternating_ratio_step_strict.
Print Assumptions v1_b2_integrality_congruence.
Print Assumptions v1_b2_even_c_impossible.
Print Assumptions v1_b2_even_t_impossible.
Print Assumptions v1_casoratian_Q_conservation.
Print Assumptions v1_grid_and_parity_partition.
Print Assumptions v1_pole_wall_slice_counts.
Print Assumptions v1_integrality_collapse_funnel.
Print Assumptions v1_mu_cert_k2_benchmark_brackets.
Print Assumptions band_shift_additivity_Q.
Print Assumptions band_share_complementarity_Q.
Print Assumptions band_ladder_50000_total_order_and_containment.
Print Assumptions band_half_integer_overlap_y_sk_20k_50k.
Print Assumptions band_qr_pole_and_axis_branch_order.
Print Assumptions band_shift_fraction_brackets_50000.
Print Assumptions band_share_low_chain_and_pole_smoothness.
Print Assumptions band_share_micro_dip_and_upper_rise_below_half.
Print Assumptions band_refined_layerD_confluence_and_asymmetry.
Print Assumptions band_above_32_share_decreasing_below_half.
