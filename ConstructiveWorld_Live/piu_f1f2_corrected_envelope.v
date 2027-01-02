(* ConstructiveWorld-Set -- F1/F2 corrected-envelope criterion faces
   (errata audit seat, wave-mu-075, batch SETCI-RSI-MU-075). References. The module's own batch receipts; no external anchor claimed here.
*)

(** * piu_f1f2_corrected_envelope: the corrected envelope criterion as exact
      integer and rational arithmetic.

    Mission.  Statement faces of the F1/F2 errata audit (battery
      s1/f1f2_audit_battery.py, counted shots md5
      632a66117e6d392a321c55ff9a7b1b07 x3 byte-identical; prereg
      s1/prereg-f1f2-audit.md A1-A3, live md5 at run time
      5730a1eb032f14b8425be444c922ecb2):
        - the corrected real-root quadratic face F = y^2 - 2 D y + N^2 pinned
          by szzb_family.tex :147 and both sweep preregs (batch-1 :41, batch-2
          4.2 item 4), against the stored bug face F = y^2 - 2 D y + N: the
          quantified shift lemma F_n2 = F_n1 + N*(N-1) and the instance
          separation at N = 5 (the ZZ2020 N), so the stored N-form envelopes
          are a provably different face;
        - the corrected ln-face assembly criterion shape: doubling the
          argument term (ln_face_corr k s = k*ln2L + 2*s) against the facet
          face that omits the factor (ln_face_facet k s = k*ln2L + s); the
          faces differ by s exactly, nonzero at s = 1/5 (the F1 factor-2
          criterion shape carried as opaque Q faces, no transcendental
          claim, no ln semantics);
        - the 48-row table with per-row N >= 2 and shift-constant faces,
          machine-read from the pinned batch-1/batch-2 receipts;
        - the 33-row stored-SURVIVOR-CERT core with the corrected-face
          (face D) verdict booleans: 32 survive, 1 row (29,1,70) flips to
          UNDECIDED (gate gmin_lo <= Lambda_hi on the corrected envelope),
          plus the 15 stored-UNDECIDED rows under face D (14 certify,
          (5,1,12) stays UNDECIDED).

    Scope honesty (E-a anchor).  This file proves integer and rational
      arithmetic faces only.  It claims NOTHING about mu, Lambda, S, s, ln,
      pi, or any irrationality exponent.  The verdict booleans are
      reading-level certificate data of the audit battery under the
      preregistered band criteria; the section-2 definitions are opaque Q
      carries with no transcendental semantics.  No Reals, no axiom, no
      承认式, no Hypothesis, no Section variable, no classical logic.

    Dependencies.  Stdlib [ZArith], [List], [QArith.QArith], [Lia].

    Constructivity.  Every theorem is unconditional: closed equations on
      [list Z], [Z], [Q] or [bool] decided by [vm_compute], and quantified
      lemmas proved by [ring]/[lia] with nonlinear atoms abstracted.

    Build.  coqc -native-compiler no -q -Q <Live> "" -Q s1 ""
      s1/piu_f1f2_corrected_envelope.v exits 0; the artifact starts with
      [436f7121 000160bc]. *)

From Stdlib Require Import ZArith List QArith.QArith Lia.
Import ListNotations.

(* ============================================================ *)
(*  Section 0.  Z helper (Z_scope opened explicitly: importing   *)
(*  QArith.QArith already opens Q_scope, so the Z lemma must     *)
(*  sit under an explicit Z_scope window).                       *)
(* ============================================================ *)

Local Open Scope Z_scope.

Lemma f_shift_pos_Z : forall N : Z, 2 <= N -> 0 < N * (N - 1).
Proof.
  intro N.
  intro HN.
  replace (N * (N - 1)) with ((N - 1) * (N - 1) + (N - 1)) by ring.
  assert (H1 : 0 <= (N - 1) * (N - 1)).
  {
    apply Z.mul_nonneg_nonneg; lia.
  }
  assert (H2 : 0 < N - 1) by lia.
  lia.
Qed.

(* ============================================================ *)
(*  Section 1.  Corrected real-root quadratic face (F = y^2-2Dy+N^2). *)
(* ============================================================ *)

Local Open Scope Q_scope.

Definition f_n1 (y D N : Q) : Q := y * y - 2 * D * y + N.
Definition f_n2 (y D N : Q) : Q := y * y - 2 * D * y + N * N.

Lemma f_n2_shift : forall y D N : Q, f_n2 y D N == f_n1 y D N + N * (N - 1).
Proof.
  intros y D N.
  unfold f_n2, f_n1.
  ring.
Qed.

Lemma f_n2_neq_f_n1_at_five_b :
  Qeq_bool (f_n2 0 0 5) (f_n1 0 0 5) = false.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma f_shift_pos_five_b : Qle_bool 1 (5 * (5 - 1)) = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(* ============================================================ *)
(*  Section 2.  Corrected ln-face assembly criterion (factor 2). *)
(* ============================================================ *)

Definition ln2L : Q :=
  (693147180559945309417232121458176568075500134360255254120680
   / 1000000000000000000000000000000000000000000000000000000000000)%Q.

Definition ln_face_corr (k s : Q) : Q := k * ln2L + 2 * s.
Definition ln_face_facet (k s : Q) : Q := k * ln2L + s.

Lemma ln_face_diff : forall k s : Q,
  ln_face_corr k s - ln_face_facet k s == s.
Proof.
  intros k s.
  unfold ln_face_corr, ln_face_facet.
  ring.
Qed.

Lemma ln_face_diff_nonzero_b :
  Qeq_bool (ln_face_corr 0 (1#5)) (ln_face_facet 0 (1#5)) = false.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma ln2L_positive_b : Qle_bool (1#2) ln2L = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(* ============================================================ *)
(*  Section 3.  The 48-row table: N >= 2 and shift constants.    *)
(* ============================================================ *)

Open Scope Z_scope.

Lemma r5_1_12_n_ge2 : 2 <= 145%Z.
Proof.
  lia.
Qed.

Lemma r5_1_12_shift_cst : 145%Z * (145%Z - 1) = 20880%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r5_7_4_n_ge2 : 2 <= 65%Z.
Proof.
  lia.
Qed.

Lemma r5_7_4_shift_cst : 65%Z * (65%Z - 1) = 4160%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r5_7_6_n_ge2 : 2 <= 85%Z.
Proof.
  lia.
Qed.

Lemma r5_7_6_shift_cst : 85%Z * (85%Z - 1) = 7140%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r13_7_30_n_ge2 : 2 <= 949%Z.
Proof.
  lia.
Qed.

Lemma r13_7_30_shift_cst : 949%Z * (949%Z - 1) = 899652%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r13_17_6_n_ge2 : 2 <= 325%Z.
Proof.
  lia.
Qed.

Lemma r13_17_6_shift_cst : 325%Z * (325%Z - 1) = 105300%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r13_17_20_n_ge2 : 2 <= 689%Z.
Proof.
  lia.
Qed.

Lemma r13_17_20_shift_cst : 689%Z * (689%Z - 1) = 474032%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r17_7_40_n_ge2 : 2 <= 1649%Z.
Proof.
  lia.
Qed.

Lemma r17_7_40_shift_cst : 1649%Z * (1649%Z - 1) = 2717552%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r17_23_10_n_ge2 : 2 <= 629%Z.
Proof.
  lia.
Qed.

Lemma r17_23_10_shift_cst : 629%Z * (629%Z - 1) = 395012%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r17_23_24_n_ge2 : 2 <= 1105%Z.
Proof.
  lia.
Qed.

Lemma r17_23_24_shift_cst : 1105%Z * (1105%Z - 1) = 1219920%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r25_17_56_n_ge2 : 2 <= 3425%Z.
Proof.
  lia.
Qed.

Lemma r25_17_56_shift_cst : 3425%Z * (3425%Z - 1) = 11727200%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r25_31_8_n_ge2 : 2 <= 1025%Z.
Proof.
  lia.
Qed.

Lemma r25_31_8_shift_cst : 1025%Z * (1025%Z - 1) = 1049600%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r25_31_42_n_ge2 : 2 <= 2725%Z.
Proof.
  lia.
Qed.

Lemma r25_31_42_shift_cst : 2725%Z * (2725%Z - 1) = 7422900%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r29_1_70_n_ge2 : 2 <= 4901%Z.
Proof.
  lia.
Qed.

Lemma r29_1_70_shift_cst : 4901%Z * (4901%Z - 1) = 24014900%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r29_41_28_n_ge2 : 2 <= 2465%Z.
Proof.
  lia.
Qed.

Lemma r29_41_28_shift_cst : 2465%Z * (2465%Z - 1) = 6073760%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r29_41_30_n_ge2 : 2 <= 2581%Z.
Proof.
  lia.
Qed.

Lemma r29_41_30_shift_cst : 2581%Z * (2581%Z - 1) = 6658980%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r37_23_84_n_ge2 : 2 <= 7585%Z.
Proof.
  lia.
Qed.

Lemma r37_23_84_shift_cst : 7585%Z * (7585%Z - 1) = 57524640%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r37_47_14_n_ge2 : 2 <= 2405%Z.
Proof.
  lia.
Qed.

Lemma r37_47_14_shift_cst : 2405%Z * (2405%Z - 1) = 5781620%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r37_47_60_n_ge2 : 2 <= 5809%Z.
Proof.
  lia.
Qed.

Lemma r37_47_60_shift_cst : 5809%Z * (5809%Z - 1) = 33738672%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r41_31_90_n_ge2 : 2 <= 9061%Z.
Proof.
  lia.
Qed.

Lemma r41_31_90_shift_cst : 9061%Z * (9061%Z - 1) = 82092660%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r41_49_10_n_ge2 : 2 <= 2501%Z.
Proof.
  lia.
Qed.

Lemma r41_49_10_shift_cst : 2501%Z * (2501%Z - 1) = 6252500%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r41_49_72_n_ge2 : 2 <= 7585%Z.
Proof.
  lia.
Qed.

Lemma r41_49_72_shift_cst : 7585%Z * (7585%Z - 1) = 57524640%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r53_17_126_n_ge2 : 2 <= 16165%Z.
Proof.
  lia.
Qed.

Lemma r53_17_126_shift_cst : 16165%Z * (16165%Z - 1) = 261291060%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r53_73_36_n_ge2 : 2 <= 6625%Z.
Proof.
  lia.
Qed.

Lemma r53_73_36_shift_cst : 6625%Z * (6625%Z - 1) = 43884000%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r53_73_70_n_ge2 : 2 <= 10229%Z.
Proof.
  lia.
Qed.

Lemma r53_73_70_shift_cst : 10229%Z * (10229%Z - 1) = 104622212%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r61_49_132_n_ge2 : 2 <= 19825%Z.
Proof.
  lia.
Qed.

Lemma r61_49_132_shift_cst : 19825%Z * (19825%Z - 1) = 393010800%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r61_71_12_n_ge2 : 2 <= 5185%Z.
Proof.
  lia.
Qed.

Lemma r61_71_12_shift_cst : 5185%Z * (5185%Z - 1) = 26879040%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r61_71_110_n_ge2 : 2 <= 17141%Z.
Proof.
  lia.
Qed.

Lemma r61_71_110_shift_cst : 17141%Z * (17141%Z - 1) = 293796740%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r65_23_154_n_ge2 : 2 <= 24245%Z.
Proof.
  lia.
Qed.

Lemma r65_23_154_shift_cst : 24245%Z * (24245%Z - 1) = 587795780%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r65_47_144_n_ge2 : 2 <= 22945%Z.
Proof.
  lia.
Qed.

Lemma r65_47_144_shift_cst : 22945%Z * (22945%Z - 1) = 526450080%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r65_79_18_n_ge2 : 2 <= 6565%Z.
Proof.
  lia.
Qed.

Lemma r65_79_18_shift_cst : 6565%Z * (6565%Z - 1) = 43092660%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r65_79_112_n_ge2 : 2 <= 18785%Z.
Proof.
  lia.
Qed.

Lemma r65_79_112_shift_cst : 18785%Z * (18785%Z - 1) = 352857440%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r65_89_42_n_ge2 : 2 <= 9685%Z.
Proof.
  lia.
Qed.

Lemma r65_89_42_shift_cst : 9685%Z * (9685%Z - 1) = 93789540%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r65_89_88_n_ge2 : 2 <= 15665%Z.
Proof.
  lia.
Qed.

Lemma r65_89_88_shift_cst : 15665%Z * (15665%Z - 1) = 245376560%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r73_7_176_n_ge2 : 2 <= 31025%Z.
Proof.
  lia.
Qed.

Lemma r73_7_176_shift_cst : 31025%Z * (31025%Z - 1) = 962519600%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r73_103_66_n_ge2 : 2 <= 14965%Z.
Proof.
  lia.
Qed.

Lemma r73_103_66_shift_cst : 14965%Z * (14965%Z - 1) = 223936260%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r73_103_80_n_ge2 : 2 <= 17009%Z.
Proof.
  lia.
Qed.

Lemma r73_103_80_shift_cst : 17009%Z * (17009%Z - 1) = 289289072%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r85_41_198_n_ge2 : 2 <= 40885%Z.
Proof.
  lia.
Qed.

Lemma r85_41_198_shift_cst : 40885%Z * (40885%Z - 1) = 1671542340%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r85_71_182_n_ge2 : 2 <= 38165%Z.
Proof.
  lia.
Qed.

Lemma r85_71_182_shift_cst : 38165%Z * (38165%Z - 1) = 1456529060%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r85_97_14_n_ge2 : 2 <= 9605%Z.
Proof.
  lia.
Qed.

Lemma r85_97_14_shift_cst : 9605%Z * (9605%Z - 1) = 92246420%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r85_97_156_n_ge2 : 2 <= 33745%Z.
Proof.
  lia.
Qed.

Lemma r85_97_156_shift_cst : 33745%Z * (33745%Z - 1) = 1138691280%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r85_113_44_n_ge2 : 2 <= 14705%Z.
Proof.
  lia.
Qed.

Lemma r85_113_44_shift_cst : 14705%Z * (14705%Z - 1) = 216222320%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r85_113_126_n_ge2 : 2 <= 28645%Z.
Proof.
  lia.
Qed.

Lemma r85_113_126_shift_cst : 28645%Z * (28645%Z - 1) = 820507380%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r89_41_208_n_ge2 : 2 <= 44945%Z.
Proof.
  lia.
Qed.

Lemma r89_41_208_shift_cst : 44945%Z * (44945%Z - 1) = 2020008080%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r89_119_48_n_ge2 : 2 <= 16465%Z.
Proof.
  lia.
Qed.

Lemma r89_119_48_shift_cst : 16465%Z * (16465%Z - 1) = 271079760%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r89_119_130_n_ge2 : 2 <= 31061%Z.
Proof.
  lia.
Qed.

Lemma r89_119_130_shift_cst : 31061%Z * (31061%Z - 1) = 964754660%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r97_7_234_n_ge2 : 2 <= 54805%Z.
Proof.
  lia.
Qed.

Lemma r97_7_234_shift_cst : 54805%Z * (54805%Z - 1) = 3003533220%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r97_137_90_n_ge2 : 2 <= 26869%Z.
Proof.
  lia.
Qed.

Lemma r97_137_90_shift_cst : 26869%Z * (26869%Z - 1) = 721916292%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma r97_137_104_n_ge2 : 2 <= 29585%Z.
Proof.
  lia.
Qed.

Lemma r97_137_104_shift_cst : 29585%Z * (29585%Z - 1) = 875242640%Z.
Proof.
  vm_compute.
  reflexivity.
Qed.

Definition all48_N : list Z := [
  145; 65; 85; 949; 325; 689; 1649; 629; 1105; 3425; 1025; 2725; 4901; 2465; 2581; 7585; 2405; 5809; 9061; 2501; 7585; 16165; 6625; 10229; 19825; 5185; 17141; 24245; 22945; 6565; 18785; 9685; 15665; 31025; 14965; 17009; 40885; 38165; 9605; 33745; 14705; 28645; 44945; 16465; 31061; 54805; 26869; 29585].

Theorem all48_N_len : length all48_N = 48%nat.
Proof.
  vm_compute.
  reflexivity.
Qed.

Definition all48_N_ge2_b : bool := forallb (fun x : Z => 2 <=? x) all48_N.

Theorem all48_N_ge2_b_true : all48_N_ge2_b = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

(* ============================================================ *)
(*  Section 4.  The 33-row core: stored survivors, face D.       *)
(* ============================================================ *)

Definition core33_rows : list (Z * Z * Z) := [
  (25%Z, 17%Z, 56%Z);
  (25%Z, 31%Z, 8%Z);
  (29%Z, 1%Z, 70%Z);
  (29%Z, 41%Z, 28%Z);
  (29%Z, 41%Z, 30%Z);
  (37%Z, 23%Z, 84%Z);
  (37%Z, 47%Z, 14%Z);
  (41%Z, 31%Z, 90%Z);
  (41%Z, 49%Z, 10%Z);
  (53%Z, 17%Z, 126%Z);
  (53%Z, 73%Z, 36%Z);
  (53%Z, 73%Z, 70%Z);
  (61%Z, 49%Z, 132%Z);
  (61%Z, 71%Z, 12%Z);
  (65%Z, 23%Z, 154%Z);
  (65%Z, 47%Z, 144%Z);
  (65%Z, 79%Z, 18%Z);
  (65%Z, 79%Z, 112%Z);
  (65%Z, 89%Z, 42%Z);
  (65%Z, 89%Z, 88%Z);
  (73%Z, 7%Z, 176%Z);
  (73%Z, 103%Z, 66%Z);
  (73%Z, 103%Z, 80%Z);
  (85%Z, 41%Z, 198%Z);
  (85%Z, 71%Z, 182%Z);
  (85%Z, 97%Z, 14%Z);
  (85%Z, 97%Z, 156%Z);
  (85%Z, 113%Z, 44%Z);
  (89%Z, 41%Z, 208%Z);
  (89%Z, 119%Z, 48%Z);
  (97%Z, 7%Z, 234%Z);
  (97%Z, 137%Z, 90%Z);
  (97%Z, 137%Z, 104%Z)].

Definition core33_survivor_D : list bool := [
  true;
  true;
  false;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true].

Theorem core33_rows_len : length core33_rows = 33%nat.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem core33_survivor_D_len : length core33_survivor_D = 33%nat.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem core33_still_survivor_count :
  length (filter (fun b : bool => b) core33_survivor_D) = 32%nat.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem core33_flip_count :
  length (filter (fun b : bool => negb b) core33_survivor_D) = 1%nat.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem flip_row_is_29_1_70 : nth 2 core33_rows (0%Z, 0%Z, 0%Z) = (29%Z, 1%Z, 70%Z).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem flip_row_verdict_D_false : nth 2 core33_survivor_D true = false.
Proof.
  vm_compute.
  reflexivity.
Qed.

(* ============================================================ *)
(*  Section 5.  The 15 stored-UNDECIDED rows under face D.       *)
(* ============================================================ *)

Definition und15_rows : list (Z * Z * Z) := [
  (5%Z, 1%Z, 12%Z);
  (5%Z, 7%Z, 4%Z);
  (5%Z, 7%Z, 6%Z);
  (13%Z, 7%Z, 30%Z);
  (13%Z, 17%Z, 6%Z);
  (13%Z, 17%Z, 20%Z);
  (17%Z, 7%Z, 40%Z);
  (17%Z, 23%Z, 10%Z);
  (17%Z, 23%Z, 24%Z);
  (25%Z, 31%Z, 42%Z);
  (37%Z, 47%Z, 60%Z);
  (41%Z, 49%Z, 72%Z);
  (61%Z, 71%Z, 110%Z);
  (85%Z, 113%Z, 126%Z);
  (89%Z, 119%Z, 130%Z)].

Definition und15_survivor_D : list bool := [
  false;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true;
  true].

Theorem und15_rows_len : length und15_rows = 15%nat.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem und15_survivor_count :
  length (filter (fun b : bool => b) und15_survivor_D) = 14%nat.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem und15_undecided_count :
  length (filter (fun b : bool => negb b) und15_survivor_D) = 1%nat.
Proof.
  vm_compute.
  reflexivity.
Qed.

(* Section end.  Zero axiom, zero 承认式, zero Hypothesis; every theorem
   above is closed under the global context (Print Assumptions driver). *)
