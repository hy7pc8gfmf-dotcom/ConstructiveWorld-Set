(* Mission. Ranking reading battery face of the Salikhov-family C/alpha
   column sweep (LIBRE-1 item 6 self-prescribed next step "Salikhov
   family re-scan with a C/alpha column", pilot reading level).  Three
   families carry in-blackboard (sigma,tau) readings: ZZ2020 (SZZB
   family point (2,2,3) on (P,w)=(5,1+2i)), zeta(3) Apery, zeta(2)
   Apery-like.  The C/alpha column (attractor distance: smaller is
   nearer the mu=2 attractor) is machine-ranked at reading level:
   ZZ 0.1623 < zeta(2) 0.8312 < zeta(3) 0.8509, monotone across all
   machine route variants (python -I battery, JSON-cross-asserted).
   Battery pins: Q-face decimal literals of the mu_cert readings and
   the ZZ sigma_bits/tau_bits certified pair; the C/alpha readings as
   exact-Q inversions of the pinned mu on the symmetric-point
   certificate curve (1 - r) * mu = 2; decimal literal pins of the
   script column cross-checked by tolerance rows; the monotone order
   and strictness rows; the ZZ non-symmetric departure row; and the
   work-order literal form degeneracy.  The work-order literal column
   formula (mu - 1) - sigma/tau vanishes identically whenever
   mu = 1 + sigma/tau (the certificate-face definition itself), so the
   ranking face rests on the two non-degenerate machine forms: the
   direct Lambda/S row (ZZ2020, python battery) and the symmetric-point
   inversion rows (zeta families).  All rows close by vm_compute on
   computable Q faces; no claim beyond the rows is frozen.
   Liberation protocol: out-of-chain seat output, separate accounting
   from the receipt layer; open shapes stay open.
   Label regime (LIBRE-1 four-label regime, annotated per section):
   [Pilot · Reading-level] -> all sections.  The two general Q lemmas
   are premise-carrier conditional arrows over the certificate-face
   algebra, not claims about any family; the monotone-in-mu shape is
   carried as a statement-only definition (open, not proven here) with
   its instances pinned by rows.  [Conjecture] / [Program] /
   [Intuition] -> not used in this file.
   Zero normality language (E-a anchor).  Zero claim inflation: cited
   values keep their blackboard sources and none is upgraded; the
   C/alpha column is a reading face over cited readings.
   Dependencies. Stdlib QArith/ZArith/Bool/Lia only (no closure-library
     imports; the anchors are blackboard citations, not tree objects).
   References. blackboard SET-REPO-MAP.md ch.15 LIBRE-1 item 6 (C/alpha
     ranking program; samples ZZ 0.1623149503 / zeta3 0.8509 /
     zeta2 0.8315); LIBRE3-VERDICTS :2171 (mu_cert readings and ZZ2020
     sigma'/tau'/C readings), :2186 (debt-ratio samples), :3032-3045
     (V3/V4/V5 family-point machine rows: Lambda(2,2,3), sigma_bits,
     tau_bits, Salikhov (3,3,5), Bai); LIBRE2-VERDICTS :3670-3684
     (zeta(2)/zeta(3) characteristic roots and ZOO bookkeeping);
     CODEBASE-STATE.md:49 (mu ladder, cited).
   Constructivity. scan-clean: no Axiom, no postulated proof, no
     sorry, no vm_cast_no_check, no Reals; conditional propositions
     carry their premises as explicit arrows (premise-carrier form);
     the open shape is carried as a Prop definition, never as a claimed
     theorem; every battery row closes by vm_compute on computable
     faces.
   Build. rocq compile -Q /tmp/pr1_reverify ""
     pi_norm_calpha_ranking_face.v (under taskpolicy -c utility
     nice -n 10) ; rocqchk -o -Q /tmp/pr1_reverify ""
     pi_norm_calpha_ranking_face. *)

From Stdlib Require Import QArith ZArith Bool Lia.

Open Scope Q_scope.

(* ===== Section 1. Cited reading pins (Q decimal literals, data face).
   Label: [Pilot · Reading-level].  mu pins: LIBRE3:2171 (zeta rows,
   full-precision printouts), item-2 machine face (ZZ).  ZZ2020
   sigma_bits/tau_bits: LIBRE3:3035/:3036 (V3 machine rows; certified
   tau = sigma/(mu-1), DIVE:43).  Lambda(2,2,3): LIBRE3:3032 (V3;
   congruent to the frozen clearing constant C at 6.9e-32).  ca_zz is
   the item-6 cited literal; the script battery reproduces it at
   5.5e-12 (machine, python -I).  The zeta C/alpha literals are the
   script column values at 7 digits; their exact-Q inversions from the
   pinned mu agree to <= 3.2e-8 (tolerance rows below).  The ZZ2020
   direct C/alpha route C/Lambda over alpha = ln N3 stays in the
   python battery (ln is not a Q face); its pinned literal is the
   cited sample itself. ===== *)

Definition mu_zz : Q := 7103205334137 # 1000000000000.
Definition mu_zeta2 : Q := 118507821911 # 10000000000.
Definition mu_zeta3 : Q := 134178202334 # 10000000000.
Definition mu_z3_zoo : Q := 134174 # 10000.
Definition lambda_zz : Q := 16218564383653017194 # 10000000000000000000.
Definition sigma_zz_bits : Q := 16755301573828802 # 1000000000000000.
Definition tau_zz_bits : Q := 27453281770009488 # 10000000000000000.
Definition ca_zz : Q := 1623149503 # 10000000000.
Definition ca_z2_lit : Q := 8312348 # 10000000.
Definition ca_z3_lit : Q := 8509445 # 10000000.
Definition zoo_aC_z2 : Q := 63557 # 10000.
Definition zoo_bC_z2 : Q := 5856 # 10000.

(* ===== Section 2. C/alpha reading faces (exact-Q derivations from the
   pins).  Label: [Pilot · Reading-level].  ca_sym_* are the
   symmetric-point inversion values 1 - 2/mu: exact C/alpha readings
   for the zeta families (both sit on the symmetric point: zeta(3)
   lambda+|lambda-| = 1, zeta(2) Vieta product -1, LIBRE2:3670/:3682),
   and for ZZ2020 only the symmetric-EQUIVALENT value (ZZ sits off the
   symmetric point, rho = |N1|/N3 = 1.3481e-6, LIBRE3:3037 - pinned by
   the departure rows below).  ca_zeta2_zoo is the ZOO bookkeeping
   route (alpha+C, beta-C) = (6.3557, 0.5856) bits, LIBRE2:3673. ===== *)

Definition qabs (x : Q) : Q := if Qle_bool 0 x then x else Qopp x.

Definition ca_zeta2_exact : Q := 1 - 2 / mu_zeta2.
Definition ca_zeta3_exact : Q := 1 - 2 / mu_zeta3.
Definition ca_sym_zz : Q := 1 - 2 / mu_zz.
Definition ca_zeta2_zoo : Q := (zoo_aC_z2 - zoo_bC_z2) / (zoo_aC_z2 + zoo_bC_z2).
Definition ca_zeta3_zoo : Q := 1 - 2 / mu_z3_zoo.

(* ===== Section 3. Conditional core (premise-carrier form) and the
   open shape.  Label: [Pilot · Reading-level].  (a) inversion arrow:
   on a symmetric family point the certificate face reads
   mu = 2/(1 - r) with r = C/alpha; in multiplied form the premise
   (1 - r) * mu = 2 with mu nonzero forces r = 1 - 2/mu.  The premises
   travel as explicit arrows; no family is claimed to satisfy them
   here (the zeta instances are pinned by rows in Section 4).
   (b) work-order literal form: the ask's literal column formula
   (mu - 1) - sigma/tau vanishes identically whenever
   mu = 1 + sigma/tau - which is the certificate-face definition
   itself; recorded as a proven conditional arrow so the degeneracy is
   a formal fact, not a side remark.  (c) ca_sym_mono_stmt: the
   monotone-in-mu shape of the inversion, carried as a statement-only
   definition (open, NOT proven in this file); its three instances on
   the pinned mu literals are machine rows below. ===== *)

Lemma ca_sym_inversion : forall r mu : Q,
  (1 - r) * mu == 2 -> ~ mu == 0 -> r == 1 - 2 / mu.
Proof.
  intros r mu H Hmu.
  assert (Hid2 : r * mu == mu - (mu - r * mu)) by ring.
  assert (Hid : mu - r * mu == (1 - r) * mu) by ring.
  assert (Hrm : r * mu == mu - 2).
  { rewrite Hid2. rewrite Hid. rewrite H. reflexivity. }
  rewrite <- (Qdiv_mult_l r mu Hmu).
  rewrite Hrm.
  unfold Qdiv.
  rewrite <- (Qmult_inv_r mu Hmu) at 1.
  ring.
Qed.

Lemma ca_workorder_form_degenerate : forall sigma tau mu : Q,
  mu - 1 == sigma / tau -> mu - 1 - sigma / tau == 0.
Proof.
  intros sigma tau mu H. rewrite H. ring.
Qed.

Definition ca_sym_mono_stmt : Prop :=
  forall mu1 mu2 : Q, 0 < mu1 -> mu1 <= mu2 -> (1 - 2 / mu1) <= (1 - 2 / mu2).

(* ===== Section 4. Machine battery rows (vm_compute).  Label:
   [Pilot · Reading-level].  4.1 symmetric-point curve instances;
   4.2 the ranking face: monotone order ZZ < zeta(2) < zeta(3) with
   strictness; 4.3 mu_cert order consistency rows; 4.4 the monotone
   instances of the open shape; 4.5 the ZZ non-symmetric departure
   rows; 4.6 the work-order degeneracy instance (ZZ certified pair,
   tolerance row); 4.7 route-consistency and cited-literal tolerance
   rows.  Tolerances are chosen with 1-2 digits of headroom over the
   script battery gaps (calpha_battery.json, python -I). ===== *)

(* 4.1 symmetric-point curve instances: each pinned inversion value r
   satisfies (1 - r) * mu = 2 exactly on the pinned mu literals. *)
Lemma row_curve_z2 : Qeq_bool ((1 - ca_zeta2_exact) * mu_zeta2) 2 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_curve_z3 : Qeq_bool ((1 - ca_zeta3_exact) * mu_zeta3) 2 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_curve_zzsym : Qeq_bool ((1 - ca_sym_zz) * mu_zz) 2 = true.
Proof. vm_compute. reflexivity. Qed.

(* 4.2 the ranking face (the deliverable order). *)
Lemma row_rank_1 : Qle_bool ca_zz ca_zeta2_exact = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_rank_2 : Qle_bool ca_zeta2_exact ca_zeta3_exact = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_rank_1_neq : Qeq_bool ca_zz ca_zeta2_exact = false.
Proof. vm_compute. reflexivity. Qed.

Lemma row_rank_2_neq : Qeq_bool ca_zeta2_exact ca_zeta3_exact = false.
Proof. vm_compute. reflexivity. Qed.

(* 4.3 mu_cert order consistency (same order as the C/alpha ranking). *)
Lemma row_mu_order_1 : Qle_bool mu_zz mu_zeta2 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_mu_order_2 : Qle_bool mu_zeta2 mu_zeta3 = true.
Proof. vm_compute. reflexivity. Qed.

(* 4.4 instances of the open monotone shape (statement-only above). *)
Lemma row_mono_inst_1 : Qle_bool ca_sym_zz ca_zeta2_exact = true.
Proof. vm_compute. reflexivity. Qed.

(* 4.5 ZZ2020 non-symmetric departure: the symmetric inversion does
   NOT reproduce ZZ's C/alpha (0.7184... vs 0.1623...); the direct
   reading sits strictly below the symmetric-equivalent value. *)
Lemma row_zz_nonsym : Qeq_bool ca_zz ca_sym_zz = false.
Proof. vm_compute. reflexivity. Qed.

Lemma row_zz_below_sym : Qle_bool ca_zz ca_sym_zz = true.
Proof. vm_compute. reflexivity. Qed.

(* 4.6 work-order literal form instance on the ZZ certified pair:
   (mu - 1) - sigma_bits/tau_bits pinned at gap <= 1e-12 (script gap
   1.9e-15). *)
Lemma row_wo_gap_zz :
  Qle_bool (qabs ((mu_zz - 1) - sigma_zz_bits / tau_zz_bits))
           (1 # 1000000000000) = true.
Proof. vm_compute. reflexivity. Qed.

(* 4.7 route consistency and cited-literal tolerance rows.
   zeta(2): ZOO bookkeeping route and the script column literal
   against the exact inversion; the cited item-6 literal 0.8315
   against both (spread ~2-3e-4 across printout roundings, ranking
   position unaffected - gap to zeta(3) is 1.95e-2). *)
Lemma row_z2_zoo : Qle_bool (qabs (ca_zeta2_zoo - ca_zeta2_exact))
                             (1 # 10000) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_z2_lit_tol : Qle_bool (qabs (ca_z2_lit - ca_zeta2_exact))
                                (1 # 10000000) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_z2_cited_zoo : Qle_bool (qabs (ca_zeta2_zoo - (8315 # 10000)))
                                  (1 # 1000) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_z2_cited_lit : Qle_bool (qabs (ca_z2_lit - (8315 # 10000)))
                                  (1 # 1000) = true.
Proof. vm_compute. reflexivity. Qed.

(* zeta(3): ZOO mu printout route (13.4174, LIBRE2:3684) and the
   script column literal against the exact inversion; the cited
   item-6 literal 0.8509 against the exact value. *)
Lemma row_z3_zoo : Qle_bool (qabs (ca_zeta3_zoo - ca_zeta3_exact))
                             (1 # 100000) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_z3_lit_tol : Qle_bool (qabs (ca_z3_lit - ca_zeta3_exact))
                                (1 # 10000000) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_z3_cited : Qle_bool (qabs (ca_z3_lit - (8509 # 10000)))
                              (1 # 1000) = true.
Proof. vm_compute. reflexivity. Qed.

(* Lambda(2,2,3) pin sits below the clearing-constant reading gap:
   the V3 row and the SPECTRA constant agree to 2.8e-16 (script); the
   pin itself is the V3 19-digit printout - data face, no Q-derivation
   claimed here. *)

(* ===== Section 5. Assumption audit.  Every battery row and both
   conditional arrows are audited closed (Print Assumptions in the
   compile log). ===== *)

Print Assumptions ca_sym_inversion.
Print Assumptions ca_workorder_form_degenerate.
Print Assumptions row_curve_z2.
Print Assumptions row_curve_z3.
Print Assumptions row_curve_zzsym.
Print Assumptions row_rank_1.
Print Assumptions row_rank_2.
Print Assumptions row_rank_1_neq.
Print Assumptions row_rank_2_neq.
Print Assumptions row_mu_order_1.
Print Assumptions row_mu_order_2.
Print Assumptions row_mono_inst_1.
Print Assumptions row_zz_nonsym.
Print Assumptions row_zz_below_sym.
Print Assumptions row_wo_gap_zz.
Print Assumptions row_z2_zoo.
Print Assumptions row_z2_lit_tol.
Print Assumptions row_z2_cited_zoo.
Print Assumptions row_z2_cited_lit.
Print Assumptions row_z3_zoo.
Print Assumptions row_z3_lit_tol.
Print Assumptions row_z3_cited.
