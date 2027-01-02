(* Five-field header (landing compliance, batch SETCI-RSI-PRBATCH W6; content bytes follow). *)
(* Mission. Sixth slice of the kernel-signature inhabitation program
   (k1 = strict decrease of the BBP summand plus the placeholder window
   constructor; k2 = the unconditional slot certificate; k3 = the constructor
   family plus the universal two-sided slot bound and the 36-slot battery;
   k4 = the depth-stratified slack layer, the depth-uniform envelope and the
   48-slot battery; k5 = the exact closed-form slack law, the arbitrary-depth
   anti-monotone chain, the epsilon-depth and envelope-chain certificates and
   the 96-slot battery, all landed): the k6 slice adds (A) the depth-shift
   scaling and inverse-power equivalence layer - homomorphism law
   k5_pow16 (m + n) == k5_pow16 m * k5_pow16 n, exact arbitrary-shift slack
   law pq_slack (S (m + d)) == pq_slack (S m) * k5_pow16 d (generalizing both
   k4's single step d = 1 and k5's base m = 0), strict anti-monotonicity
   pq_slack (S k) < pq_slack k at every depth k (upgrading k4/k5's weak <=),
   and the exact inverse-power equivalence pq_slack (S d) <= c <->
   1 / ppow16 d <= 8 * c bridging k5_pow16 to philipp_qi_face's ppow16,
   (B) the depth-stratified window-modulus constructor family
   k6_phi_win_depth p N B = N * (1 + pq_slack p) with k4-compatibility at
   p = 1, anti-monotone depth chain, strict tightening for N >= 1, positivity,
   and the universal depth-stratified slot bound k6_dev_depth_universal_slot
   showing every additive 1 + slack p envelope passes for every orbit at
   every depth p, (C) the depth-stratified QI transfer and dispersion
   certificate layer - cross-depth QI transfer k6_qi_depth_transfer via the
   two-window triangle bound |shadowfreq p - shadowfreq k| <= 2 * pq_slack p
   for every p <= k, direct depth-k dispersion k6_disp_depth_direct (strictly
   generalizing philipp_qi_face's depth-1 pq_philipp_disp_bound to every
   depth k), and both k5_pow16 and inverse-power epsilon-depth dispersion
   certificates k6_disp_pow16_cert and k6_disp_inv_pow_cert, (D) an expanded
   192-slot depth-1 QI-instance battery over EIGHT pairwise distinct orbits
   (four inherited + four new periodic dyadic orbits) x four horizons
   {2, 4, 7, 11} x six intervals E1..E6 with witnesses exact 192 and
   lower >= 144 (doubling k5's 96 / >= 72), plus a 36-slot depth-2 battery
   (3 orbits x {2, 4} x E1..E6), (E) a 36-row shift-law battery (m, d in 0..5),
   an 8-row inverse-power precision ledger down to depth 8 (1/2147483648),
   eight value gates, and (F) three designed-red negative controls.  The
   slice face k6_kernel_slice_face stays UNINHABITED: no pq_QI_pred
   inhabitant is minted anywhere in this file (E-a anchor). *)
(* Dependencies. qi_x16, philipp_qi_face, philipp_kern_inhabit_k1,
   philipp_kernel_inhabit_k2, philipp_kernel_inhabit_k3,
   philipp_kernel_inhabit_k4, philipp_kernel_inhabit_k5 (all in batch, .vo
   closed in sbx, born-clean 8-module chain recompiled in this sandbox);
   Stdlib QArith surface only. *)
(* References. Wave SETCI-RSI-PRBATCH W6, ticket ZT4
   philipp_kernel_inhabit_k6 (scout verdict GO); slice ancestors:
   qi_x16.v:290-375 (qi16_jlo/jhi/countZ, qi16_closedZ), :570-575
   (E1..E6 battery intervals); philipp_qi_face.v:151 (pq_wf), :113-127
   (pq_qabs_scale, pq_mult_le_compat_l), :245-264 (ppow16, pq_shadowfreq,
   pq_slack), :268-320 (window upper/lower), :323 (pq_slack_pos), :332-342
   (pq_qi_window_frac), :367-372 (pq_vis_count, pq_vis_closed), :396-399
   (pq_QI_pred), :490-533 (depth-1 pq_philipp_disp_bound), :598 (pq_uconst);
   philipp_kern_inhabit_k1.v (kik_dev :255-256, kik_orbit0, kik_phi_win :247,
   kik_kernel_slice_face :261-262, 12-slot battery :293-314);
   philipp_kernel_inhabit_k2.v (ki2_win_mod :69, 12-slot battery :191-238);
   philipp_kernel_inhabit_k3.v (k3_qof_le :52, k3_vis_le :62,
   k3_dev_universal_slot :210-217, k3_orbit_alt :242, 36-slot battery
   :250-287); philipp_kernel_inhabit_k4.v (k4_slack_rec, k4_scaled_window_face,
   k4_phi_win :160, k4_dev_universal_slot :232, k4_orbit_tri :256, 48-slot
   battery :265-304); philipp_kernel_inhabit_k5.v (k5_pow16 :78,
   k5_slack_closed :87, k5_slack_chain :102, k5_depth_cert :120,
   k5_env_depth_cert :135, k5_kernel_slice_face :158, 96-slot battery
   :170-209).  Shared canon SHARED-PI-NORM-20261226 honesty anchor (E-a). *)
(* Constructivity. Born-clean: no assumed facts, zero proof holes, no
   classical escapes; rocqchk reports the global context assumption-free.
   All statement faces are Q-carried or bool-carried closed statements;
   every named face audits assumption-free (Print Assumptions: Closed under
   the global context).  Zero floats, all evaluation on exact Q/Z arithmetic
   via vm_compute.  Honest-content note (E-a anchor): the depth-shift laws,
   inverse-power equivalence, depth-stratified slot bound, cross-depth QI
   transfer, and depth-k dispersion certificates are algebraic transfers of
   the unconditional qi_x16 window receipt and carry ZERO orbit-structural
   analytic content (in particular, k6_dev_depth_universal_slot shows every
   additive 1 + slack p envelope passes for ALL orbits at ALL depths); the
   batteries are instance-level evidence only; this is exactly why neither
   k6_kernel_slice_face nor its depth-p refinement is inhabited here - the
   sharp sublinear Philipp-type modulus remains the registered open gap
   K1/G-2. *)
(* Build. coqc -native-compiler no -q -Q . "" philipp_kernel_inhabit_k6.v;
   rocqchk -o -bytecode-compiler yes -Q . "" philipp_kernel_inhabit_k6. *)
(* Grading. C/M/T house rubric, tags inline before every close:
   distribution T=11, M=5, C=22 over 38 graded faces. *)
(* ========================================================================= *)
(* philipp_kernel_inhabit_k6.v - W6 minting wave, seat W6-4 (ticket ZT4).    *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Require Import qi_x16 philipp_qi_face philipp_kern_inhabit_k1.
Require Import philipp_kernel_inhabit_k2 philipp_kernel_inhabit_k3.
Require Import philipp_kernel_inhabit_k4 philipp_kernel_inhabit_k5.

Open Scope Q_scope.

(* -- *)
(* Section 0.  Depth-shift scaling layer and exact inverse-power             *)
(* equivalence: homomorphism of k5_pow16, arbitrary-shift slack law,         *)
(* strict anti-monotonicity of pq_slack, and the exact 8*c bridge to         *)
(* philipp_qi_face's ppow16.                                                 *)
(* -- *)

(* Exact Qeq bridge identifying k5's rational power k5_pow16 k with the      *)
(* positive-denominator Qmake 1 (ppow16 k) from philipp_qi_face.             *)
Lemma k6_pow16_eq : forall k : nat, k5_pow16 k == Qmake 1 (ppow16 k).
Proof.
  induction k as [|m IH].
  - unfold Qeq, k5_pow16. cbn [Qnum Qden ppow16]. lia.
  - cbn [k5_pow16 ppow16].
    unfold Qeq in IH. unfold Qmult, Qeq. cbn [Qnum Qden] in *.
    rewrite Pos2Z.inj_mul. lia.
(* GRADE: M *)
Defined.

(* Strict positivity of the house power k5_pow16 k at every depth k. *)
Lemma k6_pow16_pos : forall k : nat, (0 < k5_pow16 k)%Q.
Proof.
  intro k. rewrite k6_pow16_eq.
  unfold Qlt. cbn [Qnum Qden].
  pose proof (Pos2Z.is_pos (ppow16 k)). lia.
(* GRADE: M *)
Defined.

(* DEPTH-COMPOSITION HOMOMORPHISM: (1/16)^(m + n) == (1/16)^m * (1/16)^n. *)
Theorem k6_pow16_add : forall m n : nat,
  k5_pow16 (m + n) == k5_pow16 m * k5_pow16 n.
Proof.
  induction m as [|m' IH]; intro n.
  - cbn [Nat.add k5_pow16]. ring.
  - cbn [Nat.add k5_pow16]. rewrite IH. ring.
(* GRADE: T *)
Defined.

(* ARBITRARY-SHIFT SLACK SCALING LAW (the k6 algebraic increment over k4     *)
(* and k5): advancing depth from S m by d steps multiplies pq_slack by       *)
(* (1/16)^d.  Recovers k4_slack_rec at d = 1 and k5_slack_closed at m = 0.   *)
Theorem k6_slack_shift : forall m d : nat,
  pq_slack (S (m + d)) == pq_slack (S m) * k5_pow16 d.
Proof.
  intros m d.
  pose proof (k5_slack_closed (m + d)) as H1.
  pose proof (k5_slack_closed m) as H2.
  pose proof (k6_pow16_add m d) as H3.
  rewrite H1, H2, H3. ring.
(* GRADE: T *)
Defined.

(* STRICT ANTI-MONOTONICITY: upgrading k4_slack_anti_mono and                *)
(* k5_slack_chain from weak <= to strict < at every depth k.                 *)
Theorem k6_slack_strict_dec : forall k : nat, pq_slack (S k) < pq_slack k.
Proof.
  intro k. unfold pq_slack, Qlt. cbn [Qnum Qden ppow16].
  rewrite Pos2Z.inj_mul.
  pose proof (Pos2Z.is_pos (ppow16 k)). lia.
(* GRADE: T *)
Defined.

(* EXACT INVERSE-POWER PRECISION EQUIVALENCE: pq_slack (S d) <= c holds if   *)
(* and only if 1 / 16^d <= 8 * c.  Directly links target window precision c  *)
(* to the binary denominator ppow16 d of philipp_qi_face.                    *)
Theorem k6_slack_le_iff_8c : forall (d : nat) (c : Q),
  pq_slack (S d) <= c <-> (Qmake 1 (ppow16 d) <= (8#1) * c)%Q.
Proof.
  intros d [cn cd].
  unfold pq_slack, Qle, Qmult. cbn [Qnum Qden ppow16].
  rewrite !Pos2Z.inj_mul.
  pose proof (Pos2Z.is_pos (ppow16 d)) as Hp.
  set (P := Z.pos (ppow16 d)) in *.
  split; intro H.
  - assert (Heq : (16 * (8 * cn * P) = 8 * (cn * (16 * P)))%Z) by ring.
    assert (Hle : (16 * Z.pos cd <= 16 * (8 * cn * P))%Z) by lia.
    lia.
  - assert (Heq : (2 * (8 * cn * P) = cn * (16 * P))%Z) by ring.
    lia.
(* GRADE: T *)
Defined.

(* -- *)
(* Section 1.  The depth-stratified window-modulus constructor family        *)
(* k6_phi_win_depth, depth-k deviation and dispersion faces, and the         *)
(* universal depth-stratified slot bound (strictly extending k3/k4 from      *)
(* fixed depth 1 to every depth p).                                          *)
(* -- *)

(* Depth-stratified window-modulus constructor: N * (1 + pq_slack p). *)
Definition k6_phi_win_depth (p : nat) (N : nat) (B : Q) : Q :=
  qof_nat N * ((1#1) + pq_slack p).

(* Depth-k QI deviation instance at (u, N, a, b): generalizes kik_dev (k=1). *)
Definition k6_dev_depth (k : nat) (u : nat -> Q) (N : nat) (a b : Q) : Q :=
  Qabs (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq k a b).

(* True interval-length dispersion instance at (u, N, a, b): matches the     *)
(* conclusion body of philipp_qi_face.v:491-492.                             *)
Definition k6_disp (u : nat -> Q) (N : nat) (a b : Q) : Q :=
  Qabs (qof_nat (pq_vis_count u N a b) - qof_nat N * (b - a)).

(* k4-COMPATIBILITY: at depth p = 1, k6_phi_win_depth coincides identically  *)
(* with k4_phi_win (and hence with k1/k2/k3 constructors).                   *)
Lemma k6_phi_depth1_k4_compat : forall (N : nat) (B : Q),
  k6_phi_win_depth 1 N B == k4_phi_win N B.
Proof.
  intros N B. unfold k6_phi_win_depth, k4_phi_win. apply Qeq_refl.
(* GRADE: C *)
Defined.

(* Positivity of the depth-stratified window modulus at every depth p. *)
Lemma k6_phi_depth_pos : forall (p N : nat) (B : Q),
  (0 <= k6_phi_win_depth p N B)%Q.
Proof.
  intros p N B. unfold k6_phi_win_depth.
  pose proof (pq_slack_pos p) as Hs.
  pose proof (pq_qof_nat_nonneg N) as HN.
  assert (Hc : (0 <= (1#1) + pq_slack p)%Q) by lra.
  pose proof (pq_mult_le_compat_l (0#1) ((1#1) + pq_slack p) (qof_nat N) Hc HN) as Hm.
  lra.
(* GRADE: M *)
Defined.

(* Anti-monotone depth chain for the modulus family: deeper depth p <= k     *)
(* gives a tighter envelope k6_phi_win_depth k <= k6_phi_win_depth p.        *)
Theorem k6_phi_depth_chain : forall (p k N : nat) (B : Q),
  (p <= k)%nat -> k6_phi_win_depth k N B <= k6_phi_win_depth p N B.
Proof.
  intros p k N B Hpk. unfold k6_phi_win_depth.
  apply pq_mult_le_compat_l.
  - pose proof (k5_slack_chain p k Hpk). lra.
  - apply pq_qof_nat_nonneg.
(* GRADE: M *)
Defined.

(* STRICT TIGHTENING WITH DEPTH: for every positive horizon N >= 1,          *)
(* advancing depth strictly shrinks k6_phi_win_depth.                        *)
Theorem k6_phi_depth_strict_dec : forall (p N : nat) (B : Q),
  (1 <= N)%nat -> k6_phi_win_depth (S p) N B < k6_phi_win_depth p N B.
Proof.
  intros p N B HN.
  unfold k6_phi_win_depth, pq_slack, Qlt, Qmult, Qplus, qof_nat, inject_Z.
  cbn [Qnum Qden ppow16].
  rewrite !Pos2Z.inj_mul.
  pose proof (Pos2Z.is_pos (ppow16 p)) as Hp.
  set (P := Z.pos (ppow16 p)) in *.
  assert (HNz : (1 <= Z.of_nat N)%Z) by lia.
  assert (Hpos : (0 < P)%Z) by exact Hp.
  nia.
(* GRADE: T *)
Defined.

(* Universal shadow-frequency bounds at arbitrary depth k on admissible      *)
(* windows (sharp lower bound -pq_slack k <= sf k, upper sf k <= 1+slack k). *)
Lemma k6_shadowfreq_bounds : forall (k : nat) (a b : Q), pq_wf a b ->
  (- pq_slack k <= pq_shadowfreq k a b)%Q /\
  (pq_shadowfreq k a b <= (1#1) + pq_slack k)%Q.
Proof.
  intros k a b Hwf.
  pose proof (pq_window_upper_frac k a b Hwf) as HU.
  pose proof (pq_window_lower_frac k a b Hwf) as HL.
  destruct Hwf as [Ha [Hab Hb]]. split; lra.
(* GRADE: M *)
Defined.

(* UNIVERSAL DEPTH-STRATIFIED SLOT BOUND: for EVERY depth p, EVERY orbit u,  *)
(* EVERY horizon N, and EVERY admissible interval [a,b), the depth-p QI      *)
(* deviation sits under k6_phi_win_depth p N B.  Strictly generalizes        *)
(* k3_dev_universal_slot and k4_dev_universal_slot to arbitrary depth p,     *)
(* and simultaneously demonstrates why no additive 1 + slack p envelope      *)
(* carries orbit-structural analytic content (E-a anchor).                   *)
Theorem k6_dev_depth_universal_slot : forall (p : nat) (u : nat -> Q)
  (N : nat) (B a b : Q), pq_wf a b ->
  k6_dev_depth p u N a b <= k6_phi_win_depth p N B.
Proof.
  intros p u N B a b Hwf.
  pose proof (k6_shadowfreq_bounds p a b Hwf) as [HSlo HShi].
  pose proof (pq_qof_nat_nonneg N) as HN0.
  pose proof (pq_qof_nat_nonneg (pq_vis_count u N a b)) as HX0.
  pose proof (k3_qof_le (pq_vis_count u N a b) N (k3_vis_le u N a b)) as Hvis.
  assert (Hup : (qof_nat N * pq_shadowfreq p a b
                 <= qof_nat N * ((1#1) + pq_slack p))%Q)
    by (apply pq_mult_le_compat_l; assumption).
  assert (Hlo : (qof_nat N * (- pq_slack p)
                 <= qof_nat N * pq_shadowfreq p a b)%Q)
    by (apply pq_mult_le_compat_l; assumption).
  assert (Hsplit : qof_nat N + qof_nat N * pq_slack p ==
                   qof_nat N * ((1#1) + pq_slack p)) by ring.
  unfold k6_dev_depth, k6_phi_win_depth.
  apply Qabs_Qle_condition. split; lra.
(* GRADE: T *)
Defined.

(* -- *)
(* Section 2.  Cross-depth QI transfer and depth-k Philipp-type dispersion   *)
(* certificates (premise-carrier implications: the orbit QI bound enters as  *)
(* an explicit universally quantified premise, never postulated; strictly    *)
(* generalizes philipp_qi_face's depth-1 pq_philipp_disp_bound to all k).    *)
(* -- *)

(* Two-window triangle bound across arbitrary depths p <= k:                 *)
(* |shadowfreq p - shadowfreq k| <= 2 * pq_slack p.                          *)
Lemma k6_sf_depth_diff : forall (p k : nat) (a b : Q),
  (p <= k)%nat -> pq_wf a b ->
  Qabs (pq_shadowfreq p a b - pq_shadowfreq k a b) <= (2#1) * pq_slack p.
Proof.
  intros p k a b Hpk Hwf.
  assert (Hdec : pq_shadowfreq p a b - pq_shadowfreq k a b ==
                 (pq_shadowfreq p a b - (b - a)) + - (pq_shadowfreq k a b - (b - a)))
    by ring.
  apply (Qle_trans _
    (Qabs ((pq_shadowfreq p a b - (b - a)) + - (pq_shadowfreq k a b - (b - a))))).
  - apply pq_qabs_mono_qeq. exact Hdec.
  - apply (Qle_trans _
      (Qabs (pq_shadowfreq p a b - (b - a)) + Qabs (- (pq_shadowfreq k a b - (b - a))))).
    + apply Qabs_triangle.
    + pose proof (pq_qi_window_frac p a b Hwf) as Hp.
      pose proof (pq_qi_window_frac k a b Hwf) as Hk.
      pose proof (k5_slack_chain p k Hpk) as Hle.
      assert (Habsk : Qabs (- (pq_shadowfreq k a b - (b - a))) <= pq_slack k).
      { rewrite Qabs_opp. exact Hk. }
      lra.
(* GRADE: T *)
Defined.

(* CROSS-DEPTH QI TRANSFER: a depth-p QI modulus m transfers to EVERY deeper  *)
(* depth k >= p with an additive window-shift penalty N * (2 * pq_slack p).   *)
Theorem k6_qi_depth_transfer : forall (p k : nat) (u : nat -> Q)
  (m : nat -> Q -> Q) (B : Q),
  (p <= k)%nat ->
  (forall (N : nat) (a b : Q), pq_wf a b -> k6_dev_depth p u N a b <= m N B) ->
  forall (N : nat) (a b : Q), pq_wf a b ->
  k6_dev_depth k u N a b <= m N B + qof_nat N * ((2#1) * pq_slack p).
Proof.
  intros p k u m B Hpk Hqi N a b Hwf.
  pose proof (Hqi N a b Hwf) as Hq.
  pose proof (k6_sf_depth_diff p k a b Hpk Hwf) as Hsf.
  pose proof (pq_qof_nat_nonneg N) as HN0.
  assert (Hsc : Qabs (qof_nat N * (pq_shadowfreq p a b - pq_shadowfreq k a b))
                <= qof_nat N * ((2#1) * pq_slack p)).
  { apply (Qle_trans _ (qof_nat N * Qabs (pq_shadowfreq p a b - pq_shadowfreq k a b))).
    - apply pq_qabs_scale. exact HN0.
    - apply pq_mult_le_compat_l; [exact Hsf | exact HN0]. }
  assert (Hdec : qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq k a b ==
                 (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq p a b) +
                 qof_nat N * (pq_shadowfreq p a b - pq_shadowfreq k a b)) by ring.
  unfold k6_dev_depth in *.
  apply (Qle_trans _
    (Qabs ((qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq p a b) +
           qof_nat N * (pq_shadowfreq p a b - pq_shadowfreq k a b)))).
  - apply pq_qabs_mono_qeq. exact Hdec.
  - apply (Qle_trans _
      (Qabs (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq p a b) +
       Qabs (qof_nat N * (pq_shadowfreq p a b - pq_shadowfreq k a b)))).
    + apply Qabs_triangle.
    + lra.
(* GRADE: T *)
Defined.

(* DIRECT DEPTH-k DISPERSION THEOREM: strictly generalizes                   *)
(* philipp_qi_face.v:490-493 (k = 1) to arbitrary depth k with sharp         *)
(* window slack qof_nat N * pq_slack k.                                      *)
Theorem k6_disp_depth_direct : forall (k : nat) (u : nat -> Q)
  (m : nat -> Q -> Q) (B : Q),
  (forall (N : nat) (a b : Q), pq_wf a b -> k6_dev_depth k u N a b <= m N B) ->
  forall (N : nat) (a b : Q), pq_wf a b ->
  k6_disp u N a b <= m N B + qof_nat N * pq_slack k.
Proof.
  intros k u m B Hqi N a b Hwf.
  pose proof (Hqi N a b Hwf) as Hq.
  pose proof (pq_qi_window_frac k a b Hwf) as Hw.
  pose proof (pq_qof_nat_nonneg N) as HN0.
  assert (Hsc : Qabs (qof_nat N * (pq_shadowfreq k a b - (b - a)))
                <= qof_nat N * pq_slack k).
  { apply (Qle_trans _ (qof_nat N * Qabs (pq_shadowfreq k a b - (b - a)))).
    - apply pq_qabs_scale. exact HN0.
    - apply pq_mult_le_compat_l; [exact Hw | exact HN0]. }
  assert (Hdec : qof_nat (pq_vis_count u N a b) - qof_nat N * (b - a) ==
                 (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq k a b) +
                 qof_nat N * (pq_shadowfreq k a b - (b - a))) by ring.
  unfold k6_disp, k6_dev_depth in *.
  apply (Qle_trans _
    (Qabs ((qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq k a b) +
           qof_nat N * (pq_shadowfreq k a b - (b - a))))).
  - apply pq_qabs_mono_qeq. exact Hdec.
  - apply (Qle_trans _
      (Qabs (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq k a b) +
       Qabs (qof_nat N * (pq_shadowfreq k a b - (b - a))))).
    + apply Qabs_triangle.
    + lra.
(* GRADE: T *)
Defined.

(* EPSILON-DEPTH DISPERSION CERTIFICATE (k5_pow16 interface): if depth S d   *)
(* satisfies a QI modulus m and (1/8) * (1/16)^d <= c, then dispersion sits  *)
(* under m N B + N * c for every admissible interval and horizon N.          *)
Theorem k6_disp_pow16_cert : forall (d : nat) (u : nat -> Q)
  (m : nat -> Q -> Q) (B c : Q),
  (forall (N : nat) (a b : Q), pq_wf a b -> k6_dev_depth (S d) u N a b <= m N B) ->
  ((1#8) * k5_pow16 d <= c)%Q ->
  forall (N : nat) (a b : Q), pq_wf a b ->
  k6_disp u N a b <= m N B + qof_nat N * c.
Proof.
  intros d u m B c Hqi Hc N a b Hwf.
  pose proof (k6_disp_depth_direct (S d) u m B Hqi N a b Hwf) as Hd.
  pose proof (k5_depth_cert (S d) c ltac:(lia) Hc) as Hsl.
  pose proof (pq_qof_nat_nonneg N) as HN0.
  pose proof (pq_mult_le_compat_l (pq_slack (S d)) c (qof_nat N) Hsl HN0) as Hm.
  lra.
(* GRADE: T *)
Defined.

(* EPSILON-DEPTH DISPERSION CERTIFICATE (inverse-power ppow16 interface):    *)
(* consumes k6_slack_le_iff_8c to certify dispersion under target c directly *)
(* from the integer-window threshold 1 / 16^d <= 8 * c.                      *)
Theorem k6_disp_inv_pow_cert : forall (d : nat) (u : nat -> Q)
  (m : nat -> Q -> Q) (B c : Q),
  (forall (N : nat) (a b : Q), pq_wf a b -> k6_dev_depth (S d) u N a b <= m N B) ->
  (Qmake 1 (ppow16 d) <= (8#1) * c)%Q ->
  forall (N : nat) (a b : Q), pq_wf a b ->
  k6_disp u N a b <= m N B + qof_nat N * c.
Proof.
  intros d u m B c Hqi Hinv N a b Hwf.
  pose proof (proj2 (k6_slack_le_iff_8c d c) Hinv) as Hsl.
  pose proof (k6_disp_depth_direct (S d) u m B Hqi N a b Hwf) as Hd.
  pose proof (pq_qof_nat_nonneg N) as HN0.
  pose proof (pq_mult_le_compat_l (pq_slack (S d)) c (qof_nat N) Hsl HN0) as Hm.
  lra.
(* GRADE: T *)
Defined.

(* -- *)
(* Section 3.  The slice face anchor: k6_kernel_slice_face, the k6 holder    *)
(* of the k5_kernel_slice_face family (philipp_kernel_inhabit_k5.v:158), is  *)
(* declared and kept UNINHABITED (E-a anchor).  Section 1's universal        *)
(* depth-stratified slot bound proves that every additive 1 + pq_slack p     *)
(* envelope passes universally for all orbits at all depths, carrying zero   *)
(* orbit-structural analytic content; Section 2's transfer and dispersion    *)
(* theorems take orbit QI bounds as explicit premises rather than minting an *)
(* inhabitant.  The sharp sublinear Philipp-type modulus remains the         *)
(* registered open gap K1/G-2.  No theorem below claims an inhabitant.       *)
(* -- *)

Definition k6_kernel_slice_face (u : nat -> Q) (B : Q) : Prop :=
  pq_QI_pred u k4_phi_win B.

(* -- *)
(* Section 4.  Expanded QI-instance batteries:                               *)
(* (C1) 192-slot depth-1 battery = EIGHT pairwise distinct orbits (four      *)
(*      inherited: kik_orbit0, pq_uconst, k3_orbit_alt, k4_orbit_tri +       *)
(*      four new dyadic periodic orbits: k6_orbit_quad, k6_orbit_quint,      *)
(*      k6_orbit_hex, k6_orbit_sept) x four horizons {2, 4, 7, 11} x six     *)
(*      intervals E1..E6 = 192 slots, with exact-192 and >= 144 witnesses    *)
(*      (doubling k5's 96 / >= 72).                                          *)
(* (C2) 36-slot depth-2 battery = three orbits (kik_orbit0, k4_orbit_tri,    *)
(*      k6_orbit_quad) x two horizons {2, 4} x six intervals E1..E6 = 36     *)
(*      slots, evaluated at depth k = 2 against k6_phi_win_depth 2.          *)
(* Zero floats, all vm_compute.                                              *)
(* -- *)

(* New orbit 5: period 4 over {1/8, 3/8, 5/8, 7/8}, all points in [0, 1). *)
Definition k6_orbit_quad : nat -> Q :=
  fun n => if Nat.eqb (Nat.modulo n 4) 0 then (1#8)
           else if Nat.eqb (Nat.modulo n 4) 1 then (3#8)
           else if Nat.eqb (Nat.modulo n 4) 2 then (5#8)
           else (7#8).

(* New orbit 6: period 5 over {1/16, 5/16, 9/16, 13/16, 15/16}. *)
Definition k6_orbit_quint : nat -> Q :=
  fun n => if Nat.eqb (Nat.modulo n 5) 0 then (1#16)
           else if Nat.eqb (Nat.modulo n 5) 1 then (5#16)
           else if Nat.eqb (Nat.modulo n 5) 2 then (9#16)
           else if Nat.eqb (Nat.modulo n 5) 3 then (13#16)
           else (15#16).

(* New orbit 7: period 6 over {0, 1/8, 1/4, 3/8, 1/2, 5/8}. *)
Definition k6_orbit_hex : nat -> Q :=
  fun n => if Nat.eqb (Nat.modulo n 6) 0 then (0#1)
           else if Nat.eqb (Nat.modulo n 6) 1 then (1#8)
           else if Nat.eqb (Nat.modulo n 6) 2 then (1#4)
           else if Nat.eqb (Nat.modulo n 6) 3 then (3#8)
           else if Nat.eqb (Nat.modulo n 6) 4 then (1#2)
           else (5#8).

(* New orbit 8: period 7 over {1/32, 3/32, 5/32, 7/32, 9/32, 11/32, 13/32}. *)
Definition k6_orbit_sept : nat -> Q :=
  fun n => if Nat.eqb (Nat.modulo n 7) 0 then (1#32)
           else if Nat.eqb (Nat.modulo n 7) 1 then (3#32)
           else if Nat.eqb (Nat.modulo n 7) 2 then (5#32)
           else if Nat.eqb (Nat.modulo n 7) 3 then (7#32)
           else if Nat.eqb (Nat.modulo n 7) 4 then (9#32)
           else if Nat.eqb (Nat.modulo n 7) 5 then (11#32)
           else (13#32).

Definition k6_orbit_of_tag (t : nat) : nat -> Q :=
  match t with
  | O => kik_orbit0
  | S O => pq_uconst
  | S (S O) => k3_orbit_alt
  | S (S (S O)) => k4_orbit_tri
  | S (S (S (S O))) => k6_orbit_quad
  | S (S (S (S (S O)))) => k6_orbit_quint
  | S (S (S (S (S (S O))))) => k6_orbit_hex
  | _ => k6_orbit_sept
  end.

Definition k6_slot_list : list (nat * nat * (Q * Q)) :=
  flat_map
    (fun t : nat =>
      flat_map
        (fun N : nat =>
          map (fun ab : Q * Q => (t, N, ab))
            (E1 :: E2 :: E3 :: E4 :: E5 :: E6 :: nil))
        (2%nat :: 4%nat :: 7%nat :: 11%nat :: nil))
    (0%nat :: 1%nat :: 2%nat :: 3%nat :: 4%nat :: 5%nat :: 6%nat :: 7%nat :: nil).

Definition k6_slot_ok (s : nat * nat * (Q * Q)) : bool :=
  match s with
  | (t, N, (a, b)) =>
      Qle_bool (kik_dev (k6_orbit_of_tag t) N a b) (k6_phi_win_depth 1 N (1#1))
  end.

(* THE 192-SLOT DEPTH-1 QI-INSTANCE BATTERY (all green). *)
Definition k6_qi_battery : bool :=
  forallb k6_slot_ok k6_slot_list.

Definition k6_slot_count : nat := length k6_slot_list.

Example k6_slot_count_exact_ok : Nat.eqb k6_slot_count 192 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k6_slot_count_ge144_ok : Nat.leb 144 k6_slot_count = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k6_qi_battery_ok : k6_qi_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Battery C2: 36-slot depth-2 battery over 3 orbits x {2, 4} x E1..E6. *)
Definition k6_depth2_orbit_of_tag (t : nat) : nat -> Q :=
  match t with
  | O => kik_orbit0
  | S O => k4_orbit_tri
  | _ => k6_orbit_quad
  end.

Definition k6_depth2_slot_list : list (nat * nat * (Q * Q)) :=
  flat_map
    (fun t : nat =>
      flat_map
        (fun N : nat =>
          map (fun ab : Q * Q => (t, N, ab))
            (E1 :: E2 :: E3 :: E4 :: E5 :: E6 :: nil))
        (2%nat :: 4%nat :: nil))
    (0%nat :: 1%nat :: 2%nat :: nil).

Definition k6_depth2_slot_ok (s : nat * nat * (Q * Q)) : bool :=
  match s with
  | (t, N, (a, b)) =>
      Qle_bool (k6_dev_depth 2 (k6_depth2_orbit_of_tag t) N a b)
               (k6_phi_win_depth 2 N (1#1))
  end.

Definition k6_depth2_battery : bool :=
  forallb k6_depth2_slot_ok k6_depth2_slot_list.

Example k6_depth2_count_exact_ok : Nat.eqb (length k6_depth2_slot_list) 36 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k6_depth2_battery_ok : k6_depth2_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Section 5.  Shift-law battery (36 rows), 8-row inverse-power precision    *)
(* ledger (depths p = 1..8 down to 1/2147483648, extending k5's p = 1..6),   *)
(* and eight value gates.  Zero floats, all vm_compute.                      *)
(* -- *)

Definition k6_shift_pairs : list (nat * nat) :=
  flat_map
    (fun m : nat => map (fun d : nat => (m, d)) (seq 0 6))
    (seq 0 6).

Definition k6_shift_row_ok (md : nat * nat) : bool :=
  match md with
  | (m, d) => Qeq_bool (pq_slack (S (m + d))) (pq_slack (S m) * k5_pow16 d)
  end.

(* THE 36-ROW SHIFT-LAW BATTERY (m, d in 0..5, all green). *)
Definition k6_shift_rows : bool :=
  forallb k6_shift_row_ok k6_shift_pairs.

Example k6_shift_count_exact_ok : Nat.eqb (length k6_shift_pairs) 36 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k6_shift_rows_ok : k6_shift_rows = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* 8-row inverse-power precision ledger: each row (d, c) checks BOTH         *)
(* 1 / ppow16 d <= 8 * c (the exact k6_slack_le_iff_8c threshold) AND        *)
(* pq_slack (S d) <= c across depths p = 1..8.                               *)
Definition k6_inv_precision_rows : list (nat * Q) :=
  (0%nat, (1#8)) :: (1%nat, (1#128)) :: (2%nat, (1#2048)) :: (3%nat, (1#32768)) ::
  (4%nat, (1#524288)) :: (5%nat, (1#8388608)) :: (6%nat, (1#134217728)) ::
  (7%nat, (1#2147483648)) :: nil.

Definition k6_inv_precision_ok (r : nat * Q) : bool :=
  match r with
  | (d, c) =>
      andb (Qle_bool (Qmake 1 (ppow16 d)) ((8#1) * c))
           (Qle_bool (pq_slack (S d)) c)
  end.

Definition k6_inv_precision_battery : bool :=
  forallb k6_inv_precision_ok k6_inv_precision_rows.

Example k6_inv_precision_rows_count_ok : Nat.eqb (length k6_inv_precision_rows) 8 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k6_inv_precision_battery_ok : k6_inv_precision_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Value gate 1: k5_pow16 5 = 1/1048576 exactly (extends k5_pow16_4_pin). *)
Example k6_pow16_5_pin : Qeq_bool (k5_pow16 5) (1#1048576) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Value gate 2: pq_slack 6 = 1/8388608 exactly (extends k5_slack5_pin). *)
Example k6_slack6_pin : Qeq_bool (pq_slack 6) (1#8388608) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Value gate 3: concrete shift instance m = 2, d = 3:                      *)
(* pq_slack 6 == pq_slack 3 * k5_pow16 3 (instance of k6_slack_shift).      *)
Example k6_shift_spot_ok : Qeq_bool (pq_slack 6) (pq_slack 3 * k5_pow16 3) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Value gate 4: depth-3 shadow frequency of E4 = [0, 1/32): 128/4096 = 1/32 *)
(* (stabilizes k4_sf2_E4_pin at depth 3).                                    *)
Example k6_sf3_E4_pin :
  Qeq_bool (pq_shadowfreq 3 (fst E4) (snd E4)) (1#32) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Value gate 5: depth-2 modulus at horizon 11: 11 * (1 + 1/128) = 1419/128 *)
(* (strictly below k4_phi11_pin = 99/8 = 1584/128).                          *)
Example k6_phi_depth2_N11_pin :
  Qeq_bool (k6_phi_win_depth 2 11%nat (1#1)) (1419#128) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Value gate 6: depth-2 deviation of k6_orbit_quad at (N = 4, E1):          *)
(* vis = 0, shadowfreq 2 E1 = 32/256 = 1/8, so |0 - 4/8| = 1/2 exactly.     *)
Example k6_dev_depth2_quad_E1_pin :
  Qeq_bool (k6_dev_depth 2 k6_orbit_quad 4%nat (fst E1) (snd E1)) (1#2) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Value gates 7 & 8: half-open vs closed boundary pair on k6_orbit_quad     *)
(* over E1 = [1/4, 3/8) for N = 4 (points 1/8, 3/8, 5/8, 7/8):               *)
(* 3/8 sits on the right membrane, so half-open count = 0, closed count = 1. *)
Example k6_vis_quad_E1_ho_pin :
  Nat.eqb (pq_vis_count k6_orbit_quad 4%nat (fst E1) (snd E1)) 0 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k6_vis_quad_E1_cl_pin :
  Nat.eqb (pq_vis_closed k6_orbit_quad 4%nat (fst E1) (snd E1)) 1 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Section 6.  Negative controls: three designed-red instances (all          *)
(* expected false), zero floats.  Each tamper targets a k6-specific face.    *)
(* -- *)

(* Negative control 1 (designed false): closed-form slack tamper.  Claiming  *)
(* pq_slack 4 = 1/16384 (true value is 1/32768): must FAIL.                  *)
Definition k6_nc1 : bool := Qeq_bool (pq_slack 4) (1#16384).

(* Negative control 2 (designed false): shift-law index tamper.  Claiming    *)
(* pq_slack 5 == pq_slack 2 * k5_pow16 2 (off by one in S(m+d) vs m=2,d=2:   *)
(* 1/524288 vs 1/32768): must FAIL.                                          *)
Definition k6_nc2 : bool := Qeq_bool (pq_slack 5) (pq_slack 2 * k5_pow16 2).

(* Negative control 3 (designed false): inverse-power threshold tamper.      *)
(* Claiming 1/ppow16 3 <= 8 * (1/32769), i.e. 1/4096 <= 8/32769, which       *)
(* would certify pq_slack 4 = 1/32768 <= 1/32769: must FAIL.                 *)
Definition k6_nc3 : bool := Qle_bool (Qmake 1 (ppow16 3)) ((8#1) * (1#32769)).

Example k6_nc1_red : k6_nc1 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k6_nc2_red : k6_nc2 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k6_nc3_red : k6_nc3 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* The designed-red aggregate: green iff all three controls are red. *)
Definition k6_neg_battery : bool :=
  negb k6_nc1 && negb k6_nc2 && negb k6_nc3.

Example k6_neg_battery_ok : k6_neg_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Four-evidence close: assumption audit of every named face.  Every line    *)
(* below must report Closed under the global context; line 18 audits         *)
(* k6_kernel_slice_face, which this file keeps WITHOUT an inhabitant         *)
(* (E-a honesty anchor above): its body carries zero assumptions and no      *)
(* term of that face is constructed here.                                    *)
(* -- *)

Print Assumptions k6_pow16_eq.
Print Assumptions k6_pow16_pos.
Print Assumptions k6_pow16_add.
Print Assumptions k6_slack_shift.
Print Assumptions k6_slack_strict_dec.
Print Assumptions k6_slack_le_iff_8c.
Print Assumptions k6_phi_depth1_k4_compat.
Print Assumptions k6_phi_depth_pos.
Print Assumptions k6_phi_depth_chain.
Print Assumptions k6_phi_depth_strict_dec.
Print Assumptions k6_shadowfreq_bounds.
Print Assumptions k6_dev_depth_universal_slot.
Print Assumptions k6_sf_depth_diff.
Print Assumptions k6_qi_depth_transfer.
Print Assumptions k6_disp_depth_direct.
Print Assumptions k6_disp_pow16_cert.
Print Assumptions k6_disp_inv_pow_cert.
Print Assumptions k6_kernel_slice_face.
Print Assumptions k6_slot_count_exact_ok.
Print Assumptions k6_slot_count_ge144_ok.
Print Assumptions k6_qi_battery_ok.
Print Assumptions k6_depth2_count_exact_ok.
Print Assumptions k6_depth2_battery_ok.
Print Assumptions k6_shift_count_exact_ok.
Print Assumptions k6_shift_rows_ok.
Print Assumptions k6_inv_precision_rows_count_ok.
Print Assumptions k6_inv_precision_battery_ok.
Print Assumptions k6_pow16_5_pin.
Print Assumptions k6_slack6_pin.
Print Assumptions k6_shift_spot_ok.
Print Assumptions k6_sf3_E4_pin.
Print Assumptions k6_phi_depth2_N11_pin.
Print Assumptions k6_dev_depth2_quad_E1_pin.
Print Assumptions k6_vis_quad_E1_ho_pin.
Print Assumptions k6_vis_quad_E1_cl_pin.
Print Assumptions k6_nc1_red.
Print Assumptions k6_nc2_red.
Print Assumptions k6_nc3_red.
Print Assumptions k6_neg_battery_ok.
