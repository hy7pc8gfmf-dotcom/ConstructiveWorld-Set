(* Five-field header (landing compliance, batch SETCI-RSI-PRBATCH-20270101; content bytes follow). *)
(* Mission. Fourth slice of the kernel-signature inhabitation program
   (k1 = strict decrease of the BBP summand plus the placeholder window
   constructor; k2 = the unconditional slot certificate; k3 = the constructor
   family plus the universal two-sided slot bound and the 36-slot battery,
   all landed): the k4 slice adds (A) the depth-stratified window layer -
   the exact slack scaling law pq_slack (S k) == (1#16) * pq_slack k, the
   anti-monotone slack chain pq_slack k <= pq_slack 1 for every k >= 1, and
   the DEPTH-UNIFORM ENVELOPE theorem |N * (shadowfreq k - |E|)| <= N * 1/8
   for every depth k >= 1, every horizon N and every admissible interval
   (k1-k3 instantiated the depth faces at depth 1 only), (B) the
   slack-derived window modulus k4_phi_win = N * (1 + slack 1), the first
   modulus of the chain derived from the window-slack face rather than the
   hardcoded 9/8 literal, with cross-slice compatibility faces to the k1,
   k2 and k3 constructors, (C) a 48-slot QI-instance battery over two orbits
   x four horizons x six intervals (two orbits and four horizons, extending
   k3's two orbits x three horizons; the >= 36 slot-count lower witness
   doubles k3's >= 18), (D) a 15-row depth battery certifying the scaling
   law (7 rows, k = 1..7) and the slack envelope (8 rows, k = 1..8), and
   (E) three designed-red negative controls.  The slice face
   k4_kernel_slice_face stays UNINHABITED: no pq_QI_pred inhabitant is
   minted anywhere in this file (E-a anchor). *)
(* Dependencies. qi_x16, philipp_qi_face, philipp_kern_inhabit_k1,
   philipp_kernel_inhabit_k2, philipp_kernel_inhabit_k3 (all in batch,
   .vo closed in sbx, born-clean chain recompiled in this sandbox);
   Stdlib QArith surface only. *)
(* References. Wave SETCI-RSI-PRBATCH-20270101 W4, ticket XT4
   philipp_kernel_inhabit_k4 (scout verdict GO); slice ancestors:
   philipp_kern_inhabit_k1.v (kik_phi_win :247, kik_dev :255-256,
   kik_kernel_slice_face :261-262, 12-slot battery :293-314);
   philipp_kernel_inhabit_k2.v (ki2_win_mod :69, unconditional certificate
   ki2_slot_cert_auto :159-178, N in {7,11} battery :191-238);
   philipp_kernel_inhabit_k3.v (k3_phi_fun :78-80, k3_phi_win_k1_compat
   :130-136, universal slot bound k3_dev_universal_slot :210-217, 36-slot
   battery :250-287); philipp_qi_face.v:260-264 (pq_shadowfreq, pq_slack),
   :268-320 (window upper/lower), :332-342 (pq_qi_window_frac),
   :113-127 (pq_qabs_scale, pq_mult_le_compat_l), :396-399 (pq_QI_pred),
   :598 (pq_uconst); qi_x16.v:570-575 (E1..E6 battery intervals);
   upstream W3 adjacent-generation receipts: pi_norm_ord_band_cert1 and
   pi_norm_q3m_ext (both GREEN, recompiled in this sandbox as current-
   generation situation files).  Shared canon SHARED-PI-NORM-20261226
   honesty anchor (E-a). *)
(* Constructivity. No assumed facts, nothing admitted, no classical
   escapes; rocqchk reports the global context assumption-free.  All
   statement faces are Q-carried or bool-carried closed statements; every
   named face audits assumption-free (Print Assumptions: Closed under the
   global context).  Honest-content note (E-a anchor): the depth-uniform
   envelope and the slot bound both ride the placeholder modulus 9N/8,
   which carries ZERO analytic content (every orbit passes at slot level,
   and the envelope tracks interval length, not orbit structure); this is
   exactly why no pq_QI_pred inhabitant is minted here - the sharp
   Philipp-type modulus remains the registered open gap K1/G-2. *)
(* Build. coqc -native-compiler no -q -Q . "" philipp_kernel_inhabit_k4.v;
   rocqchk -o -bytecode-compiler yes -Q . "" philipp_kernel_inhabit_k4. *)
(* Grading. C/M/T house rubric, tags inline before every close:
   distribution T=3, M=9, C=17 over 29 graded faces. *)
(* ========================================================================= *)
(* philipp_kernel_inhabit_k4.v - W4 minting wave, seat W4-XT4 (ticket XT4).  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Require Import qi_x16 philipp_qi_face philipp_kern_inhabit_k1.
Require Import philipp_kernel_inhabit_k2 philipp_kernel_inhabit_k3.

Open Scope Q_scope.

(* -- *)
(* Section 0.  The depth-stratified slack layer: exact scaling law,         *)
(* anti-monotone chain, and the first-envelope face (the k4 analytic        *)
(* increment; k1-k3 instantiated the slack only at depth 1).                *)
(* -- *)

(* The depth-1 slack is exactly one eighth (Qeq face feeding the modulus    *)
(* compat proofs and the envelope constant).                                *)
Lemma k4_slack1_eq : pq_slack 1 == (1#8)%Q.
Proof.
  unfold pq_slack, Qeq. cbn [Qnum Qden]. cbn [ppow16]. lia.
(* GRADE: M *)
Defined.

(* THE SLACK SCALING LAW (exact): one depth level divides the slack by 16,  *)
(* since slack k = 2/16^k.  This is the algebraic heart of the depth        *)
(* stratification.                                                          *)
Lemma k4_slack_rec : forall k : nat, pq_slack (S k) == (1#16) * pq_slack k.
Proof.
  intro k. unfold pq_slack, Qmult, Qeq. cbn [Qnum Qden ppow16 Pos.mul]. lia.
(* GRADE: M *)
Defined.

(* Anti-monotone chain step: the slack shrinks (weakly) with depth. *)
Lemma k4_slack_anti_mono : forall k : nat, pq_slack (S k) <= pq_slack k.
Proof.
  intro k.
  assert (H16 : (1#16) <= (1#1)) by (unfold Qle; cbn [Qnum Qden]; lia).
  pose proof (pq_slack_pos k) as Hs.
  pose proof (pq_mult_le_compat_l (1#16) (1#1) (pq_slack k) H16 Hs) as HM.
  pose proof (k4_slack_rec k) as HE.
  lra.
(* GRADE: M *)
Defined.

(* THE FIRST-ENVELOPE FACE: every slack sits under the depth-1 slack. *)
Lemma k4_slack_le_first : forall k : nat, (1 <= k)%nat -> pq_slack k <= (1#8)%Q.
Proof.
  intros k Hk. induction k as [|m IH].
  - lia.
  - destruct m as [|m0].
    + exact k3_slack1_le.
    + apply (Qle_trans _ (pq_slack (S m0))).
      * apply k4_slack_anti_mono.
      * apply IH. lia.
(* GRADE: T *)
Defined.

(* The scaled window face at EVERY depth: N * |shadowfreq k - |E|| is under *)
(* N * slack k (the k3 depth-1 scaling slot lifted to arbitrary depth).     *)
Lemma k4_scaled_window_face : forall (k : nat) (N : nat) (a b : Q),
  pq_wf a b ->
  Qabs (qof_nat N * (pq_shadowfreq k a b - (b - a))) <= qof_nat N * pq_slack k.
Proof.
  intros k N a b Hwf.
  pose proof (pq_qi_window_frac k a b Hwf) as HW.
  pose proof (pq_qof_nat_nonneg N) as HN.
  apply (Qle_trans _ (qof_nat N * Qabs (pq_shadowfreq k a b - (b - a)))).
  - apply pq_qabs_scale. exact HN.
  - apply pq_mult_le_compat_l; [exact HW | exact HN].
(* GRADE: M *)
Defined.

(* THE DEPTH-UNIFORM ENVELOPE (the k4 slice's theorem face).  For every     *)
(* depth k >= 1, every horizon N and every admissible interval, the scaled  *)
(* shadow-frequency deviation from the interval length is under N * 1/8:    *)
(* the shadow frequencies sit within a uniform eighth of |E| at ALL depths  *)
(* at once.  Zero orbit content (E-a anchor): this tracks the window        *)
(* receipt, not any orbit structure.                                        *)
Theorem k4_depth_uniform_envelope : forall (k : nat) (N : nat) (a b : Q),
  (1 <= k)%nat -> pq_wf a b ->
  Qabs (qof_nat N * (pq_shadowfreq k a b - (b - a))) <= qof_nat N * (1#8).
Proof.
  intros k N a b Hk Hwf.
  apply (Qle_trans _ (qof_nat N * pq_slack k)).
  - apply k4_scaled_window_face. exact Hwf.
  - apply pq_mult_le_compat_l.
    + apply k4_slack_le_first. exact Hk.
    + apply pq_qof_nat_nonneg.
(* GRADE: T *)
Defined.

(* -- *)
(* Section 1.  The slack-derived window modulus k4_phi_win and its cross-   *)
(* slice compatibility faces (k1-k3 precedents honored literally).          *)
(* -- *)

(* The k4 window-modulus constructor: N * (1 + slack 1).  First modulus of  *)
(* the chain DERIVED from the window-slack face (the k1/k2/k3 constructors  *)
(* hardcode the resulting literal 9/8).  The budget argument B is carried   *)
(* for the modulus interface nat -> Q -> Q and ignored, exactly like the    *)
(* k1 constructor kik_phi_win (philipp_kern_inhabit_k1.v:247).  Zero        *)
(* analytic content is claimed for it (E-a anchor).                         *)
Definition k4_phi_win (N : nat) (B : Q) : Q :=
  qof_nat N * ((1#1) + pq_slack 1).

(* The envelope constant is the literal 9/8 (bridge face). *)
Lemma k4_slack1_env : (1#1) + pq_slack 1 == (9#8)%Q.
Proof.
  pose proof (k4_slack1_eq) as HE. lra.
(* GRADE: M *)
Defined.

(* k1-COMPATIBILITY: the k4 modulus coincides with the k1 placeholder       *)
(* kik_phi_win (which ignores its budget argument). *)
Lemma k4_phi_k1_compat : forall (N : nat) (B : Q),
  k4_phi_win N B == kik_phi_win N B.
Proof.
  intros N B.
  unfold k4_phi_win, kik_phi_win, pq_slack, qof_nat, inject_Z, Qmult, Qeq, Qplus.
  cbn [Qnum Qden ppow16 Pos.mul]. ring.
(* GRADE: M *)
Defined.

(* k2-COMPATIBILITY: the k4 modulus coincides with the k2 certificate       *)
(* modulus ki2_win_mod at budget 1 (philipp_kernel_inhabit_k2.v:69). *)
Lemma k4_phi_k2_compat : forall (N : nat) (B : Q),
  k4_phi_win N B == ki2_win_mod N (1#1).
Proof.
  intros N B.
  unfold k4_phi_win, ki2_win_mod, pq_slack, qof_nat, inject_Z, Qmult, Qeq, Qplus.
  cbn [Qnum Qden ppow16 Pos.mul]. ring.
(* GRADE: M *)
Defined.

(* k3-COMPATIBILITY: the k4 modulus coincides with the k3 constructor at    *)
(* zero budget (k3_phi_win N 0 = 9/8 * N + 0). *)
Lemma k4_phi_k3_compat : forall (N : nat) (B : Q),
  k4_phi_win N B == k3_phi_win N (0#1).
Proof.
  intros N B.
  unfold k4_phi_win, k3_phi_win, k3_phi_fun, pq_slack, qof_nat, inject_Z, Qmult, Qeq, Qplus.
  cbn [Qnum Qden ppow16 Pos.mul]. ring.
(* GRADE: M *)
Defined.

(* Constructor positivity for nonnegative horizons. *)
Lemma k4_phi_pos : forall (N : nat) (B : Q), (0 <= k4_phi_win N B)%Q.
Proof.
  intros N B.
  pose proof (pq_qof_nat_nonneg N) as HN.
  assert (Hc0 : (0 <= (1#1) + pq_slack 1)%Q)
    by (pose proof (pq_slack_pos 1); lra).
  pose proof (pq_mult_le_compat_l (0#1) ((1#1) + pq_slack 1) (qof_nat N)
    Hc0 HN) as HM.
  unfold k4_phi_win. lra.
(* GRADE: M *)
Defined.

(* -- *)
(* Section 2.  The slice face anchor: k4_kernel_slice_face, the k4 holder   *)
(* of the k3_kernel_slice_face family (philipp_kernel_inhabit_k3.v:229-230), *)
(* is declared and kept UNINHABITED (E-a anchor).  The Section 0 theorem    *)
(* proves exactly why minting an inhabitant with a placeholder modulus      *)
(* would be vacuous: the envelope tracks interval length, not orbit         *)
(* structure, and every orbit passes the slot bound.  The sharp             *)
(* Philipp-type modulus stays the registered open gap K1/G-2.  No theorem   *)
(* below claims an inhabitant.                                              *)
(* -- *)

Definition k4_kernel_slice_face (u : nat -> Q) (B : Q) : Prop :=
  pq_QI_pred u k4_phi_win B.

(* The universal slot bound restated through the slack-derived modulus:     *)
(* the k3 universal certificate transfers by the k3-compatibility face.     *)
Theorem k4_dev_universal_slot : forall (u : nat -> Q) (N : nat) (a b : Q),
  pq_wf a b -> kik_dev u N a b <= k4_phi_win N (1#1).
Proof.
  intros u N a b Hwf.
  change (k3_dev u N a b <= k4_phi_win N (1#1)).
  pose proof (k4_phi_k3_compat N (1#1)) as HE.
  apply (Qle_trans _ (k3_phi_win N (0#1))).
  - apply k3_dev_universal_slot. exact Hwf.
  - lra.
(* GRADE: T *)
Defined.

(* -- *)
(* Section 3.  The 48-slot QI-instance battery: two orbits (the constant    *)
(* 3/8 orbit pq_uconst, philipp_qi_face.v:598, and the new 3-cycle orbit    *)
(* k4_orbit_tri) x four horizons {2, 4, 7, 11} x six intervals E1..E6       *)
(* (qi_x16.v:570-575) = 48 instances, plus the slot-count witnesses (exact  *)
(* 48, lower witness >= 36 doubling k3's >= 18), plus value gates against   *)
(* the k1-k3 faces.  Zero floats, all vm_compute.                           *)
(* -- *)

(* The new 3-cycle orbit: period 3 over {1/2, 1/4, 3/8}, all points in      *)
(* [0,1); distinct from the k1 zero orbit, the k3 alternating orbit and the *)
(* constant 3/8 orbit.                                                      *)
Definition k4_orbit_tri : nat -> Q :=
  fun n => if Nat.eqb (Nat.modulo n 3) 0 then (1#2)
           else if Nat.eqb (Nat.modulo n 3) 1 then (1#4) else (3#8).

Definition k4_orbit_of_tag (t : bool) : nat -> Q :=
  if t then pq_uconst else k4_orbit_tri.

(* Slots: tag true = pq_uconst, tag false = k4_orbit_tri;                   *)
(* N in {2, 4, 7, 11}; intervals E1..E6.  48 instances. *)
Definition k4_slot_list : list (bool * nat * (Q * Q)) :=
  (true, 2%nat, E1) :: (true, 2%nat, E2) :: (true, 2%nat, E3) ::
  (true, 2%nat, E4) :: (true, 2%nat, E5) :: (true, 2%nat, E6) ::
  (true, 4%nat, E1) :: (true, 4%nat, E2) :: (true, 4%nat, E3) ::
  (true, 4%nat, E4) :: (true, 4%nat, E5) :: (true, 4%nat, E6) ::
  (true, 7%nat, E1) :: (true, 7%nat, E2) :: (true, 7%nat, E3) ::
  (true, 7%nat, E4) :: (true, 7%nat, E5) :: (true, 7%nat, E6) ::
  (true, 11%nat, E1) :: (true, 11%nat, E2) :: (true, 11%nat, E3) ::
  (true, 11%nat, E4) :: (true, 11%nat, E5) :: (true, 11%nat, E6) ::
  (false, 2%nat, E1) :: (false, 2%nat, E2) :: (false, 2%nat, E3) ::
  (false, 2%nat, E4) :: (false, 2%nat, E5) :: (false, 2%nat, E6) ::
  (false, 4%nat, E1) :: (false, 4%nat, E2) :: (false, 4%nat, E3) ::
  (false, 4%nat, E4) :: (false, 4%nat, E5) :: (false, 4%nat, E6) ::
  (false, 7%nat, E1) :: (false, 7%nat, E2) :: (false, 7%nat, E3) ::
  (false, 7%nat, E4) :: (false, 7%nat, E5) :: (false, 7%nat, E6) ::
  (false, 11%nat, E1) :: (false, 11%nat, E2) :: (false, 11%nat, E3) ::
  (false, 11%nat, E4) :: (false, 11%nat, E5) :: (false, 11%nat, E6) :: nil.

Definition k4_slot_ok (s : bool * nat * (Q * Q)) : bool :=
  match s with
  | (t, N, (a, b)) =>
      Qle_bool (kik_dev (k4_orbit_of_tag t) N a b) (k4_phi_win N (1#1))
  end.

(* THE QI-INSTANCE BATTERY (ticket face C, 48 slots, all green). *)
Definition k4_qi_battery : bool :=
  forallb k4_slot_ok k4_slot_list.

Definition k4_dev_slot_count : nat := length k4_slot_list.

(* Slot-count witnesses: exact 48, and the >= 36 lower witness doubling the *)
(* k3 slice's >= 18. *)
Example k4_slot_count_exact_ok : Nat.eqb k4_dev_slot_count 48 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k4_slot_count_ge36_ok : Nat.leb 36 k4_dev_slot_count = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k4_qi_battery_ok : k4_qi_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Section 4.  The depth battery: the 7-row slack scaling-law certification *)
(* (k = 1..7) plus the 8-row slack envelope certification (k = 1..8), with  *)
(* exact count witnesses.                                                   *)
(* -- *)

Definition k4_scale_ratio_rows : bool :=
  forallb (fun k => Qeq_bool (pq_slack (S k)) ((1#16) * pq_slack k)) (seq 1 7).

Definition k4_env_rows : bool :=
  forallb (fun k => Qle_bool (pq_slack k) (1#8)) (seq 1 8).

Definition k4_ratio_count : nat := length (seq 1 7).
Definition k4_env_count : nat := length (seq 1 8).

Example k4_scale_ratio_rows_ok : k4_scale_ratio_rows = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k4_env_rows_ok : k4_env_rows = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k4_ratio_count_exact_ok : Nat.eqb k4_ratio_count 7 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k4_env_count_exact_ok : Nat.eqb k4_env_count 8 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Section 5.  Value gates (probe-verified pins; extends the k1-k3 pinned   *)
(* values to the k4 faces and to depth 2-3 shadow frequencies).             *)
(* -- *)

(* slack 2 = 2/256 = 1/128 exactly (the scaling law at k = 1). *)
Example k4_slack2_pin : Qeq_bool (pq_slack 2) (1#128) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Depth-2 shadow frequency of E4 = [0,1/32): 8 of the 256 level-2 cells    *)
(* meet, so sf = 8/256 = 1/32 exactly (extends the depth-1 pin 1/16). *)
Example k4_sf2_E4_pin :
  Qeq_bool (pq_shadowfreq 2 (fst E4) (snd E4)) (1#32) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Depth-3 shadow frequency of E6 = [0,1): every one of the 4096 level-3    *)
(* cells meets, so sf = 1 exactly (the envelope saturation row). *)
Example k4_sf3_E6_pin :
  Qeq_bool (pq_shadowfreq 3 (fst E6) (snd E6)) (1#1) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Deviation value gate at (zero orbit, N = 11, E4): |11 - 11/16| = 165/16  *)
(* exactly (extends the k2 pin 105/16 at N = 7). *)
Example k4_dev11_E4_pin :
  Qeq_bool (kik_dev kik_orbit0 11%nat (fst E4) (snd E4)) (165#16) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Modulus value gate: k4_phi_win 11 1 = 99/8 (the k3 phi pin shape at the  *)
(* new horizon 11). *)
Example k4_phi11_pin :
  Qeq_bool (k4_phi_win 11%nat (1#1)) (99#8) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Visit-count gate for the new 3-cycle orbit: over the first 4 points      *)
(* (1/2, 1/4, 3/8, 1/2) the window E1 = [1/4,3/8) is visited exactly once. *)
Example k4_vis_tri_pin :
  Nat.eqb (pq_vis_count k4_orbit_tri 4%nat (1#4) (3#8)) 1 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Section 6.  Negative controls: three designed-red instances (all         *)
(* expected false), zero floats.  Each tamper targets a k4-specific face.   *)
(* -- *)

(* Negative control 1 (designed false): scaling-law tamper.  Claiming the   *)
(* depth-2 slack equals the depth-1 slack: 1/128 = 1/8 is false: must FAIL. *)
Definition k4_nc1 : bool := Qeq_bool (pq_slack 2) (pq_slack 1).

(* Negative control 2 (designed false): envelope anti-monotone tamper.      *)
(* Claiming slack 1 <= slack 2 (the slack would GROW with depth): must FAIL.*)
Definition k4_nc2 : bool := Qle_bool (pq_slack 1) (pq_slack 2).

(* Negative control 3 (designed false): slot-count tamper.  Claiming the    *)
(* battery carries 47 slots: the true count is 48: must FAIL.               *)
Definition k4_nc3 : bool := Nat.eqb k4_dev_slot_count 47.

Example k4_nc1_red : k4_nc1 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k4_nc2_red : k4_nc2 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k4_nc3_red : k4_nc3 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* The designed-red aggregate: green iff all three controls are red. *)
Definition k4_neg_battery : bool :=
  negb k4_nc1 && negb k4_nc2 && negb k4_nc3.

Example k4_neg_battery_ok : k4_neg_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Four-evidence close: assumption audit of every named face.  Every line   *)
(* below must report Closed under the global context.                       *)
(* -- *)

Print Assumptions k4_slack1_eq.
Print Assumptions k4_slack_rec.
Print Assumptions k4_slack_anti_mono.
Print Assumptions k4_slack_le_first.
Print Assumptions k4_scaled_window_face.
Print Assumptions k4_depth_uniform_envelope.
Print Assumptions k4_slack1_env.
Print Assumptions k4_phi_k1_compat.
Print Assumptions k4_phi_k2_compat.
Print Assumptions k4_phi_k3_compat.
Print Assumptions k4_phi_pos.
Print Assumptions k4_dev_universal_slot.
Print Assumptions k4_kernel_slice_face.
Print Assumptions k4_slot_count_exact_ok.
Print Assumptions k4_slot_count_ge36_ok.
Print Assumptions k4_qi_battery_ok.
Print Assumptions k4_scale_ratio_rows_ok.
Print Assumptions k4_env_rows_ok.
Print Assumptions k4_ratio_count_exact_ok.
Print Assumptions k4_env_count_exact_ok.
Print Assumptions k4_slack2_pin.
Print Assumptions k4_sf2_E4_pin.
Print Assumptions k4_sf3_E6_pin.
Print Assumptions k4_dev11_E4_pin.
Print Assumptions k4_phi11_pin.
Print Assumptions k4_vis_tri_pin.
Print Assumptions k4_nc1_red.
Print Assumptions k4_nc2_red.
Print Assumptions k4_nc3_red.
Print Assumptions k4_neg_battery_ok.
