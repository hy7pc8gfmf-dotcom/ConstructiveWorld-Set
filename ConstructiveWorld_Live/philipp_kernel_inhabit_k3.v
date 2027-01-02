(* Five-field header (landing compliance, batch SETCI-RSI-PRBATCH-20270101; content bytes follow). *)
(* Mission. Third slice of the kernel-signature inhabitation program (k1 =
   strict-decrease of the BBP summand k(n), k2 = the first QI-instance
   battery, both landed): the k3 slice adds (A) a window-modulus constructor
   family k3_phi_fun / k3_phi_win with monotonicity, positivity and
   k1-compatibility faces, (B) a two-sided slot bound that discharges the
   visit-count premise k1 left open (kik_dev_window_bound_slot), giving a
   universal slot-level validation of the placeholder modulus for EVERY
   orbit, (C) a 36-slot QI-instance battery over two orbits x three horizons
   x six intervals with a slot-count witness (exact 36, and the strictly
   stronger lower witness >= 18), and (D) three designed-red negative
   controls.  The slice face k3_kernel_slice_face stays UNINHABITED: no
   pq_QI_pred inhabitant is minted anywhere in this file (E-a anchor). *)
(* Dependencies. qi_x16, philipp_qi_face, philipp_kern_inhabit_k1 (all in
   batch, .vo closed in sbx); Stdlib QArith surface only. *)
(* References. Wave SETCI-RSI-PRBATCH-20270101, ticket WT4
   philipp_kernel_inhabit_k3 (scout verdict GO); philipp_kern_inhabit_k1.v
   (slice ancestor: kik_phi_win :247, kik_kernel_slice_face :261-262,
   kik_dev_window_bound_slot :272-284, 12-slot battery :293-314);
   philipp_qi_face.v:260-264 (pq_shadowfreq/pq_slack), :268-320 (window
   upper/lower), :367-372 (pq_vis_count), :396-399 (pq_QI_pred);
   qi_x16.v:573-577 (E1..E6 battery intervals).  Shared canon
   SHARED-PI-NORM-20261226 honesty anchor (E-a). *)
(* Constructivity. No assumed facts, nothing admitted, no classical
   escapes; rocqchk reports the global context assumption-free.  All
   statement faces are Q-carried or Prop-carried closed statements; every
   named face audits assumption-free (Print Assumptions: Closed under the
   global context).  Honest-content note (E-a anchor): the two-sided slot
   bound shows the placeholder modulus 9N/8 + B carries ZERO analytic
   content (every orbit passes at slot level), which is exactly why no
   pq_QI_pred inhabitant is minted here - the sharp Philipp-type modulus
   remains the registered open gap K1/G-2. *)
(* Build. coqc -native-compiler no -q -Q . "" philipp_kernel_inhabit_k3.v;
   rocqchk -o -bytecode-compiler yes -Q . "" philipp_kernel_inhabit_k3. *)
(* Grading. C/M/T house rubric, tags inline before every close:
   distribution T=3, M=9, C=13 over 25 graded faces. *)
(* ========================================================================= *)
(* philipp_kernel_inhabit_k3.v - W3 minting wave, seat W3-WT4 (ticket WT4).  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Require Import qi_x16 philipp_qi_face philipp_kern_inhabit_k1.

Open Scope Q_scope.

(* -- *)
(* Section 0.  k3-side generic helpers: Q monotone transfer of qof_nat and  *)
(* the universal visit-count bound (k1 left this premise undischarged).     *)
(* -- *)

(* Monotone transfer: nat order lifts into Q through qof_nat. *)
Lemma k3_qof_le : forall m n : nat, (m <= n)%nat -> (qof_nat m <= qof_nat n)%Q.
Proof.
  intros m n H. unfold qof_nat, inject_Z, Qle. cbn [Qnum Qden].
  rewrite Z.mul_1_r, Z.mul_1_r. apply Nat2Z.inj_le. exact H.
(* GRADE: M *)
Defined.

(* THE UNIVERSAL VISIT-COUNT BOUND: every orbit visits any window at most N *)
(* times in the first N points.  This discharges the vis-count premise of   *)
(* the k1 slice's conditional slot bound (kik_dev_window_bound_slot).       *)
Lemma k3_vis_le : forall (u : nat -> Q) (N : nat) (a b : Q),
  (pq_vis_count u N a b <= N)%nat.
Proof.
  intros u N a b. unfold pq_vis_count. induction N as [|m IH]; cbn [qcount].
  - lia.
  - destruct (pq_in_ho a b (u m)); lia.
(* GRADE: T *)
Defined.

(* -- *)
(* Section 1.  The window-modulus constructor family (ticket face: window   *)
(* constructor).  k3_phi_fun scales the horizon by a rational constant and  *)
(* adds the budget B; k3_phi_win instantiates the scale at 9/8, the exact   *)
(* zero-content placeholder scale of the k1 slice.                          *)
(* -- *)

Definition k3_phi_fun (c : Q) (N : nat) (B : Q) : Q := c * qof_nat N + B.

Definition k3_phi_win (N : nat) (B : Q) : Q := k3_phi_fun (9#8) N B.

(* The 9/8 placeholder scale is positive (literal face). *)
Lemma k3_9_8_pos : (0 <= (9#8))%Q.
Proof. unfold Qle. cbn [Qnum Qden]. lia.
(* GRADE: M *)
Defined.

(* Constructor monotonicity in the horizon N (needs the scale c >= 0;       *)
(* linear order transfer through the count scale). *)
Lemma k3_phi_fun_mono_N : forall (c : Q) (N1 N2 : nat) (B : Q),
  (0 <= c)%Q -> (N1 <= N2)%nat -> k3_phi_fun c N1 B <= k3_phi_fun c N2 B.
Proof.
  intros c N1 N2 B Hc0 H.
  pose proof (pq_mult_le_compat_l (qof_nat N1) (qof_nat N2) c
    (k3_qof_le N1 N2 H) Hc0) as HM.
  unfold k3_phi_fun. lra.
(* GRADE: M *)
Defined.

Corollary k3_phi_win_mono_N : forall (N1 N2 : nat) (B : Q),
  (N1 <= N2)%nat -> k3_phi_win N1 B <= k3_phi_win N2 B.
Proof.
  intros N1 N2 B H. apply (k3_phi_fun_mono_N (9#8)); [exact k3_9_8_pos | exact H].
(* GRADE: M *)
Defined.

(* Constructor monotonicity in the budget B. *)
Lemma k3_phi_win_mono_B : forall (N : nat) (B1 B2 : Q),
  B1 <= B2 -> k3_phi_win N B1 <= k3_phi_win N B2.
Proof.
  intros N B1 B2 H. unfold k3_phi_win, k3_phi_fun. lra.
(* GRADE: M *)
Defined.

(* Constructor positivity for nonnegative budgets. *)
Lemma k3_phi_win_pos : forall (N : nat) (B : Q),
  (0 <= B)%Q -> (0 <= k3_phi_win N B)%Q.
Proof.
  intros N B HB.
  pose proof (pq_qof_nat_nonneg N) as HN.
  pose proof (pq_mult_le_compat_l (0#1) (9#8) (qof_nat N) k3_9_8_pos HN) as HS.
  unfold k3_phi_win, k3_phi_fun. lra.
(* GRADE: M *)
Defined.

(* k1-COMPATIBILITY FACE (slice chaining): at zero budget the k3 window    *)
(* modulus coincides with the k1 slice's placeholder kik_phi_win (which     *)
(* ignores its budget argument).  The k3 constructor is therefore a strict  *)
(* extension of the k1 one, not a new analytic claim.                       *)
Lemma k3_phi_win_k1_compat : forall (N : nat) (B : Q),
  k3_phi_win N (0#1) == kik_phi_win N B.
Proof.
  intros N B.
  unfold k3_phi_win, k3_phi_fun, kik_phi_win. lra.
(* GRADE: M *)
Defined.

(* -- *)
(* Section 2.  Deviation face and the two-sided slot bound (the k3 slice's  *)
(* analytic increment over k1: the vis-count premise is discharged).        *)
(* -- *)

(* The QI deviation instance at (u, N, a, b): exactly the pq_QI_pred body   *)
(* at depth 1 (philipp_qi_face.v:396-399).                                  *)
Definition k3_dev (u : nat -> Q) (N : nat) (a b : Q) : Q :=
  Qabs (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq 1 a b).

(* The depth-1 window slack 2/16 = 1/8 is at most one eighth. *)
Lemma k3_slack1_le : pq_slack 1 <= (1#8)%Q.
Proof.
  unfold pq_slack, Qle. cbn [Qnum Qden]. cbn [ppow16]. lia.
(* GRADE: M *)
Defined.

(* Nonnegativity of the depth-1 shadow frequency on admissible windows,     *)
(* via the exact nat-count bridge qi16_closedZ.                             *)
Lemma k3_shadowfreq_nonneg : forall a b : Q, pq_wf a b ->
  (0 <= pq_shadowfreq 1 a b)%Q.
Proof.
  intros a b [Ha [Hab Hb]].
  unfold pq_shadowfreq. rewrite <- (qi16_closedZ 1 a b Ha Hab Hb).
  unfold Qle. cbn [Qnum Qden]. rewrite Z.mul_1_r, Z.mul_0_l.
  apply Nat2Z.is_nonneg.
(* GRADE: M *)
Defined.

(* THE TWO-SIDED SLOT BOUND (ticket face B increment).  For every orbit,    *)
(* every horizon and every admissible window, the depth-1 deviation is at   *)
(* most the zero-budget window modulus 9N/8.  Both one-sided shadow bounds  *)
(* (pq_window_upper_frac / pq_window_lower_frac) are lifted through the     *)
(* count scale qof_nat N >= 0; lra closes over the product atoms            *)
(* X = qof(vis), S = qof N * shadowfreq, P = qof N * (b-a), A = qof N *     *)
(* slack.  This is the placeholder-modulus validation: it holds for EVERY   *)
(* orbit, hence carries zero analytic content (E-a anchor; see Section 3).  *)
Theorem k3_dev_two_sided_slot : forall (u : nat -> Q) (N : nat) (a b : Q),
  pq_wf a b -> (pq_vis_count u N a b <= N)%nat ->
  k3_dev u N a b <= k3_phi_win N (0#1).
Proof.
  intros u N a b Hwf Hvis.
  pose proof (pq_window_upper_frac 1 a b Hwf) as HU.
  pose proof (pq_window_lower_frac 1 a b Hwf) as HL.
  pose proof (pq_qof_nat_nonneg (pq_vis_count u N a b)) as HX0.
  pose proof (pq_qof_nat_nonneg N) as HN0.
  pose proof (pq_slack_pos 1) as HS0.
  pose proof k3_slack1_le as HSl.
  destruct Hwf as [Ha [Hab Hb]].
  assert (HW0 : (0 <= b - a)%Q) by lra.
  assert (HW1 : (b - a <= (1#1))%Q) by lra.
  assert (HP0 : (qof_nat N * (0#1) <= qof_nat N * (b - a))%Q)
    by (apply pq_mult_le_compat_l; assumption).
  assert (HP1 : (qof_nat N * (b - a) <= qof_nat N * (1#1))%Q)
    by (apply pq_mult_le_compat_l; assumption).
  assert (HU2 : (qof_nat N * pq_shadowfreq 1 a b
                 <= qof_nat N * ((b - a) + pq_slack 1))%Q)
    by (apply pq_mult_le_compat_l; assumption).
  assert (HL2 : (qof_nat N * ((b - a) - pq_slack 1)
                 <= qof_nat N * pq_shadowfreq 1 a b)%Q)
    by (apply pq_mult_le_compat_l; assumption).
  assert (HS1 : (qof_nat N * pq_slack 1 <= qof_nat N * (1#8))%Q)
    by (apply pq_mult_le_compat_l; assumption).
  assert (HvisQ : (qof_nat (pq_vis_count u N a b) <= qof_nat N)%Q)
    by (apply k3_qof_le; exact Hvis).
  unfold k3_dev, k3_phi_win, k3_phi_fun.
  apply Qabs_Qle_condition. split; lra.
(* GRADE: T *)
Defined.

(* Universal corollary: the vis-count premise is always available, so the   *)
(* placeholder modulus validates at slot level for EVERY orbit whatsoever.  *)
Theorem k3_dev_universal_slot : forall (u : nat -> Q) (N : nat) (a b : Q),
  pq_wf a b -> k3_dev u N a b <= k3_phi_win N (0#1).
Proof.
  intros u N a b Hwf. apply k3_dev_two_sided_slot.
  - exact Hwf.
  - apply k3_vis_le.
(* GRADE: T *)
Defined.

(* -- *)
(* Section 3.  The slice face anchor: k3_kernel_slice_face, the k3 holder   *)
(* of the kik_kernel_slice_face family (philipp_kern_inhabit_k1.v:261-262), *)
(* is declared and kept UNINHABITED (E-a anchor).  Section 2 proves exactly *)
(* why minting an inhabitant with a placeholder modulus would be vacuous:   *)
(* every orbit passes the slot bound, so a claimed inhabitant would carry   *)
(* no Philipp-type analytic content.  The sharp modulus stays the           *)
(* registered open gap K1/G-2.  No theorem below claims an inhabitant.      *)
(* -- *)

Definition k3_kernel_slice_face (u : nat -> Q) (B : Q) : Prop :=
  pq_QI_pred u k3_phi_win B.

(* -- *)
(* Section 4.  QI-instance battery: 36 machine-verified slots = two orbits  *)
(* x three horizons x six intervals, plus the slot-count witness (exact 36  *)
(* and lower witness >= 18, strictly stronger than the k1 slice's >= 8),    *)
(* plus value gates against the k1 faces.  Zero floats, all vm_compute.     *)
(* -- *)

(* The two battery orbits: the nonzero constant 3/8 orbit (upstream         *)
(* pq_uconst, philipp_qi_face.v:598) and the alternating 1/4-1/2 orbit.     *)
(* Both are distinct from the k1 battery's zero orbit.                      *)
Definition k3_orbit_alt : nat -> Q :=
  fun n => if Nat.even n then (1#4) else (1#2).

Definition k3_orbit_of_tag (t : bool) : nat -> Q :=
  if t then pq_uconst else k3_orbit_alt.

(* Slots: tag true = pq_uconst, tag false = k3_orbit_alt;                   *)
(* N in {2, 4, 7}; intervals E1..E6 (qi_x16.v:573-577).  36 instances.      *)
Definition k3_slot_list : list (bool * nat * (Q * Q)) :=
  (true, 2%nat, E1) :: (true, 2%nat, E2) :: (true, 2%nat, E3) ::
  (true, 2%nat, E4) :: (true, 2%nat, E5) :: (true, 2%nat, E6) ::
  (true, 4%nat, E1) :: (true, 4%nat, E2) :: (true, 4%nat, E3) ::
  (true, 4%nat, E4) :: (true, 4%nat, E5) :: (true, 4%nat, E6) ::
  (true, 7%nat, E1) :: (true, 7%nat, E2) :: (true, 7%nat, E3) ::
  (true, 7%nat, E4) :: (true, 7%nat, E5) :: (true, 7%nat, E6) ::
  (false, 2%nat, E1) :: (false, 2%nat, E2) :: (false, 2%nat, E3) ::
  (false, 2%nat, E4) :: (false, 2%nat, E5) :: (false, 2%nat, E6) ::
  (false, 4%nat, E1) :: (false, 4%nat, E2) :: (false, 4%nat, E3) ::
  (false, 4%nat, E4) :: (false, 4%nat, E5) :: (false, 4%nat, E6) ::
  (false, 7%nat, E1) :: (false, 7%nat, E2) :: (false, 7%nat, E3) ::
  (false, 7%nat, E4) :: (false, 7%nat, E5) :: (false, 7%nat, E6) :: nil.

Definition k3_slot_ok (s : bool * nat * (Q * Q)) : bool :=
  match s with
  | (t, N, (a, b)) =>
      Qle_bool (k3_dev (k3_orbit_of_tag t) N a b) (k3_phi_win N (1#1))
  end.

(* THE QI-INSTANCE BATTERY (ticket face B, 36 slots, all green). *)
Definition k3_qi_battery : bool :=
  forallb k3_slot_ok k3_slot_list.

(* Slot-count witness: exact count and the strictly stronger >= 18 lower    *)
(* witness (k1 witnessed >= 8 over its 12 slots).                           *)
Definition k3_slot_count : nat := length k3_slot_list.

Definition k3_slot_count_ok : bool := Nat.leb 18 k3_slot_count.

Example k3_slot_count_exact_ok : Nat.eqb k3_slot_count 36 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k3_slot_count_ge18_ok : k3_slot_count_ok = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k3_qi_battery_ok : k3_qi_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Value gates (probe-verified pins; extends the k1 value face k(1) =       *)
(* 106/819 to the next summand, the first difference, and the k3 faces).    *)
Example k3_k2_pin_ok : Qeq_bool (kik_k 2) (829#19635) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k3_delta1_pin_ok : Qeq_bool (kik_delta 1) (66779#765765) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k3_dec2_pin_ok : qlt_bool (kik_k 3) (kik_k 2) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k3_phi_pin_ok : Qeq_bool (k3_phi_win 2 (1#1)) (13#4) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k3_vis_pin_ok :
  Nat.eqb (pq_vis_count k3_orbit_alt 4 (1#4) (3#8)) 2 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k3_dev_pin_ok :
  Qeq_bool (k3_dev k3_orbit_alt 2 (1#4) (3#8)) (3#4) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Section 5.  Negative controls: three designed-red instances (all         *)
(* expected false), zero floats.                                            *)
(* -- *)

(* Negative control 1 (designed false): bound tamper.  The tightened wrong  *)
(* modulus N/16 at the slot (pq_uconst, N = 6, E1 = [1/4, 3/8)): the        *)
(* deviation is 3/4 (probe-pinned: vis = 0 by the half-open right end,      *)
(* shadowfreq = 1/8, so |0 - 6/8| = 3/4) which exceeds 6/16 = 3/8: must     *)
(* FAIL.                                                                    *)
Definition k3_nc1 : bool :=
  Qle_bool (k3_dev pq_uconst 6 (1#4) (3#8)) (qof_nat 6 * (1#16)).

(* Negative control 2 (designed false): constructor monotonicity tamper.    *)
(* Claiming phi(3, 1) <= phi(2, 1): 35/8 <= 26/8 is false: must FAIL.       *)
Definition k3_nc2 : bool :=
  Qle_bool (k3_phi_win 3 (1#1)) (k3_phi_win 2 (1#1)).

(* Negative control 3 (designed false): slot-count tamper.  Claiming the    *)
(* battery carries 35 slots: the true count is 36: must FAIL.               *)
Definition k3_nc3 : bool := Nat.eqb k3_slot_count 35.

Example k3_nc1_red : k3_nc1 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k3_nc2_red : k3_nc2 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k3_nc3_red : k3_nc3 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* The designed-red aggregate: green iff all three controls are red. *)
Definition k3_neg_battery : bool :=
  negb k3_nc1 && negb k3_nc2 && negb k3_nc3.

Example k3_neg_battery_ok : k3_neg_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Four-evidence close: assumption audit of every named face.  Every line   *)
(* below must report Closed under the global context.                       *)
(* -- *)

Print Assumptions k3_qof_le.
Print Assumptions k3_vis_le.
Print Assumptions k3_phi_fun_mono_N.
Print Assumptions k3_phi_win_mono_N.
Print Assumptions k3_phi_win_mono_B.
Print Assumptions k3_phi_win_pos.
Print Assumptions k3_phi_win_k1_compat.
Print Assumptions k3_slack1_le.
Print Assumptions k3_shadowfreq_nonneg.
Print Assumptions k3_dev_two_sided_slot.
Print Assumptions k3_dev_universal_slot.
Print Assumptions k3_slot_count_exact_ok.
Print Assumptions k3_slot_count_ge18_ok.
Print Assumptions k3_qi_battery_ok.
Print Assumptions k3_k2_pin_ok.
Print Assumptions k3_delta1_pin_ok.
Print Assumptions k3_dec2_pin_ok.
Print Assumptions k3_phi_pin_ok.
Print Assumptions k3_vis_pin_ok.
Print Assumptions k3_dev_pin_ok.
Print Assumptions k3_nc1_red.
Print Assumptions k3_nc2_red.
Print Assumptions k3_nc3_red.
Print Assumptions k3_neg_battery_ok.
