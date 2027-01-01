(* Five-field header (landing compliance, batch SETCI-RSI-PRBATCH-20270101; content bytes follow). *)
(* Mission. Second slice (k2) of the K1 kernel-signature inhabitation program:  *)
(*   the explicit window-modulus constructor ki2_win_mod at N in {7, 11}, a     *)
(*   twelve-slot QI-instance battery over the six Brick D intervals E1..E6      *)
(*   (vm_compute green), a slot-count >= 12 machine witness, an unconditional   *)
(*   slot-certificate theorem ki2_slot_cert_auto (|dev| <= N * 9/8 for every    *)
(*   admissible interval, every horizon, every orbit), and one designed-red     *)
(*   negative control.                                                          *)
(* Dependencies. qi_x16 (qcount, qlt_bool, qof_nat, E1..E6); philipp_qi_face    *)
(*   (pq_wf, pq_vis_count, pq_shadowfreq, pq_window_upper_frac,                 *)
(*   pq_window_lower_frac, pq_qof_nat_nonneg, pq_mult_le_compat_l);             *)
(*   philipp_kern_inhabit_k1 (kik_dev, kik_orbit0, kik_kernel_slice_face);      *)
(*   Stdlib QArith surface only.                                                *)
(* References. Precedent EXP-20261227-0004 (slice k1 = philipp_kern_inhabit_k1.v); *)
(*   philipp_kern_inhabit_k1.v:261-262 (kik_kernel_slice_face, kept uninhabited *)
(*   here); philipp_qi_face.v:396-399 (pq_QI_pred), :268-297 (window pair);     *)
(*   qi_x16.v:216-219 (qcount), :570-575 (E1..E6); anti-duplication scout       *)
(*   verdict ADJUST of batch SETCI-RSI-PRBATCH-20270101-W2 (rename: "kernel"    *)
(*   spelled in full; k2 not sk); shared canon SHARED-PI-NORM-20261226 (E-a     *)
(*   honesty anchor).                                                           *)
(* Constructivity. Born-clean: no assumption vernacular, no proof holes, no     *)
(*   classical reals surface (Stdlib QArith only); rocqchk reports an empty     *)
(*   assumption section and every Print Assumptions face reads Closed under     *)
(*   the global context; all evaluation on exact Q/Z arithmetic via             *)
(*   vm_compute, zero floats; statement faces bool-carried except the marked    *)
(*   bridge slot (pure Prop proof carrier, template T16 precedent).             *)
(* Build. coqc -native-compiler no -q -Q <sbx> "" philipp_kernel_inhabit_k2.v;  *)
(*   rocqchk -o -bytecode-compiler yes -Q <sbx> "" philipp_kernel_inhabit_k2.   *)
(* ========================================================================= *)
(* philipp_kernel_inhabit_k2.v - Wave SETCI-RSI-PRBATCH-20270101-W2, seat    *)
(* T6 (mint seat 5).  Second slice of the K1 kernel-signature inhabitation   *)
(* program (slice k1 = EXP-20261227-0004).                                   *)
(*                                                                           *)
(* Name-boundary note (scout verdict ADJUST).  This module spells "kernel"   *)
(*   in full: philipp_kernel_inhabit_k2.  The suffix k2 indexes the second   *)
(*   slice of the K1 kernel-signature program; it is UNRELATED to the "sk"   *)
(*   suffix of the upstream tip-tree file philipp_tri_kernel_sk.v, whose     *)
(*   ZERO-CARRIER INHABITATION SPOT block (:824/:828) and tri-kernel window  *)
(*   regime are a different face.  No statement, definition, or window       *)
(*   constant of that sk file is consumed, duplicated, or inhabited here.    *)
(*   The window regime of this slice is the placeholder modulus              *)
(*   N * 9/8 at N in {7, 11} over E1..E6 (qi_x16.v:570-575): twelve slots.   *)
(*                                                                           *)
(* E-a honesty anchor (SHARED-PI-NORM-20261226).  kik_kernel_slice_face      *)
(*   (philipp_kern_inhabit_k1.v:261-262) is imported here and kept WITHOUT   *)
(*   an inhabitant: no term of type kik_kernel_slice_face u B is constructed *)
(*   for any orbit u or budget B in this file, and no analytic content is    *)
(*   claimed for the window modulus.  The 9/8 placeholder carries zero       *)
(*   analytic content; the battery rows are instance-level evidence only;    *)
(*   the sharp Philipp-type modulus remains the registered open gap K1/G-2.  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Require Import qi_x16.
Require Import philipp_qi_face.
Require Import philipp_kern_inhabit_k1.

Open Scope Q_scope.

(* -- *)
(* Section 0.  Slice-2 constructor and deviation faces (both Set-carried,   *)
(* computable; the modulus is a zero-content placeholder, E-a anchor).      *)
(* -- *)

(* The slice-2 window-modulus constructor: phi_win(N, B) = N * 9/8.  Same   *)
(* placeholder shape as the slice-1 constructor kik_phi_win                 *)
(* (philipp_kern_inhabit_k1.v:247); instantiated below at N in {7, 11}.     *)
(* No analytic content is claimed for it (E-a anchor).                      *)
Definition ki2_win_mod (N : nat) (B : Q) : Q := qof_nat N * (9#8).

(* The slice-2 deviation instance at (u, N, a, b): visits minus the horizon *)
(* scaled depth-1 shadow frequency, without the absolute value (the abs is  *)
(* applied explicitly where needed, matching the slice-1 face kik_dev at    *)
(* philipp_kern_inhabit_k1.v:255-256).                                      *)
Definition ki2_dev_raw (u : nat -> Q) (N : nat) (a b : Q) : Q :=
  qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq 1 a b.

(* The slice-2 deviation face coincides with the slice-1 deviation face    *)
(* kik_dev (definitional equality; the battery rows below consume kik_dev   *)
(* directly, so the certificate covers exactly the battery quantity).       *)
Lemma ki2_dev_abs_match : forall (u : nat -> Q) (N : nat) (a b : Q),
  kik_dev u N a b = Qabs (ki2_dev_raw u N a b).
Proof. intros u N a b. reflexivity.
(* GRADE: C *)
Qed.

(* -- *)
(* Section 1.  Generic caps: visit-count bound (induction), cast monotone,  *)
(* slack value at depth 1, depth-1 shadow-frequency window bounds.          *)
(* -- *)

(* THE VISIT-COUNT CAP.  The boolean enumeration qcount never exceeds its   *)
(* horizon (induction on n; qi_x16.v:216-219 definition).                   *)
Lemma ki2_qcount_le : forall (f : nat -> bool) (n : nat), (qcount f n <= n)%nat.
Proof.
  intros f n. induction n as [|m IH]; cbn [qcount].
  - lia.
  - destruct (f m); lia.
(* GRADE: T *)
Qed.

(* Monotone cast: qof_nat reflects the nat order (Qle via Qnum/Qden).       *)
Lemma ki2_qof_nat_le : forall m n : nat, (m <= n)%nat -> qof_nat m <= qof_nat n.
Proof.
  intros m n H. unfold qof_nat, Qle, inject_Z. cbn [Qnum Qden].
  rewrite !Z.mul_1_r. apply Nat2Z.inj_le. exact H.
(* GRADE: M *)
Qed.

(* The depth-1 window slack pq_slack 1 = 2/16 is exactly 1/8 (both one-     *)
(* sided faces; consumed by the two window-bound lemmas below).             *)
Lemma ki2_slack1_le : pq_slack 1 <= (1#8)%Q.
Proof.
  unfold pq_slack, Qle. cbn [ppow16 Qnum Qden Pos.mul]. lia.
(* GRADE: M *)
Qed.

Lemma ki2_slack1_ge : (1#8)%Q <= pq_slack 1.
Proof.
  unfold pq_slack, Qle. cbn [ppow16 Qnum Qden Pos.mul]. lia.
(* GRADE: M *)
Qed.

(* Depth-1 shadow-frequency upper cap: sf(1,E) <= 9/8 for every admissible  *)
(* E (consumes the qi_x16 window receipt pq_window_upper_frac,              *)
(* philipp_qi_face.v:268-269, plus the slack value 1/8 and wf bound b<=1).  *)
Lemma ki2_sf1_le_9_8 : forall (a b : Q), pq_wf a b ->
  pq_shadowfreq 1 a b <= (9#8)%Q.
Proof.
  intros a b Hwf. pose proof (pq_window_upper_frac 1 a b Hwf) as HU.
  pose proof ki2_slack1_le as HS. destruct Hwf as [Ha [Hab Hb]].
  lra.
(* GRADE: M *)
Qed.

(* Depth-1 shadow-frequency lower cap: sf(1,E) >= -1/8 for every admissible *)
(* E (consumes pq_window_lower_frac, philipp_qi_face.v:296-297, plus the    *)
(* slack UPPER value slack 1 <= 1/8 and wf bound a<=b: sf >= (b-a) - slack  *)
(* >= 0 - 1/8.  This is the negativity side the certificate's lra chain     *)
(* needs on the scaled product term.                                        *)
Lemma ki2_sf1_ge_m1_8 : forall (a b : Q), pq_wf a b ->
  (-1#8)%Q <= pq_shadowfreq 1 a b.
Proof.
  intros a b Hwf. pose proof (pq_window_lower_frac 1 a b Hwf) as HL.
  pose proof ki2_slack1_le as HS. destruct Hwf as [Ha [Hab Hb]].
  lra.
(* GRADE: M *)
Qed.

(* -- *)
(* Section 2.  THE UNCONDITIONAL SLOT CERTIFICATE (the slice-2 strengthening *)
(* over slice 1: the six-premise slot bound of k1                           *)
(* (kik_dev_window_bound_slot, philipp_kern_inhabit_k1.v:272-284) is here   *)
(* discharged outright by the visit-count cap plus the qi_x16 window       *)
(* receipt).  Still zero analytic content for the modulus: the bound is the *)
(* placeholder 9/8 > 1, not any sharp Philipp-type estimate (E-a anchor).   *)
(* -- *)

Theorem ki2_slot_cert_auto : forall (u : nat -> Q) (N : nat) (a b : Q),
  pq_wf a b -> Qabs (ki2_dev_raw u N a b) <= ki2_win_mod N (1#1).
Proof.
  intros u N a b Hwf. unfold ki2_win_mod, ki2_dev_raw.
  assert (HVn : (pq_vis_count u N a b <= N)%nat)
    by (unfold pq_vis_count; apply ki2_qcount_le).
  pose proof (ki2_qof_nat_le (pq_vis_count u N a b) N HVn) as HV.
  pose proof (pq_qof_nat_nonneg (pq_vis_count u N a b)) as HV0.
  pose proof (pq_qof_nat_nonneg N) as HN0.
  pose proof (ki2_sf1_le_9_8 a b Hwf) as HS.
  pose proof (ki2_sf1_ge_m1_8 a b Hwf) as HSm.
  assert (HMS : (qof_nat N * pq_shadowfreq 1 a b <= qof_nat N * (9#8))%Q)
    by (apply (pq_mult_le_compat_l (pq_shadowfreq 1 a b) (9#8)%Q (qof_nat N));
        assumption).
  assert (HMSm : (qof_nat N * (-1#8)%Q <= qof_nat N * pq_shadowfreq 1 a b)%Q)
    by (apply (pq_mult_le_compat_l (-1#8)%Q (pq_shadowfreq 1 a b) (qof_nat N));
        assumption).
  apply Qabs_Qle_condition. split; lra.
(* GRADE: M *)
Qed.

(* -- *)
(* Section 3.  The N in {7, 11} QI-instance battery: twelve slots           *)
(* ({7, 11} x E1..E6, qi_x16.v:570-575), all vm_compute green, plus the     *)
(* slot-count >= 12 witness, a pinned deviation value at (N = 7, E4), and   *)
(* one designed-red negative control (tightened wrong modulus).             *)
(* -- *)

Definition ki2_N7 : nat := 7%nat.
Definition ki2_N11 : nat := 11%nat.

(* The twelve battery slots: N in {7, 11} x the six Brick D intervals. *)
Definition ki2_slot_list : list (nat * (Q * Q)) :=
  (ki2_N7, E1) :: (ki2_N7, E2) :: (ki2_N7, E3) :: (ki2_N7, E4) :: (ki2_N7, E5) ::
  (ki2_N7, E6) :: (ki2_N11, E1) :: (ki2_N11, E2) :: (ki2_N11, E3) :: (ki2_N11, E4) ::
  (ki2_N11, E5) :: (ki2_N11, E6) :: nil.

(* Per-slot boolean certificate: |dev| <= phi_win(N, 1) (abs via kik_dev). *)
Definition ki2_slot_ok (u : nat -> Q) (N : nat) (ab : Q * Q) : bool :=
  Qle_bool (kik_dev u N (fst ab) (snd ab)) (ki2_win_mod N (1#1)).

(* THE QI-INSTANCE BATTERY (twelve slots, all green). *)
Definition ki2_qi_battery : bool :=
  forallb (fun s => ki2_slot_ok kik_orbit0 (fst s) (snd s)) ki2_slot_list.

(* Slot-count face and the >= 12 witness. *)
Definition ki2_slot_count : nat := length ki2_slot_list.

Definition ki2_slot_count_ok : bool := Nat.leb 12 ki2_slot_count.

(* SLOT-COUNT WITNESS (ticket face): the battery carries at least 12 QI     *)
(* instances; exactly 12 slots = {7, 11} x {E1..E6}.                        *)
Example ki2_slot_count_ge12 : ki2_slot_count_ok = true.
Proof. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* THE QI-INSTANCE BATTERY VERDICT (twelve slots, all green). *)
Example ki2_qi_battery_ok : ki2_qi_battery = true.
Proof. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* Value-gate witness at (N = 7, E4 = [0, 1/32)): the constant-zero orbit   *)
(* sits in E4 (7 visits), the depth-1 shadow frequency is 1/16              *)
(* (qi16_meet at qi_x16.v:254-256: exactly cell 0 meets [0, 1/32)), so the  *)
(* deviation is |7 - 7/16| = 105/16, pinned exactly.                        *)
Example ki2_dev7_E4_value_ok :
  Qeq_bool (kik_dev kik_orbit0 7%nat (fst E4) (snd E4)) (105#16) = true.
Proof. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* Negative control (designed red): the tightened WRONG modulus N/16 at     *)
(* slot (N = 11, E4).  There dev = 11 - 11/16 = 165/16 > 11/16: must FAIL.  *)
Definition ki2_nc1 : bool :=
  Qle_bool (kik_dev kik_orbit0 11%nat (fst E4) (snd E4)) (qof_nat 11 * (1#16)).

Example ki2_nc1_red : ki2_nc1 = false.
Proof. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* -- *)
(* Four-evidence close: assumption audit of the named faces.  Every audit   *)
(* line below must report Closed under the global context; the final line   *)
(* anchors the imported face kik_kernel_slice_face, which this file keeps   *)
(* WITHOUT an inhabitant (E-a honesty anchor above): its body carries zero  *)
(* assumptions and no term of that face is constructed here.                *)
(* -- *)

Print Assumptions ki2_dev_abs_match.
Print Assumptions ki2_qcount_le.
Print Assumptions ki2_qof_nat_le.
Print Assumptions ki2_slack1_le.
Print Assumptions ki2_slack1_ge.
Print Assumptions ki2_sf1_le_9_8.
Print Assumptions ki2_sf1_ge_m1_8.
Print Assumptions ki2_slot_cert_auto.
Print Assumptions ki2_slot_count_ge12.
Print Assumptions ki2_qi_battery_ok.
Print Assumptions ki2_dev7_E4_value_ok.
Print Assumptions ki2_nc1_red.
Print Assumptions kik_kernel_slice_face.
