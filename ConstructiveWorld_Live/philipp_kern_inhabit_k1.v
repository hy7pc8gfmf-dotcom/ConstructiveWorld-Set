(* Five-field header (landing compliance, batch SETCI-RSI-PRBATCH-20270101; content bytes follow). *)
(* Mission. First slice of the K1 kernel-signature inhabitation program: strict
   decrease of the BBP summand k(n) as a universal Q-exact theorem, plus the
   constructive window-modulus constructor segment with a 12-slot QI battery. *)
(* Dependencies. qi_x16, philipp_qi_face (both in batch); Stdlib QArith surface only. *)
(* References. Wave PI-NORM-BREAKTHROUGH-20261226, ticket kern-inhabit-k1-slice-decreasing-kn. *)
(* Constructivity. Zero axioms, zero Admitted; rocqchk reports Axioms: <none>; Print
   Assumptions faces read Closed under the global context at landing. *)
(* Build. coqc -native-compiler no -q -Q <dir> "" philipp_kern_inhabit_k1.v; rocqchk -o
   -bytecode-compiler yes -Q <dir> "" philipp_kern_inhabit_k1. *)
(* ========================================================================= *)
(* philipp_kern_inhabit_k1.v - Wave PI-NORM-BREAKTHROUGH-20261226, seat      *)
(* kern-k1 (RED32-009, ticket kern-inhabit-k1-slice-decreasing-kn).         *)
(* Mission. First slice of the K1 kernel-signature inhabitation program:    *)
(*   (A) strict-decrease universal theorem for the BBP summand              *)
(*       k(n) = 4/(8n+1) - 2/(8n+4) - 1/(8n+5) - 1/(8n+6), n >= 1,          *)
(*       Q-exact, via an algebraic closed-form difference;                  *)
(*   (B) constructive implementation segment of the kernel signature face   *)
(*       kpl_kernel_sig (philipp_kernel_plug.v:115-116 unpacks to           *)
(*       exists phi, pq_QI_pred u phi B): the explicit window-modulus       *)
(*       constructor plus a 12-slot QI-instance battery machine-verified,   *)
(*       with three designed-red negative controls.                        *)
(* Dependencies. qi_x16 (qcount, qlt_bool, E1..E6); philipp_qi_face         *)
(*   (pq_QI_pred, pq_vis_count, pq_shadowfreq, pq_wf); stdlib QArith/Lqa.   *)
(*   philipp_kernel_plug itself is NOT required here: its upstream          *)
(*   philipp_residual_bound is absent on this host (registered deviation,   *)
(*   findings report section 4); the slice targets the unpacked conjunct    *)
(*   pq_QI_pred directly, which is the same face the plug's exists binds.   *)
(* References. philipp_kernel_plug.v:108-116 (type face + open gap note);   *)
(*   philipp_qi_face.v:141 (pq_wf), :386-389 (QI predicate); qi_x16.v:573-  *)
(*   577 (battery intervals); work-order 024 seat kern-k1 section; shared   *)
(*   canon SHARED-PI-NORM-20261226 (E-a honesty anchor).                    *)
(* Constructivity. Zero Axiom/Admitted/sorry/vm_cast_no_check/Reals; all    *)
(*   statement faces bool-carried (qlt_bool/Qeq_bool/Qle_bool) except the   *)
(*   marked bridge faces (pure Prop proof bridges, template T16 precedent). *)
(*   Main theorems Defined.  Inhabitation of the kernel signature is NOT    *)
(*   claimed anywhere: the window modulus is a zero-content placeholder,    *)
(*   the 12-slot battery is instance-level evidence only, and the sharp     *)
(*   analytic modulus stays the registered open gap K1/G-2 (E-a anchor).    *)
(* Build. coqc -native-compiler no -q -Q . "" philipp_kern_inhabit_k1.v     *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Require Import qi_x16.
Require Import philipp_qi_face.

Open Scope Q_scope.

(* -- *)
(* Section 0.  Cast helpers: positive-cast translator and Q comparison      *)
(* kernel steps (all probe-validated recipes, all Defined).                 *)
(* -- *)

(* The Z.of_nat/S translation kernel: Z.of_nat (S m) is definitionally the  *)
(* positive cast of Pos.of_succ_nat m.  This is the sole bridge between the *)
(* nat-indexed denominators 8n+c and the positive-typed Qmake denominators. *)
Lemma kik_zofnat_succ : forall m : nat,
  Z.of_nat (S m) = Z.pos (Pos.of_succ_nat m).
Proof. intro m. reflexivity. Defined.

(* Universal positive-cast translator: Pos.of_succ_nat m represents m+1.   *)
Lemma kik_pdz : forall m : nat, Z.pos (Pos.of_succ_nat m) = (Z.of_nat m + 1)%Z.
Proof.
  intro m. rewrite <- kik_zofnat_succ. apply Nat2Z.inj_succ.
Defined.

(* Two-term Q comparison kernel on Qmake shapes: reduces Qlt to one Z      *)
(* cross-product inequality (no Qdiv/Qinv anywhere in this file).          *)
Lemma kik_qlt2 : forall (x y : Z) (px py : positive),
  Z.lt (x * Z.pos py) (y * Z.pos px) -> Qlt (Qmake x px) (Qmake y py).
Proof.
  intros x y px py H. unfold Qlt. cbn [Qnum Qden]. exact H.
Defined.

(* Qeq transfer and minus-pos glue (linear, lra-closed).                   *)
Lemma kik_qlt_eq_glue : forall x y z : Q, x == y -> z < y -> z < x.
Proof. intros x y z H1 H2. lra. Defined.

Lemma kik_minus_pos : forall x y : Q, (0#1) < x - y -> y < x.
Proof. intros x y H. lra. Defined.

(* -- *)
(* Section 1.  The BBP summand face k(n) and the closed-form difference.    *)
(* -- *)

(* Denominator cast: kik_pd c n is the positive representing 8n+c+1, so    *)
(* kik_pd 0 n = 8n+1, kik_pd 3 n = 8n+4, kik_pd 4 n = 8n+5, kik_pd 5 n =   *)
(* 8n+6, and kik_pd c (S n) = 8n+c+9.  No Qinv/Qdiv: every term is a       *)
(* Qmake with a positive denominator by construction.                      *)
Definition kik_pd (c n : nat) : positive := Pos.of_succ_nat (8 * n + c).

(* THE BBP SUMMAND k(n) = 4/(8n+1) - 2/(8n+4) - 1/(8n+5) - 1/(8n+6), the   *)
(* exact Q face (ticket face, work-order 024 seat kern-k1).                *)
Definition kik_k (n : nat) : Q :=
  Qmake 4 (kik_pd 0 n) - Qmake 2 (kik_pd 3 n)
    - Qmake 1 (kik_pd 4 n) - Qmake 1 (kik_pd 5 n).

(* The first difference k(n) - k(n+1). *)
Definition kik_delta (n : nat) : Q := kik_k n - kik_k (S n).

(* Paired denominator product of the c-family: kik_ec c n represents       *)
(* (8n+c+1)(8n+c+9), the closed-form difference denominator per family.    *)
Definition kik_ec (c n : nat) : positive := kik_pd c n * kik_pd c (S n).

(* The closed-form difference face:                                        *)
(*   k(n) - k(n+1) = 32/((8n+1)(8n+9)) - 16/((8n+4)(8n+12))                *)
(*                   - 8/((8n+5)(8n+13)) - 8/((8n+6)(8n+14)).              *)
Definition kik_cform (n : nat) : Q :=
  Qmake 32 (kik_ec 0 n) - Qmake 16 (kik_ec 3 n)
    - Qmake 8 (kik_ec 4 n) - Qmake 8 (kik_ec 5 n).

(* Family-0 product comparison kernel: (8n+1)(8n+9) < (8n+c+1)(8n+c+9)     *)
(* for every c >= 3 (expands to 2cA + c^2 + 10c > 0 with A = 8n >= 0).      *)
Lemma kik_e0_lt : forall (c n : nat), (3 <= c)%nat ->
  Z.lt (Z.pos (kik_ec 0 n)) (Z.pos (kik_ec c n)).
Proof.
  intros c n Hc. unfold kik_ec, kik_pd.
  rewrite !Pos2Z.inj_mul, !Nat.mul_succ_r, !kik_pdz.
  pose proof (Nat2Z.is_nonneg n) as Hn. nia.
Defined.

(* Same-numerator Q comparison: m/e_c < m/e_0 whenever e_0 < e_c (m > 0).  *)
Lemma kik_e_qlt : forall (m : Z) (c n : nat), (0 < m)%Z -> (3 <= c)%nat ->
  Qlt (Qmake m (kik_ec c n)) (Qmake m (kik_ec 0 n)).
Proof.
  intros m c n Hm Hc. apply kik_qlt2.
  pose proof (kik_e0_lt c n Hc) as Hlt.
  pose proof (Pos2Z.is_pos (kik_ec 0 n)) as Hp0.
  pose proof (Pos2Z.is_pos (kik_ec c n)) as Hpc.
  nia.
Defined.

(* Split faces feeding the lra chain: 32/e = 16/e + 16/e and 16/e = 8/e +  *)
(* 8/e as exact Qeq identities (pure Z ring kernels).                      *)
Lemma kik_psplit : forall p : positive, Qmake 32 p == Qmake 16 p + Qmake 16 p.
Proof.
  intro p. unfold Qeq, Qplus. cbn [Qnum Qden].
  rewrite Pos2Z.inj_mul. ring.
Defined.

Lemma kik_hsplit : forall p : positive, Qmake 16 p == Qmake 8 p + Qmake 8 p.
Proof.
  intro p. unfold Qeq, Qplus. cbn [Qnum Qden].
  rewrite Pos2Z.inj_mul. ring.
Defined.

(* Z-offset normalization lemmas: collapse every denominator atom to the   *)
(* single variable A = Z.of_nat (8*n) with literal offsets, so the closed- *)
(* form identity becomes a genuine polynomial identity ring can close.     *)
Lemma kik_z0 : forall n : nat, Z.of_nat (8 * n + 0) = (Z.of_nat (8 * n) + 0)%Z.
Proof. intro n. rewrite !Nat2Z.inj_add. lia. Defined.

Lemma kik_z3 : forall n : nat, Z.of_nat (8 * n + 3) = (Z.of_nat (8 * n) + 3)%Z.
Proof. intro n. rewrite !Nat2Z.inj_add. lia. Defined.

Lemma kik_z4 : forall n : nat, Z.of_nat (8 * n + 4) = (Z.of_nat (8 * n) + 4)%Z.
Proof. intro n. rewrite !Nat2Z.inj_add. lia. Defined.

Lemma kik_z5 : forall n : nat, Z.of_nat (8 * n + 5) = (Z.of_nat (8 * n) + 5)%Z.
Proof. intro n. rewrite !Nat2Z.inj_add. lia. Defined.

Lemma kik_z80 : forall n : nat, Z.of_nat (8 * n + 8 + 0) = (Z.of_nat (8 * n) + 8)%Z.
Proof. intro n. rewrite !Nat2Z.inj_add. lia. Defined.

Lemma kik_z83 : forall n : nat, Z.of_nat (8 * n + 8 + 3) = (Z.of_nat (8 * n) + 11)%Z.
Proof. intro n. rewrite !Nat2Z.inj_add. lia. Defined.

Lemma kik_z84 : forall n : nat, Z.of_nat (8 * n + 8 + 4) = (Z.of_nat (8 * n) + 12)%Z.
Proof. intro n. rewrite !Nat2Z.inj_add. lia. Defined.

Lemma kik_z85 : forall n : nat, Z.of_nat (8 * n + 8 + 5) = (Z.of_nat (8 * n) + 13)%Z.
Proof. intro n. rewrite !Nat2Z.inj_add. lia. Defined.

(* THE CLOSED-FORM DIFFERENCE THEOREM (the ticket's algebraic closed form). *)
Theorem kik_delta_cform : forall n : nat, kik_delta n == kik_cform n.
Proof.
  intro n.
  unfold kik_delta, kik_cform, kik_k, kik_ec, kik_pd.
  unfold Qeq, Qminus, Qopp, Qplus. cbn [Qnum Qden].
  rewrite !Pos2Z.inj_mul, !Nat.mul_succ_r, !kik_pdz.
  rewrite !kik_z0, !kik_z3, !kik_z4, !kik_z5.
  rewrite !kik_z80, !kik_z83, !kik_z84, !kik_z85.
  ring.
Defined.

(* Positivity of the closed form for every n: the lra chain rewrites       *)
(* 32/e0 - 16/e3 - 8/e4 - 8/e5 with 32/e0 = 16/e0 + 16/e0 and 16/e0 =      *)
(* 8/e0 + 8/e0, then every remaining paren is positive by the family       *)
(* comparisons 16/e3 < 16/e0, 8/e4 < 8/e0, 8/e5 < 8/e0.                    *)
Theorem kik_cform_pos : forall n : nat, Qlt (0#1) (kik_cform n).
Proof.
  intro n.
  assert (Hm16 : (0 < 16)%Z) by lia.
  assert (Hm8 : (0 < 8)%Z) by lia.
  assert (Hc3 : (3 <= 3)%nat) by lia.
  assert (Hc4 : (3 <= 4)%nat) by lia.
  assert (Hc5 : (3 <= 5)%nat) by lia.
  pose proof (kik_e_qlt 16 3 n Hm16 Hc3) as H3.
  pose proof (kik_e_qlt 8 4 n Hm8 Hc4) as H4.
  pose proof (kik_e_qlt 8 5 n Hm8 Hc5) as H5.
  pose proof (kik_psplit (kik_ec 0 n)) as H6.
  pose proof (kik_hsplit (kik_ec 0 n)) as H7.
  unfold kik_cform. lra.
Defined.

(* -- *)
(* Section 2.  The strict-decrease universal theorem (the analytic seed,    *)
(* ticket face A) and its Qlt bridge.                                      *)
(* -- *)

(* Positivity of the first difference (bridge consumed by the main face).  *)
Theorem kik_delta_pos : forall n : nat, (1 <= n)%nat ->
  Qlt (0#1) (kik_delta n).
Proof.
  intros n Hn. apply (kik_qlt_eq_glue (kik_delta n) (kik_cform n) (0#1)).
  - apply kik_delta_cform.
  - apply kik_cform_pos.
Defined.

(* MAIN THEOREM (ticket face A).  k is strictly decreasing on n >= 1,      *)
(* bool-carried (Set statement face via the house comparator qlt_bool).    *)
Theorem kik_k_strict_dec : forall n : nat, (1 <= n)%nat ->
  qlt_bool (kik_k (S n)) (kik_k n) = true.
Proof.
  intros n Hn. apply (proj2 (qlt_bool_iff (kik_k (S n)) (kik_k n))).
  apply kik_minus_pos. exact (kik_delta_pos n Hn).
Defined.

(* [bridge face, pure Prop proof carrier - template T16 precedent]         *)
Lemma kik_k_strict_dec_Qlt : forall n : nat, (1 <= n)%nat ->
  (kik_k (S n) < kik_k n)%Q.
Proof.
  intros n Hn. apply (proj1 (qlt_bool_iff (kik_k (S n)) (kik_k n))).
  apply kik_k_strict_dec. exact Hn.
Qed.

(* -- *)
(* Section 3.  The kernel-signature first-slice constructor face (ticket    *)
(* face B) - explicit window modulus, PLACEHOLDER with zero analytic       *)
(* content: it satisfies the letter of the QI instance bound at every      *)
(* concrete slot, but the sharp Philipp-type modulus is the registered     *)
(* open gap K1/G-2 and is NOT claimed here (E-a anchor).                   *)
(* -- *)

(* The explicit constructor face: the window modulus phi_win(N, B) =       *)
(* N * 9/8.  Zero analytic content by design (see honesty note above).     *)
Definition kik_phi_win (N : nat) (B : Q) : Q := qof_nat N * (9#8).

(* The placeholder orbit for instance checks: the T-fixed-point seed       *)
(* orbit u0(j) = 0 (concrete, computable; NOT the BBP pi track orbit).     *)
Definition kik_orbit0 : nat -> Q := fun _ => (0#1).

(* The QI deviation instance at (u, N, a, b): exactly the pq_QI_pred body  *)
(* at depth 1 (philipp_qi_face.v:386-389).                                 *)
Definition kik_dev (u : nat -> Q) (N : nat) (a b : Q) : Q :=
  Qabs (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq 1 a b).

(* REGISTERED OPEN FACE: the first-slice target.  This file does NOT       *)
(* inhabit kpl_kernel_sig for any orbit; pq_QI_pred u kik_phi_win B is     *)
(* kept uninhabited.  The battery below is instance-level evidence only.   *)
Definition kik_kernel_slice_face (u : nat -> Q) (B : Q) : Prop :=
  pq_QI_pred u kik_phi_win B.

(* [bridge face, pure Prop proof carrier]  Premise-decomposition slot      *)
(* bound (template T16 shape: premises are explicit universally quantified *)
(* arguments, no Section, no Hypothesis, no Axiom).  The product term      *)
(* qof_nat N * pq_shadowfreq 1 a b is kept as one opaque atom and its      *)
(* one-sided bounds ride in as premises (lra is linear-only, so the        *)
(* variable-variable product cannot be derived inline).  The premises'     *)
(* generic discharge is NOT claimed (that discharge with a sharp modulus   *)
(* is exactly the open K1/G-2 content).                                    *)
Lemma kik_dev_window_bound_slot : forall (u : nat -> Q) (N : nat) (a b : Q),
  pq_wf a b ->
  (0 <= qof_nat (pq_vis_count u N a b))%Q ->
  (qof_nat (pq_vis_count u N a b) <= qof_nat N)%Q ->
  (0 <= qof_nat N)%Q ->
  (0 <= qof_nat N * pq_shadowfreq 1 a b)%Q ->
  (qof_nat N * pq_shadowfreq 1 a b <= qof_nat N * (9#8))%Q ->
  Qabs (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq 1 a b)
    <= kik_phi_win N (1#1).
Proof.
  intros u N a b Hwf HX0 Hvis HN0 HMSlo HMShi.
  unfold kik_phi_win. apply Qabs_Qle_condition. split; lra.
Qed.

(* -- *)
(* Section 4.  QI-instance battery: 12 machine-verified slots (>= 8), plus  *)
(* three designed-red negative controls (all expected red), zero floats.   *)
(* -- *)

(* Battery slots: N in {3, 5} x the six Brick D intervals E1..E6           *)
(* (qi_x16.v:573-577).  12 instances.                                      *)
Definition kik_slot_list : list (nat * (Q * Q)) :=
  (3%nat, E1) :: (3%nat, E2) :: (3%nat, E3) :: (3%nat, E4) :: (3%nat, E5) ::
  (3%nat, E6) :: (5%nat, E1) :: (5%nat, E2) :: (5%nat, E3) :: (5%nat, E4) ::
  (5%nat, E5) :: (5%nat, E6) :: nil.

Definition kik_slot_ok (u : nat -> Q) (N : nat) (ab : Q * Q) : bool :=
  Qle_bool (kik_dev u N (fst ab) (snd ab)) (kik_phi_win N (1#1)).

Definition kik_qi_battery : bool :=
  forallb (fun s => kik_slot_ok kik_orbit0 (fst s) (snd s)) kik_slot_list.

(* Machine witness that the battery carries at least 8 instances. *)
Definition kik_slot_count : nat := length kik_slot_list.

Definition kik_slot_count_ok : bool := Nat.leb 8 kik_slot_count.

Example kik_slot_count_ge8 : kik_slot_count_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* THE QI-INSTANCE BATTERY (ticket face B, 12 slots, all green). *)
Example kik_qi_battery_ok : kik_qi_battery = true.
Proof. vm_compute. reflexivity. Qed.

(* Value-gate witness: k(1) = 106/819 exact (Fraction pre-verified). *)
Definition kik_k1_value : bool := Qeq_bool (kik_k 1) (106#819).
Example kik_k1_value_ok : kik_k1_value = true.
Proof. vm_compute. reflexivity. Qed.

(* Negative control 1 (designed false): window-modulus tamper.  With the  *)
(* tightened wrong modulus N/16 at slot (N = 5, [1/16, 3/16)) the         *)
(* deviation is 5/8 (shadowfreq 1/8, orbit outside) > 5/16: must FAIL.     *)
Definition kik_nc1 : bool :=
  Qle_bool (kik_dev kik_orbit0 5 (1#16) (3#16)) (qof_nat 5 * (1#16)).

(* Negative control 2 (designed false): decrease tamper.  Claiming        *)
(* k(2) < k(3) (an increase) contradicts strict decrease: must FAIL.      *)
Definition kik_nc2 : bool := qlt_bool (kik_k 2) (kik_k 3).

(* Negative control 3 (designed false): closed-form tamper.  Claiming     *)
(* delta(1) equals the leading term 32/((9)(17)) alone: must FAIL.        *)
Definition kik_nc3 : bool := Qeq_bool (kik_delta 1) (Qmake 32 (kik_ec 0 1)).

Example kik_nc1_red : kik_nc1 = false.
Proof. vm_compute. reflexivity. Qed.

Example kik_nc2_red : kik_nc2 = false.
Proof. vm_compute. reflexivity. Qed.

Example kik_nc3_red : kik_nc3 = false.
Proof. vm_compute. reflexivity. Qed.

(* The designed-red aggregate: green iff all three controls are red. *)
Definition kik_neg_battery : bool :=
  negb kik_nc1 && negb kik_nc2 && negb kik_nc3.

Example kik_neg_battery_ok : kik_neg_battery = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* Four-evidence close: axiom audit of every named face.  Every conditional *)
(* face is a closed implication with premises as arguments; every audit     *)
(* line below must report Closed.                                          *)
(* -- *)

Print Assumptions kik_zofnat_succ.
Print Assumptions kik_pdz.
Print Assumptions kik_qlt2.
Print Assumptions kik_qlt_eq_glue.
Print Assumptions kik_minus_pos.
Print Assumptions kik_e0_lt.
Print Assumptions kik_e_qlt.
Print Assumptions kik_psplit.
Print Assumptions kik_hsplit.
Print Assumptions kik_delta_cform.
Print Assumptions kik_cform_pos.
Print Assumptions kik_delta_pos.
Print Assumptions kik_k_strict_dec.
Print Assumptions kik_k_strict_dec_Qlt.
Print Assumptions kik_dev_window_bound_slot.
Print Assumptions kik_slot_count_ge8.
Print Assumptions kik_qi_battery_ok.
Print Assumptions kik_k1_value_ok.
Print Assumptions kik_nc1_red.
Print Assumptions kik_nc2_red.
Print Assumptions kik_nc3_red.
Print Assumptions kik_neg_battery_ok.
