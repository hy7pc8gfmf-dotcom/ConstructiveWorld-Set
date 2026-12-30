(* Mission. philipp_tri_kernel_sk: W3 cleaned certification unit; statements
   are proven by constructive tactics (vm_compute / reflexivity) with Qed
   closure. Skeleton of the analytic trigonometric kernel (pi-norm campaign,
   kernel seat, wave SETCI-RSI-RED32-035), the Section-carrier skeleton of
   the trigonometric conditional theorem family in three groups (main bound,
   partial sums, frequency separation; see the section banners below).
   Carrier convention: the analytic premises live in Section
   TriKernelSection as named premises carried into TYPES, never assumption
   channels; after Section End every conditional face is a closed implication
   over quantified arguments. REPRESENTATION (honest, zero floats, no
   Coq.Reals, no classical logic): the trig sum rides its real-part carrier
   f : nat -> Q and finite Q sums; the analytic content (Weyl-type estimates,
   the constructive rate, the orthogonality modulus) is NOT proved here:
   carried by named premises Hweyl / Hcap / Horth; discharging them is the
   open true-math margin (wave-red32-009 scope.md s5 T1: registered, not
   pretended). E-a layer account: conditional-face engineering; no
   normality/distribution/equidistribution claim; moduli Wd / Ws consumed,
   never constructed; Bailey-Crandall remains the Level-5 wall.
   Dependencies. Bool, Lia, List, PeanoNat, QArith, Qabs, ZArith.
   Constructivity. No classical assumption entries; PA closure verified by
   coqchk (assumption census: none). Labels: [unconditional] = closed face
   outside Section; [CONDITIONAL] = Section-carrier or explicit-premise
   implication; [PROGRAM-T1] = program layer; [PILOT] = never promoted.
   Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile
   (-Q <LIVE root> ""; convention of philipp_kernel_bc.v:48-53).
   References. W3 cleaned package [batch]; receipts in cert.json /
   VERDICT-W3-[batch].md; OUT/pi-zeng/SHARED-BRIEF-PI-NORM.md (canon);
   wave-red32-009 scope.md s5 T1 + s3-4; k-1/philipp_kernel_bc.v
   :67/:272-373/:592-666/:759-850; k-2/philipp_kernel_plug.v; PIPELINE.md;
   wave-red32-004/verdict.md s6-7 (C07..C11 face rows). *)







































From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia List.

Open Scope Q_scope.

(* -- *)
(* Section 0.  Power face and small Q bridges.  All unconditional.          *)
(* -- *)

Fixpoint qpowQ (x : Q) (n : nat) : Q :=
  match n with
  | O => (1#1)
  | S m => x * qpowQ x m
  end.

(* [unconditional] Positive power preserves positivity. *)
Lemma tsk_qpow_pos : forall (x : Q) (n : nat), (0 < x)%Q -> (0 < qpowQ x n)%Q.
Proof.
  intros x n Hx. destruct x as [nx dx]. induction n as [|m IH].
  - unfold Qlt. cbn [qpowQ Qnum Qden]. lia.
  - cbn [qpowQ]. destruct (qpowQ (Qmake nx dx) m) as [np dp] eqn:Eq. cbn in IH.
    unfold Qlt in IH, Hx. cbn in IH, Hx. unfold Qlt. cbn [Qmult Qnum Qden].
    assert (Hnp : (0 < np)%Z) by lia.
    assert (Hnx : (1 <= nx)%Z) by lia.
    assert (Hnp1 : (1 <= np)%Z) by lia.
    assert (Hnp0 : (0 <= np)%Z) by lia.
    assert (H01 : (0 <= 1)%Z) by lia.
    pose proof (Z.mul_le_mono_nonneg 1 nx 1 np H01 Hnx H01 Hnp1) as HP.
    lia.
Qed.

(* [unconditional] Z product of two positives is positive. *)
Lemma tsk_zmul_pos : forall x y : Z, (0 < x)%Z -> (0 < y)%Z -> (0 < x * y)%Z.
Proof.
  intros x y Hx Hy.
  assert (Hx1 : (1 <= x)%Z) by lia.
  assert (Hy1 : (1 <= y)%Z) by lia.
  assert (Hy0 : (0 <= y)%Z) by lia.
  pose proof (Z.mul_le_mono_nonneg_r 1 x y Hy0 Hx1) as HH.
  lia.
Qed.

(* Standalone nat-to-Q cast (shape of wave-red32-002/qi_x16.v:111, which   *)
(* is where the upstream modules take it from; stdlib has no qof_nat). *)
Definition qof_nat (n : nat) : Q := inject_Z (Z.of_nat n).

(* [unconditional] qof_nat successor face. *)
Lemma tsk_qof_nat_S : forall n : nat, qof_nat (S n) == qof_nat n + (1#1)%Q.
Proof.
  intro n. unfold qof_nat, inject_Z, Qeq. cbn [Qnum Qden Qplus].
  rewrite Nat2Z.inj_succ. lia.
Qed.

(* [unconditional] Multiplicative successor face used by the Markov walk. *)
Lemma tsk_qofnat_succ_mul : forall (n : nat) (t : Q),
  qof_nat (S n) * t == qof_nat n * t + t.
Proof.
  intros n t. pose proof (tsk_qof_nat_S n) as HS.
  assert (HM : (qof_nat (S n) * t == (qof_nat n + (1#1)) * t)%Q)
    by (apply (@Qmult_comp _ _ HS _ _ (Qeq_refl t))).
  assert (HI : ((qof_nat n + (1#1)) * t
                == qof_nat n * t + (1#1) * t)%Q) by ring.
  assert (H1 : ((1#1) * t == t)%Q) by ring.
  pose proof (@Qplus_comp _ _ (Qeq_refl (qof_nat n * t)) _ _ H1) as HP.
  exact (@Qeq_trans _ _ _ HM (@Qeq_trans _ _ _ HI HP)).
Qed.

(* [unconditional] Qeq-into-Qle transfers (raw dances, deterministic). *)
Lemma tsk_qeq_le_l : forall x y z : Q, x == y -> (y <= z)%Q -> (x <= z)%Q.
Proof.
  intros [nx dx] [ny dy] [nz dz] Heq Hle.
  unfold Qeq in Heq. cbn in Heq. unfold Qle in Hle |- *. cbn in Hle |- *.
  apply (proj2 (Z.mul_le_mono_pos_r _ _ (Z.pos dy) (Pos2Z.is_pos dy))).
  assert (HL : ((nx * Z.pos dz) * Z.pos dy = (ny * Z.pos dz) * Z.pos dx)%Z).
  { replace ((nx * Z.pos dz) * Z.pos dy)%Z
      with ((nx * Z.pos dy) * Z.pos dz)%Z by ring.
    rewrite Heq. ring. }
  assert (HR : ((ny * Z.pos dz) * Z.pos dx <= (nz * Z.pos dy) * Z.pos dx)%Z)
    by (apply Z.mul_le_mono_nonneg_r; [apply Pos2Z.is_nonneg | exact Hle]).
  rewrite HL.
  replace ((nz * Z.pos dx) * Z.pos dy)%Z
    with ((nz * Z.pos dy) * Z.pos dx)%Z by ring.
  exact HR.
Qed.

(* [unconditional] *)
Lemma tsk_qeq_le_r : forall x y z : Q, x == y -> (z <= y)%Q -> (z <= x)%Q.
Proof.
  intros [nx dx] [ny dy] [nz dz] Heq Hle.
  unfold Qeq in Heq. cbn in Heq. unfold Qle in Hle |- *. cbn in Hle |- *.
  apply (proj2 (Z.mul_le_mono_pos_r _ _ (Z.pos dy) (Pos2Z.is_pos dy))).
  assert (HL : ((nz * Z.pos dx) * Z.pos dy = (nz * Z.pos dy) * Z.pos dx)%Z) by ring.
  assert (HR : ((nz * Z.pos dy) * Z.pos dx <= (ny * Z.pos dz) * Z.pos dx)%Z)
    by (apply Z.mul_le_mono_nonneg_r; [apply Pos2Z.is_nonneg | exact Hle]).
  assert (HL2 : ((ny * Z.pos dz) * Z.pos dx = (nx * Z.pos dz) * Z.pos dy)%Z).
  { replace ((nx * Z.pos dz) * Z.pos dy)%Z
      with ((nx * Z.pos dy) * Z.pos dz)%Z by ring.
    rewrite Heq. ring. }
  rewrite HL.
  apply (Z.le_trans _ ((ny * Z.pos dz) * Z.pos dx)).
  - exact HR.
  - rewrite HL2. apply Z.le_refl.
Qed.

(* [unconditional] *)
Lemma tsk_Qabs_nonneg : forall x : Q, (0 <= Qabs x)%Q.
Proof.
  intros [n d]. unfold Qle, Qabs. cbn [Qnum Qden].
  destruct (Z.abs_spec n) as [[E1 E2] | [E1 E2]]; rewrite E2; lia.
Qed.

(* [unconditional] *)
Lemma tsk_mul_nonneg : forall x y : Q, (0 <= x)%Q -> (0 <= y)%Q -> (0 <= x * y)%Q.
Proof.
  intros [nx dx] [ny dy] Hx Hy.
  unfold Qle in Hx, Hy. cbn in Hx, Hy.
  assert (Hx' : (0 <= nx)%Z) by lia.
  assert (Hy' : (0 <= ny)%Z) by lia.
  pose proof (Z.mul_nonneg_nonneg nx ny Hx' Hy') as HH.
  unfold Qle, Qmult. cbn [Qnum Qden]. lia.
Qed.

(* [unconditional] Left multiplication by a nonnegative Q factor is       *)
(* order-preserving. *)
Lemma tsk_mul_le_compat_l : forall (w x y : Q),
  (0 <= w)%Q -> (x <= y)%Q -> (w * x <= w * y)%Q.
Proof.
  intros [nw dw] [nx dx] [ny dy] Hw Hle.
  unfold Qle in Hw, Hle. cbn [Qnum Qden] in Hw, Hle.
  assert (Hnw : (0 <= nw)%Z) by lia.
  assert (Hq : (0 <= nw * Z.pos dw)%Z)
    by (apply Z.mul_nonneg_nonneg; [exact Hnw | apply Pos2Z.is_nonneg]).
  pose proof (Z.mul_le_mono_nonneg_r (nx * Z.pos dy) (ny * Z.pos dx)
               (nw * Z.pos dw) Hq Hle) as HM.
  unfold Qle, Qmult. cbn [Qnum Qden].
  rewrite !Pos2Z.inj_mul.
  replace ((nw * nx) * (Z.pos dw * Z.pos dy))%Z
    with ((nx * Z.pos dy) * (nw * Z.pos dw))%Z by ring.
  replace ((nw * ny) * (Z.pos dw * Z.pos dx))%Z
    with ((ny * Z.pos dx) * (nw * Z.pos dw))%Z by ring.
  exact HM.
Qed.

(* [unconditional] Cancellation of a strictly positive Q factor. *)
Lemma tsk_mul_le_cancel : forall w x y : Q,
  (0 < w)%Q -> (w * x <= w * y)%Q -> (x <= y)%Q.
Proof.
  intros [nw dw] [nx dx] [ny dy] Hw Hle.
  assert (Hnw : (0 < nw)%Z) by (unfold Qlt in Hw; cbn in Hw; lia).
  assert (Hpwd : (0 < nw * Z.pos dw)%Z)
    by (apply tsk_zmul_pos; [exact Hnw | apply Pos2Z.is_pos]).
  unfold Qle in Hle. cbn in Hle. unfold Qle. cbn.
  rewrite !Pos2Z.inj_mul in Hle.
  apply (proj2 (Z.mul_le_mono_pos_r _ _ (nw * Z.pos dw) Hpwd)).
  lia.
Qed.

(* [unconditional] *)
Lemma tsk_qlt_le : forall x : Q, (0 < x)%Q -> (0 <= x)%Q.
Proof.
  intros [n d] Hx. unfold Qlt in Hx; cbn in Hx. unfold Qle; cbn. lia.
Qed.

(* [unconditional] One minus r is nonnegative under r < 1. *)
Lemma tsk_1mr_nonneg : forall r : Q, (r < 1)%Q -> (0 <= 1 - r)%Q.
Proof.
  intros [a d] Hr1. unfold Qlt in Hr1; cbn in Hr1.
  unfold Qle, Qminus, Qopp, Qplus. cbn [Qnum Qden]. lia.
Qed.

(* [unconditional] One minus r is strictly positive under r < 1. *)
Lemma tsk_1mr_pos : forall r : Q, (r < 1)%Q -> (0 < 1 - r)%Q.
Proof.
  intros [a d] Hr1. unfold Qlt in Hr1; cbn in Hr1.
  unfold Qlt, Qminus, Qopp, Qplus. cbn [Qnum Qden]. lia.
Qed.

(* [unconditional] Subtracting a nonnegative Q value does not increase. *)
Lemma tsk_sub_add_le : forall x y : Q, (0 <= y)%Q -> ((x - y) <= x)%Q.
Proof.
  intros x y Hy.
  assert (Hopp : ((- y) <= (0#1))%Q).
  { destruct y as [ny dy].
    assert (Hny0 : (0 <= ny)%Z) by (unfold Qle in Hy; cbn in Hy; lia).
    unfold Qle, Qopp. cbn [Qnum Qden]. lia. }
  assert (HR : (x == x + (0#1))%Q) by ring.
  eapply tsk_qeq_le_r; [ exact HR | ].
  unfold Qminus. apply Qplus_le_compat; [apply Qle_refl | exact Hopp].
Qed.

(* [unconditional] Adding a nonnegative Q value does not decrease. *)
Lemma tsk_le_add_r : forall x z : Q, (0 <= z)%Q -> (x <= x + z)%Q.
Proof.
  intros x z Hz.
  assert (H0 : (x == x + (0#1))%Q) by ring.
  eapply tsk_qeq_le_l;
    [ exact H0
    | apply Qplus_le_compat; [apply Qle_refl | exact Hz] ].
Qed.

(* [unconditional] Qabs respects Qeq. *)
Lemma tsk_qabs_qeq : forall x y : Q, x == y -> Qabs x == Qabs y.
Proof.
  intros [nx dx] [ny dy] Heq.
  unfold Qeq in Heq. cbn [Qnum Qden] in Heq.
  unfold Qabs, Qeq. cbn [Qnum Qden].
  destruct (Z.abs_spec nx) as [[E1 E2] | [E1 E2]];
  destruct (Z.abs_spec ny) as [[F1 F2] | [F1 F2]];
  lia.
Qed.

(* [unconditional] Qabs vanishes only at zero (sign-case form, all       *)
(* steps linear). *)
Lemma tsk_qabs_zero_inv : forall x : Q, Qabs x == (0#1)%Q -> x == (0#1)%Q.
Proof.
  intros [n d] Hx.
  unfold Qeq. cbn [Qnum Qden].
  unfold Qabs in Hx. unfold Qeq in Hx. cbn [Qnum Qden] in Hx.
  destruct (Z.abs_spec n) as [[E1 E2] | [E1 E2]]; lia.
Qed.

(* [unconditional] Nonzero argument (Qeq sense) has strictly positive     *)
(* absolute value. *)
Lemma tsk_qabs_pos_of_neq :
  forall x : Q, ~ (x == (0#1)%Q) -> (0 < Qabs x)%Q.
Proof.
  intros [n d] Hx.
  assert (Hn : (n <> 0)%Z).
  { intro Hn0. apply Hx. unfold Qeq. cbn [Qnum Qden].
    rewrite Hn0. reflexivity. }
  unfold Qlt, Qabs. cbn [Qnum Qden].
  destruct (Z.abs_spec n) as [[E1 E2] | [E1 E2]]; lia.
Qed.

(* [unconditional] Qabs is even under negation. *)
Lemma tsk_qabs_opp : forall x : Q, Qabs (- x) == Qabs x.
Proof.
  intros [n d]. unfold Qabs, Qopp, Qeq. cbn [Qnum Qden]. lia.
Qed.

(* -- *)
(* Section 1.  Sum carriers (GROUP 1 + GROUP 2 data faces).  Definitions   *)
(* are division-free Fixpoints on Q; the trigonometric term carrier is the  *)
(* real-part sequence f : nat -> Q (no Reals, no complex, no classical      *)
(* machinery; the analytic content rides the named premises below).         *)
(* -- *)

(* [PROGRAM-T1] Primary-frequency carrier finite sum. *)
Fixpoint tri_sum (f : nat -> Q) (N : nat) : Q :=
  match N with
  | O => (0#1)
  | S m => tri_sum f m + f m
  end.

(* [PROGRAM-T1] Tail block of the carrier starting at index N, length K. *)
Fixpoint tailsum (f : nat -> Q) (N K : nat) : Q :=
  match K with
  | O => (0#1)
  | S m => tailsum f N m + f (N + m)%nat
  end.

(* [PROGRAM-T1] Absolute-tail block (the envelope carrier). *)
Fixpoint tailabs (f : nat -> Q) (N K : nat) : Q :=
  match K with
  | O => (0#1)
  | S m => tailabs f N m + Qabs (f (N + m)%nat)
  end.

(* [PROGRAM-T1] Threshold count: positions j < K whose carrier term meets  *)
(* the threshold t in absolute value. *)
Fixpoint tcnt (t : Q) (f : nat -> Q) (N K : nat) : nat :=
  match K with
  | O => 0%nat
  | S m => tcnt t f N m
           + (if Qle_bool t (Qabs (f (N + m)%nat)) then 1%nat else 0%nat)
  end.

(* [PROGRAM-T1] Frequency separation gap (GROUP 3 face). *)
Definition trisep (a b : Q) : Q := Qabs (a - b).

(* Strict-Q boolean probe (shape of wave-red32-002/qi_x16.v:258 qlt_bool;  *)
(* the stdlib QArith ships Qle_bool and Qeq_bool but no Qlt_bool). *)
Definition tsk_qlt_bool (x y : Q) : bool :=
  match x, y with
  | Qmake nx dx, Qmake ny dy => Z.ltb (nx * Z.pos dy) (ny * Z.pos dx)
  end.

(* [unconditional] Tri_sum unfolds by the last term. *)
Lemma tsk_sum_S : forall (f : nat -> Q) (N : nat),
  tri_sum f (S N) == tri_sum f N + f N.
Proof.
  intros f N. cbn [tri_sum]. apply Qeq_refl.
Qed.

(* [unconditional] The zero carrier sums to zero (pilot support face). *)
Lemma tsk_sum_zero : forall N : nat, tri_sum (fun _ => (0#1)) N == (0#1)%Q.
Proof.
  intro N. induction N as [|n IH].
  - cbn [tri_sum]. apply Qeq_refl.
  - cbn [tri_sum].
    eapply Qeq_trans;
      [ apply (@Qplus_comp _ _ IH _ _ (Qeq_refl (0#1))) | ring ].
Qed.

(* [unconditional] The zero carrier has zero absolute tail (pilot support). *)
Lemma tsk_tailabs_zero : forall N : nat,
  tailabs (fun _ => (0#1)) 0 N == (0#1)%Q.
Proof.
  intro N. induction N as [|n IH].
  - cbn [tailabs]. apply Qeq_refl.
  - cbn [tailabs].
    eapply Qeq_trans;
      [ apply (@Qplus_comp _ _ IH _ _ (Qeq_refl (0#1))) | ring ].
Qed.

(* [unconditional] GROUP 2 append identity: a partial sum splits at M. *)
Lemma tsk_sum_append : forall (f : nat -> Q) (M K : nat),
  tri_sum f (M + K)%nat == tri_sum f M + tailsum f M K.
Proof.
  intros f M. induction K as [|k IH].
  - rewrite Nat.add_0_r. cbn [tri_sum tailsum]. ring.
  - replace (M + S k)%nat with (S (M + k)%nat) by lia.
    cbn [tri_sum tailsum].
    assert (H : (tri_sum f (M + k)%nat + f (M + k)%nat
                 == tri_sum f M + tailsum f M k + f (M + k)%nat)%Q)
      by (apply (@Qplus_comp _ _ IH _ _ (Qeq_refl (f (M + k)%nat)))).
    eapply Qeq_trans; [ exact H | ring ].
Qed.

(* [unconditional] GROUP 2 partial-difference identity (Qeq form). *)
Lemma tsk_partial_append_face : forall (f : nat -> Q) (M K : nat),
  tri_sum f (M + K)%nat - tri_sum f M == tailsum f M K.
Proof.
  intros f M K.
  assert (H1 : (tri_sum f (M + K)%nat - tri_sum f M
                == tri_sum f M + tailsum f M K - tri_sum f M)%Q)
    by (apply (@Qminus_comp _ _ (tsk_sum_append f M K)
                   _ _ (Qeq_refl (tri_sum f M)))).
  eapply Qeq_trans; [ exact H1 | ring ].
Qed.

(* [unconditional] GROUP 1 triangle socket: the block sum is bounded by   *)
(* its absolute block. *)
Lemma tsk_triangle_at : forall (f : nat -> Q) (N K : nat),
  Qabs (tailsum f N K) <= tailabs f N K.
Proof.
  intros f N. induction K as [|k IH].
  - cbn [tailsum tailabs].
    assert (Hz : (Qabs (Qmake 0 1) == (0#1))%Q)
      by (unfold Qabs, Qeq; cbn [Qnum Qden]; reflexivity).
    apply (tsk_qeq_le_l _ _ _ Hz). apply Qle_refl.
  - replace (N + S k)%nat with (S (N + k)%nat) by lia.
    cbn [tailsum tailabs].
    pose proof (Qabs_triangle (tailsum f N k) (f (N + k)%nat)) as HT.
    apply (Qle_trans _ (Qabs (tailsum f N k) + Qabs (f (N + k)%nat))).
    + exact HT.
    + apply Qplus_le_compat; [exact IH | apply Qle_refl].
Qed.

(* [unconditional] Pointwise domination lifts to absolute blocks. *)
Lemma tsk_absum_dom : forall (f g : nat -> Q) (N K : nat),
  (forall m : nat, Qabs (f m) <= g m)%Q ->
  tailabs f N K <= tailsum g N K.
Proof.
  intros f g N K Hdom. induction K as [|k IH].
  - cbn [tailabs tailsum]. apply Qle_refl.
  - replace (N + S k)%nat with (S (N + k)%nat) by lia.
    cbn [tailabs tailsum].
    apply Qplus_le_compat; [exact IH | apply (Hdom (N + k)%nat)].
Qed.

(* [unconditional] GROUP 1 domination socket: a dominated carrier has its *)
(* full sum bounded by the dominating sequence's full sum. *)
Lemma tsk_dom_bound : forall (f g : nat -> Q) (N : nat),
  (forall m : nat, Qabs (f m) <= g m)%Q ->
  Qabs (tri_sum f N) <= tri_sum g N.
Proof.
  intros f g N Hdom.
  assert (Hid_aux : forall N0 : nat, tri_sum f N0 == tailsum f 0 N0).
  { intro N0. induction N0 as [|n IH].
    - cbn [tri_sum tailsum]. apply Qeq_refl.
    - replace (0 + S n)%nat with (S n)%nat by lia.
      cbn [tri_sum tailsum Nat.add].
      eapply Qeq_trans;
        [ apply (@Qplus_comp _ _ IH _ _ (Qeq_refl (f n))) | ring ]. }
  assert (Hidg_aux : forall N0 : nat, tailsum g 0 N0 == tri_sum g N0).
  { intro N0. induction N0 as [|n IH].
    - cbn [tri_sum tailsum]. apply Qeq_refl.
    - replace (0 + S n)%nat with (S n)%nat by lia.
      cbn [tri_sum tailsum Nat.add].
      eapply Qeq_trans;
        [ apply (@Qplus_comp _ _ IH _ _ (Qeq_refl (g n))) | ring ]. }
  pose proof (Hid_aux N) as Hid.
  pose proof (Hidg_aux N) as Hidg.
  apply (Qle_trans _ (tailabs f 0 N)).
  - apply (tsk_qeq_le_l _ _ _ (tsk_qabs_qeq _ _ Hid)).
    apply tsk_triangle_at.
  - apply (Qle_trans _ (tailsum g 0 N)).
    + apply tsk_absum_dom. exact Hdom.
    + apply (tsk_qeq_le_l _ _ _ Hidg). apply Qle_refl.
Qed.

(* [unconditional] GROUP 1 Markov core: the threshold count is capped by  *)
(* the absolute tail (division-free; t > 0). *)
Lemma tsk_markov : forall (t : Q) (f : nat -> Q) (N K : nat),
  (0 < t)%Q -> (qof_nat (tcnt t f N K) * t <= tailabs f N K)%Q.
Proof.
  intros t f N K Ht. destruct t as [tn tdn].
  induction K as [|m IH].
  - cbn [tcnt tailabs]. unfold qof_nat, inject_Z.
    cbn [Qmult Qnum Qden Z.of_nat]. unfold Qle. cbn. lia.
  - cbn [tcnt tailabs]. destruct (Qle_bool (Qmake tn tdn)
                                 (Qabs (f (N + m)%nat))) eqn:Et.
    + apply Qle_bool_iff in Et.
      replace ((tcnt (Qmake tn tdn) f N m + 1)%nat)
        with (S (tcnt (Qmake tn tdn) f N m)) by lia.
      assert (HA : (qof_nat (S (tcnt (Qmake tn tdn) f N m)) * Qmake tn tdn
                    == qof_nat (tcnt (Qmake tn tdn) f N m) * Qmake tn tdn
                       + Qmake tn tdn)%Q)
        by (apply tsk_qofnat_succ_mul).
      apply (tsk_qeq_le_l _ _ _ HA).
      apply (Qle_trans _ (tailabs f N m + Qmake tn tdn)).
      * apply Qplus_le_compat; [exact IH | apply Qle_refl].
      * apply Qplus_le_compat; [apply Qle_refl | exact Et].
    + rewrite Nat.add_0_r.
      apply (Qle_trans _ (tailabs f N m)).
      * exact IH.
      * apply tsk_le_add_r.
        pose proof (tsk_Qabs_nonneg (f (N + m)%nat)) as HQ. exact HQ.
Qed.

(* -- *)
(* Section 2.  GROUP 2 geometric block cap (the rate face).  All           *)
(* unconditional implications; the geometric premise is an explicit        *)
(* per-term domination argument, never an axiom.                            *)
(* -- *)

(* [unconditional] Strengthened telescoping form on the absolute tail     *)
(* (division-free; port of the philipp_kernel_bc.v:320 shape). *)
Lemma tsk_geo_tailabs_strong :
  forall (f : nat -> Q) (C r : Q) (N K : nat),
  (forall m : nat, Qabs (f m) <= C * qpowQ r m)%Q ->
  (0 <= C)%Q -> (0 < r)%Q -> (r < 1)%Q ->
  ((1 - r) * tailabs f N K <= C * qpowQ r N - C * qpowQ r (N + K)%nat)%Q.
Proof.
  intros f C r N K Hdom HC Hr0 Hr1. induction K as [|k IH].
  - rewrite Nat.add_0_r. cbn [tailabs].
    assert (HA : ((1 - r) * (0#1) == (0#1))%Q) by ring.
    assert (HB : (C * qpowQ r N - C * qpowQ r N == (0#1))%Q) by ring.
    apply (tsk_qeq_le_l _ _ _ HA). apply (tsk_qeq_le_r _ _ _ HB). apply Qle_refl.
  - replace (N + S k)%nat with (S (N + k)%nat) by lia. cbn [tailabs qpowQ].
    pose proof (Hdom (N + k)%nat) as Hdk.
    assert (HCKp : (0 <= qpowQ r (N + k)%nat)%Q)
      by (apply tsk_qlt_le; apply tsk_qpow_pos; exact Hr0).
    pose proof (tsk_mul_nonneg C (qpowQ r (N + k)%nat) HC HCKp) as HCK0.
    assert (HA : ((1 - r) * (tailabs f N k + Qabs (f (N + k)%nat))
                  == (1 - r) * tailabs f N k + (1 - r) * Qabs (f (N + k)%nat))%Q)
      by ring.
    assert (HC1 : ((1 - r) * tailabs f N k + (1 - r) * Qabs (f (N + k)%nat)
                   <= (1 - r) * tailabs f N k
                      + (1 - r) * (C * qpowQ r (N + k)%nat))%Q)
      by (apply Qplus_le_compat;
          [apply Qle_refl |
           apply tsk_mul_le_compat_l;
           [apply tsk_1mr_nonneg; exact Hr1 | exact Hdk]]).
    assert (HC2 : ((1 - r) * tailabs f N k + (1 - r) * (C * qpowQ r (N + k)%nat)
                   <= (C * qpowQ r N - C * qpowQ r (N + k)%nat)
                      + (1 - r) * (C * qpowQ r (N + k)%nat))%Q)
      by (apply Qplus_le_compat; [exact IH | apply Qle_refl]).
    assert (HR : ((C * qpowQ r N - C * qpowQ r (N + k)%nat)
                  + (1 - r) * (C * qpowQ r (N + k)%nat)
                  == C * qpowQ r N - C * (r * qpowQ r (N + k)%nat))%Q) by ring.
    apply (tsk_qeq_le_l _ _ _ HA).
    apply (Qle_trans _
          ((1 - r) * tailabs f N k + (1 - r) * (C * qpowQ r (N + k)%nat))).
    + exact HC1.
    + apply (Qle_trans _
          ((C * qpowQ r N - C * qpowQ r (N + k)%nat)
           + (1 - r) * (C * qpowQ r (N + k)%nat))).
      * exact HC2.
      * eapply tsk_qeq_le_r; [ exact (@Qeq_sym _ _ HR) | apply Qle_refl ].
Qed.

(* [unconditional] GROUP 2 THE BLOCK CAP: the absolute value of a trig    *)
(* tail block is geometrically capped, division-free strong form.          *)
Lemma tsk_tri_block_cap_strong :
  forall (f : nat -> Q) (C r : Q) (M K : nat),
  (forall m : nat, Qabs (f m) <= C * qpowQ r m)%Q ->
  (0 <= C)%Q -> (0 < r)%Q -> (r < 1)%Q ->
  ((1 - r) * Qabs (tailsum f M K)
   <= C * qpowQ r M - C * qpowQ r (M + K)%nat)%Q.
Proof.
  intros f C r M K Hdom HC Hr0 Hr1.
  pose proof (tsk_geo_tailabs_strong f C r M K Hdom HC Hr0 Hr1) as HS.
  assert (H2 : ((1 - r) * Qabs (tailsum f M K)
                <= (1 - r) * tailabs f M K)%Q)
    by (apply tsk_mul_le_compat_l;
        [apply tsk_1mr_nonneg; exact Hr1 | apply tsk_triangle_at]).
  apply (Qle_trans _ ((1 - r) * tailabs f M K)).
  - exact H2.
  - exact HS.
Qed.

(* [unconditional] GROUP 2 weak block cap. *)
Lemma tsk_tri_block_cap :
  forall (f : nat -> Q) (C r : Q) (M K : nat),
  (forall m : nat, Qabs (f m) <= C * qpowQ r m)%Q ->
  (0 <= C)%Q -> (0 < r)%Q -> (r < 1)%Q ->
  ((1 - r) * Qabs (tailsum f M K) <= C * qpowQ r M)%Q.
Proof.
  intros f C r M K Hdom HC Hr0 Hr1.
  pose proof (tsk_tri_block_cap_strong f C r M K Hdom HC Hr0 Hr1) as HS.
  assert (HY : (0 <= C * qpowQ r (M + K)%nat)%Q)
    by (apply tsk_mul_nonneg;
        [exact HC | apply tsk_qlt_le; apply tsk_qpow_pos; exact Hr0]).
  apply (Qle_trans _ (C * qpowQ r M - C * qpowQ r (M + K)%nat)).
  - exact HS.
  - apply tsk_sub_add_le. exact HY.
Qed.

(* [unconditional] GROUP 1 block socket: a partial sum differs from its   *)
(* prefix part by at most the absolute tail block. *)
Lemma tsk_main_block : forall (f : nat -> Q) (M K : nat),
  Qabs (tri_sum f (M + K)%nat)
  <= Qabs (tri_sum f M) + tailabs f M K.
Proof.
  intros f M K.
  apply (tsk_qeq_le_l _ _ _ (tsk_qabs_qeq _ _ (tsk_sum_append f M K))).
  apply (Qle_trans _ (Qabs (tri_sum f M) + Qabs (tailsum f M K))).
  - apply Qabs_triangle.
  - apply Qplus_le_compat;
      [apply Qle_refl | apply tsk_triangle_at].
Qed.

(* -- *)
(* Section 3.  GROUP 3 frequency separation algebra.  All unconditional.   *)
(* -- *)

(* [unconditional] Separation is bounded by the sum of absolute values. *)
Lemma tsk_sep_triangle : forall a b : Q, trisep a b <= Qabs a + Qabs b.
Proof.
  intros a b.
  assert (HE : ((a - b) == (a + (-b)))%Q) by ring.
  apply (Qle_trans _ (Qabs a + Qabs (- b))).
  - apply (tsk_qeq_le_l _ _ _ (tsk_qabs_qeq _ _ HE)).
    apply Qabs_triangle.
  - apply Qplus_le_compat; [apply Qle_refl |].
    apply (tsk_qeq_le_l _ _ _ (tsk_qabs_opp b)). apply Qle_refl.
Qed.

(* [unconditional] Separation is translation invariant. *)
Lemma tsk_sep_shift : forall a b c : Q, trisep (a + c) (b + c) == trisep a b.
Proof.
  intros a b c.
  assert (HE : ((a + c) - (b + c) == (a - b))%Q) by ring.
  unfold trisep. apply (tsk_qabs_qeq _ _ HE).
Qed.

(* [unconditional] Zero separation forces equal frequencies. *)
Lemma tsk_sep_eq_zero : forall a b : Q, trisep a b == (0#1)%Q -> a == b.
Proof.
  intros a b H. unfold trisep in H.
  pose proof (tsk_qabs_zero_inv (a - b) H) as H0.
  assert (HE : (a == b + (a - b))%Q) by ring.
  assert (H2 : (b + (a - b) == b + (0#1))%Q)
    by (apply (@Qplus_comp _ _ (Qeq_refl b) _ _ H0)).
  assert (H3 : (b + (0#1) == b)%Q) by ring.
  exact (@Qeq_trans _ _ _ HE (@Qeq_trans _ _ _ H2 H3)).
Qed.

(* [unconditional] Distinct frequencies (Qeq sense) have a strictly       *)
(* positive gap. *)
Lemma tsk_sep_pos_of_distinct :
  forall a b : Q, ~ (a == b)%Q -> (0 < trisep a b)%Q.
Proof.
  intros a b Hne.
  apply (tsk_qabs_pos_of_neq (a - b)).
  intro H0.
  apply Hne.
  assert (HE : (a == b + (a - b))%Q) by ring.
  assert (H1 : (b + (a - b) == b + (0#1))%Q)
    by (apply (@Qplus_comp _ _ (Qeq_refl b) _ _ H0)).
  assert (H2 : (b + (0#1) == b)%Q) by ring.
  exact (@Qeq_trans _ _ _ HE (@Qeq_trans _ _ _ H1 H2)).
Qed.

(* -- *)
(* Section 4.  THE SECTION CARRIER (this wave's sanctioned main form).     *)
(* Every premise is a named Hypothesis carried into the type; no assumption channel,    *)
(* no admission escape, no classical logic.  After Section End every face below    *)
(* is a closed implication over universally quantified arguments.          *)
(* -- *)

Section TriKernelSection.

(* Frequencies (GROUP 3 data). *)
Variable alpha beta : Q.

(* [PROGRAM-T1] Term carriers: primary frequency (f) and difference        *)
(* frequency (g).  The exponential e(i*alpha*n) has no constructive Q      *)
(* carrier; these sequences are the honest real-part interface.            *)
Variable f g : nat -> Q.

(* [PROGRAM-T1] Moduli interface slots (the G-1 shape: consumed, never     *)
(* constructed).  Wd bounds the primary sum (Weyl-type modulus estimate);  *)
(* Ws bounds the absolute tail of the difference carrier (orthogonality    *)
(* modulus face).  Nothing on disk constructs either; the wave-red32-009   *)
(* scope.md T1 slot (Reals/complex dependency face) stays open.            *)
Variable Wd Ws : nat -> Q.

(* Envelope constants (GROUP 2 data) and the separation floor (GROUP 3). *)
Variable C r delta0 : Q.

(* [CONDITIONAL-premise] GROUP 1 analytic premise: Weyl-type modulus.      *)
(* THE true-math margin of this skeleton; discharging it for a concrete    *)
(* (carrier, modulus) pair is the open T1/T2 work.  Never claimed.         *)
Hypothesis Hweyl : forall N : nat, Qabs (tri_sum f N) <= Wd N.

(* [CONDITIONAL-premise] GROUP 2 geometric domination of the carrier. *)
Hypothesis Hgeod : forall m : nat, Qabs (f m) <= C * qpowQ r m.

(* [CONDITIONAL-premise] Envelope side conditions. *)
Hypothesis HC0 : (0 <= C)%Q.
Hypothesis Hr0 : (0 < r)%Q.
Hypothesis Hr1 : (r < 1)%Q.

(* [CONDITIONAL-premise] GROUP 2 constructive rate face (the cap that      *)
(* drives stability).  On disk this premise is provable unconditionally    *)
(* (philipp_kernel_bc.v:378-516, kbc_geo_pow_cap); it is carried as a      *)
(* named premise here to keep the skeleton stdlib-only and dependency-     *)
(* free. *)
Hypothesis Hcap : forall eps : Q, (0 < eps)%Q ->
  exists N0 : nat, forall N : nat, (N0 <= N)%nat ->
    (C * qpowQ r N <= eps * (1 - r))%Q.

(* [CONDITIONAL-premise] GROUP 3 separation premise: the two frequencies   *)
(* differ, with an explicit named floor.  For a concrete pair this         *)
(* discharges by arithmetic (battery row tsk_row_sep). *)
Hypothesis Hsep : (0 < delta0)%Q /\ (delta0 <= trisep alpha beta)%Q.

(* [CONDITIONAL-premise] GROUP 3 analytic premise: orthogonality modulus   *)
(* for the difference carrier (what the gap would feed, in absolute-tail   *)
(* form; the plain-sum form lifts through the triangle socket).  THE       *)
(* true-math margin; never claimed, never pretended. *)
Hypothesis Horth : forall N : nat, (tailabs g 0 N <= Ws N)%Q.

(* GROUP 1 faces. *)

(* [CONDITIONAL] [PROGRAM-T1] GROUP 1 main-bound face: the trig sum is     *)
(* bounded by the Weyl modulus (the socket statement). *)
Lemma tsk_main_weyl : forall N : nat, Qabs (tri_sum f N) <= Wd N.
Proof. intro N. exact (Hweyl N). Qed.

(* [CONDITIONAL] GROUP 1 density-reading face (division-free): a           *)
(* pointwise-linear modulus turns the main bound into a density bound. *)
Lemma tsk_main_avg : forall eps : Q,
  (forall N : nat, Wd N <= qof_nat N * eps)%Q ->
  forall N : nat, Qabs (tri_sum f N) <= qof_nat N * eps.
Proof.
  intros eps Hemp N.
  apply (Qle_trans _ (Wd N)).
  - exact (Hweyl N).
  - apply Hemp.
Qed.

(* GROUP 2 faces. *)

(* [CONDITIONAL] GROUP 2 partial-sum stability: under the constructive     *)
(* rate face, tail blocks of the trig sum die uniformly (the honest        *)
(* constructive stand-in for "the partial sums are Cauchy"; no classical   *)
(* machinery). *)
Lemma tsk_partial_stable : forall eps : Q, (0 < eps)%Q ->
  exists N0 : nat, forall (M K : nat), (N0 <= M)%nat ->
    (Qabs (tailsum f M K) <= eps)%Q.
Proof.
  intros eps Heps.
  destruct (Hcap eps Heps) as [N0 HcapN].
  exists N0. intros M K HM.
  pose proof (tsk_tri_block_cap f C r M K Hgeod HC0 Hr0 Hr1) as HS.
  pose proof (HcapN M HM) as HcapM.
  assert (HY : (0 <= C * qpowQ r (M + K)%nat)%Q)
    by (apply tsk_mul_nonneg;
        [exact HC0 | apply tsk_qlt_le; apply tsk_qpow_pos; exact Hr0]).
  apply (tsk_mul_le_cancel (1 - r)).
  - apply tsk_1mr_pos. exact Hr1.
  - apply (tsk_qeq_le_r _ _ _ (Qmult_comm (1 - r) eps)).
    apply (Qle_trans _ (C * qpowQ r M)).
    + exact HS.
    + exact HcapM.
Qed.

(* [CONDITIONAL] GROUP 2 partial-difference cap: the increment of the      *)
(* partial-sum sequence over a block is geometrically capped. *)
Lemma tsk_partial_diff_cap : forall M K : nat,
  ((1 - r) * Qabs (tri_sum f (M + K)%nat - tri_sum f M)
   <= C * qpowQ r M - C * qpowQ r (M + K)%nat)%Q.
Proof.
  intros M K.
  pose proof (tsk_tri_block_cap_strong f C r M K Hgeod HC0 Hr0 Hr1) as HS.
  assert (H3 : ((1 - r) * Qabs (tri_sum f (M + K)%nat - tri_sum f M)
                <= (1 - r) * Qabs (tailsum f M K))%Q).
  { apply tsk_mul_le_compat_l.
    - apply tsk_1mr_nonneg. exact Hr1.
    - apply (tsk_qeq_le_l _ _ _
               (tsk_qabs_qeq _ _ (tsk_partial_append_face f M K))).
      apply Qle_refl. }
  apply (Qle_trans _ ((1 - r) * Qabs (tailsum f M K))).
  - exact H3.
  - exact HS.
Qed.

(* GROUP 3 faces. *)

(* [CONDITIONAL] GROUP 3 gap face (named floor under the true gap). *)
Lemma tsk_sep_gap : (delta0 <= trisep alpha beta)%Q.
Proof. exact (proj2 Hsep). Qed.

(* [CONDITIONAL] GROUP 3 shift face: the named floor survives a common     *)
(* frequency shift (the gap is a property of the difference). *)
Lemma tsk_sep_shift_stable : forall gamma : Q,
  (delta0 <= trisep (alpha + gamma) (beta + gamma))%Q.
Proof.
  intro gamma.
  apply (tsk_qeq_le_r _ _ _ (tsk_sep_shift alpha beta gamma)).
  exact (proj2 Hsep).
Qed.

(* [CONDITIONAL] GROUP 3 THE CONSUMPTION FACE: under the orthogonality     *)
(* modulus the count of strong-interference positions of the difference    *)
(* carrier is capped by Ws (Markov consumption; this is the shape the      *)
(* Weyl-orthogonality content of T1 would feed). *)
Lemma tsk_sep_count_cap : forall (t : Q) (N : nat), (0 < t)%Q ->
  (qof_nat (tcnt t g 0 N) * t <= Ws N)%Q.
Proof.
  intros t N Ht.
  apply (Qle_trans _ (tailabs g 0 N)).
  - apply tsk_markov. exact Ht.
  - apply Horth.
Qed.

End TriKernelSection.

(* After Section End every named face above is an honest implication.      *)
(* Example shape (argument order = declaration order):                     *)
(*   tsk_main_weyl : forall alpha beta f g Wd Ws C r delta0,               *)
(*     (forall N, Qabs (tri_sum f N) <= Wd N) ->             [Hweyl]       *)
(*     (forall m, Qabs (f m) <= C * qpowQ r m) ->            [Hgeod]       *)
(*     0 <= C -> 0 < r -> r < 1 ->                          [side]        *)
(*     (forall eps, 0 < eps -> exists N0, ...) ->            [Hcap]        *)
(*     0 < delta0 /\ delta0 <= trisep alpha beta ->          [Hsep]        *)
(*     (forall N, tailabs g 0 N <= Ws N) ->                  [Horth]       *)
(*     forall N, Qabs (tri_sum f N) <= Wd N.                               *)
(* The premises are universally quantified arguments, never axioms.        *)

(* -- *)
(* Section 5.  [PILOT] inhabitation spot and numeric battery (zero floats; *)
(* all evaluation on exact Q/Z arithmetic via vm_compute).                 *)
(* -- *)

(* [PILOT] THE ZERO-CARRIER INHABITATION SPOT: the discharged main-bound   *)
(* face fires end-to-end at the zero carrier with the separated pair       *)
(* (alpha, beta) = (0, 1).  PILOT-LEVEL ONLY: the zero carrier is trivial; *)
(* inhabitation by a NONTRIVIAL carrier is the open T1/T2/T3 gap, never    *)
(* claimed, never pretended; this spot forbids promotion. *)
Theorem tsk_zero_pilot : forall (Wd0 Ws0 : nat -> Q),
  (forall N : nat, (0 <= Wd0 N)%Q) ->
  (forall N : nat, (0 <= Ws0 N)%Q) ->
  Qabs (tri_sum (fun _ => (0#1)) 100%nat) <= Wd0 (100%nat).
Proof.
  intros Wd0 Ws0 Hwd0 Hws0.
  assert (Hp1 : forall N : nat,
             Qabs (tri_sum (fun _ => (0#1)) N) <= Wd0 N).
  { intro N.
    apply (tsk_qeq_le_l _ _ _ (tsk_qabs_qeq _ _ (tsk_sum_zero N))).
    assert (Hz : (Qabs (Qmake 0 1) == (0#1))%Q)
      by (unfold Qabs, Qeq; cbn [Qnum Qden]; reflexivity).
    apply (tsk_qeq_le_l _ _ _ Hz). apply (Hwd0 N). }
  assert (Hp2 : forall m : nat,
             Qabs ((fun _ => (0#1)) m) <= (0#1) * qpowQ (1#2) m).
  { intro m.
    assert (HR : ((0#1) * qpowQ (1#2) m == (0#1))%Q) by ring.
    assert (Hz : (Qabs (Qmake 0 1) == (0#1))%Q)
      by (unfold Qabs, Qeq; cbn [Qnum Qden]; reflexivity).
    apply (tsk_qeq_le_r _ _ _ HR).
    apply (tsk_qeq_le_l _ _ _ Hz). apply Qle_refl. }
  assert (Hp3 : (0 <= (0#1))%Q) by apply Qle_refl.
  assert (Hp4 : (0 < (1#2))%Q) by (unfold Qlt; cbn; lia).
  assert (Hp5 : ((1#2) < (1#1))%Q) by (unfold Qlt; cbn; lia).
  assert (Hp6 : forall eps : Q, (0 < eps)%Q ->
             exists N0 : nat, forall N : nat, (N0 <= N)%nat ->
               ((0#1) * qpowQ (1#2) N <= eps * ((1#1) - (1#2)))%Q).
  { intros eps Heps. exists 0%nat. intros N HN.
    assert (HL : ((0#1) * qpowQ (1#2) N == (0#1))%Q) by ring.
    assert (HR2 : (0 <= eps * ((1#1) - (1#2)))%Q).
    { apply tsk_mul_nonneg.
      - apply tsk_qlt_le. exact Heps.
      - unfold Qle; cbn; lia. }
    apply (tsk_qeq_le_l _ _ _ HL). exact HR2. }
  assert (Hp7 : (0 < (1#1))%Q /\ ((1#1) <= trisep (0#1) (1#1))%Q).
  { split.
    - unfold Qlt; cbn; lia.
    - assert (HE : (Qabs ((0#1) - (1#1)) == (1#1))%Q)
        by (unfold Qabs, Qminus, Qopp, Qeq; cbn [Qnum Qden]; reflexivity).
      unfold trisep. apply (tsk_qeq_le_l _ _ _ HE). apply Qle_refl. }
  assert (Hp8 : forall N : nat, tailabs (fun _ => (0#1)) 0 N <= Ws0 N).
  { intro N. apply (tsk_qeq_le_l _ _ _ (tsk_tailabs_zero N)). apply (Hws0 N). }
  exact (tsk_main_weyl (fun _ => (0#1)) Wd0 Hp1 (100%nat)).
Qed.

(* -- *)
(* Section 6.  Numeric battery and designed negative controls (zero        *)
(* floats; all evaluation on exact Q/Z arithmetic via vm_compute).         *)
(*   tsk_frow : alternating half/zero carrier (readout face);              *)
(*   tsk_fgeo : decaying carrier (1/2)^(n+1) (rate face).                  *)
(* -- *)

Definition tsk_frow (n : nat) : Q := if Nat.even n then (1#2) else (0#1).

Definition tsk_fgeo (n : nat) : Q := qpowQ (1#2) (S n).

(* Markov row: 20 threshold hits of size 1/4 weigh 5, under the tail 10. *)
Definition tsk_row_markov : bool :=
  Qle_bool (qof_nat (tcnt (1#4) tsk_frow 0 40) * (1#4))
           (tailabs tsk_frow 0 40).

(* Geometric row: the block cap bites on the decaying carrier (strong      *)
(* form at M = 10, K = 20, C = r = 1/2). *)
Definition tsk_row_geo : bool :=
  Qle_bool ((1#2) * Qabs (tailsum tsk_fgeo 10 20))
           (qpowQ (1#2) 10 - qpowQ (1#2) 30).

(* Separation row: the pair (0, 1) has a strictly positive gap. *)
Definition tsk_row_sep : bool := tsk_qlt_bool (0#1) (trisep (0#1) (1#1)).

(* Domination row: the alternating carrier is dominated by the constant    *)
(* half sequence (group-1 socket bites at N = 40). *)
Definition tsk_row_dom : bool :=
  Qle_bool (Qabs (tri_sum tsk_frow 40))
           (tri_sum (fun _ => (1#2)) 40).

(* Negative control 1 (design red): the Markov cap cannot shrink below    *)
(* the true count weight (5 <= 1 must FAIL).  Expected false. *)
Definition tsk_nc1 : bool :=
  Qle_bool (qof_nat (tcnt (1#4) tsk_frow 0 40) * (1#4)) (1#1).

(* Negative control 2 (design red): the alternating sum EQUALS 5 must     *)
(* FAIL (the true value is 10).  Expected false. *)
Definition tsk_nc2 : bool := Qeq_bool (tri_sum tsk_frow 40) (5#1).

(* Negative control 3 (design red): identical frequencies have zero gap,  *)
(* so a strict positivity probe must FAIL.  Expected false. *)
Definition tsk_nc3 : bool := tsk_qlt_bool (0#1) (trisep (0#1) (0#1)).

(* [unconditional] The battery is green and all three negative controls    *)
(* are red (the negb faces assert the designed failures). *)
Definition tsk_battery : bool :=
  andb tsk_row_markov
       (andb tsk_row_geo
             (andb tsk_row_sep
                   (andb tsk_row_dom
                         (andb (negb tsk_nc1)
                               (andb (negb tsk_nc2) (negb tsk_nc3)))))).

Theorem tsk_battery_ok : tsk_battery = true.
Proof. vm_compute. reflexivity. Qed.

Example tsk_nc1_red : tsk_nc1 = false.
Proof. vm_compute. reflexivity. Qed.

Example tsk_nc2_red : tsk_nc2 = false.
Proof. vm_compute. reflexivity. Qed.

Example tsk_nc3_red : tsk_nc3 = false.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* Four-evidence close: axiom audit of the named faces.  Section premises  *)
(* are quantified arguments; every audit line below must report Closed     *)
(* under the global context.                                               *)
(* -- *)

Print Assumptions tsk_triangle_at.
Print Assumptions tsk_markov.
Print Assumptions tsk_dom_bound.
Print Assumptions tsk_geo_tailabs_strong.
Print Assumptions tsk_tri_block_cap_strong.
Print Assumptions tsk_tri_block_cap.
Print Assumptions tsk_main_block.
Print Assumptions tsk_sep_triangle.
Print Assumptions tsk_sep_pos_of_distinct.
Print Assumptions tsk_main_weyl.
Print Assumptions tsk_main_avg.
Print Assumptions tsk_partial_stable.
Print Assumptions tsk_partial_diff_cap.
Print Assumptions tsk_sep_gap.
Print Assumptions tsk_sep_shift_stable.
Print Assumptions tsk_sep_count_cap.
Print Assumptions tsk_zero_pilot.
Print Assumptions tsk_nc1_red.
Print Assumptions tsk_nc2_red.
Print Assumptions tsk_nc3_red.
Print Assumptions tsk_battery_ok.
