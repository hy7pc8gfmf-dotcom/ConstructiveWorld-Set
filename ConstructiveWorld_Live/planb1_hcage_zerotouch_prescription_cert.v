(* ConstructiveWorld-Set - certificate unit of the Hcage zero-touch prescription
   piece: numeric ground faces and the Q-layer rate faces. *)
(* Mission. Companion certificate unit of the Hcage zero-touch prescription
   piece: the reduction-closed numeric ground faces (the kappa power pins,
   the c0 exact decomposition checks, the (D)-calibration anchor pair, the
   q = 1 anchors, the double-limb anchor) and the local Q bridges (power
   positivity, square packing, two-sided monotonicity, inverse
   nonnegativity, order reflection on squares), together with the rate-slot
   face re-cast at exponent E = 10 and the abstract slot-11 distance face.
   The split keeps reduction tactics out of the proof-surface unit and
   keeps both units inside the line budget (certificate-separation rule). *)
(* Dependencies. Stdlib QArith, Qabs, ZArith, Arith, Lia, Qpower;
   S02_CauchyComplete (QltT/QleT'/QeqT carriers and the two-way Q gates);
   piu_mu_criterion (QeqT/ZleT/NleT/QleT carriers, the inverse
   nonnegativity face); the proof-surface unit
   planb1_hcage_zerotouch_prescription for the pinned constants kappa and
   c0 (one-way upward Require). *)
(* References. Stdlib Q lemmas (Qpower_plus, Qmult_le_compat_r,
   Qmult_lt_compat_r, Qmult_lt_0_compat, Qabs_Qmult, Qabs_pos); the S02
   carrier bridges (QltT_to_Qlt, Qlt_to_QltT, QleT'_to_Qle, Qle_to_QleT',
   qeq_imp_qeqT, qeqT_imp_qeq); the piu_mu carrier constructors and
   piu_mu_Qinv_nonneg. *)
(* Constructivity. Every named statement carries a Set-sorted conclusion
   through the piu_mu and S02 carriers; transparent definitions over
   stdlib Q lemmas; postulate-free, admission-free; every named statement
   closes under the global context. *)
(* Build. coqc -native-compiler no -q -Q . "" (Rocq 9.3.0, single lane,
   cpu_guard wrapped) after the proof-surface unit; coqchk carries
   -bytecode-compiler yes. *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Qpower.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import planb1_hcage_zerotouch_prescription.

(* ================================================================== *)
(* Section 1. Numeric ground faces (reduction-closed anchors).        *)
(* ================================================================== *)

Lemma planb_b_kappa_pow12 : piu_mu_QeqT (inject_Z (12 ^ 7)%Z) (inject_Z 35831808%Z).
Proof. apply piu_mu_QeqT_i. vm_compute. reflexivity. Defined.

Lemma planb_b_kappa_decomp : piu_mu_QeqT (inject_Z (2 ^ 14 * 3 ^ 7)%Z) (inject_Z 35831808%Z).
Proof. apply piu_mu_QeqT_i. vm_compute. reflexivity. Defined.

(* c0 unchanged: c0 = 1/(2*kappa) = 1/71663616 (the exact              *)
(* decomposition re-check).                                            *)
Lemma planb_b_c0_bool : piu_mu_QeqT planb_b_c0 (1 # 71663616)%Q.
Proof. apply piu_mu_QeqT_i. vm_compute. reflexivity. Defined.

Lemma planb_b_c0_half_kappa_inv : piu_mu_QeqT planb_b_c0 ((1 # 2) / planb_b_kappa)%Q.
Proof. apply piu_mu_QeqT_i. vm_compute. reflexivity. Defined.

(* (D)-calibration pair: the slope certificate and its minimality twin. *)
(* Z-carried (binary) - the unary-nat computation of 20^7 overflows    *)
(* the evaluation stack; the integer comparison is the anchor.          *)
Lemma planb_b_anchor_A1 : piu_mu_ZleT (2 ^ 17 * 3 ^ 7)%Z (20 ^ 7)%Z.
Proof. apply piu_mu_ZleT_i. vm_compute. discriminate. Defined.

Lemma planb_b_anchor_A2_min : piu_mu_QltT (inject_Z (20 ^ 6)%Z) (inject_Z (2 ^ 17 * 3 ^ 6)%Z).
Proof. apply piu_mu_QltT_i. vm_compute. reflexivity. Defined.

(* (B) q = 1 anchors: 2^34 <= kappa^2 and 2^17 <= kappa. *)
Lemma planb_b_anchor_kappa_sq : piu_mu_QeqT (inject_Z (35831808 * 35831808)%Z) (inject_Z 1283918464548864%Z).
Proof. apply piu_mu_QeqT_i. vm_compute. reflexivity. Defined.

Lemma planb_b_anchor_C3 : piu_mu_ZleT (2 ^ 34)%Z (35831808 * 35831808)%Z.
Proof. apply piu_mu_ZleT_i. vm_compute. discriminate. Defined.

Lemma planb_b_anchor_C4 : piu_mu_ZleT (2 ^ 17)%Z 35831808%Z.
Proof. apply piu_mu_ZleT_i. vm_compute. discriminate. Defined.

(* the q = 1 double-limb anchor: 2*1*3 <= 20 (small nat, unary-safe). *)
Lemma planb_b_anchor_D1 : piu_mu_NleT (2 * 1 * 3) 20%nat.
Proof. apply piu_mu_NleT_i. lia. Defined.

(* ================================================================== *)
(* Section 2. Local Q bridges (the standard Q-bridge shapes re-pinned  *)
(*            locally over the S02 carriers).                          *)
(* ================================================================== *)

Lemma planb_b_pow_pos_lt : forall (x : Q) (n : nat),
  (0 < x)%Q -> S02_CauchyComplete.QltT 0%Q (Qpower x (Z.of_nat n)).
Proof.
  intros x n Hx. apply Qlt_to_QltT.
  induction n as [|n IH].
  - cbn [Z.of_nat]. rewrite Qpower_0_r. unfold Qlt. cbn. lia.
  - assert (Hne : ~ (x == 0)%Q).
    { intro Hc. unfold Qeq in Hc. cbn in Hc. unfold Qlt in Hx. cbn in Hx. lia. }
    assert (Hs : (Z.of_nat (Datatypes.S n) = Z.of_nat n + 1)%Z) by lia.
    rewrite Hs.
    rewrite (Qpower_plus x (Z.of_nat n) (Z.of_nat 1) Hne).
    replace (Qpower x 1) with x by reflexivity.
    rewrite Qmult_comm.
    exact (Qmult_lt_0_compat _ _ Hx IH).
Defined.

Lemma planb_b_qpow2_mul : forall x : Q, ~ (x == 0)%Q ->
  S02_CauchyComplete.QeqT (Qpower x (Z.of_nat 2)) ((x * x)%Q).
Proof.
  intros x Hne. apply qeq_imp_qeqT.
  replace (Z.of_nat 2) with (Z.of_nat 1 + Z.of_nat 1)%Z by reflexivity.
  rewrite (Qpower_plus x (Z.of_nat 1) (Z.of_nat 1) Hne).
  rewrite Qpower_1_r. reflexivity.
Defined.

(* left-multiplied monotonicity is not a stdlib Q lemma: the right-     *)
(* multiplied forms commute into it.                                    *)
Lemma planb_b_qmult_le_compat_l : forall x y z : Q,
  (x <= y)%Q -> (0 <= z)%Q -> S02_CauchyComplete.QleT' (z * x) (z * y).
Proof.
  intros x y z H1 H2. apply Qle_to_QleT'.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Defined.

(* inverse nonnegativity (the piu_mu_criterion face read out to the     *)
(* QleT' carrier).                                                      *)
Lemma planb_b_qinv_nneg : forall y : Q, (0 < y)%Q -> S02_CauchyComplete.QleT' 0%Q (/ y).
Proof.
  intros y Hy. apply Qle_to_QleT'.
  destruct (piu_mu_Qinv_nonneg y Hy) as [H]. exact H.
Defined.

(* left-multiplied strict monotonicity (comm plus the right-multiplied  *)
(* stdlib form; Qmult_lt_compat_l does not exist in this stdlib).       *)
Lemma planb_b_qmult_lt_compat_l : forall x y z : Q,
  (0 < z)%Q -> (x < y)%Q -> S02_CauchyComplete.QltT (z * x) (z * y).
Proof.
  intros x y z H1 H2. apply Qlt_to_QltT.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_lt_compat_r; assumption.
Defined.

(* order-reflecting squares on the positive domain. *)
Lemma planb_b_qsq_ord_reflect : forall x y : Q,
  (0 < x)%Q -> (0 < y)%Q -> (x * x <= y * y)%Q -> S02_CauchyComplete.QleT' x y.
Proof.
  intros x y Hx Hy Hsq.
  destruct (Qlt_le_dec y x) as [Hyx | Hle].
  - exfalso.
    assert (H1 : (y * y < y * x)%Q)
      by (apply QltT_to_Qlt; apply planb_b_qmult_lt_compat_l;
          [exact Hy | exact Hyx]).
    assert (H2 : (y * x < x * x)%Q) by (apply Qmult_lt_compat_r; assumption).
    assert (H3 : (y * y < x * x)%Q) by (apply (Qlt_trans _ (y * x)); assumption).
    exact (Qlt_irrefl (y * y) (Qlt_le_trans _ _ _ H3 Hsq)).
  - apply Qle_to_QleT'. exact Hle.
Defined.

(* ================================================================== *)
(* Section 3. The rate-slot face re-cast at E = 10 (the exponent       *)
(*            7 -> 10 replacement) and the abstract slot-11 face.      *)
(* ================================================================== *)

(* The (B) first-power rate face: MuBound at (sigma, tau) = (18, 2)     *)
(* unwinds to c0 <= dval * q^10; the even span 20 makes q^20 the exact  *)
(* square (bQ^10)^2 - the half-integer absorption segment of the        *)
(* sigma = 17 chain is deleted.                                         *)
Lemma planb_b_rate_c0_E10 :
  forall (dval : Z -> Z -> Q) (p0 : Z) (q0 : nat),
  (1 <= q0)%nat -> piu_mu_QleT 0%Q (dval (Z.of_nat q0) (- p0)%Z) ->
  piu_mu_MuBound 18%nat 2%nat dval (35831808 # 1)%Q (1 # 2)%Q ->
  S02_CauchyComplete.QleT' ((1 # 1) / (2 * (35831808 # 1))%Q)
    (dval (Z.of_nat q0) (- p0)%Z
     * Qpower (inject_Z (Z.of_nat q0)) (Z.of_nat 10))%Q.
Proof.
  intros dval p0 q0 Hq0 Hnn Hmb.
  destruct Hnn as [Hnn].
  pose proof (Hmb p0 q0 Hq0) as Hm0. destruct Hm0 as [Hm0].
  remember (dval (Z.of_nat q0) (- p0)%Z) as W eqn:HW in *.
  remember (inject_Z (Z.of_nat q0)) as bQ eqn:HQb in *.
  remember (35831808 # 1)%Q as kq eqn:HKq in *.
  assert (Hbpos : (0 < bQ)%Q).
  { rewrite HQb. unfold inject_Z, Qlt. cbn. lia. }
  assert (Hbne : ~ (bQ == 0)%Q).
  { rewrite HQb. intro Hc. unfold inject_Z, Qeq in Hc. cbn [Qnum Qden] in Hc.
    lia. }
  assert (HWne : ~ (W == 0)%Q).
  { intro Hc. rewrite Hc in Hm0.
    assert (Hz : Qpower 0%Q (Z.of_nat 2) == 0%Q) by reflexivity.
    rewrite Hz in Hm0. rewrite Qmult_0_r in Hm0. rewrite Qmult_0_l in Hm0.
    unfold Qle in Hm0. cbn in Hm0. lia. }
  assert (HWpos : (0 < W)%Q).
  { destruct (Qlt_le_dec 0 W) as [HL | HR]; [exact HL | exfalso].
    apply HWne. apply Qle_antisym; [exact HR | exact Hnn]. }
  assert (Hne12 : ~ ((1 # 2) == 0)%Q) by (unfold Qeq; cbn; lia).
  assert (HneK : ~ (kq == 0)%Q).
  { rewrite HKq. unfold Qeq. cbn. lia. }
  assert (HB10ne : ~ (Qpower bQ (Z.of_nat 10) == 0)%Q).
  { pose proof (QltT_to_Qlt _ _ (planb_b_pow_pos_lt bQ 10 Hbpos)) as HP.
    intro Hc. rewrite Hc in HP. unfold Qlt in HP. cbn in HP. lia. }
  (* bQ^20 = (bQ^10)^2 - the exact square at the even span 20 *)
  assert (H20 : Qpower bQ (Z.of_nat (18 + 2))
                == Qpower (Qpower bQ (Z.of_nat 10)) (Z.of_nat 2)).
  { replace (Z.of_nat (18 + 2)) with (Z.of_nat (10 + 10)) by reflexivity.
    rewrite (Qpower_plus bQ (Z.of_nat 10) (Z.of_nat 10) Hbne).
    rewrite <- (qeqT_imp_qeq _ _
      (planb_b_qpow2_mul (Qpower bQ (Z.of_nat 10)) HB10ne)).
    reflexivity. }
  (* unpack the squares into multiplied form *)
  pose proof (qeqT_imp_qeq _ _ (planb_b_qpow2_mul (1 # 2)%Q Hne12)) as Hq12.
  pose proof (qeqT_imp_qeq _ _ (planb_b_qpow2_mul kq HneK)) as HqK.
  pose proof (qeqT_imp_qeq _ _ (planb_b_qpow2_mul W HWne)) as HqW.
  rewrite Hq12, HqK, HqW in Hm0.
  rewrite H20 in Hm0.
  pose proof (qeqT_imp_qeq _ _
    (planb_b_qpow2_mul (Qpower bQ (Z.of_nat 10)) HB10ne)) as HqB10.
  rewrite HqB10 in Hm0.
  (* Hm0 : (1/2)*(1/2) <= kq*kq*(W*W)*(bQ10*bQ10)                       *)
  (* pack: = (kq*W*bQ10) * (kq*W*bQ10) = Y*Y                            *)
  (* (Q ring proves Qeq, not Eq - the replace side-goal is Eq, so the   *)
  (* reorders are carried as Qeq asserts plus setoid rewrites.)         *)
  assert (Hpack : (kq * kq * (W * W)
                   * (Qpower bQ (Z.of_nat 10) * Qpower bQ (Z.of_nat 10)))%Q
                  == (kq * W * Qpower bQ (Z.of_nat 10)
                      * (kq * W * Qpower bQ (Z.of_nat 10)))%Q)
    by ring.
  rewrite Hpack in Hm0.
  (* the square opens directly at the exact division: Hm0 is             *)
  (* (1/2)^2 <= Y^2 at Y = kq*W*bQ^10 - the half-integer absorption      *)
  (* of the sigma = 17 chain (the lone-bQ grow segment) is deleted,      *)
  (* since the even span 20 leaves no lone bQ factor to absorb.          *)
  assert (HhalfK : ((1 # 2)
                    <= kq * W * Qpower bQ (Z.of_nat 10))%Q).
  { apply QleT'_to_Qle.
    apply (planb_b_qsq_ord_reflect (1 # 2)%Q
             (kq * W * Qpower bQ (Z.of_nat 10))).
    - unfold Qlt. cbn. lia.
    - apply Qmult_lt_0_compat.
      + apply Qmult_lt_0_compat.
        * rewrite HKq. unfold Qlt. cbn. lia.
        * exact HWpos.
      + apply QltT_to_Qlt. apply (planb_b_pow_pos_lt bQ 10 Hbpos).
    - exact Hm0. }
  (* cancel kappa: c0 = (1/2)/kq <= W * bQ^10 *)
  apply S02_CauchyComplete.Qle_to_QleT'.
  assert (Hc0split : ((1 # 1) / (2 * kq)%Q
                      == (1 # 2) * / kq)%Q).
  { rewrite HKq. unfold Qdiv, Qmult; cbn; ring. }
  rewrite Hc0split.
  apply (Qle_trans _ ((W * Qpower bQ (Z.of_nat 10)) * kq * / kq)%Q).
  - apply Qmult_le_compat_r.
    + rewrite (Qmult_comm (W * Qpower bQ (Z.of_nat 10)) kq).
      assert (Has1 : (kq * (W * Qpower bQ (Z.of_nat 10)))%Q
                     == (kq * W * Qpower bQ (Z.of_nat 10))%Q)
        by ring.
      rewrite Has1. exact HhalfK.
    + pose proof (planb_b_qinv_nneg kq ltac:(rewrite HKq; unfold Qlt; cbn; lia))
        as Hinv.
      exact (QleT'_to_Qle _ _ Hinv).
  - rewrite <- Qmult_assoc.
    rewrite (Qmult_inv_r kq HneK).
    rewrite Qmult_1_r. apply Qle_refl.
Defined.

(* The abstract slot-11 distance face: the first-power face at exponent *)
(* 10 plus the mirror premise yields the point distance bound           *)
(* c0 / q^11 <= |xk - r|; the point xk is an abstract Q so the face     *)
(* stays out of the real-layer dependency closure.                      *)
Lemma planb_b_rate_dist_slot11 :
  forall (dval : Z -> Z -> Q) (r xk : Q) (p0 : Z) (q0 : nat),
  S02_CauchyComplete.QeqT (inject_Z (Z.of_nat q0) * r) (inject_Z p0) ->
  (1 <= q0)%nat ->
  S02_CauchyComplete.QleT' ((1 # 1) / (2 * (35831808 # 1))%Q)
    (dval (Z.of_nat q0) (- p0)%Z
     * Qpower (inject_Z (Z.of_nat q0)) (Z.of_nat 10))%Q ->
  S02_CauchyComplete.QleT' (dval (Z.of_nat q0) (- p0)%Z)
    (Qabs (inject_Z (Z.of_nat q0) * xk - inject_Z p0)) ->
  S02_CauchyComplete.QleT' ((1 # 1) / (2 * (35831808 # 1))%Q
      / Qpower (inject_Z (Z.of_nat q0)) (Z.of_nat 11))%Q
    (Qabs (xk - r)).
Proof.
  intros dval r xk p0 q0 Hred Hq0 Hc0 Hx.
  pose proof (S02_CauchyComplete.QleT'_to_Qle _ _ Hc0) as H1.
  pose proof (S02_CauchyComplete.QleT'_to_Qle _ _ Hx) as H2.
  remember (dval (Z.of_nat q0) (- p0)%Z) as W eqn:HW in *.
  remember (inject_Z (Z.of_nat q0)) as bQ eqn:HQb in *.
  remember (Qpower bQ (Z.of_nat 10)) as B10 eqn:HQ10 in *.
  remember (Qpower bQ (Z.of_nat 11)) as B11 eqn:HQ11 in *.
  assert (Hbpos : (0 < bQ)%Q).
  { rewrite HQb. unfold inject_Z, Qlt. cbn. lia. }
  assert (HB10pos : (0 < B10)%Q)
    by (rewrite HQ10; apply QltT_to_Qlt; apply (planb_b_pow_pos_lt bQ 10 Hbpos)).
  assert (HB11pos : (0 < B11)%Q)
    by (rewrite HQ11; apply QltT_to_Qlt; apply (planb_b_pow_pos_lt bQ 11 Hbpos)).
  assert (HB11eq : (B11 == bQ * B10)%Q).
  { rewrite HQ11, HQ10.
    replace (Z.of_nat 11)%Z with (Z.of_nat 1 + Z.of_nat 10)%Z by reflexivity.
    rewrite (Qpower_plus bQ (Z.of_nat 1) (Z.of_nat 10)
               ltac:(intro Hc; exfalso; rewrite HQb in Hc;
                     unfold inject_Z, Qeq in Hc; cbn in Hc; lia)).
    rewrite Qpower_1_r. reflexivity. }
  assert (Habs : (Qabs (bQ * xk - inject_Z p0) == bQ * Qabs (xk - r))%Q).
  { rewrite <- (qeqT_imp_qeq _ _ Hred).
    assert (Hsp : (bQ * xk - bQ * r == bQ * (xk - r))%Q) by ring.
    rewrite Hsp, Qabs_Qmult, (Qabs_pos bQ (Qlt_le_weak 0 bQ Hbpos)).
    reflexivity. }
  assert (H3 : ((1 # 1) / (2 * (35831808 # 1))%Q <= Qabs (xk - r) * B11)%Q).
  { apply (Qle_trans _ (W * B10)).
    - exact H1.
    - apply (Qle_trans _ (Qabs (bQ * xk - inject_Z p0) * B10)).
      + apply Qmult_le_compat_r; [exact H2 | apply Qlt_le_weak; exact HB10pos].
      + rewrite Habs, (Qmult_comm bQ (Qabs (xk - r))), <- Qmult_assoc,
          <- HB11eq.
        apply Qle_refl. }
  apply S02_CauchyComplete.Qle_to_QleT'. unfold Qdiv.
  apply (Qle_trans _ (Qabs (xk - r) * B11 * / B11)).
  - apply Qmult_le_compat_r;
      [exact H3 | exact (QleT'_to_Qle _ _ (planb_b_qinv_nneg B11 HB11pos))].
  - rewrite <- Qmult_assoc.
    rewrite Qmult_inv_r
      by (intro Hc; exfalso; unfold Qeq in Hc; cbn in Hc;
          unfold Qlt in HB11pos; cbn in HB11pos; lia).
    rewrite Qmult_1_r. apply Qle_refl.
Defined.

(* Assumption audit for the certificate-local faces. *)

Print Assumptions planb_b_pow_pos_lt.
Print Assumptions planb_b_qpow2_mul.
Print Assumptions planb_b_qmult_le_compat_l.
Print Assumptions planb_b_qinv_nneg.
Print Assumptions planb_b_qmult_lt_compat_l.
Print Assumptions planb_b_qsq_ord_reflect.
Print Assumptions planb_b_rate_c0_E10.
Print Assumptions planb_b_rate_dist_slot11.
