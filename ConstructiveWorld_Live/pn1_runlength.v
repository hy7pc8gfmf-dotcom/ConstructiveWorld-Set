(* ========================================================================= *)
(* Mission.        Constructive base-b digit run-length upper bounds from    *)
(*                 explicit Diophantine separation lower bounds: both        *)
(*                 consecutive-zero runs and consecutive-(b-1) runs (via     *)
(*                 borrow/carry reduction) in pure Q/Z/N arithmetic.         *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia), C0_SetOrderQ, C0_DigitStream. *)
(* References.     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation (run-length bounds from irrationality       *)
(*                 exponents).                                               *)
(* Constructivity. Zero axioms, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QltS/NleS/NeqS), all proofs Defined. *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" pn1_runlength.v                                   *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Local Set-Carrier Proof Helpers (Internal Tactics Only)                *)
(* ------------------------------------------------------------------------- *)

Ltac pn1_hyp_Qle H P :=
  match type of H with
  | QleS ?x ?y =>
      assert (P : x <= y) by (
        let Fq := fresh "Fq" in
        let Htmp := fresh "Htmp" in
        pose proof H as Htmp;
        destruct (Qle_bool x y) eqn:Fq;
        [apply Qle_bool_iff; exact Fq
        | exfalso; unfold QleS in Htmp; rewrite Fq in Htmp;
          destruct (BoolEq_false_true_empty Htmp)])
  end.

Ltac pn1_hyp_Qeq H P :=
  match type of H with
  | QeqS ?x ?y =>
      assert (P : x == y) by (
        let Fq := fresh "Fq" in
        let Htmp := fresh "Htmp" in
        pose proof H as Htmp;
        destruct (Qeq_bool x y) eqn:Fq;
        [apply Qeq_bool_iff; exact Fq
        | exfalso; unfold QeqS in Htmp; rewrite Fq in Htmp;
          destruct (BoolEq_false_true_empty Htmp)])
  end.

Ltac pn1_hyp_Neq H P :=
  match type of H with
  | NeqS ?x ?y =>
      assert (P : x = y) by (
        let Fq := fresh "Fq" in
        let Htmp := fresh "Htmp" in
        pose proof H as Htmp;
        destruct (N.eqb x y) eqn:Fq;
        [apply N.eqb_eq; exact Fq
        | exfalso; unfold NeqS in Htmp; rewrite Fq in Htmp;
          destruct (BoolEq_false_true_empty Htmp)])
  end.

Ltac pn1_hyp_Zle H P :=
  match type of H with
  | ZleS ?x ?y =>
      assert (P : (x <= y)%Z) by (
        let Fq := fresh "Fq" in
        let Htmp := fresh "Htmp" in
        pose proof H as Htmp;
        destruct (Z.leb x y) eqn:Fq;
        [apply Z.leb_le; exact Fq
        | exfalso; unfold ZleS in Htmp; rewrite Fq in Htmp;
          destruct (BoolEq_false_true_empty Htmp)])
  end.

Ltac pn1_hyp_Zeq H P :=
  match type of H with
  | ZeqS ?x ?y =>
      assert (P : x = y) by (
        let Fq := fresh "Fq" in
        let Htmp := fresh "Htmp" in
        pose proof H as Htmp;
        destruct (Z.eqb x y) eqn:Fq;
        [apply Z.eqb_eq; exact Fq
        | exfalso; unfold ZeqS in Htmp; rewrite Fq in Htmp;
          destruct (BoolEq_false_true_empty Htmp)])
  end.

Ltac pn1_goal_ZleS H :=
  unfold ZleS;
  match goal with
  | |- BoolEq (Z.leb ?x ?y) true =>
      destruct (Z.leb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Z.leb_le in H; rewrite H in Eqg; discriminate Eqg]
  end.

Ltac pn1_goal_ZltS H :=
  unfold ZltS;
  match goal with
  | |- BoolEq (Z.ltb ?x ?y) true =>
      destruct (Z.ltb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Z.ltb_lt in H; rewrite H in Eqg; discriminate Eqg]
  end.

Ltac pn1_goal_NleS H :=
  unfold NleS;
  match goal with
  | |- BoolEq (N.leb ?x ?y) true =>
      destruct (N.leb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply N.leb_le in H; rewrite H in Eqg; discriminate Eqg]
  end.

(* ------------------------------------------------------------------------- *)
(* 2. Rational Exponent Decomposition and Diophantine Separation Predicate   *)
(* ------------------------------------------------------------------------- *)

Definition nu_den (nu : Q) : N := N.pos (Qden nu).

Definition nu_m1_num (nu : Q) : N :=
  Z.to_N (Qnum nu - Z.pos (Qden nu))%Z.

Definition nu_m2_num (nu : Q) : N :=
  Z.to_N (Qnum nu - 2 * Z.pos (Qden nu))%Z.

(* Exact d-th power form of |x - p/q| >= c0 * q^(1 - nu) over QReal,         *)
(* where d = Qden nu and (nu - 1) * d = Qnum nu - Qden nu.                   *)
Definition DiophSep (x : QReal) (nu c0 : Q) : Set :=
  forall (q : positive) (p : Z) (k : N),
    QleS (Qpow_N c0 (nu_den nu))
         (Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) (nu_den nu)
          * Qpow_N (inject_Z (Z.pos q)) (nu_m1_num nu)).

Lemma nu_m1_eq_m2_plus_den : forall nu : Q,
  QltS 2 nu ->
  NeqS (nu_m1_num nu) (nu_m2_num nu + nu_den nu)%N.
Proof.
  intros nu Hnu.
  hyp_Qlt Hnu Pnu.
  assert (Hlt : (2 * Z.pos (Qden nu) < Qnum nu)%Z).
  { unfold Qlt in Pnu. cbn [Qnum Qden] in Pnu. lia. }
  assert (Heq : nu_m1_num nu = (nu_m2_num nu + nu_den nu)%N).
  { apply N2Z.inj.
    unfold nu_m1_num, nu_m2_num, nu_den.
    rewrite N2Z.inj_add.
    rewrite !Z2N.id by lia.
    change (Z.of_N (N.pos (Qden nu))) with (Z.pos (Qden nu)).
    lia. }
  goal_NeqS_from Heq.
Defined.

Lemma nu_m1_mul_den : forall nu : Q,
  QltS 2 nu ->
  QeqS (inject_Z (Z.of_N (nu_m1_num nu)))
       ((nu - 1) * inject_Z (Z.of_N (nu_den nu))).
Proof.
  intros nu Hnu.
  hyp_Qlt Hnu Pnu.
  destruct nu as [a b].
  assert (Hlt : (2 * Z.pos b < a)%Z).
  { unfold Qlt in Pnu. cbn [Qnum Qden] in Pnu. lia. }
  assert (Heq : inject_Z (Z.of_N (nu_m1_num (a # b))) ==
                ((a # b) - 1) * inject_Z (Z.of_N (nu_den (a # b)))).
  { unfold nu_m1_num, nu_den. cbn [Qnum Qden].
    rewrite Z2N.id by lia.
    change (Z.of_N (N.pos b)) with (Z.pos b).
    unfold Qeq, Qminus, Qplus, Qopp, Qmult, inject_Z. cbn [Qnum Qden].
    rewrite !Pos.mul_1_r.
    ring. }
  goal_QeqS_from Heq.
Defined.

Lemma nu_m2_mul_den : forall nu : Q,
  QltS 2 nu ->
  QeqS (inject_Z (Z.of_N (nu_m2_num nu)))
       ((nu - 2) * inject_Z (Z.of_N (nu_den nu))).
Proof.
  intros nu Hnu.
  hyp_Qlt Hnu Pnu.
  destruct nu as [a b].
  assert (Hlt : (2 * Z.pos b < a)%Z).
  { unfold Qlt in Pnu. cbn [Qnum Qden] in Pnu. lia. }
  assert (Heq : inject_Z (Z.of_N (nu_m2_num (a # b))) ==
                ((a # b) - 2) * inject_Z (Z.of_N (nu_den (a # b)))).
  { unfold nu_m2_num, nu_den. cbn [Qnum Qden].
    rewrite Z2N.id by lia.
    change (Z.of_N (N.pos b)) with (Z.pos b).
    unfold Qeq, Qminus, Qplus, Qopp, Qmult, inject_Z. cbn [Qnum Qden].
    rewrite !Pos.mul_1_r.
    ring. }
  goal_QeqS_from Heq.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Power Monotonicity and Bridges to C0_DigitStream Carriers              *)
(* ------------------------------------------------------------------------- *)

Lemma Qpow_N_le_mono_l : forall (a b : Q) (n : N),
  QleS 0 a -> QleS a b -> QleS (Qpow_N a n) (Qpow_N b n).
Proof.
  intros a b n Ha Hab.
  pn1_hyp_Qle Ha Pa.
  pn1_hyp_Qle Hab Pab.
  assert (H : Qpow_N a n <= Qpow_N b n).
  { induction n using N.peano_ind.
    - unfold Qpow_N. simpl. apply Qle_refl.
    - assert (Ha_s : Qpow_N a (N.succ n) == Qpow_N a n * a).
      { pose proof (Qpow_N_succ a n) as Hs. pn1_hyp_Qeq Hs Ps. exact Ps. }
      assert (Hb_s : Qpow_N b (N.succ n) == Qpow_N b n * b).
      { pose proof (Qpow_N_succ b n) as Hs. pn1_hyp_Qeq Hs Ps. exact Ps. }
      rewrite Ha_s, Hb_s.
      apply Qmult_le_compat_nonneg.
      + split; [apply Qpower_0_le; exact Pa | exact IHn].
      + split; [exact Pa | exact Pab]. }
  goal_QleS_from H.
Defined.

Lemma Qpow_N_mult_exp : forall (q : Q) (n m : N),
  QeqS (Qpow_N (Qpow_N q n) m) (Qpow_N q (n * m)%N).
Proof.
  intros q n m.
  assert (Heq : Qpow_N (Qpow_N q n) m == Qpow_N q (n * m)%N).
  { unfold Qpow_N. rewrite N2Z.inj_mul, Qpower_mult. reflexivity. }
  goal_QeqS_from Heq.
Defined.

Definition dioph_sep_to_irrat_measure
  (x : QReal) (nu c0 : Q)
  (Hnu : QltS 2 nu) (Hc0 : QltS 0 c0)
  (Hsep : DiophSep x nu c0)
  : IrratMeasureWitness x.
Proof.
  refine (mkIrratMeasureWitness x
    (nu_m2_num nu) (nu_den nu) _ c0 Hc0 _).
  - assert (Hge1 : (1 <= nu_den nu)%N).
    { unfold nu_den. pose proof (Pos2Z.is_pos (Qden nu)). lia. }
    pn1_goal_NleS Hge1.
  - intros q p k.
    pose proof (Hsep q p k) as Hs.
    pn1_hyp_Qle Hs Ps.
    pose proof (nu_m1_eq_m2_plus_den nu Hnu) as Hm1.
    pn1_hyp_Neq Hm1 Pm1.
    set (Qz := inject_Z (Z.pos q)).
    set (d := nu_den nu) in *.
    assert (Hqz_pos : 0 < Qz) by (unfold Qz, Qlt, inject_Z; simpl; pose proof (Pos2Z.is_pos q); lia).
    assert (Hqz_nn : 0 <= Qz) by (apply Qlt_le_weak; exact Hqz_pos).
    assert (Hqz_nz : ~ Qz == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Hqz_pos).
    assert (Hlin : Qz * (qr_approx x k - (p # q)) == Qz * qr_approx x k - inject_Z p).
    { rewrite Qmake_Qdiv. fold Qz.
      assert (Hmul : Qz * (qr_approx x k - inject_Z p / Qz) ==
                     Qz * qr_approx x k - Qz * (inject_Z p / Qz)).
      { generalize Qz (qr_approx x k) (inject_Z p / Qz). clear. intros u v w. ring. }
      rewrite Hmul, (Qmult_div_r (inject_Z p) Qz Hqz_nz).
      reflexivity. }
    assert (Habs_eq : Qabs (Qz * qr_approx x k - inject_Z p) + Qz * qpow2_neg k ==
                      Qz * (Qabs (qr_approx x k - (p # q)) + qpow2_neg k)).
    { rewrite <- Hlin, Qabs_Qmult, (Qabs_pos Qz Hqz_nn).
      generalize Qz (Qabs (qr_approx x k - (p # q))) (qpow2_neg k). clear.
      intros u v w. ring. }
    assert (Hpow_abs : Qpow_N (Qabs (Qz * qr_approx x k - inject_Z p) + Qz * qpow2_neg k) d ==
                       Qpow_N Qz d * Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) d).
    { unfold Qpow_N. rewrite Habs_eq, Qmult_power. reflexivity. }
    assert (Hrhs : Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) d
                   * Qpow_N Qz (nu_m1_num nu) ==
                   Qpow_N (Qabs (Qz * qr_approx x k - inject_Z p) + Qz * qpow2_neg k) d
                   * Qpow_N Qz (nu_m2_num nu)).
    { rewrite Hpow_abs, Pm1.
      pose proof (Qpow_N_add Qz (nu_m2_num nu) d) as Hadd.
      pn1_hyp_Qeq Hadd Padd.
      rewrite Padd.
      generalize (Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) d)
                 (Qpow_N Qz (nu_m2_num nu)) (Qpow_N Qz d).
      clear. intros u v w. ring. }
    assert (Hgoal : Qpow_N c0 d <=
                    Qpow_N (Qabs (Qz * qr_approx x k - inject_Z p) + Qz * qpow2_neg k) d
                    * Qpow_N Qz (nu_m2_num nu)).
    { rewrite <- Hrhs. exact Ps. }
    goal_QleS_from Hgoal.
Defined.

Definition dioph_sep_to_nonbadic
  (b : N) (Hb : NleS 2%N b)
  (x : QReal) (nu c0 : Q)
  (Hnu : QltS 2 nu) (Hc0 : QltS 0 c0)
  (Hsep : DiophSep x nu c0)
  : NonBadicWitness b x :=
  irrat_measure_to_nonbadic b Hb x
    (dioph_sep_to_irrat_measure x nu c0 Hnu Hc0 Hsep).

Definition imw_tau_pos_p (x : QReal) (IM : IrratMeasureWitness x) : positive :=
  match imw_tau x IM with
  | N0 => 1%positive
  | Npos p => p
  end.

Definition imw_nu (x : QReal) (IM : IrratMeasureWitness x) : Q :=
  (Z.of_N (imw_alpha x IM) + 2 * Z.pos (imw_tau_pos_p x IM))%Z # (imw_tau_pos_p x IM).

Lemma imw_nu_gt2 :
  forall (x : QReal) (IM : IrratMeasureWitness x),
    NleS 1%N (imw_alpha x IM) ->
    QltS 2 (imw_nu x IM).
Proof.
  intros x IM Halpha.
  hyp_Nle Halpha Palpha.
  assert (Hlt : 2 < imw_nu x IM).
  { unfold imw_nu, Qlt. cbn [Qnum Qden]. lia. }
  goal_QltS_from Hlt.
Defined.

Theorem irrat_measure_to_dioph_sep :
  forall (x : QReal) (IM : IrratMeasureWitness x),
    DiophSep x (imw_nu x IM) (imw_c0 x IM).
Proof.
  intros x IM q p k.
  pose proof (imw_tau_pos x IM) as Htau.
  hyp_Nle Htau Ptau.
  assert (Htau_eq : N.pos (imw_tau_pos_p x IM) = imw_tau x IM).
  { unfold imw_tau_pos_p. destruct (imw_tau x IM) as [| tp]; [lia | reflexivity]. }
  assert (Hden_eq : nu_den (imw_nu x IM) = imw_tau x IM).
  { unfold nu_den, imw_nu. cbn [Qden]. exact Htau_eq. }
  assert (Hm1_eq : nu_m1_num (imw_nu x IM) = (imw_alpha x IM + imw_tau x IM)%N).
  { apply N2Z.inj.
    unfold nu_m1_num, imw_nu. cbn [Qnum Qden].
    rewrite Z2N.id by lia.
    rewrite N2Z.inj_add, <- Htau_eq.
    change (Z.of_N (N.pos (imw_tau_pos_p x IM))) with (Z.pos (imw_tau_pos_p x IM)).
    lia. }
  pose proof (imw_bound x IM q p k) as Him.
  pn1_hyp_Qle Him Pim.
  set (Qz := inject_Z (Z.pos q)).
  assert (Hqz_pos : 0 < Qz) by (unfold Qz, Qlt, inject_Z; simpl; pose proof (Pos2Z.is_pos q); lia).
  assert (Hqz_nn : 0 <= Qz) by (apply Qlt_le_weak; exact Hqz_pos).
  assert (Hqz_nz : ~ Qz == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Hqz_pos).
  assert (Hlin : Qz * (qr_approx x k - (p # q)) == Qz * qr_approx x k - inject_Z p).
  { rewrite Qmake_Qdiv. fold Qz.
    assert (Hmul : Qz * (qr_approx x k - inject_Z p / Qz) ==
                   Qz * qr_approx x k - Qz * (inject_Z p / Qz)).
    { generalize Qz (qr_approx x k) (inject_Z p / Qz). clear. intros u v w. ring. }
    rewrite Hmul, (Qmult_div_r (inject_Z p) Qz Hqz_nz).
    reflexivity. }
  assert (Habs_eq : Qabs (Qz * qr_approx x k - inject_Z p) + Qz * qpow2_neg k ==
                    Qz * (Qabs (qr_approx x k - (p # q)) + qpow2_neg k)).
  { rewrite <- Hlin, Qabs_Qmult, (Qabs_pos Qz Hqz_nn).
    generalize Qz (Qabs (qr_approx x k - (p # q))) (qpow2_neg k). clear.
    intros u v w. ring. }
  assert (Hgoal : Qpow_N (imw_c0 x IM) (nu_den (imw_nu x IM)) <=
                  Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) (nu_den (imw_nu x IM))
                  * Qpow_N Qz (nu_m1_num (imw_nu x IM))).
  { rewrite Hden_eq, Hm1_eq.
    pose proof (Qpow_N_add Qz (imw_alpha x IM) (imw_tau x IM)) as Hadd.
    pn1_hyp_Qeq Hadd Padd.
    rewrite Padd.
    assert (Hpow_abs : Qpow_N (Qabs (Qz * qr_approx x k - inject_Z p) + Qz * qpow2_neg k)
                              (imw_tau x IM) ==
                       Qpow_N Qz (imw_tau x IM)
                       * Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) (imw_tau x IM)).
    { unfold Qpow_N. rewrite Habs_eq, Qmult_power. reflexivity. }
    assert (Hrhs : Qpow_N (Qabs (Qz * qr_approx x k - inject_Z p) + Qz * qpow2_neg k)
                          (imw_tau x IM)
                   * Qpow_N Qz (imw_alpha x IM) ==
                   Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) (imw_tau x IM)
                   * (Qpow_N Qz (imw_alpha x IM) * Qpow_N Qz (imw_tau x IM))).
    { rewrite Hpow_abs.
      generalize (Qpow_N Qz (imw_tau x IM))
                 (Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) (imw_tau x IM))
                 (Qpow_N Qz (imw_alpha x IM)).
      clear. intros u v w. ring. }
    rewrite <- Hrhs. exact Pim. }
  goal_QleS_from Hgoal.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. Explicit Run-Length Constant C_b and D := (b/(b-1))/c0                 *)
(* ------------------------------------------------------------------------- *)

Definition ceil_inv_Q (c0 : Q) : N :=
  Z.to_N ((Z.pos (Qden c0) + Qnum c0 - 1) / Qnum c0)%Z.

Definition run_const_N (b : N) (c0 : Q) : N :=
  ((N.size (ceil_inv_Q c0 - 1)%N + N.log2 b - 1) / N.log2 b)%N.

Definition run_const_Q (b : N) (c0 : Q) : Q :=
  inject_Z (Z.of_N (run_const_N b c0)).

Definition run_D_Q (b : N) (c0 : Q) : Q :=
  (inject_Z (Z.of_N b) / inject_Z (Z.of_N b - 1)%Z) / c0.

Theorem run_const_spec :
  forall (b : N) (c0 : Q),
    NleS 2%N b -> QltS 0 c0 ->
    QleS 1 (c0 * Qpow_N (inject_Z (Z.of_N b)) (run_const_N b c0)).
Proof.
  intros b c0 Hb Hc0.
  hyp_Nle Hb Pb.
  hyp_Qlt Hc0 Pc0.
  destruct c0 as [cn cd].
  assert (Hnum : (0 < cn)%Z) by (unfold Qlt in Pc0; cbn [Qnum Qden] in Pc0; lia).
  pose proof (Pos2Z.is_pos cd) as Hden.
  assert (Hq_ge1 : (1 <= (Z.pos cd + cn - 1) / cn)%Z).
  { pose proof (Z.div_mod (Z.pos cd + cn - 1) cn ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (Z.pos cd + cn - 1) cn ltac:(lia)) as Hmb.
    destruct (Z.le_gt_cases ((Z.pos cd + cn - 1) / cn) 0%Z) as [Hle | Hgt]; [| lia].
    assert (Hmul : (cn * ((Z.pos cd + cn - 1) / cn) <= cn * 0)%Z)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    lia. }
  assert (HA_le : (Z.pos cd <= cn * ((Z.pos cd + cn - 1) / cn))%Z).
  { pose proof (Z.div_mod (Z.pos cd + cn - 1) cn ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (Z.pos cd + cn - 1) cn ltac:(lia)) as Hmb.
    lia. }
  assert (HR_Z : Z.of_N (ceil_inv_Q (cn # cd)) = ((Z.pos cd + cn - 1) / cn)%Z).
  { unfold ceil_inv_Q. cbn [Qnum Qden]. apply Z2N.id. lia. }
  assert (HR_ge1 : (1 <= ceil_inv_Q (cn # cd))%N).
  { apply (proj2 (N2Z.inj_le 1%N (ceil_inv_Q (cn # cd)))).
    unfold ceil_inv_Q. cbn [Qnum Qden].
    rewrite (Z2N.id ((Z.pos cd + cn - 1) / cn)) by lia.
    exact Hq_ge1. }
  assert (HR_sz : (ceil_inv_Q (cn # cd)
                   <= N.pow 2%N (N.size (ceil_inv_Q (cn # cd) - 1)%N))%N).
  { pose proof (N.size_gt (ceil_inv_Q (cn # cd) - 1)%N) as Hgt. lia. }
  pose proof (N.log2_spec b ltac:(lia)) as [Hlog_lo Hlog_hi].
  assert (Hs_pos : (1 <= N.log2 b)%N).
  { destruct (N.eq_dec (N.log2 b) 0%N) as [E0 | Hne].
    - exfalso. rewrite E0 in Hlog_hi.
      assert (H2 : (b < 2)%N).
      { change (2 ^ N.succ 0)%N with 2%N in Hlog_hi. exact Hlog_hi. }
      lia.
    - assert (Hgt0 : (0 < N.log2 b)%N) by (apply N.neq_0_lt_0; exact Hne).
      lia. }
  assert (Hsk : (N.size (ceil_inv_Q (cn # cd) - 1)%N
                 <= N.log2 b * run_const_N b (cn # cd))%N).
  { unfold run_const_N.
    pose proof (N.div_mod (N.size (ceil_inv_Q (cn # cd) - 1)%N + N.log2 b - 1)
                  (N.log2 b) ltac:(lia)) as Hdm.
    pose proof (N.mod_lt (N.size (ceil_inv_Q (cn # cd) - 1)%N + N.log2 b - 1)
                  (N.log2 b) ltac:(lia)) as Hml.
    lia. }
  assert (HR_le_bK : (ceil_inv_Q (cn # cd)
                      <= N.pow b (run_const_N b (cn # cd)))%N).
  { eapply N.le_trans; [exact HR_sz |].
    eapply N.le_trans; [apply N.pow_le_mono_r; [lia | exact Hsk] |].
    rewrite N.pow_mul_r.
    apply N.pow_le_mono_l. exact Hlog_lo. }
  pose proof (Qpow_N_inject_Z (Z.of_N b) (run_const_N b (cn # cd))) as Hpi.
  pn1_hyp_Qeq Hpi Ppi.
  rewrite <- N2Z.inj_pow in Ppi.
  assert (Hmul_le : (cn * Z.of_N (ceil_inv_Q (cn # cd))
                     <= cn * Z.of_N (N.pow b (run_const_N b (cn # cd))))%Z)
    by (apply Z.mul_le_mono_nonneg_l;
        [lia
        | exact (proj1 (N2Z.inj_le (ceil_inv_Q (cn # cd))
                          (N.pow b (run_const_N b (cn # cd)))) HR_le_bK)]).
  assert (HA_le' : (Z.pos cd <= cn * Z.of_N (ceil_inv_Q (cn # cd)))%Z)
    by (rewrite <- HR_Z in HA_le; exact HA_le).
  assert (Hfin : (Z.pos cd <= cn * Z.of_N (N.pow b (run_const_N b (cn # cd))))%Z)
    by (eapply Z.le_trans; [exact HA_le' | exact Hmul_le]).
  assert (HgoalZ : 1 <= (cn # cd) * inject_Z (Z.of_N (N.pow b (run_const_N b (cn # cd))))).
  { revert Hfin.
    generalize (Z.of_N (N.pow b (run_const_N b (cn # cd)))).
    intros z Hfin.
    unfold Qle, Qmult, inject_Z. simpl. lia. }
  rewrite <- Ppi in HgoalZ.
  goal_QleS_from HgoalZ.
Defined.

Lemma inv_c0_le_run_D_Q :
  forall (b : N) (c0 : Q),
    NleS 2%N b -> QltS 0 c0 ->
    QleS (1 / c0) (run_D_Q b c0).
Proof.
  intros b c0 Hb Hc0.
  hyp_Nle Hb Pb.
  hyp_Qlt Hc0 Pc0.
  set (bq := inject_Z (Z.of_N b)).
  set (bm1 := inject_Z (Z.of_N b - 1)%Z).
  assert (Hbm1_pos : 0 < bm1) by (unfold bm1, Qlt, inject_Z; simpl; lia).
  assert (Hratio : 1 <= bq / bm1).
  { apply Qle_shift_div_l; [exact Hbm1_pos |].
    rewrite Qmult_1_l.
    unfold bm1, bq, Qle, inject_Z. simpl. lia. }
  assert (Hgoal : 1 / c0 <= run_D_Q b c0).
  { unfold run_D_Q, Qdiv. fold bq bm1.
    apply Qmult_le_compat_r;
      [exact Hratio | apply Qinv_le_0_compat; apply Qlt_le_weak; exact Pc0]. }
  goal_QleS_from Hgoal.
Defined.

Theorem run_const_D_spec :
  forall (b : N) (c0 : Q),
    NleS 2%N b -> QltS 0 c0 ->
    QleS (run_D_Q b c0)
         (Qpow_N (inject_Z (Z.of_N b)) (N.succ (run_const_N b c0))).
Proof.
  intros b c0 Hb Hc0.
  hyp_Nle Hb Pb.
  hyp_Qlt Hc0 Pc0.
  set (bq := inject_Z (Z.of_N b)).
  set (bm1 := inject_Z (Z.of_N b - 1)%Z).
  set (K := run_const_N b c0).
  assert (Hbm1_pos : 0 < bm1) by (unfold bm1, Qlt, inject_Z; simpl; lia).
  assert (Hratio_nn : 0 <= bq / bm1).
  { apply Qle_shift_div_l; [exact Hbm1_pos |].
    rewrite Qmult_0_l. unfold bq, Qle, inject_Z. simpl. lia. }
  assert (Hratio_le : bq / bm1 <= bq).
  { apply Qle_shift_div_r; [exact Hbm1_pos |].
    unfold bq, bm1. rewrite <- inject_Z_mult.
    unfold Qle, inject_Z. simpl.
    assert (Hmul : (Z.of_N b * 1 <= Z.of_N b * (Z.of_N b - 1))%Z)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    lia. }
  pose proof (run_const_spec b c0 Hb Hc0) as Hcs.
  pn1_hyp_Qle Hcs Pcs.
  fold bq K in Pcs.
  assert (Hinv_le : / c0 <= Qpow_N bq K).
  { apply Qle_shift_inv_r; [exact Pc0 |].
    rewrite Qmult_comm. exact Pcs. }
  assert (Hinv_nn : 0 <= / c0) by (apply Qinv_le_0_compat; apply Qlt_le_weak; exact Pc0).
  assert (Hprod : run_D_Q b c0 <= bq * Qpow_N bq K).
  { unfold run_D_Q, Qdiv. fold bq bm1.
    apply Qmult_le_compat_nonneg.
    - split; [exact Hratio_nn | exact Hratio_le].
    - split; [exact Hinv_nn | exact Hinv_le]. }
  assert (Hsucc : Qpow_N bq (N.succ K) == Qpow_N bq K * bq).
  { pose proof (Qpow_N_succ bq K) as Hs. pn1_hyp_Qeq Hs Ps. exact Ps. }
  assert (Hgoal : run_D_Q b c0 <= Qpow_N bq (N.succ K)).
  { rewrite Hsucc, Qmult_comm. exact Hprod. }
  goal_QleS_from Hgoal.
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. Scaled-Floor Step Identities and Consecutive-Digit Collapse            *)
(* ------------------------------------------------------------------------- *)

Lemma word_at_diff_bounds :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (M L : N),
    prod
      (ZleS (Z.of_N (N.pow b L) * scaled_floor b x W M)%Z
            (scaled_floor b x W (M + L)%N))
      (ZltS (scaled_floor b x W (M + L)%N)
            (Z.of_N (N.pow b L) * (scaled_floor b x W M + 1))%Z).
Proof.
  intros b x W M L.
  pose proof (nbw_base_ge2 b x W) as Hb.
  hyp_Nle Hb Pb.
  set (k0 := nbw_prec b M (nbw_gap b x W M)).
  set (k1 := nbw_prec b (M + L)%N (nbw_gap b x W (M + L)%N)).
  set (k := N.max k0 k1).
  assert (Hk0 : NleS k0 k).
  { assert (H : (k0 <= k)%N) by (unfold k; apply N.le_max_l). pn1_goal_NleS H. }
  assert (Hk1 : NleS k1 k).
  { assert (H : (k1 <= k)%N) by (unfold k; apply N.le_max_r). pn1_goal_NleS H. }
  destruct (digit_stream_interval_invariant b x W M k Hk0) as [Hlo0 Hhi0].
  destruct (digit_stream_interval_invariant b x W (M + L)%N k Hk1) as [Hlo1 Hhi1].
  hyp_Qlt Hlo0 Plo0. hyp_Qlt Hhi0 Phi0.
  hyp_Qlt Hlo1 Plo1. hyp_Qlt Hhi1 Phi1.
  set (m0 := scaled_floor b x W M) in *.
  set (m1 := scaled_floor b x W (M + L)%N) in *.
  set (BM := Qpow_N (inject_Z (Z.of_N b)) M) in *.
  set (BL := Qpow_N (inject_Z (Z.of_N b)) L) in *.
  set (BML := Qpow_N (inject_Z (Z.of_N b)) (M + L)%N) in *.
  assert (HBM_pos : 0 < BM) by (unfold BM; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
  assert (HBML_pos : 0 < BML) by (unfold BML; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
  assert (HBM_nz : ~ BM == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBM_pos).
  assert (HBML_nz : ~ BML == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBML_pos).
  assert (Hadd : BML == BM * BL).
  { pose proof (Qpow_N_add (inject_Z (Z.of_N b)) M L) as Ha. pn1_hyp_Qeq Ha Pa. exact Pa. }
  assert (HBL_Z : BL == inject_Z (Z.of_N (N.pow b L))).
  { pose proof (Qpow_N_inject_Z (Z.of_N b) L) as Hi. pn1_hyp_Qeq Hi Pi.
    unfold BL. rewrite Pi, N2Z.inj_pow. reflexivity. }
  assert (Hcmp1 : inject_Z m0 / BM < inject_Z (m1 + 1) / BML)
    by (exact (Qlt_trans _ _ _ Plo0 Phi1)).
  assert (Hcmp2 : inject_Z m1 / BML < inject_Z (m0 + 1) / BM)
    by (exact (Qlt_trans _ _ _ Plo1 Phi0)).
  assert (Hmul1 : (inject_Z m0 / BM) * BML < (inject_Z (m1 + 1) / BML) * BML)
    by (apply Qmult_lt_compat_r; [exact HBML_pos | exact Hcmp1]).
  assert (Hmul2 : (inject_Z m1 / BML) * BML < (inject_Z (m0 + 1) / BM) * BML)
    by (apply Qmult_lt_compat_r; [exact HBML_pos | exact Hcmp2]).
  assert (Hscale : forall z : Z, (inject_Z z / BM) * BML == inject_Z (Z.of_N (N.pow b L) * z)).
  { intro z.
    rewrite Hadd.
    assert (Hr : (inject_Z z / BM) * (BM * BL) == (BM * (inject_Z z / BM)) * BL).
    { generalize BM BL (inject_Z z / BM). clear. intros v w u. ring. }
    rewrite Hr, (Qmult_div_r (inject_Z z) BM HBM_nz), HBL_Z, inject_Z_mult.
    apply Qmult_comm. }
  assert (Hcancel : forall z : Z, (inject_Z z / BML) * BML == inject_Z z).
  { intro z. rewrite Qmult_comm. apply Qmult_div_r. exact HBML_nz. }
  rewrite (Hscale m0), (Hcancel (m1 + 1)%Z) in Hmul1.
  rewrite (Hcancel m1), (Hscale (m0 + 1)%Z) in Hmul2.
  assert (H1 : (Z.of_N (N.pow b L) * m0 <= m1)%Z).
  { unfold Qlt, inject_Z in Hmul1. simpl in Hmul1. lia. }
  assert (H2 : (m1 < Z.of_N (N.pow b L) * (m0 + 1))%Z).
  { unfold Qlt, inject_Z in Hmul2. simpl in Hmul2. lia. }
  split; [pn1_goal_ZleS H1 | pn1_goal_ZltS H2].
Defined.

Lemma scaled_floor_step_bounds :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N),
    prod
      (ZleS (Z.of_N b * scaled_floor b x W n)%Z
            (scaled_floor b x W (N.succ n)))
      (ZltS (scaled_floor b x W (N.succ n))
            (Z.of_N b * (scaled_floor b x W n + 1))%Z).
Proof.
  intros b x W n.
  destruct (word_at_diff_bounds b x W n 1%N) as [Hlo Hhi].
  rewrite N.add_1_r, N.pow_1_r in Hlo, Hhi.
  exact (Hlo, Hhi).
Defined.

Lemma scaled_floor_succ_eq :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N),
    ZeqS (scaled_floor b x W (N.succ n))
         (Z.of_N b * scaled_floor b x W n + Z.of_N (digit_at b x W n))%Z.
Proof.
  intros b x W n.
  destruct (scaled_floor_step_bounds b x W n) as [Hlo _].
  pn1_hyp_Zle Hlo Plo.
  assert (Heq : scaled_floor b x W (N.succ n) =
                (Z.of_N b * scaled_floor b x W n + Z.of_N (digit_at b x W n))%Z).
  { unfold digit_at. rewrite Z2N.id by lia. lia. }
  goal_ZeqS_from Heq.
Defined.

Lemma run_of_zeros_floor_eq :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (M L : N),
    (forall i : N, NltS i L -> NeqS (digit_at b x W (M + i)%N) 0%N) ->
    ZeqS (scaled_floor b x W (M + L)%N)
         (Z.of_N (N.pow b L) * scaled_floor b x W M)%Z.
Proof.
  intros b x W M L Hrun.
  assert (Hrun_p : forall i : N, (i < L)%N -> digit_at b x W (M + i)%N = 0%N).
  { intros i Hi.
    assert (HiS : NltS i L) by (goal_NltS_from Hi).
    pose proof (Hrun i HiS) as Hd.
    pn1_hyp_Neq Hd Pd. exact Pd. }
  assert (Heq : scaled_floor b x W (M + L)%N =
                (Z.of_N (N.pow b L) * scaled_floor b x W M)%Z).
  { clear Hrun. revert Hrun_p.
    induction L using N.peano_ind; intro Hrun_p.
    - rewrite N.add_0_r, N.pow_0_r. change (Z.of_N 1%N) with 1%Z. ring.
    - assert (Hsub : forall i : N, (i < L)%N -> digit_at b x W (M + i)%N = 0%N).
      { intros i Hi. apply Hrun_p. lia. }
      specialize (IHL Hsub).
      assert (HdL : digit_at b x W (M + L)%N = 0%N) by (apply Hrun_p; lia).
      pose proof (scaled_floor_succ_eq b x W (M + L)%N) as Hstep.
      pn1_hyp_Zeq Hstep Pstep.
      rewrite N.add_succ_r, Pstep, HdL, IHL, N.pow_succ_r', N2Z.inj_mul.
      change (Z.of_N 0%N) with 0%Z.
      ring. }
  goal_ZeqS_from Heq.
Defined.

Lemma run_of_maxdigits_floor_eq :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (M L : N),
    (forall i : N, NltS i L -> NeqS (digit_at b x W (M + i)%N) (b - 1)%N) ->
    ZeqS (scaled_floor b x W (M + L)%N)
         (Z.of_N (N.pow b L) * (scaled_floor b x W M + 1) - 1)%Z.
Proof.
  intros b x W M L Hrun.
  pose proof (nbw_base_ge2 b x W) as Hb.
  hyp_Nle Hb Pb.
  assert (Hrun_p : forall i : N, (i < L)%N -> digit_at b x W (M + i)%N = (b - 1)%N).
  { intros i Hi.
    assert (HiS : NltS i L) by (goal_NltS_from Hi).
    pose proof (Hrun i HiS) as Hd.
    pn1_hyp_Neq Hd Pd. exact Pd. }
  assert (Heq : scaled_floor b x W (M + L)%N =
                (Z.of_N (N.pow b L) * (scaled_floor b x W M + 1) - 1)%Z).
  { clear Hrun. revert Hrun_p.
    induction L using N.peano_ind; intro Hrun_p.
    - rewrite N.add_0_r, N.pow_0_r. change (Z.of_N 1%N) with 1%Z. ring.
    - assert (Hsub : forall i : N, (i < L)%N -> digit_at b x W (M + i)%N = (b - 1)%N).
      { intros i Hi. apply Hrun_p. lia. }
      specialize (IHL Hsub).
      assert (HdL : digit_at b x W (M + L)%N = (b - 1)%N) by (apply Hrun_p; lia).
      pose proof (scaled_floor_succ_eq b x W (M + L)%N) as Hstep.
      pn1_hyp_Zeq Hstep Pstep.
      rewrite N.add_succ_r, Pstep, HdL, IHL, N.pow_succ_r', N2Z.inj_mul.
      rewrite N2Z.inj_sub by lia.
      change (Z.of_N 1%N) with 1%Z.
      ring. }
  goal_ZeqS_from Heq.
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. Unified Approximation Error and Core Power/Linear Run-Length Engine    *)
(* ------------------------------------------------------------------------- *)

Lemma approx_err_from_floor_bracket :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (M L : N) (p : Z) (q : positive),
    NeqS (N.pos q) (N.pow b M) ->
    ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N) ->
    ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z ->
    let k0 := nbw_prec b (M + L)%N (nbw_gap b x W (M + L)%N) in
    QltS (Qabs (qr_approx x k0 - (p # q)) + qpow2_neg k0)
         (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N).
Proof.
  intros b x W M L p q Hq Hlo Hhi k0.
  pose proof (nbw_base_ge2 b x W) as Hb. hyp_Nle Hb Pb.
  pn1_hyp_Neq Hq Pq.
  pn1_hyp_Zle Hlo Plo.
  pn1_hyp_Zle Hhi Phi.
  set (delta := nbw_gap b x W (M + L)%N) in *.
  set (B := Qpow_N (inject_Z (Z.of_N b)) (M + L)%N) in *.
  set (m := scaled_floor b x W (M + L)%N) in *.
  pose proof (nbw_gap_pos b x W (M + L)%N) as Hdp. hyp_Qlt Hdp Pdp.
  assert (HB_pos : 0 < B) by (unfold B; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
  assert (HB_nn : 0 <= B) by (apply Qlt_le_weak; exact HB_pos).
  destruct (scaled_floor_margin b x W (M + L)%N k0 (NleS_refl k0)) as [Hm_lo Hm_hi].
  hyp_Qlt Hm_lo Pm_lo.
  hyp_Qlt Hm_hi Pm_hi.
  fold delta B m in Pm_lo, Pm_hi.
  pose proof (nbw_prec_bound b (M + L)%N delta Hb Hdp) as Hpb.
  hyp_Qlt Hpb Ppb.
  fold k0 B in Ppb.
  set (P := inject_Z (Z.of_N (N.pow b L) * p)).
  assert (Hlo_q : P - 1 <= inject_Z m).
  { unfold P, Qle, Qminus, Qplus, Qopp, inject_Z. cbn [Qnum Qden]. lia. }
  assert (Hhi_q : inject_Z (m + 1) <= P + 1).
  { unfold P, Qle, Qplus, inject_Z. cbn [Qnum Qden]. lia. }
  assert (Hdiff_lo : -(1 - (1 # 2) * delta) < B * qr_approx x k0 - P).
  { assert (H1 : (P - 1) + (1 # 2) * delta <= inject_Z m + (1 # 2) * delta)
      by (apply Qplus_le_l; exact Hlo_q).
    assert (H2 : (P - 1) + (1 # 2) * delta < B * qr_approx x k0)
      by (exact (Qle_lt_trans _ _ _ H1 Pm_lo)).
    assert (H3 : ((P - 1) + (1 # 2) * delta) + (- P) < B * qr_approx x k0 + (- P))
      by (apply Qplus_lt_l; exact H2).
    assert (HL : ((P - 1) + (1 # 2) * delta) + (- P) == -(1 - (1 # 2) * delta))
      by (generalize P delta; clear; intros u v; ring).
    rewrite HL in H3. exact H3. }
  assert (Hdiff_hi : B * qr_approx x k0 - P < 1 - (1 # 2) * delta).
  { assert (H1 : inject_Z (m + 1) - (1 # 2) * delta <= (P + 1) - (1 # 2) * delta)
      by (unfold Qminus; apply Qplus_le_l; exact Hhi_q).
    assert (H2 : B * qr_approx x k0 < (P + 1) - (1 # 2) * delta)
      by (exact (Qlt_le_trans _ _ _ Pm_hi H1)).
    assert (H3 : B * qr_approx x k0 + (- P) < ((P + 1) - (1 # 2) * delta) + (- P))
      by (apply Qplus_lt_l; exact H2).
    assert (HR : ((P + 1) - (1 # 2) * delta) + (- P) == 1 - (1 # 2) * delta)
      by (generalize P delta; clear; intros u v; ring).
    rewrite HR in H3. exact H3. }
  assert (Habs_B : Qabs (B * qr_approx x k0 - P) < 1 - (1 # 2) * delta).
  { apply Qabs_Qlt_condition. split; [exact Hdiff_lo | exact Hdiff_hi]. }
  assert (Hqdelta : 0 < (1 # 4) * delta).
  { rewrite <- (Qmult_0_l delta).
    apply Qmult_lt_compat_r; [exact Pdp | unfold Qlt; simpl; lia]. }
  assert (Hsum_lt : Qabs (B * qr_approx x k0 - P) + B * qpow2_neg k0 < 1).
  { assert (H1 : Qabs (B * qr_approx x k0 - P) + B * qpow2_neg k0 <
                 (1 - (1 # 2) * delta) + (1 # 4) * delta)
      by (exact (Qplus_lt_compat _ _ _ _ Habs_B Ppb)).
    assert (HR : (1 - (1 # 2) * delta) + (1 # 4) * delta == 1 + -((1 # 4) * delta))
      by (generalize delta; clear; intro u; ring).
    rewrite HR in H1.
    assert (Htail : -((1 # 4) * delta) < 0).
    { change (- ((1 # 4) * delta) < - 0)%Q. apply Qopp_lt_compat. exact Hqdelta. }
    assert (H2 : (1 # 1) + -((1 # 4) * delta) < (1 # 1) + 0)
      by exact (proj2 (Qplus_lt_r _ _ (1 # 1)) Htail).
    exact (Qlt_trans _ _ _ H1 H2). }
  assert (HB_pq : B * (p # q) == P).
  { assert (HB_Z : B == inject_Z (Z.of_N (N.pow b (M + L)%N))).
    { pose proof (Qpow_N_inject_Z (Z.of_N b) (M + L)%N) as Hi.
      pn1_hyp_Qeq Hi Pi. unfold B. rewrite Pi, N2Z.inj_pow. reflexivity. }
    assert (HB_fac : B == inject_Z (Z.pos q) * inject_Z (Z.of_N (N.pow b L))).
    { rewrite HB_Z, N.pow_add_r, <- Pq, N2Z.inj_mul, inject_Z_mult.
      reflexivity. }
    set (Qz := inject_Z (Z.pos q)).
    set (BL := inject_Z (Z.of_N (N.pow b L))).
    assert (Hqz_pos : 0 < Qz) by (unfold Qz, Qlt, inject_Z; simpl; pose proof (Pos2Z.is_pos q); lia).
    assert (Hqz_nz : ~ Qz == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Hqz_pos).
    rewrite HB_fac, Qmake_Qdiv. fold Qz BL.
    assert (Hr : (Qz * BL) * (inject_Z p / Qz) == BL * (Qz * (inject_Z p / Qz))).
    { generalize Qz BL (inject_Z p / Qz). clear. intros u v w. ring. }
    rewrite Hr, (Qmult_div_r (inject_Z p) Qz Hqz_nz).
    unfold P, BL. rewrite inject_Z_mult. reflexivity. }
  assert (Hscaled_eq : B * (Qabs (qr_approx x k0 - (p # q)) + qpow2_neg k0) ==
                       Qabs (B * qr_approx x k0 - P) + B * qpow2_neg k0).
  { assert (Hlin : B * (qr_approx x k0 - (p # q)) == B * qr_approx x k0 - P).
    { rewrite <- HB_pq.
      generalize B (qr_approx x k0) (p # q). clear. intros u v w. ring. }
    assert (Habs_sc : B * Qabs (qr_approx x k0 - (p # q)) == Qabs (B * qr_approx x k0 - P)).
    { rewrite <- Hlin, Qabs_Qmult, (Qabs_pos B HB_nn). reflexivity. }
    assert (Hdistr : B * (Qabs (qr_approx x k0 - (p # q)) + qpow2_neg k0) ==
                     B * Qabs (qr_approx x k0 - (p # q)) + B * qpow2_neg k0).
    { generalize B (Qabs (qr_approx x k0 - (p # q))) (qpow2_neg k0). clear. intros u v w. ring. }
    rewrite Hdistr, Habs_sc. reflexivity. }
  assert (Hgoal : Qabs (qr_approx x k0 - (p # q)) + qpow2_neg k0 < 1 / B).
  { apply Qlt_shift_div_l; [exact HB_pos |].
    rewrite Qmult_comm, Hscaled_eq. exact Hsum_lt. }
  goal_QltS_from Hgoal.
Defined.

Theorem run_bracket_power_start :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (M L : N) (p : Z),
    NleS 2%N b -> QltS 2 nu -> QltS 0 c0 -> DiophSep x nu c0 ->
    ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N) ->
    ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z ->
    QleS (Qpow_N c0 (nu_den nu) * Qpow_N (inject_Z (Z.of_N b)) (L * nu_den nu)%N)
         (Qpow_N (inject_Z (Z.of_N b)) (M * nu_m2_num nu)%N).
Proof.
  intros b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi.
  hyp_Nle Hb Pb.
  hyp_Qlt Hnu Pnu.
  hyp_Qlt Hc0 Pc0.
  pose proof (nu_m1_eq_m2_plus_den nu Hnu) as Hm1.
  pn1_hyp_Neq Hm1 Pm1.
  set (d := nu_den nu) in *.
  set (a1 := nu_m1_num nu) in *.
  set (a2 := nu_m2_num nu) in *.
  set (bq := inject_Z (Z.of_N b)) in *.
  destruct (N.pow b M) as [| q] eqn:Eqbm.
  - exfalso.
    assert (Hnz : (N.pow b M <> 0)%N) by (apply N.pow_nonzero; lia).
    apply Hnz. exact Eqbm.
  - assert (Hq : NeqS (N.pos q) (N.pow b M)).
    { symmetry in Eqbm. goal_NeqS_from Eqbm. }
    set (k0 := nbw_prec b (M + L)%N (nbw_gap b x W (M + L)%N)).
    set (E := Qabs (qr_approx x k0 - (p # q)) + qpow2_neg k0).
    pose proof (approx_err_from_floor_bracket b x W M L p q Hq Hlo Hhi) as HerrS.
    cbv zeta in HerrS.
    hyp_Qlt HerrS Perr.
    fold k0 in Perr. fold bq in Perr.
    fold E in Perr.
    assert (HE_nn : 0 <= E).
    { unfold E.
      assert (H1 : 0 <= Qabs (qr_approx x k0 - (p # q))) by apply Qabs_nonneg.
      pose proof (qpow2_neg_pos k0) as Hq2. hyp_Qlt Hq2 Pq2.
      rewrite <- (Qplus_0_l 0).
      apply Qplus_le_compat; [exact H1 | apply Qlt_le_weak; exact Pq2]. }
    assert (HE_nnS : QleS 0 E) by (goal_QleS_from HE_nn).
    assert (Herr_leS : QleS E (1 / Qpow_N bq (M + L)%N)).
    { assert (Hle : E <= 1 / Qpow_N bq (M + L)%N) by (apply Qlt_le_weak; exact Perr).
      goal_QleS_from Hle. }
    pose proof (Qpow_N_le_mono_l E (1 / Qpow_N bq (M + L)%N) d HE_nnS Herr_leS) as HE_powS.
    pn1_hyp_Qle HE_powS PE_pow.
    assert (Hinv_pow : Qpow_N (1 / Qpow_N bq (M + L)%N) d == 1 / Qpow_N bq ((M + L) * d)%N).
    { unfold Qpow_N. rewrite Qdiv_power, Qpower_1, <- Qpower_mult, <- N2Z.inj_mul.
      reflexivity. }
    rewrite Hinv_pow in PE_pow.
    pose proof (Hsep q p k0) as Hs.
    pn1_hyp_Qle Hs Ps.
    fold d a1 E in Ps.
    assert (Hbridge : forall u0 v0 : Q, Qeq_bool u0 v0 = true -> Qle_bool u0 v0 = true).
    { intros u0 v0 Heq.
      apply Z.leb_le. apply Z.eqb_eq in Heq. lia. }
    assert (Hqz_pos : 0 < inject_Z (Z.pos q))
      by (unfold Qlt, inject_Z; simpl; pose proof (Pos2Z.is_pos q); lia).
    assert (Hq_eq : inject_Z (Z.pos q) == Qpow_N bq M).
    { pose proof (Qpow_N_inject_Z (Z.of_N b) M) as Hi.
      pn1_hyp_Qeq Hi Pi.
      unfold bq. rewrite Pi, <- N2Z.inj_pow, Eqbm. reflexivity. }
    assert (Hq_leP : inject_Z (Z.pos q) <= Qpow_N bq M).
    { apply Qle_bool_iff. apply Hbridge. apply Qeq_eq_bool. exact Hq_eq. }
    assert (Hq0 : QleS 0 (inject_Z (Z.pos q))).
    { assert (Hle : 0 <= inject_Z (Z.pos q)) by (apply Qlt_le_weak; exact Hqz_pos).
      goal_QleS_from Hle. }
    assert (Hq_le : QleS (inject_Z (Z.pos q)) (Qpow_N bq M))
      by (goal_QleS_from Hq_leP).
    assert (Hq_pow_leP : Qpow_N (inject_Z (Z.pos q)) a1 <= Qpow_N bq (M * a1)%N).
    { pose proof (Qpow_N_le_mono_l (inject_Z (Z.pos q)) (Qpow_N bq M) a1 Hq0 Hq_le) as Hx.
      assert (HxP : Qpow_N (inject_Z (Z.pos q)) a1 <= Qpow_N (Qpow_N bq M) a1).
      { apply Qle_bool_iff. destruct Hx. reflexivity. }
      pose proof (Qpow_N_mult_exp bq M a1) as Hme.
      pn1_hyp_Qeq Hme Pme.
      apply Qeq_eq_bool in Pme.
      apply Hbridge in Pme.
      pose proof (proj1 (Qle_bool_iff (Qpow_N (Qpow_N bq M) a1)
                                      (Qpow_N bq (M * a1)%N)) Pme) as Pme2.
      eapply Qle_trans; [exact HxP | exact Pme2]. }
    assert (Hq_pow_le2P : Qpow_N E d * Qpow_N (inject_Z (Z.pos q)) a1 <=
                          Qpow_N E d * Qpow_N bq (M * a1)%N).
    { apply Qmult_le_compat_nonneg.
      - split; [apply Qpower_0_le; exact HE_nn | apply Qle_refl].
      - split.
        + apply Qpower_0_le. apply Qlt_le_weak. exact Hqz_pos.
        + exact Hq_pow_leP. }
    assert (Hbq_pos : 0 < bq) by (unfold bq, Qlt, inject_Z; simpl; lia).
    assert (HBMa1_nn : 0 <= Qpow_N bq (M * a1)%N)
      by (apply Qpower_0_le; apply Qlt_le_weak; exact Hbq_pos).
    assert (Hcomb_mid : Qpow_N E d * Qpow_N bq (M * a1)%N <=
                        (1 / Qpow_N bq ((M + L) * d)%N) * Qpow_N bq (M * a1)%N)
      by (apply Qmult_le_compat_r; [exact PE_pow | exact HBMa1_nn]).
    assert (Hcomb2 : Qpow_N c0 d <= Qpow_N E d * Qpow_N bq (M * a1)%N).
    { eapply Qle_trans; [exact Ps | exact Hq_pow_le2P]. }
    assert (Hcomb : Qpow_N c0 d <= (1 / Qpow_N bq ((M + L) * d)%N) * Qpow_N bq (M * a1)%N).
    { eapply Qle_trans; [exact Hcomb2 | exact Hcomb_mid]. }
    assert (HBMLd_pos : 0 < Qpow_N bq ((M + L) * d)%N)
      by (apply Qpower_0_lt; exact Hbq_pos).
    assert (HBMLd_nz : ~ Qpow_N bq ((M + L) * d)%N == 0)
      by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBMLd_pos).
    assert (Hmul : Qpow_N c0 d * Qpow_N bq ((M + L) * d)%N <= Qpow_N bq (M * a1)%N).
    { assert (Hm : Qpow_N c0 d * Qpow_N bq ((M + L) * d)%N <=
                   ((1 / Qpow_N bq ((M + L) * d)%N) * Qpow_N bq (M * a1)%N)
                   * Qpow_N bq ((M + L) * d)%N)
        by (apply Qmult_le_compat_r; [exact Hcomb | apply Qlt_le_weak; exact HBMLd_pos]).
      assert (Hr : ((1 / Qpow_N bq ((M + L) * d)%N) * Qpow_N bq (M * a1)%N)
                   * Qpow_N bq ((M + L) * d)%N ==
                   (Qpow_N bq ((M + L) * d)%N * (1 / Qpow_N bq ((M + L) * d)%N))
                   * Qpow_N bq (M * a1)%N).
      { generalize (Qpow_N bq (M * a1)%N) (Qpow_N bq ((M + L) * d)%N)
                   (1 / Qpow_N bq ((M + L) * d)%N). clear. intros v w u. ring. }
      rewrite Hr, (Qmult_div_r 1 _ HBMLd_nz), Qmult_1_l in Hm.
      exact Hm. }
    assert (HexpL : ((M + L) * d = L * d + M * d)%N)
      by (rewrite N.mul_add_distr_r, N.add_comm; reflexivity).
    assert (HexpR : (M * a1 = M * a2 + M * d)%N)
      by (rewrite Pm1, N.mul_add_distr_l; reflexivity).
    rewrite HexpL, HexpR in Hmul.
    pose proof (Qpow_N_add bq (L * d)%N (M * d)%N) as HLadd. pn1_hyp_Qeq HLadd PLadd.
    pose proof (Qpow_N_add bq (M * a2)%N (M * d)%N) as HRadd. pn1_hyp_Qeq HRadd PRadd.
    rewrite PLadd, PRadd in Hmul.
    assert (Hassoc : (Qpow_N c0 d * Qpow_N bq (L * d)%N) * Qpow_N bq (M * d)%N <=
                     Qpow_N bq (M * a2)%N * Qpow_N bq (M * d)%N).
    { assert (He : (Qpow_N c0 d * Qpow_N bq (L * d)%N) * Qpow_N bq (M * d)%N ==
                   Qpow_N c0 d * (Qpow_N bq (L * d)%N * Qpow_N bq (M * d)%N)).
      { generalize (Qpow_N c0 d) (Qpow_N bq (L * d)%N) (Qpow_N bq (M * d)%N).
        clear. intros u v w. ring. }
      rewrite He. exact Hmul. }
    assert (HBMd_pos : 0 < Qpow_N bq (M * d)%N) by (apply Qpower_0_lt; exact Hbq_pos).
    assert (Hgoal : Qpow_N c0 d * Qpow_N bq (L * d)%N <= Qpow_N bq (M * a2)%N)
      by (exact (Qmult_lt_0_le_reg_r _ _ _ HBMd_pos Hassoc)).
    goal_QleS_from Hgoal.
Defined.

Theorem run_bracket_power_end :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (M L : N) (p : Z),
    NleS 2%N b -> QltS 2 nu -> QltS 0 c0 -> DiophSep x nu c0 ->
    ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N) ->
    ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z ->
    QleS (Qpow_N (inject_Z (Z.of_N b)) (L * nu_m1_num nu)%N)
         (Qpow_N (1 / c0) (nu_den nu)
          * Qpow_N (inject_Z (Z.of_N b)) ((M + L) * nu_m2_num nu)%N).
Proof.
  intros b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi.
  hyp_Nle Hb Pb.
  hyp_Qlt Hc0 Pc0.
  pose proof (nu_m1_eq_m2_plus_den nu Hnu) as Hm1.
  pn1_hyp_Neq Hm1 Pm1.
  pose proof (run_bracket_power_start b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi) as Hps.
  pn1_hyp_Qle Hps Pps.
  set (d := nu_den nu) in *.
  set (a1 := nu_m1_num nu) in *.
  set (a2 := nu_m2_num nu) in *.
  set (bq := inject_Z (Z.of_N b)) in *.
  assert (Hbq_pos : 0 < bq) by (unfold bq, Qlt, inject_Z; simpl; lia).
  assert (HBLa2_nn : 0 <= Qpow_N bq (L * a2)%N)
    by (apply Qpower_0_le; apply Qlt_le_weak; exact Hbq_pos).
  assert (Hstep1 : (Qpow_N c0 d * Qpow_N bq (L * d)%N) * Qpow_N bq (L * a2)%N <=
                   Qpow_N bq (M * a2)%N * Qpow_N bq (L * a2)%N)
    by (apply Qmult_le_compat_r; [exact Pps | exact HBLa2_nn]).
  pose proof (Qpow_N_add bq (L * d)%N (L * a2)%N) as HLadd. pn1_hyp_Qeq HLadd PLadd.
  pose proof (Qpow_N_add bq (M * a2)%N (L * a2)%N) as HRadd. pn1_hyp_Qeq HRadd PRadd.
  assert (HexpL : (L * d + L * a2 = L * a1)%N)
    by (rewrite Pm1, N.mul_add_distr_l, N.add_comm; reflexivity).
  assert (HexpR : (M * a2 + L * a2 = (M + L) * a2)%N)
    by (rewrite N.mul_add_distr_r; reflexivity).
  assert (Hstep2 : Qpow_N c0 d * Qpow_N bq (L * a1)%N <= Qpow_N bq ((M + L) * a2)%N).
  { rewrite <- HexpL, <- HexpR, PLadd, PRadd.
    assert (He : Qpow_N c0 d * (Qpow_N bq (L * d)%N * Qpow_N bq (L * a2)%N) ==
                 (Qpow_N c0 d * Qpow_N bq (L * d)%N) * Qpow_N bq (L * a2)%N).
    { generalize (Qpow_N c0 d) (Qpow_N bq (L * d)%N) (Qpow_N bq (L * a2)%N).
      clear. intros u v w. ring. }
    rewrite He. exact Hstep1. }
  assert (Hc0_nz : ~ c0 == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Pc0).
  assert (Hinv_nn : 0 <= 1 / c0).
  { unfold Qdiv. rewrite Qmult_1_l. apply Qinv_le_0_compat. apply Qlt_le_weak. exact Pc0. }
  assert (Hinv_pow_nn : 0 <= Qpow_N (1 / c0) d) by (apply Qpower_0_le; exact Hinv_nn).
  assert (Hinv_mul : Qpow_N (1 / c0) d * Qpow_N c0 d == 1).
  { unfold Qpow_N. rewrite <- Qmult_power.
    unfold Qdiv. rewrite Qmult_1_l, (Qmult_comm (/ c0) c0), (Qmult_inv_r c0 Hc0_nz).
    apply Qpower_1. }
  assert (Hgoal : Qpow_N bq (L * a1)%N <= Qpow_N (1 / c0) d * Qpow_N bq ((M + L) * a2)%N).
  { assert (Hm : (Qpow_N c0 d * Qpow_N bq (L * a1)%N) * Qpow_N (1 / c0) d <=
                 Qpow_N bq ((M + L) * a2)%N * Qpow_N (1 / c0) d)
      by (apply Qmult_le_compat_r; [exact Hstep2 | exact Hinv_pow_nn]).
    assert (HL : (Qpow_N c0 d * Qpow_N bq (L * a1)%N) * Qpow_N (1 / c0) d ==
                 (Qpow_N (1 / c0) d * Qpow_N c0 d) * Qpow_N bq (L * a1)%N).
    { generalize (Qpow_N c0 d) (Qpow_N bq (L * a1)%N) (Qpow_N (1 / c0) d).
      clear. intros u v w. ring. }
    rewrite HL, Hinv_mul, Qmult_1_l in Hm.
    rewrite (Qmult_comm (Qpow_N bq ((M + L) * a2)%N) (Qpow_N (1 / c0) d)) in Hm.
    exact Hm. }
  goal_QleS_from Hgoal.
Defined.

Theorem run_bracket_linear_N_start :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (M L : N) (p : Z),
    NleS 2%N b -> QltS 2 nu -> QltS 0 c0 -> DiophSep x nu c0 ->
    ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N) ->
    ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z ->
    NleS (L * nu_den nu)%N
         (M * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi.
  hyp_Nle Hb Pb.
  pose proof (run_bracket_power_start b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi) as Hps.
  pn1_hyp_Qle Hps Pps.
  pose proof (run_const_spec b c0 Hb Hc0) as Hcs.
  set (d := nu_den nu) in *.
  set (a2 := nu_m2_num nu) in *.
  set (K := run_const_N b c0) in *.
  set (bq := inject_Z (Z.of_N b)) in *.
  assert (H01 : QleS 0 1) by (assert (H : 0 <= 1) by (unfold Qle; simpl; lia); goal_QleS_from H).
  pose proof (Qpow_N_le_mono_l 1 (c0 * Qpow_N bq K) d H01 Hcs) as HcpS.
  pn1_hyp_Qle HcpS Pcp.
  assert (H1pow : Qpow_N 1 d == 1) by (unfold Qpow_N; apply Qpower_1).
  assert (Hcp_eq : Qpow_N (c0 * Qpow_N bq K) d == Qpow_N c0 d * Qpow_N bq (K * d)%N).
  { pose proof (Qpow_N_mult_exp bq K d) as Hm.
    pn1_hyp_Qeq Hm Pm.
    rewrite <- Pm. unfold Qpow_N. rewrite Qmult_power. reflexivity. }
  rewrite Hcp_eq, H1pow in Pcp.
  assert (Hbq_pos : 0 < bq) by (unfold bq, Qlt, inject_Z; simpl; lia).
  assert (HBLd_nn : 0 <= Qpow_N bq (L * d)%N)
    by (apply Qpower_0_le; apply Qlt_le_weak; exact Hbq_pos).
  assert (HBKd_nn : 0 <= Qpow_N bq (K * d)%N)
    by (apply Qpower_0_le; apply Qlt_le_weak; exact Hbq_pos).
  assert (Hchain1 : Qpow_N bq (L * d)%N <=
                    (Qpow_N c0 d * Qpow_N bq (K * d)%N) * Qpow_N bq (L * d)%N).
  { rewrite <- (Qmult_1_l (Qpow_N bq (L * d)%N)) at 1.
    apply Qmult_le_compat_r; [exact Pcp | exact HBLd_nn]. }
  assert (Hchain2 : (Qpow_N c0 d * Qpow_N bq (L * d)%N) * Qpow_N bq (K * d)%N <=
                    Qpow_N bq (M * a2)%N * Qpow_N bq (K * d)%N)
    by (apply Qmult_le_compat_r; [exact Pps | exact HBKd_nn]).
  assert (Hreassoc : (Qpow_N c0 d * Qpow_N bq (K * d)%N) * Qpow_N bq (L * d)%N ==
                     (Qpow_N c0 d * Qpow_N bq (L * d)%N) * Qpow_N bq (K * d)%N).
  { generalize (Qpow_N c0 d) (Qpow_N bq (K * d)%N) (Qpow_N bq (L * d)%N).
    clear. intros u v w. ring. }
  rewrite Hreassoc in Hchain1.
  assert (Hpow_le : Qpow_N bq (L * d)%N <= Qpow_N bq (M * a2 + K * d)%N).
  { pose proof (Qpow_N_add bq (M * a2)%N (K * d)%N) as Hadd.
    pn1_hyp_Qeq Hadd Padd.
    rewrite Padd.
    exact (Qle_trans _ _ _ Hchain1 Hchain2). }
  assert (Hbq_gt1 : 1 < bq) by (unfold bq, Qlt, inject_Z; simpl; lia).
  unfold Qpow_N in Hpow_le.
  pose proof (Qpower_le_compat_l_inv bq _ _ Hpow_le Hbq_gt1) as Hexp_Z.
  assert (Hgoal : (L * d <= M * a2 + K * d)%N) by (apply N2Z.inj_le; exact Hexp_Z).
  pn1_goal_NleS Hgoal.
Defined.

Lemma linear_N_start_to_Q_start :
  forall (b : N) (nu c0 : Q) (M L : N),
    QltS 2 nu ->
    NleS (L * nu_den nu)%N
         (M * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N ->
    QleS (inject_Z (Z.of_N L))
         ((nu - 2) * inject_Z (Z.of_N M) + run_const_Q b c0).
Proof.
  intros b nu c0 M L Hnu Hn.
  hyp_Nle Hn Pn.
  pose proof (nu_m2_mul_den nu Hnu) as Hm2.
  pn1_hyp_Qeq Hm2 Pm2.
  set (d := nu_den nu) in *.
  set (a2 := nu_m2_num nu) in *.
  set (K := run_const_N b c0) in *.
  assert (HZ : (Z.of_N L * Z.of_N d <= Z.of_N M * Z.of_N a2 + Z.of_N K * Z.of_N d)%Z)
    by (rewrite <- !N2Z.inj_mul, <- N2Z.inj_add; apply N2Z.inj_le; exact Pn).
  assert (HQ : inject_Z (Z.of_N L) * inject_Z (Z.of_N d) <=
               inject_Z (Z.of_N M) * inject_Z (Z.of_N a2)
               + inject_Z (Z.of_N K) * inject_Z (Z.of_N d)).
  { rewrite <- !inject_Z_mult, <- inject_Z_plus, <- Zle_Qle. exact HZ. }
  rewrite Pm2 in HQ.
  assert (HR : inject_Z (Z.of_N M) * ((nu - 2) * inject_Z (Z.of_N d))
               + inject_Z (Z.of_N K) * inject_Z (Z.of_N d) ==
               ((nu - 2) * inject_Z (Z.of_N M) + run_const_Q b c0) * inject_Z (Z.of_N d)).
  { unfold run_const_Q. fold K.
    generalize (inject_Z (Z.of_N M)) (nu - 2) (inject_Z (Z.of_N d)) (inject_Z (Z.of_N K)).
    clear. intros u v w z. ring. }
  rewrite HR in HQ.
  assert (Hd_pos : 0 < inject_Z (Z.of_N d)).
  { unfold d, nu_den, Qlt, inject_Z. simpl. pose proof (Pos2Z.is_pos (Qden nu)). lia. }
  assert (Hgoal : inject_Z (Z.of_N L) <= (nu - 2) * inject_Z (Z.of_N M) + run_const_Q b c0)
    by (exact (Qmult_lt_0_le_reg_r _ _ _ Hd_pos HQ)).
  goal_QleS_from Hgoal.
Defined.

Lemma linear_N_start_to_N_end :
  forall (b : N) (nu c0 : Q) (N_end L : N),
    QltS 2 nu ->
    NleS L N_end ->
    NleS (L * nu_den nu)%N
         ((N_end - L) * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N ->
    NleS (L * nu_m1_num nu)%N
         (N_end * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b nu c0 N_end L Hnu HL Hn.
  hyp_Nle HL PL.
  hyp_Nle Hn Pn.
  pose proof (nu_m1_eq_m2_plus_den nu Hnu) as Hm1.
  pn1_hyp_Neq Hm1 Pm1.
  assert (Hgoal : (L * nu_m1_num nu <=
                   N_end * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N).
  { rewrite Pm1.
    assert (H1 : (L * (nu_m2_num nu + nu_den nu) = L * nu_m2_num nu + L * nu_den nu)%N)
      by apply N.mul_add_distr_l.
    assert (H2 : ((N_end - L) * nu_m2_num nu + L * nu_m2_num nu = N_end * nu_m2_num nu)%N).
    { rewrite <- N.mul_add_distr_r. rewrite N.sub_add by exact PL. reflexivity. }
    lia. }
  pn1_goal_NleS Hgoal.
Defined.

Lemma linear_N_end_to_Q_end :
  forall (b : N) (nu c0 : Q) (N_end L : N),
    QltS 2 nu ->
    NleS (L * nu_m1_num nu)%N
         (N_end * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N ->
    QleS (inject_Z (Z.of_N L) * (nu - 1))
         ((nu - 2) * inject_Z (Z.of_N N_end) + run_const_Q b c0).
Proof.
  intros b nu c0 N_end L Hnu Hn.
  hyp_Nle Hn Pn.
  pose proof (nu_m1_mul_den nu Hnu) as Hm1. pn1_hyp_Qeq Hm1 Pm1.
  pose proof (nu_m2_mul_den nu Hnu) as Hm2. pn1_hyp_Qeq Hm2 Pm2.
  set (d := nu_den nu) in *.
  set (a1 := nu_m1_num nu) in *.
  set (a2 := nu_m2_num nu) in *.
  set (K := run_const_N b c0) in *.
  assert (HZ : (Z.of_N L * Z.of_N a1 <= Z.of_N N_end * Z.of_N a2 + Z.of_N K * Z.of_N d)%Z)
    by (rewrite <- !N2Z.inj_mul, <- N2Z.inj_add; apply N2Z.inj_le; exact Pn).
  assert (HQ : inject_Z (Z.of_N L) * inject_Z (Z.of_N a1) <=
               inject_Z (Z.of_N N_end) * inject_Z (Z.of_N a2)
               + inject_Z (Z.of_N K) * inject_Z (Z.of_N d)).
  { rewrite <- !inject_Z_mult, <- inject_Z_plus, <- Zle_Qle. exact HZ. }
  rewrite Pm1, Pm2 in HQ.
  assert (HL : inject_Z (Z.of_N L) * ((nu - 1) * inject_Z (Z.of_N d)) ==
               (inject_Z (Z.of_N L) * (nu - 1)) * inject_Z (Z.of_N d)).
  { generalize (inject_Z (Z.of_N L)) (nu - 1) (inject_Z (Z.of_N d)).
    clear. intros u v w. ring. }
  assert (HR : inject_Z (Z.of_N N_end) * ((nu - 2) * inject_Z (Z.of_N d))
               + inject_Z (Z.of_N K) * inject_Z (Z.of_N d) ==
               ((nu - 2) * inject_Z (Z.of_N N_end) + run_const_Q b c0) * inject_Z (Z.of_N d)).
  { unfold run_const_Q. fold K.
    generalize (inject_Z (Z.of_N N_end)) (nu - 2) (inject_Z (Z.of_N d)) (inject_Z (Z.of_N K)).
    clear. intros u v w z. ring. }
  rewrite HL, HR in HQ.
  assert (Hd_pos : 0 < inject_Z (Z.of_N d)).
  { unfold d, nu_den, Qlt, inject_Z. simpl. pose proof (Pos2Z.is_pos (Qden nu)). lia. }
  assert (Hgoal : inject_Z (Z.of_N L) * (nu - 1) <=
                  (nu - 2) * inject_Z (Z.of_N N_end) + run_const_Q b c0)
    by (exact (Qmult_lt_0_le_reg_r _ _ _ Hd_pos HQ)).
  goal_QleS_from Hgoal.
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Main Run-Length Upper Bound Theorems (Zeros and Max-Digits Dual Forms) *)
(* ------------------------------------------------------------------------- *)

Theorem run_of_zeros_power_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) 0%N) ->
    QleS (Qpow_N (inject_Z (Z.of_N b)) (L * nu_m1_num nu)%N)
         (Qpow_N (1 / c0) (nu_den nu)
          * Qpow_N (inject_Z (Z.of_N b)) (N_end * nu_m2_num nu)%N).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  hyp_Nle HL PL.
  set (M := (N_end - L)%N).
  pose proof (run_of_zeros_floor_eq b x W M L Hrun) as Hfl.
  pn1_hyp_Zeq Hfl Pfl.
  set (p := scaled_floor b x W M) in *.
  assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
  { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
      by (rewrite Pfl; lia).
    pn1_goal_ZleS H. }
  assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
  { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
      by (rewrite Pfl; lia).
    pn1_goal_ZleS H. }
  pose proof (run_bracket_power_end b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi) as Hres.
  replace (M + L)%N with N_end in Hres by (unfold M; lia).
  exact Hres.
Defined.

Theorem run_of_maxdigits_power_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) (b - 1)%N) ->
    QleS (Qpow_N (inject_Z (Z.of_N b)) (L * nu_m1_num nu)%N)
         (Qpow_N (1 / c0) (nu_den nu)
          * Qpow_N (inject_Z (Z.of_N b)) (N_end * nu_m2_num nu)%N).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  hyp_Nle HL PL.
  set (M := (N_end - L)%N).
  pose proof (run_of_maxdigits_floor_eq b x W M L Hrun) as Hfl.
  pn1_hyp_Zeq Hfl Pfl.
  set (p := (scaled_floor b x W M + 1)%Z) in *.
  assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
  { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
      by (rewrite Pfl; lia).
    pn1_goal_ZleS H. }
  assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
  { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
      by (rewrite Pfl; lia).
    pn1_goal_ZleS H. }
  pose proof (run_bracket_power_end b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi) as Hres.
  replace (M + L)%N with N_end in Hres by (unfold M; lia).
  exact Hres.
Defined.

Theorem run_of_zeros_power_bound_D :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) 0%N) ->
    QleS (Qpow_N (inject_Z (Z.of_N b)) (L * nu_m1_num nu)%N)
         (Qpow_N (run_D_Q b c0) (nu_den nu)
          * Qpow_N (inject_Z (Z.of_N b)) (N_end * nu_m2_num nu)%N).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  pose proof (run_of_zeros_power_bound b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun) as Hpb.
  pn1_hyp_Qle Hpb Ppb.
  hyp_Nle Hb Pb.
  hyp_Qlt Hc0 Pc0.
  assert (Hinv_nn : QleS 0 (1 / c0)).
  { assert (H : 0 <= 1 / c0).
    { unfold Qdiv. rewrite Qmult_1_l. apply Qinv_le_0_compat. apply Qlt_le_weak. exact Pc0. }
    goal_QleS_from H. }
  pose proof (Qpow_N_le_mono_l (1 / c0) (run_D_Q b c0) (nu_den nu)
                Hinv_nn (inv_c0_le_run_D_Q b c0 Hb Hc0)) as Hdm.
  pn1_hyp_Qle Hdm Pdm.
  assert (Hbn_nn : 0 <= Qpow_N (inject_Z (Z.of_N b)) (N_end * nu_m2_num nu)%N)
    by (apply Qpower_0_le; unfold Qle, inject_Z; simpl; lia).
  assert (Hgoal : Qpow_N (inject_Z (Z.of_N b)) (L * nu_m1_num nu)%N <=
                  Qpow_N (run_D_Q b c0) (nu_den nu)
                  * Qpow_N (inject_Z (Z.of_N b)) (N_end * nu_m2_num nu)%N).
  { eapply Qle_trans; [exact Ppb |].
    apply Qmult_le_compat_r; [exact Pdm | exact Hbn_nn]. }
  goal_QleS_from Hgoal.
Defined.

Theorem run_of_maxdigits_power_bound_D :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) (b - 1)%N) ->
    QleS (Qpow_N (inject_Z (Z.of_N b)) (L * nu_m1_num nu)%N)
         (Qpow_N (run_D_Q b c0) (nu_den nu)
          * Qpow_N (inject_Z (Z.of_N b)) (N_end * nu_m2_num nu)%N).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  pose proof (run_of_maxdigits_power_bound b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun) as Hpb.
  pn1_hyp_Qle Hpb Ppb.
  hyp_Nle Hb Pb.
  hyp_Qlt Hc0 Pc0.
  assert (Hinv_nn : QleS 0 (1 / c0)).
  { assert (H : 0 <= 1 / c0).
    { unfold Qdiv. rewrite Qmult_1_l. apply Qinv_le_0_compat. apply Qlt_le_weak. exact Pc0. }
    goal_QleS_from H. }
  pose proof (Qpow_N_le_mono_l (1 / c0) (run_D_Q b c0) (nu_den nu)
                Hinv_nn (inv_c0_le_run_D_Q b c0 Hb Hc0)) as Hdm.
  pn1_hyp_Qle Hdm Pdm.
  assert (Hbn_nn : 0 <= Qpow_N (inject_Z (Z.of_N b)) (N_end * nu_m2_num nu)%N)
    by (apply Qpower_0_le; unfold Qle, inject_Z; simpl; lia).
  assert (Hgoal : Qpow_N (inject_Z (Z.of_N b)) (L * nu_m1_num nu)%N <=
                  Qpow_N (run_D_Q b c0) (nu_den nu)
                  * Qpow_N (inject_Z (Z.of_N b)) (N_end * nu_m2_num nu)%N).
  { eapply Qle_trans; [exact Ppb |].
    apply Qmult_le_compat_r; [exact Pdm | exact Hbn_nn]. }
  goal_QleS_from Hgoal.
Defined.

Theorem run_of_zeros_bound_N_start :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (M + i)%N) 0%N) ->
    NleS (L * nu_den nu)%N
         (M * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun.
  pose proof (run_of_zeros_floor_eq b x W M L Hrun) as Hfl.
  pn1_hyp_Zeq Hfl Pfl.
  set (p := scaled_floor b x W M) in *.
  assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
  { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
      by (rewrite Pfl; lia).
    pn1_goal_ZleS H. }
  assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
  { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
      by (rewrite Pfl; lia).
    pn1_goal_ZleS H. }
  exact (run_bracket_linear_N_start b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi).
Defined.

Theorem run_of_maxdigits_bound_N_start :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (M + i)%N) (b - 1)%N) ->
    NleS (L * nu_den nu)%N
         (M * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun.
  pose proof (run_of_maxdigits_floor_eq b x W M L Hrun) as Hfl.
  pn1_hyp_Zeq Hfl Pfl.
  set (p := (scaled_floor b x W M + 1)%Z) in *.
  assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
  { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
      by (rewrite Pfl; lia).
    pn1_goal_ZleS H. }
  assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
  { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
      by (rewrite Pfl; lia).
    pn1_goal_ZleS H. }
  exact (run_bracket_linear_N_start b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi).
Defined.

Theorem run_of_zeros_bound_N :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) 0%N) ->
    NleS (L * nu_m1_num nu)%N
         (N_end * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  exact (linear_N_start_to_N_end b nu c0 N_end L Hnu HL
           (run_of_zeros_bound_N_start b x W nu c0 (N_end - L)%N L
              Hb Hnu Hc0 Hsep Hrun)).
Defined.

Theorem run_of_maxdigits_bound_N :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) (b - 1)%N) ->
    NleS (L * nu_m1_num nu)%N
         (N_end * nu_m2_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  exact (linear_N_start_to_N_end b nu c0 N_end L Hnu HL
           (run_of_maxdigits_bound_N_start b x W nu c0 (N_end - L)%N L
              Hb Hnu Hc0 Hsep Hrun)).
Defined.

Theorem run_of_zeros_bound_from_start :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (M + i)%N) 0%N) ->
    QleS (inject_Z (Z.of_N L))
         ((nu - 2) * inject_Z (Z.of_N M) + run_const_Q b c0).
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun.
  exact (linear_N_start_to_Q_start b nu c0 M L Hnu
           (run_of_zeros_bound_N_start b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun)).
Defined.

Theorem run_of_maxdigits_bound_from_start :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (M + i)%N) (b - 1)%N) ->
    QleS (inject_Z (Z.of_N L))
         ((nu - 2) * inject_Z (Z.of_N M) + run_const_Q b c0).
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun.
  exact (linear_N_start_to_Q_start b nu c0 M L Hnu
           (run_of_maxdigits_bound_N_start b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun)).
Defined.

Theorem run_of_zeros_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) 0%N) ->
    QleS (inject_Z (Z.of_N L) * (nu - 1))
         ((nu - 2) * inject_Z (Z.of_N N_end) + run_const_Q b c0).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  exact (linear_N_end_to_Q_end b nu c0 N_end L Hnu
           (run_of_zeros_bound_N b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun)).
Defined.

Theorem run_of_maxdigits_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) (b - 1)%N) ->
    QleS (inject_Z (Z.of_N L) * (nu - 1))
         ((nu - 2) * inject_Z (Z.of_N N_end) + run_const_Q b c0).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  exact (linear_N_end_to_Q_end b nu c0 N_end L Hnu
           (run_of_maxdigits_bound_N b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun)).
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. Word-Level and Irrationality-Measure Witness Corollaries               *)
(* ------------------------------------------------------------------------- *)

Theorem word_zeros_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NeqS (word_at b x W M L) 0%N ->
    QleS (inject_Z (Z.of_N L))
         ((nu - 2) * inject_Z (Z.of_N M) + run_const_Q b c0).
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hw.
  pn1_hyp_Neq Hw Pw.
  destruct (word_at_diff_bounds b x W M L) as [Hdiff_lo _].
  pn1_hyp_Zle Hdiff_lo Pdiff_lo.
  assert (Hfl : scaled_floor b x W (M + L)%N =
                (Z.of_N (N.pow b L) * scaled_floor b x W M)%Z).
  { assert (Hz : Z.of_N (word_at b x W M L) = 0%Z) by (rewrite Pw; reflexivity).
    unfold word_at in Hz. rewrite Z2N.id in Hz by lia. lia. }
  set (p := scaled_floor b x W M) in *.
  assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
  { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
      by (rewrite Hfl; lia).
    pn1_goal_ZleS H. }
  assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
  { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
      by (rewrite Hfl; lia).
    pn1_goal_ZleS H. }
  exact (linear_N_start_to_Q_start b nu c0 M L Hnu
           (run_bracket_linear_N_start b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi)).
Defined.

Theorem word_maxdigits_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NeqS (word_at b x W M L) (N.pow b L - 1)%N ->
    QleS (inject_Z (Z.of_N L))
         ((nu - 2) * inject_Z (Z.of_N M) + run_const_Q b c0).
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hw.
  hyp_Nle Hb Pb.
  pn1_hyp_Neq Hw Pw.
  destruct (word_at_diff_bounds b x W M L) as [Hdiff_lo _].
  pn1_hyp_Zle Hdiff_lo Pdiff_lo.
  assert (HbL_ge1 : (1 <= N.pow b L)%N) by (apply N.pow_lower_bound; lia).
  assert (Hfl : scaled_floor b x W (M + L)%N =
                (Z.of_N (N.pow b L) * (scaled_floor b x W M + 1) - 1)%Z).
  { assert (Hz : Z.of_N (word_at b x W M L) = (Z.of_N (N.pow b L) - 1)%Z).
    { rewrite Pw. rewrite N2Z.inj_sub by exact HbL_ge1. reflexivity. }
    unfold word_at in Hz. rewrite Z2N.id in Hz by lia.
    assert (Hd : (Z.of_N (N.pow b L) * (scaled_floor b x W M + 1) =
                  Z.of_N (N.pow b L) * scaled_floor b x W M + Z.of_N (N.pow b L))%Z) by ring.
    lia. }
  set (p := (scaled_floor b x W M + 1)%Z) in *.
  assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
  { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
      by (rewrite Hfl; lia).
    pn1_goal_ZleS H. }
  assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
  { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
      by (rewrite Hfl; lia).
    pn1_goal_ZleS H. }
  exact (linear_N_start_to_Q_start b nu c0 M L Hnu
           (run_bracket_linear_N_start b x W nu c0 M L p Hb Hnu Hc0 Hsep Hlo Hhi)).
Defined.

Theorem irrat_measure_run_of_zeros_bound :
  forall (b : N) (x : QReal) (IM : IrratMeasureWitness x) (W : NonBadicWitness b x)
         (N_end L : N),
    NleS 2%N b ->
    NleS 1%N (imw_alpha x IM) ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) 0%N) ->
    QleS (inject_Z (Z.of_N L) * (imw_nu x IM - 1))
         ((imw_nu x IM - 2) * inject_Z (Z.of_N N_end) + run_const_Q b (imw_c0 x IM)).
Proof.
  intros b x IM W N_end L Hb Halpha HL Hrun.
  exact (run_of_zeros_bound b x W (imw_nu x IM) (imw_c0 x IM) N_end L
           Hb (imw_nu_gt2 x IM Halpha) (imw_c0_pos x IM)
           (irrat_measure_to_dioph_sep x IM) HL Hrun).
Defined.

Theorem irrat_measure_run_of_maxdigits_bound :
  forall (b : N) (x : QReal) (IM : IrratMeasureWitness x) (W : NonBadicWitness b x)
         (N_end L : N),
    NleS 2%N b ->
    NleS 1%N (imw_alpha x IM) ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) (b - 1)%N) ->
    QleS (inject_Z (Z.of_N L) * (imw_nu x IM - 1))
         ((imw_nu x IM - 2) * inject_Z (Z.of_N N_end) + run_const_Q b (imw_c0 x IM)).
Proof.
  intros b x IM W N_end L Hb Halpha HL Hrun.
  exact (run_of_maxdigits_bound b x W (imw_nu x IM) (imw_c0 x IM) N_end L
           Hb (imw_nu_gt2 x IM Halpha) (imw_c0_pos x IM)
           (irrat_measure_to_dioph_sep x IM) HL Hrun).
Defined.

(* ------------------------------------------------------------------------- *)
(* 9. Axiom-Freedom Verification                                             *)
(* ------------------------------------------------------------------------- *)

Print Assumptions dioph_sep_to_irrat_measure.
Print Assumptions dioph_sep_to_nonbadic.
Print Assumptions irrat_measure_to_dioph_sep.
Print Assumptions run_const_spec.
Print Assumptions run_const_D_spec.
Print Assumptions run_of_zeros_power_bound.
Print Assumptions run_of_maxdigits_power_bound.
Print Assumptions run_of_zeros_power_bound_D.
Print Assumptions run_of_maxdigits_power_bound_D.
Print Assumptions run_of_zeros_bound_N_start.
Print Assumptions run_of_maxdigits_bound_N_start.
Print Assumptions run_of_zeros_bound_N.
Print Assumptions run_of_maxdigits_bound_N.
Print Assumptions run_of_zeros_bound_from_start.
Print Assumptions run_of_maxdigits_bound_from_start.
Print Assumptions run_of_zeros_bound.
Print Assumptions run_of_maxdigits_bound.
Print Assumptions word_zeros_bound.
Print Assumptions word_maxdigits_bound.
Print Assumptions irrat_measure_run_of_zeros_bound.
Print Assumptions irrat_measure_run_of_maxdigits_bound.
