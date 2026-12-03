(* ===================================================================== *)
(* Module   : abl_ln2_theta_upper                                        *)
(* Mission. Upper arm with theta := 4/5 of the ln2 irrationality decay   *)
(*   chain.  (A) The (7/40)^n quadratic decay bound: h(t) =              *)
(*   t(1-t)/(1+t)^2 <= 7/40 via the positive-definite quadratic          *)
(*   47t^2 - 26t + 7 (discriminant -640 < 0; completed square            *)
(*   47(t-13/47)^2 + 160/47 > 0, pure Q, no hypotheses), pointwise       *)
(*   power iteration, and the budget 4^n*(7/40)^n = (7/10)^n <= (4/5)^n. *)
(*   (B) The utilde-arm quadratic window key 2n(k+2) <= (k+1)(k+5),      *)
(*   exactly the key behind the utilde ratio (n+k+1)(k+2)/(2(k+1)(k+3))  *)
(*   <= 3/4 with zero slack on the whole band k >= 2n, so both arms of   *)
(*   w = u + utilde decay at the pure geometric rate 3/4 with no         *)
(*   constant 2 (complementary to the refutation w(3,3) > (3/4)*w(3,2)   *)
(*   outside the band); tail constant 8 -> 4, gap <= 2^(n+2)*(3/4)^(SM-2n). *)
(* Dependencies. Stdlib QArith ZArith Arith Lia Setoid Extraction;       *)
(*   S01_BaseRing, S02_CauchyComplete, S03_QExp, BeukersLists,           *)
(*   PsQReindex, S07_RealSetoidExpLog (Id_eq on the bkC step),           *)
(*   abl_ln2_tail_bound, abl_ln2_sharp_weight.                           *)
(* References. Beukers 1979 sharp-weight ln2 variant, upper arm;         *)
(*   sibling Set pieces abl_ln2_tail_bound and abl_ln2_sharp_weight.     *)
(* Constructivity. Every named statement face is Set-carried: order      *)
(*   faces via QltT/QleT' (boolean identity carriers), equality via      *)
(*   QeqT, nat order via NatLe; zero Prop statements, zero sigT          *)
(*   embedding, zero classical logic; Prop reasoning stays inside proof  *)
(*   bodies; every item ends Defined (no pure-Prop bridge survives on    *)
(*   the statement face, so no Qed anywhere); vm_compute confined to     *)
(*   the three concrete numeric pins.                                    *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""            *)
(*   abl_ln2_theta_upper.v (r237 compile driver, sandbox copy).          *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import BeukersLists PsQReindex.
Require Import S07_RealSetoidExpLog.
Require Import abl_ln2_tail_bound.
Require Import abl_ln2_sharp_weight.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0. Workpiece tools: square nonnegativity, nat division-monotonicity cancellation, and the four atoms of the quadratic window key band. *)
(* ============================================================ *)

(* Square nonnegativity (the core of the completed-square kernel): QleT' 0 (s*s). *)
Lemma lnt2_sq_nonneg : forall s : Q, QleT' 0 (s * s)%Q.
Proof.
  intros s. apply Qle_to_QleT'.
  destruct (Qlt_le_dec s 0) as [Hlt | Hle].
  - assert (Hn : Qlt 0 (Qopp s)) by (apply (Qopp_lt_compat s 0); exact Hlt).
    apply (Qle_trans 0%Q ((Qopp s) * (Qopp s))%Q (s * s)%Q).
    + apply Qmult_le_0_compat; apply Qlt_le_weak; exact Hn.
    + apply (QleT'_to_Qle _ _). apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
  - apply Qmult_le_0_compat; exact Hle.
Defined.

(* nat division-monotonicity cancellation: NatLe 1 p and NatLe (a*p) (b*p) give NatLe a b
   (the (k+1)-factor elimination in the bkC shift chain). *)
Lemma lnt2_nat_cancel_r : forall a b p : nat,
  NatLe 1 p -> NatLe (a * p) (b * p) -> NatLe a b.
Proof.
  intros a b p Hp H. apply NatLe_lift.
  apply (proj2 (Nat.mul_le_mono_pos_r a b p
                  ltac:(pose proof (NatLe_drop _ _ Hp); lia))).
  apply NatLe_drop. exact H.
Defined.

(* Band lower edge: NatLe (2*n) k gives the quadratic window key
   (the composite atom covering the band from the peak point k = 2n upward). *)
Lemma lnt2_key_of_ge : forall n k : nat,
  NatLe (2 * n) k ->
  NatLe (2 * n * (k + 2)) ((k + 1) * (k + 5)).
Proof.
  intros n k H.
  pose proof (NatLe_drop _ _ H) as HP.
  apply NatLe_lift.
  assert (H1 : 2 * n * k <= k * k) by (apply Nat.mul_le_mono_r; lia).
  assert (H2 : 2 * n * 2 <= k * 2) by (apply Nat.mul_le_mono_r; lia).
  assert (H3 : 0 <= k * k) by (apply (Nat.mul_le_mono 0 k 0 k); lia).
  lia.
Defined.

(* Band linear corollary: the quadratic window key gives the u-arm linear
   window NatLe (2*n) (k+4) ((k+1)*(k+5) = (k+2)*(k+4) - 3, so the quadratic
   band is a proper subband of the linear window). *)
Lemma lnt2_key_lin : forall n k : nat,
  NatLe (2 * n * (k + 2)) ((k + 1) * (k + 5)) ->
  NatLe (2 * n) (k + 4).
Proof.
  intros n k H.
  pose proof (NatLe_drop _ _ H) as HP.
  apply NatLe_lift.
  destruct (le_lt_dec (2 * n) (k + 4)) as [Hle | Hgt].
  - exact Hle.
  - exfalso.
    assert (Hlow : (k + 5) * (k + 2) <= 2 * n * (k + 2))
      by (apply Nat.mul_le_mono_r; lia).
    lia.
Defined.

(* Band one-step monotonicity: the key at k gives the key at S k
   (the nat-ized monotonicity of f(k) = (k+1)*(k+5)/(k+2): substitute
   NatLe (2*n) (k+4) via lnt2_key_lin and expand). *)
Lemma lnt2_key_mono : forall n k : nat,
  NatLe (2 * n * (k + 2)) ((k + 1) * (k + 5)) ->
  NatLe (2 * n * (Datatypes.S k + 2)) ((Datatypes.S k + 1) * (Datatypes.S k + 5)).
Proof.
  intros n k H.
  pose proof (NatLe_drop _ _ H) as HP.
  pose proof (NatLe_drop _ _ (lnt2_key_lin n k H)) as Hlin.
  apply NatLe_lift.
  assert (H1 : 2 * n * k <= (k + 4) * k)
    by (apply (Nat.mul_le_mono_r (2 * n) (k + 4) k); exact Hlin).
  assert (H2 : 2 * n * 3 <= (k + 4) * 3)
    by (apply (Nat.mul_le_mono_r (2 * n) (k + 4) 3); exact Hlin).
  lia.
Defined.

(* Band shift: the key at k gives the key at k+d (iteration along S, for
   pointwise key extraction along the tail). *)
Lemma lnt2_key_shift : forall (n k d : nat),
  NatLe (2 * n * (k + 2)) ((k + 1) * (k + 5)) ->
  NatLe (2 * n * (k + d + 2)) ((k + d + 1) * (k + d + 5)).
Proof.
  intros n k d H. induction d as [| d IHd].
  - rewrite !Nat.add_0_r. exact H.
  - replace (k + Datatypes.S d) with (Datatypes.S (k + d)) by lia.
    exact (lnt2_key_mono n (k + d) IHd).
Defined.

(* Band sampling: NatLe k m and the key at k give the key at m
   (use-site friendly form). *)
Lemma lnt2_key_at : forall (n k m : nat),
  NatLe k m ->
  NatLe (2 * n * (k + 2)) ((k + 1) * (k + 5)) ->
  NatLe (2 * n * (m + 2)) ((m + 1) * (m + 5)).
Proof.
  intros n k m Hkm H.
  pose proof (NatLe_drop _ _ Hkm) as HkmP.
  assert (Hd := lnt2_key_shift n k (m - k) H).
  replace (k + (m - k) + 2) with (m + 2) in Hd by lia.
  replace (k + (m - k) + 1) with (m + 1) in Hd by lia.
  replace (k + (m - k) + 5) with (m + 5) in Hd by lia.
  exact Hd.
Defined.

(* ============================================================ *)
(* Section A. The (7/40) quadratic decay bound: positive-definite kernel, power iteration, and the theta := 4/5 budget arm. *)
(* ============================================================ *)

Lemma lnt2_pow_nonneg : forall (n : nat) (a : Q), QleT' 0 a -> QleT' 0 (q_pow a n).
Proof.
  intros n a Ha. induction n as [| n IHn].
  - cbn [q_pow]. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
  - apply Qle_to_QleT'.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ a n)).
    apply Qmult_le_0_compat.
    + exact (QleT'_to_Qle _ _ Ha).
    + exact (QleT'_to_Qle _ _ IHn).
Defined.

Lemma lnt2_pow_mono : forall (n : nat) (a b : Q),
  QleT' 0 a -> QleT' a b -> QleT' (q_pow a n) (q_pow b n).
Proof.
  intros n a b Ha0 Hab.
  assert (Hb0 : Qle 0 b) by (apply (Qle_trans 0%Q a b);
    [apply QleT'_to_Qle; exact Ha0 | apply QleT'_to_Qle; exact Hab]).
  apply Qle_to_QleT'.
  induction n as [| n IHn].
  - cbn [q_pow]. apply Qle_refl.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ a n)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ b n)).
    apply (Qle_trans (a * q_pow a n)%Q (b * q_pow a n)%Q (b * q_pow b n)%Q).
    + apply Qmult_le_compat_r;
        [exact (QleT'_to_Qle _ _ Hab)
         | exact (QleT'_to_Qle _ _ (lnt2_pow_nonneg n a Ha0))].
    + apply (QleT'_to_Qle _ _). apply lnt_Qmult_le_compat_l.
      * apply Qle_to_QleT'. exact Hb0.
      * apply Qle_to_QleT'. exact IHn.
Defined.

Lemma lnt2_pow_mul : forall (n : nat) (a b : Q),
  QeqT (q_pow a n * q_pow b n)%Q (q_pow (a * b)%Q n).
Proof.
  intros n a b. apply qeq_imp_qeqT. induction n as [| n IHn].
  - cbn [q_pow]. ring.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ a n)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ b n)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (a * b)%Q n)).
    rewrite <- IHn. ring.
Defined.

(* The (7/40) positive-definite quadratic kernel: 40*t*(1-t) <= 7*(1+t)^2,
   premise-free (the positive quadratic 47t^2 - 26t + 7 of discriminant
   26^2 - 4*47*7 = -640 < 0, completed square 47(t-13/47)^2 + 160/47 > 0).
   This is the division-free Q reading of h(t) <= 7/40. *)
Theorem lnt2_hquad : forall t : Q,
  QleT' ((40 # 1)%Q * (t * (1 - t)))%Q
        ((7 # 1)%Q * ((1 + t) * (1 + t)))%Q.
Proof.
  intros t.
  assert (Hsq : Qle 0 ((47 # 1)%Q * ((t - (13 # 47)) * (t - (13 # 47)))%Q)).
  { apply Qmult_le_0_compat.
    - unfold Qle. cbn [Qnum Qden]. lia.
    - apply QleT'_to_Qle. apply lnt2_sq_nonneg. }
  assert (Hsum : Qle 0 (((47 # 1)%Q * ((t - (13 # 47)) * (t - (13 # 47)))
                           + (160 # 47))%Q)).
  { apply (Qle_trans 0%Q ((0 + 0)%Q)
             (((47 # 1)%Q * ((t - (13 # 47)) * (t - (13 # 47))))
                + (160 # 47))%Q).
    - apply (QleT'_to_Qle _ _). apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply Qplus_le_compat.
      + exact Hsq.
      + unfold Qle. cbn [Qnum Qden]. lia. }
  apply Qle_to_QleT'.
  apply (Qle_trans ((40 # 1)%Q * (t * (1 - t)))%Q
           (((40 # 1)%Q * (t * (1 - t)))
              + (((47 # 1)%Q * ((t - (13 # 47)) * (t - (13 # 47))))
                 + (160 # 47)))%Q
           ((7 # 1)%Q * ((1 + t) * (1 + t)))%Q).
  - apply (Qle_trans ((40 # 1)%Q * (t * (1 - t)))%Q
             (((40 # 1)%Q * (t * (1 - t))) + 0)%Q
             (((40 # 1)%Q * (t * (1 - t)))
                + (((47 # 1)%Q * ((t - (13 # 47)) * (t - (13 # 47))))
                   + (160 # 47)))%Q).
    + rewrite Qplus_0_r. apply Qle_refl.
    + apply Qplus_le_compat; [apply Qle_refl | exact Hsum].
  - apply (QleT'_to_Qle _ _). apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

(* Pointwise (7/40)^n power iteration: 0 <= t <= 1 gives
   q_pow(40*t*(1-t))^n <= q_pow(7*(1+t)^2)^n -- the monotone power transfer
   of the quadratic form along n (t*(1-t) >= 0 on [0,1]). *)
Theorem lnt2_hquad_pow : forall (n : nat) (t : Q),
  QleT' 0 t -> QleT' t 1 ->
  QleT' (q_pow ((40 # 1)%Q * (t * (1 - t)))%Q n)
        (q_pow ((7 # 1)%Q * ((1 + t) * (1 + t)))%Q n).
Proof.
  intros n t Ht0 Ht1.
  pose proof (QleT'_to_Qle _ _ Ht0) as Ht0'.
  pose proof (QleT'_to_Qle _ _ Ht1) as Ht1'.
  assert (Hs : Qle 0 (1 - t)%Q).
  { pose proof (proj2 (Qplus_le_r t 1 (Qopp t)) Ht1') as Hm.
    apply (Qle_trans 0%Q (Qopp t + t)%Q (1 - t)%Q).
    - apply (QleT'_to_Qle _ _). apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply (Qle_trans (Qopp t + t)%Q (Qopp t + 1)%Q (1 - t)%Q).
      + exact Hm.
      + apply (QleT'_to_Qle _ _). apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  apply lnt2_pow_mono.
  - apply Qle_to_QleT'. apply Qmult_le_0_compat.
    + unfold Qle. cbn [Qnum Qden]. lia.
    + apply Qmult_le_0_compat; [exact Ht0' | exact Hs].
  - apply lnt2_hquad.
Defined.

(* The theta := 4/5 budget arm (the theta-naming core):
   4^n * (7/40)^n = (7/10)^n <= (4/5)^n -- the Q-face closure of the budget
   L_n * I'_n <= 4^n * (7/40)^n = 0.7^n <= theta^n. *)
Theorem lnt2_theta_budget : forall n : nat,
  QleT' (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q (q_pow (4 # 5)%Q n)%Q.
Proof.
  intros n.
  apply (qleT'_trans (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q
           (q_pow ((4 # 1)%Q * (7 # 40)%Q)%Q n) (q_pow (4 # 5)%Q n)).
  - apply (lnt_leT'_eq_l (q_pow ((4 # 1)%Q * (7 # 40)%Q)%Q n)
             (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q
             (q_pow ((4 # 1)%Q * (7 # 40)%Q)%Q n)).
    + apply lnt_QeqT_sym. apply lnt2_pow_mul.
    + apply qleT'_refl.
  - apply lnt2_pow_mono.
    + apply Qle_to_QleT'. unfold Qle, Qmult. cbn [Qnum Qden]. lia.
    + apply Qle_to_QleT'. unfold Qle, Qmult. cbn [Qnum Qden]. lia.
Defined.

(* Numeric anchor 1 (inside the band, at the true peak): t = 13/47, where
   h = 221/1800 ~ 0.1228 <= 7/40 = 0.175 (machine pin). *)
Theorem lnt2_hquad_anchor : QleT'
  ((40 # 1)%Q * ((13 # 47)%Q * ((1 # 1)%Q - (13 # 47)%Q)))%Q
  ((7 # 1)%Q * (((1 # 1)%Q + (13 # 47)%Q) * ((1 # 1)%Q + (13 # 47)%Q)))%Q.
Proof. vm_compute. reflexivity. Defined.

(* Numeric anchor 2 (budget instance): (7/10)^3 = 343/1000 <= (4/5)^3 = 64/125
   (0.343 <= 0.512, machine pin). *)
Theorem lnt2_theta_anchor : QleT' (q_pow (7 # 10)%Q 3) (q_pow (4 # 5)%Q 3).
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section B. The utilde-arm quadratic window key and the pure-ratio power form of w (first-order shape on the key band). *)
(* ============================================================ *)

(* The utilde-arm pure-ratio tier: the quadratic key 2n(k+2) <= (k+1)(k+5)
   gives utilde(n,k+1) <= (3/4)*utilde(n,k).
   Algebra: utilde(n,k+1)/utilde(n,k) = (n+k+1)(k+2)/(2(k+1)(k+3)), and the
   ratio <= 3/4 reads 2(n+k+1)(k+2) <= 3(k+1)(k+3), i.e. 2n(k+2) <= (k+1)(k+5)
   -- the quadratic key is the exact key of the utilde 3/4 window (zero
   slack; contrast the u-arm linear key 2n <= k+4). *)
Theorem lnt2_uterm_ratio34 : forall n k : nat,
  NatLe (2 * n * (k + 2)) ((k + 1) * (k + 5)) ->
  QleT' (lnw_uterm n (Datatypes.S k)) ((3 # 4)%Q * lnw_uterm n k)%Q.
Proof.
  intros n k H. pose proof (NatLe_drop _ _ H) as HP. apply Qle_to_QleT'.
  assert (HsS : lnw_uterm n (Datatypes.S k)
    == ((Z.of_nat (bkC (Datatypes.S (n + k)) n) # 1) *
          Qinv ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S k))) # 1) *
                ((2 # 1)%Q * q_pow (2 # 1)%Q (Datatypes.S k))))%Q).
  { unfold lnw_uterm, Qdiv.
    replace (n + Datatypes.S k) with (Datatypes.S (n + k)) by lia.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (2 # 1)%Q (Datatypes.S k))). reflexivity. }
  assert (HsT : lnw_uterm n k
    == ((Z.of_nat (bkC (n + k) n) # 1) *
          Qinv ((Z.of_nat (Datatypes.S (Datatypes.S k)) # 1) *
                q_pow (2 # 1)%Q (Datatypes.S k)))%Q).
  { unfold lnw_uterm, Qdiv. reflexivity. }
  set (C1 := (Z.of_nat (bkC (Datatypes.S (n + k)) n) # 1)%Q).
  set (C0 := (Z.of_nat (bkC (n + k) n) # 1)%Q).
  set (a1 := (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S k))) # 1)%Q).
  set (a0 := (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)%Q).
  set (Qp := q_pow (2 # 1)%Q (Datatypes.S k)).
  assert (Ha1 : Qlt 0 a1) by (apply QltT_to_Qlt; apply rx_Qlt_Z1; lia).
  assert (Ha0 : Qlt 0 a0) by (apply QltT_to_Qlt; apply rx_Qlt_Z1; lia).
  assert (HQp : Qlt 0 Qp) by (apply QltT_to_Qlt; apply lnt_pow2_pos).
  assert (Ha1HQ : Qlt 0 (a1 * ((2 # 1)%Q * Qp))%Q)
    by (apply Qmult_lt_0_compat; [exact Ha1 | apply Qmult_lt_0_compat;
         [apply QltT_to_Qlt; apply rx_Qlt_Z1; lia | exact HQp]]).
  assert (Ha0Q : Qlt 0 (a0 * Qp)%Q) by (apply Qmult_lt_0_compat; assumption).
  (* nat core: 2*C1*(k+2) <= 3*C0*(k+3) (the quadratic key plus the bkC
     shift identity with (k+1)-factor elimination). *)
  assert (Hnat : NatLe (2 * bkC (Datatypes.S (n + k)) n * Datatypes.S (Datatypes.S k))
                       (3 * bkC (n + k) n * Datatypes.S (Datatypes.S (Datatypes.S k)))).
  { pose proof (RealSetoid.Id_eq _ _ (lnt_bkC_step n k)) as Hstep.
    assert (Hkey : 2 * (n + Datatypes.S k) * Datatypes.S (Datatypes.S k)
                 <= 3 * Datatypes.S (Datatypes.S (Datatypes.S k)) * Datatypes.S k).
    { assert (E1 : 2 * (n + Datatypes.S k) * Datatypes.S (Datatypes.S k)
                 = 2 * n * Datatypes.S (Datatypes.S k)
                   + 2 * Datatypes.S k * Datatypes.S (Datatypes.S k)) by ring.
      rewrite E1. lia. }
    assert (Hm : bkC (n + k) n * (2 * (n + Datatypes.S k) * Datatypes.S (Datatypes.S k))
               <= bkC (n + k) n
                    * (3 * Datatypes.S (Datatypes.S (Datatypes.S k)) * Datatypes.S k))
      by (apply Nat.mul_le_mono_l; exact Hkey).
    assert (HeqL : 2 * bkC (Datatypes.S (n + k)) n * Datatypes.S (Datatypes.S k)
                     * Datatypes.S k
                 = bkC (n + k) n
                     * (2 * (n + Datatypes.S k) * Datatypes.S (Datatypes.S k))).
    { replace (2 * bkC (Datatypes.S (n + k)) n * Datatypes.S (Datatypes.S k)
                 * Datatypes.S k)
        with (2 * (bkC (Datatypes.S (n + k)) n * Datatypes.S k)
                * Datatypes.S (Datatypes.S k)) by ring.
      rewrite Hstep. ring. }
    assert (HeqR : 3 * bkC (n + k) n * Datatypes.S (Datatypes.S (Datatypes.S k))
                     * Datatypes.S k
                 = bkC (n + k) n
                     * (3 * Datatypes.S (Datatypes.S (Datatypes.S k)) * Datatypes.S k))
      by ring.
    assert (Hscaled : 2 * bkC (Datatypes.S (n + k)) n * Datatypes.S (Datatypes.S k)
                        * Datatypes.S k
                    <= 3 * bkC (n + k) n * Datatypes.S (Datatypes.S (Datatypes.S k))
                         * Datatypes.S k).
    { rewrite HeqL, HeqR. exact Hm. }
    apply (lnt2_nat_cancel_r _ _ (Datatypes.S k) ltac:(apply NatLe_lift; lia)).
    apply NatLe_lift. exact Hscaled. }
  (* Q bridge of the nat core (bk_Qle_nat and bk_Qmul_nat). *)
  assert (HQcore : Qle ((2 # 1)%Q * C1 * a0) ((3 # 1)%Q * C0 * a1)).
  { assert (H1 : Qle ((Z.of_nat (2 * bkC (Datatypes.S (n + k)) n
                          * Datatypes.S (Datatypes.S k)) # 1)%Q)
                     ((Z.of_nat (3 * bkC (n + k) n
                          * Datatypes.S (Datatypes.S (Datatypes.S k))) # 1)%Q)).
    { apply (QleT'_to_Qle _ _). apply bk_Qle_nat. exact Hnat. }
    assert (HassocL : (2 * bkC (Datatypes.S (n + k)) n * Datatypes.S (Datatypes.S k))
                    = 2 * (bkC (Datatypes.S (n + k)) n * Datatypes.S (Datatypes.S k)))
      by ring.
    assert (HassocR : (3 * bkC (n + k) n * Datatypes.S (Datatypes.S (Datatypes.S k)))
                    = 3 * (bkC (n + k) n * Datatypes.S (Datatypes.S (Datatypes.S k))))
      by ring.
    rewrite HassocL, HassocR in H1.
    assert (E1 : (Z.of_nat (bkC (Datatypes.S (n + k)) n
                    * Datatypes.S (Datatypes.S k)) # 1)%Q
                 == (C1 * a0)%Q)
      by (symmetry; apply qeqT_imp_qeq; apply bk_Qmul_nat).
    assert (E2 : (Z.of_nat (bkC (n + k) n
                    * Datatypes.S (Datatypes.S (Datatypes.S k))) # 1)%Q
                 == (C0 * a1)%Q)
      by (symmetry; apply qeqT_imp_qeq; apply bk_Qmul_nat).
    rewrite <- (qeqT_imp_qeq _ _
                  (bk_Qmul_nat 2 (bkC (Datatypes.S (n + k)) n
                        * Datatypes.S (Datatypes.S k)))) in H1.
    rewrite <- (qeqT_imp_qeq _ _
                  (bk_Qmul_nat 3 (bkC (n + k) n
                        * Datatypes.S (Datatypes.S (Datatypes.S k))))) in H1.
    rewrite E1, E2 in H1.
    change (Z.of_nat 2 # 1)%Q with (2 # 1)%Q in H1.
    change (Z.of_nat 3 # 1)%Q with (3 # 1)%Q in H1.
    assert (E3 : ((2 # 1)%Q * (C1 * a0))%Q == ((2 # 1)%Q * C1 * a0)%Q) by ring.
    assert (E4 : ((3 # 1)%Q * (C0 * a1))%Q == ((3 # 1)%Q * C0 * a1)%Q) by ring.
    rewrite E3, E4 in H1. exact H1. }
  (* Exploded-shape cancellation chain (the a0/a1-shifted ratio tier). *)
  assert (Hmain : Qle ((C1 * Qinv (a1 * ((2 # 1)%Q * Qp)))%Q)
                      (((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))%Q)).
  { assert (Hxz : ((C1 * Qinv (a1 * ((2 # 1)%Q * Qp)))
                     * ((a1 * ((2 # 1)%Q * Qp)) * (a0 * Qp)))%Q
                 == (C1 * (a0 * Qp))%Q).
    { assert (Hcert : Qinv (a1 * ((2 # 1)%Q * Qp))
                        * (a1 * ((2 # 1)%Q * Qp)) == 1%Q)
        by (apply qeqT_imp_qeq; apply lnt_qinv_mul_cancel;
              apply Qlt_to_QltT; exact Ha1HQ).
      rewrite <- Qmult_assoc.
      transitivity (C1 * ((Qinv (a1 * ((2 # 1)%Q * Qp))
                            * (a1 * ((2 # 1)%Q * Qp))) * (a0 * Qp)))%Q.
      - ring.
      - rewrite Hcert. ring. }
    assert (Hyz : (((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))
                     * ((a1 * ((2 # 1)%Q * Qp)) * (a0 * Qp)))%Q
                 == ((3 # 4)%Q * C0 * a1 * ((2 # 1)%Q * Qp))%Q).
    { assert (Hcert0 : Qinv (a0 * Qp) * (a0 * Qp) == 1%Q)
        by (apply qeqT_imp_qeq; apply lnt_qinv_mul_cancel;
              apply Qlt_to_QltT; exact Ha0Q).
      rewrite <- Qmult_assoc, <- Qmult_assoc.
      transitivity ((3 # 4)%Q * C0
                      * ((Qinv (a0 * Qp) * (a0 * Qp))
                           * (a1 * ((2 # 1)%Q * Qp))))%Q.
      - ring.
      - rewrite Hcert0. ring. }
    apply (QleT'_to_Qle _ _).
    apply (lnt_qle_mul_cancel_r
      ((C1 * Qinv (a1 * ((2 # 1)%Q * Qp)))%Q)
      (((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))%Q)
      (((a1 * ((2 # 1)%Q * Qp)) * (a0 * Qp))%Q)).
    - apply Qlt_to_QltT. apply Qmult_lt_0_compat; [exact Ha1HQ | exact Ha0Q].
    - apply Qle_to_QleT'.
      apply (Qle_trans ((C1 * Qinv (a1 * ((2 # 1)%Q * Qp)))
                          * ((a1 * ((2 # 1)%Q * Qp)) * (a0 * Qp)))%Q
                (C1 * (a0 * Qp))%Q
                (((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))
                    * ((a1 * ((2 # 1)%Q * Qp)) * (a0 * Qp)))%Q).
      + exact (QleT'_to_Qle _ _ (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ Hxz))).
      + apply (QleT'_to_Qle _ _).
        apply (lnt_qle_mul_cancel_r (C1 * (a0 * Qp))%Q
          (((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))
             * ((a1 * ((2 # 1)%Q * Qp)) * (a0 * Qp)))%Q
          (((2 # 1)%Q * Qp))%Q).
        * apply Qlt_to_QltT. apply Qmult_lt_0_compat;
            [apply QltT_to_Qlt; apply rx_Qlt_Z1; lia | exact HQp].
        * apply Qle_to_QleT'.
          apply (Qle_trans ((C1 * (a0 * Qp)) * ((2 # 1)%Q * Qp))%Q
                   (((2 # 1)%Q * C1 * a0) * (Qp * Qp))%Q
                   ((((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))
                       * ((a1 * ((2 # 1)%Q * Qp)) * (a0 * Qp)))
                      * ((2 # 1)%Q * Qp))%Q).
          -- assert (E5 : ((C1 * (a0 * Qp)) * ((2 # 1)%Q * Qp))%Q
                         == (((2 # 1)%Q * C1 * a0) * (Qp * Qp))%Q) by ring.
             exact (QleT'_to_Qle _ _ (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ E5))).
          -- apply (Qle_trans (((2 # 1)%Q * C1 * a0) * (Qp * Qp))%Q
                     (((3 # 1)%Q * C0 * a1) * (Qp * Qp))%Q
                     ((((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))
                          * ((a1 * ((2 # 1)%Q * Qp)) * (a0 * Qp)))
                        * ((2 # 1)%Q * Qp))%Q).
             ++ apply Qmult_le_compat_r.
                ** exact HQcore.
                ** apply Qlt_le_weak. apply Qmult_lt_0_compat; exact HQp.
             ++ assert (E6 : (((3 # 1)%Q * C0 * a1) * (Qp * Qp))%Q
                             == ((((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))
                                    * ((a1 * ((2 # 1)%Q * Qp)) * (a0 * Qp)))
                                   * ((2 # 1)%Q * Qp))%Q)
               by (rewrite Hyz; ring).
                exact (QleT'_to_Qle _ _ (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ E6))). }
  (* Three-stage transfer: the exploded shape meets the lnw_uterm shape. *)
  apply (Qle_trans (lnw_uterm n (Datatypes.S k))
           (C1 * Qinv (a1 * ((2 # 1)%Q * Qp)))%Q
           ((3 # 4)%Q * lnw_uterm n k)%Q).
  - exact (QleT'_to_Qle _ _ (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ HsS))).
  - apply (Qle_trans _ (((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))%Q) _).
    + exact Hmain.
    + assert (Ey : ((3 # 4)%Q * (C0 * Qinv (a0 * Qp)))%Q
                 == ((3 # 4)%Q * lnw_uterm n k)%Q).
      { rewrite HsT. apply Qeq_refl. }
      exact (QleT'_to_Qle _ _ (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ Ey))).
Defined.

(* The u-arm pure-ratio tier: the quadratic key gives the linear key
   (NatLe (2*n) (k+4), via lnt2_key_lin), which feeds the landed ratio tier
   directly -- the quadratic band is a proper subband of the linear window,
   so the u-arm needs no new proof. *)
Theorem lnt2_pterm_ratio34 : forall n k : nat,
  NatLe (2 * n * (k + 2)) ((k + 1) * (k + 5)) ->
  QleT' (lnt_pterm n (Datatypes.S k)) ((3 # 4)%Q * lnt_pterm n k)%Q.
Proof.
  intros n k H. apply lnt_pterm_ratio. apply lnt2_key_lin. exact H.
Defined.

(* Pure-ratio step of w: the quadratic key gives w(n,k+1) <= (3/4)*w(n,k)
   -- both arms decay at rate at most 3/4 (u through the linear subband,
   utilde through the exact quadratic key), so the constant-free absorption
   of the (1+t) weight holds on this band.  Honest contrast: the machine
   refutation w(3,3) > (3/4)*w(3,2) sits at n=3, k=2 where the key reads
   2*3*4 = 24 > 21 -- outside the band; the refutation anchor and this band
   are complementary without contradiction. *)
Theorem lnt2_wterm_step : forall n k : nat,
  NatLe (2 * n * (k + 2)) ((k + 1) * (k + 5)) ->
  QleT' (lnw_wterm n (Datatypes.S k)) ((3 # 4)%Q * lnw_wterm n k)%Q.
Proof.
  intros n k H.
  apply (qleT'_trans (lnw_wterm n (Datatypes.S k))
           ((lnt_pterm n (Datatypes.S k) + lnw_uterm n (Datatypes.S k))%Q)
           ((3 # 4)%Q * lnw_wterm n k)%Q).
  - apply qeq_leT'. unfold lnw_wterm. apply qeq_imp_qeqT. ring.
  - apply (qleT'_trans
             ((lnt_pterm n (Datatypes.S k) + lnw_uterm n (Datatypes.S k))%Q)
             (((3 # 4)%Q * lnt_pterm n k + (3 # 4)%Q * lnw_uterm n k)%Q)
             ((3 # 4)%Q * lnw_wterm n k)%Q).
    + apply qleT'_plus_compat;
        [apply lnt2_pterm_ratio34; exact H | apply lnt2_uterm_ratio34; exact H].
    + apply qeq_leT'. unfold lnw_wterm. apply qeq_imp_qeqT. ring.
Defined.

(* The pure-ratio power form (first-order shape of the theta upper arm):
   on the key band, w(n,k+j) <= w(n,k)*(3/4)^j -- no constant 2 (contrast
   the sharp-weight power tier, where the pure ratio is machine-refuted on
   the linear window and the constant-2 recipe is necessary; inside the
   quadratic key band the pure geometric rate is restored). *)
Theorem lnt2_wterm_pow_pure : forall (n k j : nat),
  NatLe (2 * n * (k + 2)) ((k + 1) * (k + 5)) ->
  QleT' (lnw_wterm n (k + j)) (lnw_wterm n k * q_pow (3 # 4)%Q j)%Q.
Proof.
  intros n k j H. induction j as [| j IHj].
  - apply (lnt_leT'_eq_r (lnw_wterm n (k + 0))
             (lnw_wterm n k * 1%Q)%Q (lnw_wterm n k * q_pow (3 # 4)%Q 0)%Q).
    + apply qeq_imp_qeqT. cbn [q_pow]. ring.
    + replace (k + 0) with k by lia.
      apply qeq_leT'. apply qeq_imp_qeqT. ring.
  - replace (k + Datatypes.S j) with (Datatypes.S (k + j)) by lia.
    apply (lnt_leT'_eq_r (lnw_wterm n (Datatypes.S (k + j)))
             (lnw_wterm n k * ((3 # 4)%Q * q_pow (3 # 4)%Q j))%Q
             (lnw_wterm n k * q_pow (3 # 4)%Q (Datatypes.S j))%Q).
    + apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ (3 # 4)%Q j)). ring.
    + apply (qleT'_trans (lnw_wterm n (Datatypes.S (k + j)))
               ((3 # 4)%Q * lnw_wterm n (k + j))%Q
               (lnw_wterm n k * ((3 # 4)%Q * q_pow (3 # 4)%Q j))%Q).
      * apply lnt2_wterm_step.
        apply (lnt2_key_at n k (k + j));
          [apply NatLe_lift; lia | exact H].
      * apply (lnt_leT'_eq_r ((3 # 4)%Q * lnw_wterm n (k + j))%Q
                 ((3 # 4)%Q * (lnw_wterm n k * q_pow (3 # 4)%Q j))%Q
                 (lnw_wterm n k * ((3 # 4)%Q * q_pow (3 # 4)%Q j))%Q).
        -- apply qeq_imp_qeqT. ring.
        -- apply (qleT'_mult_compat_l (lnw_wterm n (k + j))
                     (lnw_wterm n k * q_pow (3 # 4)%Q j) (3 # 4)%Q
                     lnt_rho_le0 IHj).
Defined.

(* Numeric anchor 3 (pure ratio on the band): at n=3, k=6 = 2n (key
   2*3*8 = 48 <= 7*11 = 77, inside the band) w(3,7) <= (3/4)*w(3,6) --
   on the same band the sharp-weight power tier would need the constant-2
   recipe (machine pin). *)
Theorem lnt2_band_wterm_anchor : QleT' (lnw_wterm 3 7)
  ((3 # 4)%Q * lnw_wterm 3 6)%Q.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section C. The assembly arm: key-band tail control, additive gap, and the C(n)rho^M final shape (same window as the sharp-weight combined form). *)
(* ============================================================ *)

(* Key-band tail control: NatLe (2*n) (M+1) gives
   sum_{i<d} w(n,M+1+i) <= 4*w(n,M+1) -- same window as the sharp-weight
   combined form, with the landed constant 8 halved to 4. *)
Theorem lnt2_wterm_tail_pure : forall (n M d : nat),
  NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
        ((4 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q.
Proof.
  intros n M d H.
  pose proof (NatLe_drop _ _ H) as HMP.
  assert (Hkey : NatLe (2 * n * (Datatypes.S M + 2))
                       ((Datatypes.S M + 1) * (Datatypes.S M + 5)))
    by (apply lnt2_key_of_ge; apply NatLe_lift; lia).
  apply qleT'_trans with
    (lnw_wterm n (Datatypes.S M)
       * ((4 # 1)%Q * (1 - q_pow (3 # 4)%Q d)%Q))%Q.
  - apply (lnt_leT'_eq_r
      (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
      ((sum_upto d (fun i : nat =>
                          (lnw_wterm n (Datatypes.S M) * q_pow (3 # 4)%Q i))%Q))
      ((lnw_wterm n (Datatypes.S M)
          * ((4 # 1)%Q * (1 - q_pow (3 # 4)%Q d)%Q))%Q)).
    + apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (lnt_sum_scale d (lnw_wterm n (Datatypes.S M))
                                  (fun i : nat => q_pow (3 # 4)%Q i))).
      rewrite (qeqT_imp_qeq _ _ (lnt_geo_partial d)). apply Qeq_refl.
    + apply lnt_sum_le. intros i Hi.
      apply (qleT'_trans (lnw_wterm n (M + Datatypes.S i))
              (lnw_wterm n (Datatypes.S M + i))
              (lnw_wterm n (Datatypes.S M) * q_pow (3 # 4)%Q i)).
      * apply qeq_leT'. apply qeq_imp_qeqT.
        replace (M + Datatypes.S i) with (Datatypes.S M + i) by lia.
        apply Qeq_refl.
      * apply (lnt2_wterm_pow_pure n (Datatypes.S M) i). exact Hkey.
  - apply qleT'_trans with
      (lnw_wterm n (Datatypes.S M) * ((4 # 1)%Q * 1)%Q)%Q.
    + apply (qleT'_mult_compat_l ((4 # 1)%Q * (1 - q_pow (3 # 4)%Q d)%Q)
               ((4 # 1)%Q * 1)%Q (lnw_wterm n (Datatypes.S M))).
      * apply qltT_leT'. apply lnw_wterm_pos.
      * apply qleT'_mult_compat_l.
        { apply lnt_q4_le0. }
        { apply lnt_sub_le1. apply lnt_pow_pos_le. }
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
Defined.

(* Key-band additive gap: NatLe (2*n) (M+1) gives
   S^w_{M+d} <= S^w_M + 4*w(n,M+1) -- the key-band composition of the
   sharp-weight additive gap architecture (constant 8 halved). *)
Theorem lnt2_wgap_pure : forall (n M d : nat),
  NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
        (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
           + (4 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q.
Proof.
  intros n M d H.
  apply (lnt_leT'_eq_l
    ((sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
       + sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))%Q)
    (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
    (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
       + (4 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q).
  - apply lnt_QeqT_sym. apply lnt_sum_range.
  - apply Qle_to_QleT'. apply Qplus_le_compat.
    + apply Qle_refl.
    + apply QleT'_to_Qle. apply lnt2_wterm_tail_pure. exact H.
Defined.

(* The combined final shape (C(n)rho^M, key-band form): NatLe 1 n and
   NatLe (2*n) (M+1) give gap <= 2^(n+2)*(3/4)^(S M - 2n) -- same window and
   same rate (rho = 3/4) as the sharp-weight combined form, with C down from
   2^(n+3) to 2^(n+2) (peak account 2/1 unchanged, tail account 8/4 halved:
   the explicit composition). *)
Theorem lnt2_wgap_geo_quarter : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
        (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
           + (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
                * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
Proof.
  intros n M d Hn HM.
  pose proof (NatLe_drop _ _ Hn) as HnP.
  pose proof (NatLe_drop _ _ HM) as HMP.
  apply qleT'_trans with
    (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
       + ((4 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q)%Q.
  - apply lnt2_wgap_pure. exact HM.
  - apply qleT'_plus_compat.
    + apply qleT'_refl.
    + assert (Hkey2n : NatLe (2 * n * (2 * n + 2)) ((2 * n + 1) * (2 * n + 5)))
        by (apply lnt2_key_of_ge; apply NatLe_lift; lia).
      assert (Hpow := lnt2_wterm_pow_pure n (2 * n)
                        (Datatypes.S M - 2 * n) Hkey2n).
      replace (2 * n + (Datatypes.S M - 2 * n)) with (Datatypes.S M) in Hpow
        by lia.
      assert (Hpk : QleT' (lnw_wterm n (2 * n)) (q_pow (2 # 1)%Q n))
        by (apply lnw_wterm_peak; exact Hn).
      assert (Hchain : QleT' (lnw_wterm n (Datatypes.S M))
                         (q_pow (2 # 1)%Q n
                            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))).
      { apply qleT'_trans with
          ((lnw_wterm n (2 * n))
             * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q.
        - exact Hpow.
        - apply (qleT'_mult_compat_r (lnw_wterm n (2 * n))
                   (q_pow (2 # 1)%Q n)
                   (q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))
                   (lnt_pow_pos_le (Datatypes.S M - 2 * n)) Hpk). }
      assert (Hxy : QleT' ((4 # 1)%Q * lnw_wterm n (Datatypes.S M))
                      (((4 # 1)%Q * q_pow (2 # 1)%Q n)
                         * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
      { apply qleT'_trans with
          ((4 # 1)%Q
             * (q_pow (2 # 1)%Q n
                  * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)))%Q.
        - apply (qleT'_mult_compat_l (lnw_wterm n (Datatypes.S M))
                   (q_pow (2 # 1)%Q n
                      * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)) (4 # 1)%Q
                   lnt_q4_le0 Hchain).
        - apply qeq_leT'. apply qeq_imp_qeqT. ring. }
      assert (E42 : ((4 # 1)%Q * q_pow (2 # 1)%Q n)%Q
                   == q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))).
      { replace (Datatypes.S (Datatypes.S n)) with (2 + n) by lia.
        rewrite (qeqT_imp_qeq _ _ (q_pow_add (2 # 1)%Q 2 n)). cbn [q_pow]. ring. }
      apply (lnt_leT'_eq_r
        ((4 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q
        (((4 # 1)%Q * q_pow (2 # 1)%Q n)
           * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q
        (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
           * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
      * apply qeq_imp_qeqT. rewrite E42. apply Qeq_refl.
      * exact Hxy.
Defined.

(* ============================================================ *)
(* Section D. Closedness audit and independent extraction. *)
(* ============================================================ *)

Print Assumptions lnt2_sq_nonneg.
Print Assumptions lnt2_nat_cancel_r.
Print Assumptions lnt2_key_of_ge.
Print Assumptions lnt2_key_lin.
Print Assumptions lnt2_key_mono.
Print Assumptions lnt2_key_shift.
Print Assumptions lnt2_key_at.
Print Assumptions lnt2_pow_nonneg.
Print Assumptions lnt2_pow_mono.
Print Assumptions lnt2_pow_mul.
Print Assumptions lnt2_hquad.
Print Assumptions lnt2_hquad_pow.
Print Assumptions lnt2_theta_budget.
Print Assumptions lnt2_hquad_anchor.
Print Assumptions lnt2_theta_anchor.
Print Assumptions lnt2_uterm_ratio34.
Print Assumptions lnt2_pterm_ratio34.
Print Assumptions lnt2_wterm_step.
Print Assumptions lnt2_wterm_pow_pure.
Print Assumptions lnt2_band_wterm_anchor.
Print Assumptions lnt2_wterm_tail_pure.
Print Assumptions lnt2_wgap_pure.
Print Assumptions lnt2_wgap_geo_quarter.

From Stdlib Require Import Extraction.
Separate Extraction lnt2_hquad lnt2_theta_budget lnt2_theta_anchor
  lnt2_wterm_pow_pure lnt2_wgap_pure lnt2_wgap_geo_quarter
  lnt2_band_wterm_anchor.
