(* ===================================================================== *)
(* Module   : abl_ln2_sharp_weight                                       *)
(* Mission. Sharp-weight decay core of the ln2 irrationality chain, the  *)
(*   (1+t)-weighted variant of the pole-series tail object:              *)
(*   w(n,k) = u(n,k) + utilde(n,k) = C(n+k,n)/((k+1)*2^(k+1)) +          *)
(*   C(n+k,n)/((k+2)*2^(k+1)), the termwise Q coding of int_0^1          *)
(*   (1+t)*(t/2)^k dt.  Delivered: weight absorption utilde <= u (hence  *)
(*   u <= w <= 2u); geometric window w(n,k+j) <= 2*w(n,k)*(3/4)^j under  *)
(*   2n <= k+4; tail control sum w(n,M+1+i) <= 8*w(n,M+1); additive gap; *)
(*   peak w(n,k) <= 2^n; combined gap <= 2^(n+3)*(3/4)^(S M-2n); the     *)
(*   identity w(n,k) == C(n+k,n)*wcore(k) with wcore the pint reading of *)
(*   int_0^1 (1+t)*(1/2^(k+1))*t^k dt; numeric anchors and the machine   *)
(*   refutation w(3,3) > (3/4)*w(3,2) at the window edge.                *)
(* Dependencies. Stdlib QArith.QArith ZArith.ZArith Arith.Arith Lia      *)
(*   Setoid Extraction; S01_BaseRing, S02_CauchyComplete, S03_QExp,      *)
(*   BeukersLists, PsQReindex, PolyIntegral, abl_ln2_tail_bound.         *)
(* References. ConstructiveWorld-Main module abl_ln2_sharp_weight (names *)
(*   carried over); sibling Set piece abl_ln2_tail_bound; Beukers 1979.  *)
(* Constructivity. Every named statement face is Set-carried: order      *)
(*   faces via QltT/QleT' (boolean identity carriers), equality via      *)
(*   QeqT, nat order via NatLe; zero Prop statements, zero sigT          *)
(*   embedding, zero classical logic; Prop reasoning stays inside proof  *)
(*   bodies; every item ends Defined (no opaque terminator anywhere,     *)
(*   since no pure-Prop bridge survives on the statement face);          *)
(*   vm_compute confined to the three concrete numeric pins.             *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""            *)
(*   abl_ln2_sharp_weight.v (the r237 compile driver, sandbox copy).     *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
Require Import BeukersLists PsQReindex PolyIntegral.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import abl_ln2_tail_bound.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0. Nonnegative rational constants and the division monotonicity core (the weight-absorption workhorse). *)
(* ============================================================ *)

Lemma lnw_q2_le0 : QleT' 0 (2 # 1)%Q.
Proof. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia. Defined.

Lemma lnw_q8_le0 : QleT' 0 (8 # 1)%Q.
Proof. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia. Defined.

Lemma lnw_q16_le0 : QleT' 0 (16 # 1)%Q.
Proof. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia. Defined.

(* Division monotonicity core: 0 < a, d1 <= d2, 0 < d1, 0 < p give
   a/(d2*p) <= a/(d1*p).  Both sides are multiplied by M = (d1*p)*(d2*p)
   and the common factor cancels through the Set-level cancellation
   lemma; every face stays in the QltT/QleT' carriers. *)
Lemma lnw_qinv_den_le : forall (a d1 d2 p : Q),
  QltT 0 a -> QleT' d1 d2 -> QltT 0 d1 -> QltT 0 p ->
  QleT' (a * Qinv (d2 * p)) (a * Qinv (d1 * p)).
Proof.
  intros a d1 d2 p Ha Hd Hd1 Hp.
  assert (Hd2 : QltT 0 d2) by (apply (qltT_leT'_ltT 0%Q d1 d2); assumption).
  assert (Hd1p : QltT 0 (d1 * p)%Q).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat; apply QltT_to_Qlt; assumption. }
  assert (Hd2p : QltT 0 (d2 * p)%Q).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat; apply QltT_to_Qlt; assumption. }
  assert (HM : QltT 0 ((d1 * p) * (d2 * p))%Q).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat; apply QltT_to_Qlt; assumption. }
  assert (Hc1 : QeqT (Qinv (d2 * p) * (d2 * p)) 1%Q)
    by (apply lnt_qinv_mul_cancel; exact Hd2p).
  assert (Hc2 : QeqT (Qinv (d1 * p) * (d1 * p)) 1%Q)
    by (apply lnt_qinv_mul_cancel; exact Hd1p).
  assert (EL : QeqT ((a * Qinv (d2 * p)) * ((d1 * p) * (d2 * p)))%Q
                    (a * (d1 * p))%Q).
  { apply qeq_imp_qeqT.
    transitivity (a * ((Qinv (d2 * p) * (d2 * p)) * (d1 * p)))%Q.
    - ring.
    - rewrite (qeqT_imp_qeq _ _ Hc1). ring. }
  assert (ER : QeqT ((a * Qinv (d1 * p)) * ((d1 * p) * (d2 * p)))%Q
                    (a * (d2 * p))%Q).
  { apply qeq_imp_qeqT.
    transitivity (a * ((Qinv (d1 * p) * (d1 * p)) * (d2 * p)))%Q.
    - ring.
    - rewrite (qeqT_imp_qeq _ _ Hc2). ring. }
  assert (Hdd : QleT' (d1 * p) (d2 * p))
    by (apply (qleT'_mult_compat_r d1 d2 p (qltT_leT' 0%Q p Hp) Hd)).
  assert (Had : QleT' (a * (d1 * p)) (a * (d2 * p)))
    by (apply (lnt_Qmult_le_compat_l (d1 * p) (d2 * p) a (qltT_leT' 0%Q a Ha) Hdd)).
  assert (Hmid : QleT' (a * (d2 * p))
                   ((a * Qinv (d1 * p)) * ((d1 * p) * (d2 * p)))%Q).
  { apply qeq_leT'. exact (lnt_QeqT_sym _ _ ER). }
  apply (lnt_qle_mul_cancel_r (a * Qinv (d2 * p)) (a * Qinv (d1 * p))
           ((d1 * p) * (d2 * p)) HM).
  apply (lnt_leT'_eq_l (a * (d1 * p))
           ((a * Qinv (d2 * p)) * ((d1 * p) * (d2 * p)))%Q
           ((a * Qinv (d1 * p)) * ((d1 * p) * (d2 * p)))%Q).
  - exact (lnt_QeqT_sym _ _ EL).
  - apply (qleT'_trans (a * (d1 * p)) (a * (d2 * p))
             ((a * Qinv (d1 * p)) * ((d1 * p) * (d2 * p)))%Q).
    + exact Had.
    + exact Hmid.
Defined.

(* ============================================================ *)
(* Section A. The sharp-weight object: w(n,k) = u(n,k) + utilde(n,k), the (1+t)-weight one-step family. *)
(* ============================================================ *)

(* The +t arm: utilde(n,k) = C(n+k,n)/((k+2)*2^(k+1)), the same
   AP-normalized Q coding of int_0^1 t*(t/2)^k dt. *)
Definition lnw_uterm (n k : nat) : Q :=
  ((Z.of_nat (bkC (n + k) n) # 1) /
     ((Z.of_nat (Datatypes.S (Datatypes.S k)) # 1) *
        q_pow (2 # 1)%Q (Datatypes.S k)))%Q.

(* The sharp weight: the termwise Q coding of (1+t)*(t/2)^k on [0,1]. *)
Definition lnw_wterm (n k : nat) : Q :=
  (lnt_pterm n k + lnw_uterm n k)%Q.

Theorem lnw_uterm_pos : forall n k : nat, QltT 0 (lnw_uterm n k).
Proof.
  intros n k. apply Qlt_to_QltT. unfold lnw_uterm, Qdiv.
  apply Qmult_lt_0_compat.
  - assert (HbP : (1 <= bkC (n + k) n)%nat)
      by (apply NatLe_drop; apply bkC_pos; apply NatLe_lift; lia).
    assert (Hz : (0 <= Z.of_nat (bkC (n + k) n))%Z) by apply Nat2Z.is_nonneg.
    unfold Qlt. cbn [Qnum Qden Qmult Pos.mul]. lia.
  - apply Qinv_lt_0_compat. apply Qmult_lt_0_compat.
    + apply QltT_to_Qlt. apply rx_Qlt_Z1. lia.
    + apply QltT_to_Qlt. apply lnt_pow2_pos.
Defined.

(* Core weight absorption: utilde(n,k) <= u(n,k), i.e. 1/(k+2) <= 1/(k+1)
   inside the shared binomial factor -- the +t arm never enlarges the
   base term, the minimal nontriviality of the (1+t) variant. *)
Theorem lnw_uterm_le : forall n k : nat, QleT' (lnw_uterm n k) (lnt_pterm n k).
Proof.
  intros n k. unfold lnw_uterm, lnt_pterm, Qdiv.
  apply lnw_qinv_den_le.
  - assert (HbP : (1 <= bkC (n + k) n)%nat)
      by (apply NatLe_drop; apply bkC_pos; apply NatLe_lift; lia).
    assert (Hz : (0 <= Z.of_nat (bkC (n + k) n))%Z) by apply Nat2Z.is_nonneg.
    apply rx_Qlt_Z1. lia.
  - apply bk_Qle_nat. apply NatLe_lift. lia.
  - apply rx_Qlt_Z1. lia.
  - apply lnt_pow2_pos.
Defined.

(* Core positivity (downstream leg): 0 < w(n,k). *)
Theorem lnw_wterm_pos : forall n k : nat, QltT 0 (lnw_wterm n k).
Proof.
  intros n k.
  apply (qltT_leT'_ltT 0%Q (lnw_uterm n k) (lnw_wterm n k)).
  - apply lnw_uterm_pos.
  - unfold lnw_wterm.
    apply (lnt_leT'_eq_l ((lnw_uterm n k + 0)%Q) (lnw_uterm n k)
             ((lnt_pterm n k + lnw_uterm n k)%Q)).
    + apply qeq_imp_qeqT. ring.
    + apply (qleT'_plus_compat (lnw_uterm n k) (lnt_pterm n k) 0%Q
               (lnw_uterm n k)).
      * apply lnw_uterm_le.
      * apply qltT_leT'. apply lnw_uterm_pos.
Defined.

(* Core lower clamp: u(n,k) <= w(n,k), definitional, for tail re-derivation. *)
Theorem lnw_wterm_ge : forall n k : nat, QleT' (lnt_pterm n k) (lnw_wterm n k).
Proof.
  intros n k. unfold lnw_wterm.
  apply (lnt_leT'_eq_l ((lnt_pterm n k + 0)%Q) (lnt_pterm n k)
           ((lnt_pterm n k + lnw_uterm n k)%Q)).
  - apply qeq_imp_qeqT. ring.
  - apply (qleT'_plus_compat (lnt_pterm n k) (lnt_pterm n k) 0%Q
             (lnw_uterm n k)).
    + apply qleT'_refl.
    + apply qltT_leT'. apply lnw_uterm_pos.
Defined.

(* Core upper clamp (the (1+t) <= 2 boundedness of the integration domain,
   at the Q face): w(n,k) <= 2*u(n,k). *)
Theorem lnw_wterm_le2 : forall n k : nat,
  QleT' (lnw_wterm n k) ((2 # 1)%Q * lnt_pterm n k)%Q.
Proof.
  intros n k.
  apply (qleT'_trans (lnw_wterm n k) ((lnt_pterm n k + lnt_pterm n k)%Q)
           ((2 # 1)%Q * lnt_pterm n k)%Q).
  - unfold lnw_wterm.
    apply (qleT'_plus_compat (lnt_pterm n k) (lnt_pterm n k)
             (lnw_uterm n k) (lnt_pterm n k)).
    + apply qleT'_refl.
    + apply lnw_uterm_le.
  - apply qeq_leT'. unfold lnw_wterm. apply qeq_imp_qeqT. ring.
Defined.

(* ============================================================ *)
(* Section B. The geometric tier: one weight step up, decay rate still geometric (constant-2 absorption). *)
(* ============================================================ *)

(* Power tier: 2n <= k+4 gives w(n,k+j) <= 2*w(n,k)*(3/4)^j.  Recipe:
   w(k+j) <= 2*u(k+j) <= 2*u(k)*rho^j <= 2*w(k)*rho^j, all three steps on
   the landed piece; the rate rho = 3/4 is unchanged, the price of the
   weight step is the explicit constant 2. *)
Theorem lnw_wterm_pow : forall (n k j : nat),
  NatLe (2 * n) (k + 4) ->
  QleT' (lnw_wterm n (k + j))
    ((2 # 1)%Q * (lnw_wterm n k * q_pow (3 # 4)%Q j))%Q.
Proof.
  intros n k j H.
  apply (qleT'_trans (lnw_wterm n (k + j))
           ((2 # 1)%Q * lnt_pterm n (k + j))%Q
           ((2 # 1)%Q * (lnw_wterm n k * q_pow (3 # 4)%Q j))%Q).
  - apply lnw_wterm_le2.
  - apply (qleT'_trans ((2 # 1)%Q * lnt_pterm n (k + j))%Q
             ((2 # 1)%Q * (lnt_pterm n k * q_pow (3 # 4)%Q j))%Q
             ((2 # 1)%Q * (lnw_wterm n k * q_pow (3 # 4)%Q j))%Q).
    + apply qleT'_mult_compat_l; [apply lnw_q2_le0 | apply lnt_pterm_pow; exact H].
    + apply qleT'_mult_compat_l; [apply lnw_q2_le0 |].
      apply (qleT'_mult_compat_r (lnt_pterm n k) (lnw_wterm n k)
               (q_pow (3 # 4)%Q j) (lnt_pow_pos_le j) (lnw_wterm_ge n k)).
Defined.

(* Tail control (the sharp-weight Cauchy modulus core): 2n <= M+4 gives
   sum_{i<d} w(n,M+1+i) <= 8*w(n,M+1).  Recipe: sum w <= 2*sum u <=
   2*4*u = 8*u <= 8*w (the landed constant 4, doubled). *)
Theorem lnw_wterm_tail : forall (n M d : nat),
  NatLe (2 * n) (M + 4) ->
  QleT' (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
        ((8 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q.
Proof.
  intros n M d H.
  apply (qleT'_trans (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
           ((8 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q
           ((8 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q).
  - apply (qleT'_trans (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
             ((2 # 1)%Q * sum_upto d (fun i : nat => lnt_pterm n (M + Datatypes.S i)))%Q
             ((8 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q).
    + apply (lnt_leT'_eq_r
        (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
        (sum_upto d (fun i : nat => ((2 # 1)%Q * lnt_pterm n (M + Datatypes.S i))%Q))
        ((2 # 1)%Q * sum_upto d (fun i : nat => lnt_pterm n (M + Datatypes.S i)))%Q).
      * apply lnt_sum_scale.
      * apply lnt_sum_le. intros i Hi. apply lnw_wterm_le2.
    + apply (lnt_leT'_eq_r
        ((2 # 1)%Q * sum_upto d (fun i : nat => lnt_pterm n (M + Datatypes.S i)))%Q
        ((2 # 1)%Q * ((4 # 1)%Q * lnt_pterm n (Datatypes.S M)))%Q
        ((8 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q).
      * apply qeq_imp_qeqT. ring.
      * apply qleT'_mult_compat_l;
          [apply lnw_q2_le0 | apply lnt_pterm_tail; exact H].
  - apply qleT'_mult_compat_l; [apply lnw_q8_le0 | apply lnw_wterm_ge].
Defined.

(* Additive gap (the convergence-bridge Cauchy modulus, sharp-weight form):
   S^w_{M+d} <= S^w_M + 8*w(n,M+1). *)
Theorem lnw_wterm_gap : forall (n M d : nat),
  NatLe (2 * n) (M + 4) ->
  QleT' (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
        (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
           + (8 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q.
Proof.
  intros n M d H.
  apply (lnt_leT'_eq_l
    ((sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
       + sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))%Q)
    (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
    (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
       + (8 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q).
  - exact (lnt_QeqT_sym _ _ (lnt_sum_range d M (fun k : nat => lnw_wterm n k))).
  - apply (qleT'_plus_compat
      (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k))
      (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k))
      (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
      ((8 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q).
    + apply qleT'_refl.
    + apply lnw_wterm_tail. exact H.
Defined.

(* Absolute peak tier (sharp-weight form): 1 <= n gives w(n,k) <= 2^n
   (the landed 2^(n-1), doubled). *)
Theorem lnw_wterm_peak : forall n k : nat,
  NatLe 1 n -> QleT' (lnw_wterm n k) (q_pow (2 # 1)%Q n).
Proof.
  intros n k Hn. pose proof (NatLe_drop _ _ Hn) as HnP.
  assert (E2n : q_pow (2 # 1)%Q n == ((2 # 1)%Q * q_pow (2 # 1)%Q (n - 1))%Q).
  { assert (Hm : exists m : nat, n = Datatypes.S m) by (exists (n - 1); lia).
    destruct Hm as [m Hm]. subst n.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (2 # 1)%Q m)).
    replace (Datatypes.S m - 1) with m by lia.
    apply Qeq_refl. }
  apply (qleT'_trans (lnw_wterm n k) ((2 # 1)%Q * lnt_pterm n k)%Q
           (q_pow (2 # 1)%Q n)).
  - apply lnw_wterm_le2.
  - apply (lnt_leT'_eq_r ((2 # 1)%Q * lnt_pterm n k)%Q
             ((2 # 1)%Q * q_pow (2 # 1)%Q (n - 1))%Q (q_pow (2 # 1)%Q n)).
    + exact (lnt_QeqT_sym _ _ (qeq_imp_qeqT _ _ E2n)).
    + apply (qleT'_mult_compat_l (lnt_pterm n k) (q_pow (2 # 1)%Q (n - 1))
               (2 # 1)%Q lnw_q2_le0 (lnt_pterm_peak n k Hn)).
Defined.

(* Combined form (C(n)*rho^M, sharp-weight version): 1 <= n, 2n <= M+1
   give gap <= 2^(n+3)*(3/4)^(S M-2n) -- rho = 3/4 unchanged, C doubled
   twice (tail 8/4 and peak 2/1). *)
Theorem lnw_wgap_geo : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
        (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
           + (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
                * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
Proof.
  intros n M d Hn HM.
  pose proof (NatLe_drop _ _ Hn) as HnP. pose proof (NatLe_drop _ _ HM) as HMP.
  apply (qleT'_trans
    (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
    (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
       + ((8 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q)%Q
    (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
       + ((q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q))%Q).
  - apply lnw_wterm_gap. apply NatLe_lift. lia.
  - apply (qleT'_plus_compat
      (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k))
      (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k))
      ((8 # 1)%Q * lnw_wterm n (Datatypes.S M))%Q
      ((q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
          * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)).
    + apply qleT'_refl.
    + assert (Hpow := lnt_pterm_pow n (2 * n) (Datatypes.S M - 2 * n)
                        ltac:(apply NatLe_lift; lia)).
      replace (2 * n + (Datatypes.S M - 2 * n)) with (Datatypes.S M) in Hpow
        by lia.
      assert (Hpk : QleT' (lnt_pterm n (2 * n)) (q_pow (2 # 1)%Q (n - 1)))
        by (apply lnt_pterm_peak; exact Hn).
      assert (Hchain : QleT' (lnt_pterm n (Datatypes.S M))
                         ((q_pow (2 # 1)%Q (n - 1)
                            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)))).
      { apply (qleT'_trans (lnt_pterm n (Datatypes.S M))
                 ((lnt_pterm n (2 * n)) * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q
                 ((q_pow (2 # 1)%Q (n - 1)
                    * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)))).
        - exact Hpow.
        - apply (qleT'_mult_compat_r (lnt_pterm n (2 * n))
                   (q_pow (2 # 1)%Q (n - 1))
                   (q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))
                   (lnt_pow_pos_le (Datatypes.S M - 2 * n)) Hpk). }
      assert (Hxy : QleT' ((8 # 1)%Q * lnw_wterm n (Datatypes.S M))
                      ((16 # 1)%Q * (q_pow (2 # 1)%Q (n - 1)
                          * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)))%Q).
      { apply (qleT'_trans ((8 # 1)%Q * lnw_wterm n (Datatypes.S M))
                 ((16 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q
                 ((16 # 1)%Q * (q_pow (2 # 1)%Q (n - 1)
                     * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)))%Q).
        - apply (lnt_leT'_eq_r ((8 # 1)%Q * lnw_wterm n (Datatypes.S M))
                   ((8 # 1)%Q * ((2 # 1)%Q * lnt_pterm n (Datatypes.S M)))%Q
                   ((16 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q).
          + apply qeq_imp_qeqT. ring.
          + apply qleT'_mult_compat_l;
              [apply lnw_q8_le0 | apply lnw_wterm_le2].
        - apply (qleT'_mult_compat_l (lnt_pterm n (Datatypes.S M))
                   (q_pow (2 # 1)%Q (n - 1)
                      * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)) (16 # 1)%Q
                   lnw_q16_le0 Hchain). }
      assert (E162 : ((16 # 1)%Q * q_pow (2 # 1)%Q (n - 1))%Q
                   == q_pow (2 # 1)%Q
                        (Datatypes.S (Datatypes.S (Datatypes.S n)))).
      { replace (Datatypes.S (Datatypes.S (Datatypes.S n))) with (4 + (n - 1))
          by lia.
        rewrite (qeqT_imp_qeq _ _ (q_pow_add (2 # 1)%Q 4 (n - 1))).
        cbn [q_pow]. ring. }
      apply (lnt_leT'_eq_r ((8 # 1)%Q * lnw_wterm n (Datatypes.S M))
        ((16 # 1)%Q * (q_pow (2 # 1)%Q (n - 1)
            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)))%Q
        ((q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))) *
            q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
      * apply qeq_imp_qeqT. rewrite <- E162. ring.
      * exact Hxy.
Defined.

(* ============================================================ *)
(* Section C. The pint interface and the honesty anchor: the Q-face carrier of the integral reading, plus the pure-ratio refutation. *)
(* ============================================================ *)

(* The weight core: (1/(k+1)+1/(k+2))/2^(k+1), the Q-level termwise value
   of int_0^1 (1+t)*(1/2^(k+1))*t^k dt (the pint_integral semantics),
   without the binomial factor. *)
Definition lnw_wcore (k : nat) : Q :=
  ((1 # 1)%Q / ((Z.of_nat (Datatypes.S k) # 1) *
                  q_pow (2 # 1)%Q (Datatypes.S k)) +
   (1 # 1)%Q / ((Z.of_nat (Datatypes.S (Datatypes.S k)) # 1) *
                  q_pow (2 # 1)%Q (Datatypes.S k)))%Q.

(* Interface piece 1 (C-factor extraction): w(n,k) == C(n+k,n)*wcore(k) --
   the explicit separation of the combinatorial factor from the weight
   core, the pint termwise-integral family. *)
Theorem lnw_wterm_core : forall n k : nat,
  QeqT (lnw_wterm n k) ((Z.of_nat (bkC (n + k) n) # 1) * lnw_wcore k)%Q.
Proof.
  intros n k. apply qeq_imp_qeqT.
  unfold lnw_wterm, lnt_pterm, lnw_uterm, lnw_wcore, Qdiv. ring.
Defined.

(* Interface piece 2 (pint welding): the pint reading of
   int_0^1 (1+t)*(1/2^(k+1))*t^k dt equals the weight core -- one integral
   on each arm (t^k and t^(k+1)) of the (1+t) weight. *)
Theorem lnw_pint_wcore : forall k : nat,
  QeqT (pint_integral (pint_scale (Qinv (q_pow (2 # 1)%Q (Datatypes.S k)))
                         (pint_pow_poly k)) +
        pint_integral (pint_scale (Qinv (q_pow (2 # 1)%Q (Datatypes.S k)))
                         (pint_pow_poly (Datatypes.S k))))%Q
       (lnw_wcore k).
Proof.
  intros k. apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _
    (pint_integral_scale (Qinv (q_pow (2 # 1)%Q (Datatypes.S k)))
       (pint_pow_poly k))) as Hs1.
  pose proof (qeqT_imp_qeq _ _
    (pint_integral_scale (Qinv (q_pow (2 # 1)%Q (Datatypes.S k)))
       (pint_pow_poly (Datatypes.S k)))) as Hs2.
  pose proof (qeqT_imp_qeq _ _ (pint_integral_pow_poly k)) as Hp1.
  pose proof (qeqT_imp_qeq _ _ (pint_integral_pow_poly (Datatypes.S k))) as Hp2.
  rewrite Hs1, Hs2, Hp1, Hp2.
  unfold lnw_wcore, Qdiv.
  rewrite !Qinv_mult_distr.
  ring.
Defined.

(* Numeric anchor 1: w(0,0) == 3/4 (= 1/2 + 1/4, machine pin). *)
Theorem lnw_anchor_w00 : QeqT (lnw_wterm 0 0) (3 # 4)%Q.
Proof. vm_compute. reflexivity. Defined.

(* Numeric anchor 2: w(2,2) == 7/16 (= 1/4 + 3/16, machine pin). *)
Theorem lnw_anchor_w22 : QeqT (lnw_wterm 2 2) (7 # 16)%Q.
Proof. vm_compute. reflexivity. Defined.

(* Honesty anchor (fail-loud): the pure sharp-weight ratio tier is
   machine-refuted at the exact window edge -- at n=3, k=2 (window edge
   2n = k+4 = 6) one has w(3,3)/w(3,2) = 27/35 > 3/4, roughly 0.771.  A
   uniform geometric rate for the (1+t) variant therefore needs the
   constant-2 absorption (the power-tier recipe is necessary, not
   redundant) -- the retarget verdict piece of this weight family. *)
Theorem lnw_wratio_refuted34 : QltT ((3 # 4)%Q * lnw_wterm 3 2)%Q (lnw_wterm 3 3).
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section D. Closedness audit and independent extraction. *)
(* ============================================================ *)

Print Assumptions lnw_q2_le0.
Print Assumptions lnw_q8_le0.
Print Assumptions lnw_q16_le0.
Print Assumptions lnw_qinv_den_le.
Print Assumptions lnw_uterm.
Print Assumptions lnw_wterm.
Print Assumptions lnw_uterm_pos.
Print Assumptions lnw_uterm_le.
Print Assumptions lnw_wterm_pos.
Print Assumptions lnw_wterm_ge.
Print Assumptions lnw_wterm_le2.
Print Assumptions lnw_wterm_pow.
Print Assumptions lnw_wterm_tail.
Print Assumptions lnw_wterm_gap.
Print Assumptions lnw_wterm_peak.
Print Assumptions lnw_wgap_geo.
Print Assumptions lnw_wcore.
Print Assumptions lnw_wterm_core.
Print Assumptions lnw_pint_wcore.
Print Assumptions lnw_anchor_w00.
Print Assumptions lnw_anchor_w22.
Print Assumptions lnw_wratio_refuted34.

From Stdlib Require Import Extraction.
Separate Extraction lnw_wterm_le2 lnw_wterm_pow lnw_wterm_tail lnw_wterm_gap
  lnw_wterm_peak lnw_wgap_geo lnw_wterm_core lnw_pint_wcore
  lnw_anchor_w22 lnw_wratio_refuted34.
