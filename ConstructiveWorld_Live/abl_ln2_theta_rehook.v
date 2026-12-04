(* ===================================================================== *)
(* Module   : abl_ln2_theta_rehook                                       *)
(* Mission. Rehooks the theta = 4/5 upper arm of the ln 2 irrationality  *)
(*   chain into the ln w / ln a carrier assembly. (1) Constant update on *)
(*   the ln w geometric tail: gap bound 2^(n+3)*(3/4)^(SM-2n) improved   *)
(*   to 2^(n+2)*(3/4)^(SM-2n) at the same window 2n <= M+1 and rate 3/4  *)
(*   (replacement closed by lnt2_wgap_geo_quarter; tail and reorder      *)
(*   limbs re-derived via lnf_range_gap_cancel / lnf_tail_transport /    *)
(*   lnf_sum_scale_r; old 2^(n+3) forms kept as corollaries through the  *)
(*   monotone step 2^(n+2) <= 2^(n+3)). (2) The theta budget             *)
(*   4^n*(7/40)^n <= theta^n with theta := 4/5 enters lna_supply_rem'    *)
(*   via real-layer constant bridges and the usage bridge, the lower     *)
(*   limb carried as a premise; (3) N := 2n + 4*2^(n+2)*den(eps)      *)
(*   makes 2^(n+2)*(3/4)^(SM-2n) < eps and 2n <= M+1 simultaneous.       *)
(* Dependencies. Stdlib QArith/Qabs, Arith, ZArith, Lia, Extraction;     *)
(*   S01_BaseRing, S02_CauchyComplete, S03_QExp, Ln2Bridge, PsQReindex;  *)
(*   abl_ln2_tail_bound, numer_int, sharp_weight, ireal, reorder,        *)
(*   assembly, theta_upper.                                              *)
(* References. Beukers 1979 sharp-weight ln 2 variant; statement donors  *)
(*   lnt2_wgap_geo_quarter, lnt2_theta_budget, lnr_vanish, lna_supply_rem'. *)
(* Constructivity. Every statement face is Set-carried: order faces via  *)
(*   QltT/QleT' (boolean Id carriers), equality via QeqT, nat order via  *)
(*   NatLe, real order via real_lt/real_le (sigT/Or encodings); zero     *)
(*   Prop statements; Prop reasoning (Qeq/Qle/Qlt, lia/nia) stays inside *)
(*   proof bodies; every item ends Defined, so no Qed appears anywhere;  *)
(*   vm_compute confined to the three concrete numeric pins.             *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""            *)
(*   abl_ln2_theta_rehook.v (r237 compile driver, sandbox copy).         *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith ZArith.ZArith Lia.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import Ln2Bridge PsQReindex.
Require Import abl_ln2_tail_bound.
Require Import abl_ln2_numer_int.
Require Import abl_ln2_sharp_weight.
Require Import abl_ln2_ireal.
Require Import abl_ln2_reorder.
Require Import abl_ln2_assembly.
Require Import abl_ln2_theta_upper.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0. Real-layer constant comparison bridges: the Q-layer   *)
(*   order/equality faces lifted to real_eq/real_lt/real_le on    *)
(*   real_const values (the carriers for the theta budget leg).   *)
(* ============================================================ *)

(* Constant-real equality: QeqT a b gives real_eq (real_const a) (real_const b).
   The eps/N universal face of real_eq with N := 0 and the pointwise
   |a - b| == 0 < eps, discharged by the Q-layer transfer engine. *)
Lemma lnr2_const_eq : forall a b : Q, QeqT a b -> real_eq (real_const a) (real_const b).
Proof.
  intros a b H eps Heps. exists 0%nat. intros n Hn.
  change (projT1 (real_const a) n) with a.
  change (projT1 (real_const b) n) with b.
  apply Qlt_to_QltT. apply (lnr_qlt_transfer_l (Qabs (a - b))%Q 0%Q eps).
  - assert (E : (a - b)%Q == 0%Q) by (rewrite (qeqT_imp_qeq _ _ H); ring).
    apply (Qeq_trans (Qabs (a - b))%Q (Qabs 0%Q) 0%Q).
    + apply Qabs_wd. exact E.
    + unfold Qabs. reflexivity.
  - apply QltT_to_Qlt. exact Heps.
Defined.

(* Constant-real strict order: QltT a b gives real_lt (real_const a) (real_const b).
   Explicit witness eps := (b - a)/2 with N := 0: positivity of eps and the
   pointwise (b - a)/2 < b - a (since a < b). *)
Lemma lnr2_const_lt : forall a b : Q, QltT a b -> real_lt (real_const a) (real_const b).
Proof.
  intros a b Hab.
  pose proof (QltT_to_Qlt _ _ Hab) as HabP.
  assert (H0 : Qlt 0 (b - a)%Q).
  { pose proof (proj2 (Qplus_lt_r a b (Qopp a)) HabP) as Ht.
    apply (lnr_qlt_transfer_l 0%Q (Qopp a + a)%Q (b - a)%Q).
    - apply Qeq_sym. ring.
    - apply (lnr_qlt_transfer_r (Qopp a + a)%Q (Qopp a + b)%Q (b - a)%Q Ht).
      ring. }
  assert (H1 : Qlt ((b - a) * (1 # 2))%Q (b - a)%Q).
  { apply (lnr_qlt_transfer_r ((b - a) * (1 # 2))%Q ((b - a) * (1 # 1))%Q
             (b - a)%Q).
    - apply (lnr_qmult_lt_compat_l (1 # 2)%Q (1 # 1)%Q (b - a)%Q H0).
      unfold Qlt. cbn [Qnum Qden]. lia.
    - ring. }
  assert (H2 : Qlt 0 ((b - a) * (1 # 2))%Q).
  { apply (lnr_qlt_transfer_r 0%Q ((1 # 2) * (b - a))%Q
             ((b - a) * (1 # 2))%Q).
    - apply (lnr_qlt_transfer_l 0%Q (0 * (b - a))%Q
               ((1 # 2) * (b - a))%Q).
      + apply Qeq_sym. ring.
      + apply Qmult_lt_compat_r.
        * exact H0.
        * unfold Qlt. cbn [Qnum Qden]. lia.
    - ring. }
  exists ((b - a) * (1 # 2))%Q. split.
  - apply Qlt_to_QltT. exact H2.
  - exists 0%nat. intros n Hn.
    change (projT1 (real_const b) n) with b.
    change (projT1 (real_const a) n) with a.
    apply Qlt_to_QltT. exact H1.
Defined.

(* Constant-real order: QleT' a b gives real_le (real_const a) (real_const b).
   The Or encoding of real_le is split by the decidable Q comparison:
   the strict side goes through lnr2_const_lt, the equality side through
   lnr2_const_eq via Q antisymmetry. *)
Lemma lnr2_const_le : forall a b : Q, QleT' a b -> real_le (real_const a) (real_const b).
Proof.
  intros a b Hab.
  pose proof (QleT'_to_Qle _ _ Hab) as HabP.
  destruct (Qlt_le_dec a b) as [Hlt | Hge].
  - left. apply lnr2_const_lt. apply Qlt_to_QltT. exact Hlt.
  - right. apply lnr2_const_eq. apply qeq_imp_qeqT.
    apply Qle_antisym; [exact HabP | exact Hge].
Defined.

(* ============================================================ *)
(* Section 1. Constant update on the ln w geometric tail: C from      *)
(*   2^(n+3) improved to 2^(n+2) at the same window and rate.     *)
(* ============================================================ *)

(* Replacement final form (same window and signature as the pool piece,
   C halved): 1 <= n, 2n <= M+1 give the tail gap bound with C := 2^(n+2).
   Closed by the statement-identical quadratic-window piece. *)
Theorem lnr2_wgap_geo : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
        (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
           + (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
                * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
Proof. exact lnt2_wgap_geo_quarter. Defined.

(* Power-of-two monotone atom: 2^(n+2) <= 2^(n+3) (the shared core of the
   two legacy corollaries). q_pow_succ supplies QeqT (2^(n+3)) (2 * 2^(n+2));
   the rewritten face goes through the 1 * X definitional conversion. *)
Lemma lnr2_pow2_step : forall n : nat,
  QleT' (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n)))
        (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))).
Proof.
  intro n.
  apply (lnt_leT'_eq_r (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n)))
          ((2 # 1)%Q * q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n)))
          (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n))))).
  - apply Qeq_sym. apply qeqT_imp_qeq. apply q_pow_succ.
  - apply (lnt_leT'_eq_l ((1 # 1)%Q
                           * q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n)))%Q
            (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n)))
            ((2 # 1)%Q * q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n)))).
    + ring.
    + apply (qleT'_mult_compat_r (1 # 1)%Q (2 # 1)%Q
               (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n)))).
      * apply Qle_to_QleT'. apply Qlt_le_weak. apply lnt_pow2_pos.
      * apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* Legacy corollary, additive gap form: the original 2^(n+3) statement is
   closed monotonically from the improved form through lnr2_pow2_step, so
   every previous use site of the old constant stays valid. *)
Theorem lnr2_wgap_geo_legacy : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
        (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
           + (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
                * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
Proof.
  intros n M d Hn HM.
  apply qleT'_trans with
    (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
       + (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
  - apply lnr2_wgap_geo; assumption.
  - apply qleT'_plus_compat; [apply qleT'_refl |].
    apply (qleT'_mult_compat_r
             (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n)))
             (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n))))
             (q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))
             (lnt_pow_pos_le (Datatypes.S M - 2 * n))
             (lnr2_pow2_step n)).
Defined.

(* Sharp-weight tail gap, half-constant version: 1 <= n, 2n <= M+1 give
   sum_{i<d} w(n, M+1+i) <= 2^(n+2)*(3/4)^(SM-2n), read out of the
   additive gap form by the prefix-cancellation machine
   lnf_range_gap_cancel. *)
Theorem lnr2_wtail_geo : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
        ((q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
          * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
Proof.
  intros n M d Hn HM.
  apply (lnf_range_gap_cancel (fun k => lnw_wterm n k) M d).
  apply lnr2_wgap_geo; assumption.
Defined.

(* Legacy corollary, tail gap form: the original 2^(n+3) statement closed
   monotonically from the half-constant version, so the reorder machines
   anchored at the old constant can switch anchors directly. *)
Theorem lnr2_wtail_geo_legacy : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
        ((q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
          * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
Proof.
  intros n M d Hn HM.
  apply qleT'_trans with
    ((q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
      * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
  - apply lnr2_wtail_geo; assumption.
  - apply (qleT'_mult_compat_r
             (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n)))
             (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n))))
             (q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))
             (lnt_pow_pos_le (Datatypes.S M - 2 * n))
             (lnr2_pow2_step n)).
Defined.

(* Reorder-error limb, half-constant version: with b_j nonnegative weights,
   sum_j b_j * (sharp-weight tail gap) <= (sum b) * 2^(n+2)*(3/4)^(SM-2n).
   lnf_sum_scale_r absorbs the weight sum and lnf_tail_transport moves
   each branch to the j-independent half-constant geometric bound. *)
Theorem lnr2_wgap_limb : forall (n J M d : nat) (b : nat -> Q),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  (forall j : nat, NatLe (Datatypes.S j) J -> QleT' 0 (b j)) ->
  QleT' (sum_upto J (fun j => (b j
                      * sum_upto d (fun i => lnw_wterm n
                                                    (M + Datatypes.S i)))%Q))
        ((sum_upto J b)
         * (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
Proof.
  intros n J M d b Hn HM Hb.
  apply (lnt_leT'_eq_r
    (sum_upto J (fun j => (b j
                   * sum_upto d (fun i => lnw_wterm n
                                                 (M + Datatypes.S i)))%Q))
    (sum_upto J (fun j => (b j
                   * (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
                      * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q))
    ((sum_upto J b)
     * (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
        * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q).
  - apply qeqT_imp_qeq. apply lnf_sum_scale_r.
  - apply (lnf_tail_transport b
             (fun j => sum_upto d (fun i => lnw_wterm n
                                                   (M + Datatypes.S i)))
             (fun j => (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
                        * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)
             J Hb).
    intros j Hj. apply lnr2_wtail_geo; assumption.
Defined.

(* Numeric pin 1 (named slot instance): the definitional pin of the theta
   slot lna_theta_mod = 4/5 (vm_compute). *)
Theorem lnr2_theta_mod_anchor : QeqT lna_theta_mod (4 # 5)%Q.
Proof. vm_compute. reflexivity. Defined.

(* Numeric pin 2 (half-constant instance): at n = 3, M = 6 = 2n in band,
   the new constant 2^5 * (3/4)^(7-6) = 24, half of the old 2^6 * (3/4) = 48
   (vm_compute). *)
Theorem lnr2_C_quarter_anchor :
  QeqT (24 # 1)%Q (q_pow (2 # 1)%Q 5 * q_pow (3 # 4)%Q 1)%Q.
Proof. vm_compute. reflexivity. Defined.

(* Numeric pin 3 (in-band point): w(3,7) <= 24, the pointwise incarnation
   of the new constant at n = 3, M = 6 in band; the old constant gave 48 at
   the same point, so the update is a pure tightening (vm_compute). *)
Theorem lnr2_wtail3_anchor : QleT' (lnw_wterm 3 7) (24 # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 2. Theta composite limb entering the supply assembly       *)
(*   (named-slot budget plus the upper-limb usage bridge).        *)
(* ============================================================ *)

(* Theta budget at the assembly named slot: 4^n*(7/40)^n <= theta^n with
   theta := lna_theta_mod (= 4/5, definitionally convertible, so closed
   directly by the named-slot budget piece lnt2_theta_budget). *)
Theorem lnr2_theta_budget_rem : forall n : nat,
  QleT' (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n)%Q (q_pow lna_theta_mod n)%Q.
Proof. exact lnt2_theta_budget. Defined.

(* Upper-limb usage bridge: if the line object |A_n * X - B_n| is already
   constrained by the budget face 4^n*(7/40)^n (the real-face supply of the
   L_n * I'_n budget), then the real-layer lift lnr2_const_le of the Q-layer
   budget and real_le_trans assemble the upper limb
   ln2b_line_upper lna_Amod lna_Bmod lna_theta_mod. *)
Theorem lnr2_rem_upper_of_budget :
  (forall n : nat, real_le (ln2b_line lna_Amod lna_Bmod n)
                     (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))) ->
  ln2b_line_upper lna_Amod lna_Bmod lna_theta_mod.
Proof.
  intro Hb. intro n.
  apply (real_le_trans (ln2b_line lna_Amod lna_Bmod n)
          (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))
          (real_const (q_pow lna_theta_mod n))).
  - apply Hb.
  - apply lnr2_const_le. apply lnr2_theta_budget_rem.
Defined.

(* Two-limb assembly hook: the lower limb is carried honestly as a
   premise (the carrier condition clo <= |A*X - B| is not claimed here),
   while the upper limb enters through the theta budget face via the usage
   bridge -- the two-stage assembly of the B side (lna_Bmod filled) of the
   supply type at the theta composite half. *)
Theorem lnr2_supply_rem_theta_hook :
  ln2b_line_lower lna_Amod lna_Bmod lna_clo_mod ->
  (forall n : nat, real_le (ln2b_line lna_Amod lna_Bmod n)
                     (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))) ->
  lna_supply_rem'.
Proof.
  intros Hlo Hb. apply lna_supply_rem'_assemble.
  split; [exact Hlo | apply lnr2_rem_upper_of_budget; exact Hb].
Defined.

(* ============================================================ *)
(* Section 3. Sharp-weight decay vanish engine (the half-constant     *)
(*   carrier of the decay leg of the assembly's honest boundary). *)
(* ============================================================ *)

(* Half-constant geometric modulus: g(n, m) := 2^(n+2) * (3/4)^(Sm - 2n). *)
Definition lnr2_gapbound (n m : nat) : Q :=
  (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S n))
   * q_pow (3 # 4)%Q (Datatypes.S m - 2 * n))%Q.

(* Modulus vanish: QltT 0 eps gives the explicit rate N := 2n + 4*2^(n+2)*den(eps)
   such that for every M >= N the window 2n <= M+1 holds and simultaneously
   2^(n+2)*(3/4)^(SM-2n) < eps.  Chain: g <= 2^(n+2)*3/(E+3) < 2^(n+2)*3/(X+3)
   < eps with E := SM-2n >= X+1, X := 4*2^(n+2)*pd; the cross-multiplication
   3*A*pd < pn*(4*A*pd+3) splits into an inner one-sided inequality and a
   monotone leg pn*(4*A*pd+3) >= 4*A*pd+3 synthesized by hand with
   Z.mul_le_mono_nonneg_r. *)
Theorem lnr2_wgapbound_vanish : forall (n : nat) (eps : Q), QltT 0 eps ->
  sigT (fun N : nat => forall M : nat, NatLe N M ->
    And (NatLe (2 * n) (M + 1))
        (QltT (lnr2_gapbound n M) eps)).
Proof.
  intros n [pn pd] Heps.
  pose proof (QltT_to_Qlt 0%Q (pn # pd) Heps) as Heps0.
  unfold Qlt in Heps0. cbn [Qnum Qden] in Heps0.
  assert (Hpn : (0 < pn)%Z) by lia.
  assert (Hpd : (0 < Z.pos pd)%Z) by apply Pos2Z.is_pos.
  exists (2 * n + (4 * 2 ^ Datatypes.S (Datatypes.S n)
                     * Z.to_nat (Z.pos pd)))%nat.
  intros M Hm.
  pose proof (NatLe_drop _ _ Hm) as HmP.
  assert (HE : (4 * 2 ^ Datatypes.S (Datatypes.S n) * Z.to_nat (Z.pos pd) + 1
                <= Datatypes.S M - 2 * n)%nat) by lia.
  split.
  - apply NatLe_lift. lia.
  - assert (HA1 : (0 < Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)))%Z).
    { apply (proj1 (Nat2Z.inj_lt 0 (2 ^ Datatypes.S (Datatypes.S n)))).
      pose proof (lnt_pow2_ge1 (Datatypes.S (Datatypes.S n))). lia. }
    assert (HApos : QltT 0 ((Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)) # 1)%Q))
      by (apply rx_Qlt_Z1; exact HA1).
    assert (HZK : (Z.of_nat (4 * 2 ^ Datatypes.S (Datatypes.S n)
                             * Z.to_nat (Z.pos pd))
                  = 4 * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)) * Z.pos pd)%Z).
    { rewrite (Nat2Z.inj_mul (4 * 2 ^ Datatypes.S (Datatypes.S n))
                (Z.to_nat (Z.pos pd))).
      rewrite (Z2Nat.id (Z.pos pd)) by lia.
      rewrite (Nat2Z.inj_mul 4 (2 ^ Datatypes.S (Datatypes.S n))). lia. }
    apply Qlt_to_QltT. unfold lnr2_gapbound.
    apply (Qlt_trans _ ((Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)) # 1)%Q
                        * ((3 # 1)%Q / ((Z.of_nat (4 * 2 ^ Datatypes.S
                                              (Datatypes.S n)
                                              * Z.to_nat (Z.pos pd)) + 3) # 1)%Q))%Q).
    + apply (Qle_lt_trans _ ((Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)) # 1)%Q
                             * ((3 # 1)%Q / ((Z.of_nat (Datatypes.S M - 2 * n)
                                                + 3) # 1)%Q))%Q).
      * apply (Qle_trans _ ((Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)) # 1)%Q
                            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
        -- apply lnr_qeq_le. apply qeqT_imp_qeq.
           apply lnr_qeqT_mult_compat_r. apply qeq_imp_qeqT.
           apply lnt_qpow_Zofnat.
        -- apply lnt_Qmult_le_compat_l.
           ++ apply Qlt_le_weak. apply QltT_to_Qlt. exact HApos.
           ++ apply lnr_q34_pow_le3.
      * apply lnr_qmult_lt_compat_l.
        -- apply QltT_to_Qlt. exact HApos.
        -- apply lnr_qdivint_antitone; lia.
    + apply (lnr_q3divz_lt (Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)))
              (Z.of_nat (4 * 2 ^ Datatypes.S (Datatypes.S n)
                         * Z.to_nat (Z.pos pd)) + 3)%Z
              pn pd).
      * exact HA1.
      * lia.
      * exact Hpn.
      * rewrite HZK.
        assert (Hlow : (Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)) * 3 * Z.pos pd
                        < 4 * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n))
                            * Z.pos pd + 3)%Z).
        { assert (Hap : (0 <= Z.of_nat (2 ^ Datatypes.S (Datatypes.S n))
                           * Z.pos pd)%Z)
            by (apply Z.mul_nonneg_nonneg; lia).
          nia. }
        assert (Hmono : (4 * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n))
                           * Z.pos pd + 3
                         <= pn * (4 * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n))
                                    * Z.pos pd + 3))%Z).
        { apply (Z.le_trans (4 * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n))
                              * Z.pos pd + 3)%Z
                  (1 * (4 * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n))
                         * Z.pos pd + 3))%Z
                  (pn * (4 * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n))
                          * Z.pos pd + 3))%Z).
          - rewrite Z.mul_1_l. apply Z.le_refl.
          - apply Z.mul_le_mono_nonneg_r; lia. }
        exact (Z.lt_le_trans _ _ _ Hlow Hmono).
Defined.

(* Sharp-weight decay vanish engine (the Archimedean certificate of the
   w-series tail gap): 1 <= n and QltT 0 eps give N such that for all
   M >= N and all d, sum_{i<d} w(n, M+1+i) < eps -- the composition of the
   half-constant tail gap bound (lnr2_wtail_geo) with the modulus vanish
   (lnr2_wgapbound_vanish), the carried face of the decay leg listed in
   the assembly's honest boundary. *)
Theorem lnr2_wvanish : forall (n : nat) (eps : Q),
  NatLe 1 n -> QltT 0 eps ->
  sigT (fun N : nat => forall (M d : nat), NatLe N M ->
    QltT (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i))) eps).
Proof.
  intros n eps Hn Heps.
  destruct (lnr2_wgapbound_vanish n eps Heps) as [N Hv].
  exists N. intros M d Hm. destruct (Hv M Hm) as [Hwin Hlt].
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ (lnr2_gapbound n M)).
  - apply QleT'_to_Qle. apply lnr2_wtail_geo; assumption.
  - apply QltT_to_Qlt. exact Hlt.
Defined.

(* ============================================================ *)
(* Section 4. Assumption audit and independent extraction             *)
(* ============================================================ *)

Print Assumptions lnr2_const_eq.
Print Assumptions lnr2_const_lt.
Print Assumptions lnr2_const_le.
Print Assumptions lnr2_wgap_geo.
Print Assumptions lnr2_pow2_step.
Print Assumptions lnr2_wgap_geo_legacy.
Print Assumptions lnr2_wtail_geo.
Print Assumptions lnr2_wtail_geo_legacy.
Print Assumptions lnr2_wgap_limb.
Print Assumptions lnr2_theta_mod_anchor.
Print Assumptions lnr2_C_quarter_anchor.
Print Assumptions lnr2_wtail3_anchor.
Print Assumptions lnr2_theta_budget_rem.
Print Assumptions lnr2_rem_upper_of_budget.
Print Assumptions lnr2_supply_rem_theta_hook.
Print Assumptions lnr2_wgapbound_vanish.
Print Assumptions lnr2_wvanish.

From Stdlib Require Import Extraction.
Separate Extraction lnr2_theta_budget_rem lnr2_wgap_geo lnr2_wtail_geo
  lnr2_wgap_limb lnr2_wgapbound_vanish lnr2_wvanish lnr2_const_le
  lnr2_rem_upper_of_budget lnr2_supply_rem_theta_hook.
