(* ===================================================================== *)
(* Module   : abl_ln2_transfer_limb                                      *)
(* Mission. Pointwise-to-sum transfer limb of the ln2 irrationality      *)
(*   chain, over the Q finite-sum container face (sum_upto, the          *)
(*   algebraic carrier of an integral face here). Layer 1: discrete      *)
(*   transfer generics -- pointwise P(k) <= B for all k < M (Set-level   *)
(*   index witness Id (Nat.ltb k M) true) gives sum_{k<M} P <= M*B, with *)
(*   And and sigT max-witness forms. Layer 2: carrier instantiations --  *)
(*   sum_{k<M} w(n,k) <= M*2^n (peak), the baseline u twin, key-band     *)
(*   w(n,m) <= 2^n*(3/4)^(m-2n), window sum_{i<d} w(n,M+1+i) <=          *)
(*   d*2^n*(3/4)^(SM-2n), full container S_{M+d} <= SM*2^n + that tail.  *)
(*   Layer 3: alternating split -- 1 = (1+a)*sum_{j<J}(-a)^j + (-a)^J,   *)
(*   the J-step finite form of 1/(1+t) = 1 - t/(1+t) (zero hypotheses),  *)
(*   its Q-scalar transfer, and numeric anchors.                         *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia/Setoid/Extraction;      *)
(*   S01_BaseRing, S02_CauchyComplete, S03_QExp;                        *)
(*   abl_ln2_tail_bound, abl_ln2_sharp_weight, abl_ln2_theta_upper.     *)
(* References. Beukers 1979 ln2 sharp-weight variant, transfer limb;    *)
(*   the "(7/40)^n pointwise bound to series sum" budget line (AE 3.4)  *)
(*   on its container face; the three sibling pieces of this chain.     *)
(* Constructivity. Statement faces fully Set-carried: NatLe (nat order), *)
(*   Id (Nat.ltb k M) true (strict index face), QleT'/QeqT, And/sigT;    *)
(*   Prop order inputs recast as NatLe witnesses, read via NatLe_drop_le *)
(*   at proof positions only; Qle_to_QleT', QltT_to_Qlt, Qlt_le_weak,    *)
(*   Qmult_le_compat_r at proof positions only; zero axioms, zero        *)
(*   admits, zero classical logic; every named item ends Defined, no     *)
(*   Qed anywhere (the strict-order reflection lives as local proof-body *)
(*   assertions); vm_compute confined to the two numeric pins.           *)
(* Build. r237 fastcheck driver: rocq c -native-compiler no -q -Q <Set Live root> "" <this file>, deps pre-seeded. *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import abl_ln2_tail_bound.
Require Import abl_ln2_sharp_weight.
Require Import abl_ln2_theta_upper.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0. Workpiece tools: Set-level strict index witness,   *)
(* nat counting-scale core, rho-power anti-monotonicity.         *)
(* ============================================================ *)

(* Set-level strict index witness: the boolean identity reflection of   *)
(* k < M (same family as the S01 NatLe carrier, built on Nat.ltb).      *)
Definition lnt3_nlt (k M : nat) : Set := Id (Nat.ltb k M) true.

(** nat counting-scale core (the M*B induction atom of layer 1):
    (S M)#1*B == (M#1)*B + B as a QeqT statement. *)
Lemma lnt3_qscale_succ : forall (M : nat) (B : Q),
  QeqT ((Z.of_nat (Datatypes.S M) # 1) * B)%Q
       (((Z.of_nat M # 1) * B + B)%Q).
Proof.
  intros M B. apply qeq_imp_qeqT.
  assert (Hz : (Z.of_nat (Datatypes.S M) # 1)%Q == ((Z.of_nat M # 1)%Q + 1)%Q).
  { assert (Hn : Z.of_nat (Datatypes.S M) = (Z.of_nat M + 1)%Z) by lia.
    unfold Qeq. cbn [Qnum Qden Qplus Qmult]. rewrite Hn. lia. }
  rewrite Hz. ring.
Defined.

(** rho = 3/4 power anti-monotonicity (0 < rho <= 1 band): NatLe d e
    gives rho^e <= rho^d, via rho^(S e) == rho * rho^e <= 1 * rho^e. *)
Lemma lnt3_rho_pow_anti : forall d e : nat, NatLe d e ->
  QleT' (q_pow (3 # 4)%Q e) (q_pow (3 # 4)%Q d).
Proof.
  intros d e. revert d. induction e as [| e IHe]; intros d Hde.
  - assert (Hd0 : d = 0%nat) by (pose proof (NatLe_drop_le d 0 Hde); lia).
    rewrite Hd0. apply qleT'_refl.
  - destruct (Nat.eq_dec d (Datatypes.S e)) as [Hd | Hd].
    + rewrite Hd. apply qleT'_refl.
    + assert (Hle : (d <= e)%nat)
        by (pose proof (NatLe_drop_le d (Datatypes.S e) Hde); lia).
      apply (qleT'_trans (q_pow (3 # 4)%Q (Datatypes.S e))
              ((3 # 4)%Q * q_pow (3 # 4)%Q e)%Q (q_pow (3 # 4)%Q d)).
      * apply lnt_leT'_eq_l with (x := ((3 # 4)%Q * q_pow (3 # 4)%Q e)%Q).
        -- apply qeq_imp_qeqT. apply Qeq_sym. apply qeqT_imp_qeq.
           apply q_pow_succ.
        -- apply qleT'_refl.
      * apply (qleT'_trans ((3 # 4)%Q * q_pow (3 # 4)%Q e)%Q
                (q_pow (3 # 4)%Q e) (q_pow (3 # 4)%Q d)).
        -- apply lnt_leT'_eq_r with (y := (1 * q_pow (3 # 4)%Q e)%Q).
           ++ apply qeq_imp_qeqT. ring.
           ++ apply Qle_to_QleT'. apply Qmult_le_compat_r.
              ** unfold Qle. cbn [Qnum Qden]. lia.
              ** apply QleT'_to_Qle. apply lnt_pow_pos_le.
        -- apply IHe. apply NatLe_lift. exact Hle.
Defined.

(* ============================================================ *)
(* Section 1. Layer 1: discrete transfer generics (Q face,       *)
(* sigT / And Set carriers).                                     *)
(* ============================================================ *)

(** Generic A (uniform-bound transfer): pointwise P(k) <= B for all
    k < M (Set-level strict index witness) gives sum_{k<M} P <= M*B. *)
Theorem lnt3_sum_bmax : forall (M : nat) (P : nat -> Q) (B : Q),
  (forall k : nat, lnt3_nlt k M -> QleT' (P k) B) ->
  QleT' (sum_upto M P) ((Z.of_nat M # 1) * B)%Q.
Proof.
  intros M P B. induction M as [| M IH]; intros Hpt.
  - apply lnt_leT'_eq_r with (y := 0%Q).
    + apply qeq_imp_qeqT. cbn [Z.of_nat]. ring.
    + cbn [sum_upto]. apply qleT'_refl.
  - cbn [sum_upto].
    apply (qleT'_trans (sum_upto M P + P M)%Q
            ((Z.of_nat M # 1) * B + B)%Q
            ((Z.of_nat (Datatypes.S M) # 1) * B)%Q).
    + apply qleT'_plus_compat.
      * apply IH. intros k Hk. apply Hpt.
        unfold lnt3_nlt.
        destruct (Nat.ltb k (Datatypes.S M)) eqn:E2.
        -- apply id_refl.
        -- exfalso.
           assert (Hk1 : (k < M)%nat).
           { destruct (Nat.ltb k M) eqn:E1.
             - exact (proj1 (Nat.ltb_lt k M) E1).
             - unfold lnt3_nlt in Hk. rewrite E1 in Hk. inversion Hk. }
           apply (proj1 (Nat.ltb_ge k (Datatypes.S M))) in E2. lia.
      * apply Hpt.
        unfold lnt3_nlt.
        destruct (Nat.ltb M (Datatypes.S M)) eqn:E3.
        -- apply id_refl.
        -- exfalso.
           apply (proj1 (Nat.ltb_ge M (Datatypes.S M))) in E3. lia.
    + apply qeq_leT'. apply lnt_QeqT_sym. apply lnt3_qscale_succ.
Defined.

(** Generic B (max witness, And form): the maximum is given by a witness
    index m0 < M together with the pointwise transfer function (a Set
    product carrier, no Prop existence) gives sum_{k<M} P <= M*P(m0). *)
Theorem lnt3_sum_bmax_wit : forall (M : nat) (P : nat -> Q) (m0 : nat),
  And (lnt3_nlt m0 M)
      (forall k : nat, lnt3_nlt k M -> QleT' (P k) (P m0)) ->
  QleT' (sum_upto M P) ((Z.of_nat M # 1) * P m0)%Q.
Proof.
  intros M P m0 H. destruct H as [Hm0 Hpt].
  apply lnt3_sum_bmax. intros k Hk. apply Hpt. exact Hk.
Defined.

(** Generic B' (sigT witness form): the constructive carrier of
    "sum P <= M*max P" -- the maximum is supplied as a sigT witness
    (the index m0 and the pointwise transfer function), and the
    conclusion is itself a sigT witness (bound B := P(m0)). *)
Theorem lnt3_sum_bmax_sig : forall (M : nat) (P : nat -> Q),
  sigT (fun m0 : nat =>
          And (lnt3_nlt m0 M)
              (forall k : nat, lnt3_nlt k M -> QleT' (P k) (P m0))) ->
  sigT (fun B : Q => QleT' (sum_upto M P) ((Z.of_nat M # 1) * B)%Q).
Proof.
  intros M P H. destruct H as [m0 Hm]. destruct Hm as [Hm0 Hpt].
  exists (P m0). apply lnt3_sum_bmax_wit. split.
  - exact Hm0.
  - exact Hpt.
Defined.

(* ============================================================ *)
(* Section 2. Layer 2: lnw / lnt carrier instantiations          *)
(* (sharp-weight pointwise band into sum band).                  *)
(* ============================================================ *)

(** Instantiation 1 (sharp-weight partial-sum container bound):
    NatLe 1 n gives sum_{k<M} w(n,k) <= M*2^n, the direct transfer of
    the pointwise peak bound through the layer-1 generic. *)
Theorem lnt3_wsum_peak : forall (n M : nat), NatLe 1 n ->
  QleT' (sum_upto M (lnw_wterm n))
        ((Z.of_nat M # 1) * q_pow (2 # 1)%Q n)%Q.
Proof.
  intros n M Hn. apply lnt3_sum_bmax. intros k Hk.
  apply lnw_wterm_peak. exact Hn.
Defined.

(** Instantiation 2 (baseline u carrier, same shape):
    NatLe 1 n gives sum_{k<M} u(n,k) <= M*2^(n-1). *)
Theorem lnt3_usum_peak : forall (n M : nat), NatLe 1 n ->
  QleT' (sum_upto M (lnt_pterm n))
        ((Z.of_nat M # 1) * q_pow (2 # 1)%Q (n - 1))%Q.
Proof.
  intros n M Hn. apply lnt3_sum_bmax. intros k Hk.
  apply lnt_pterm_peak. exact Hn.
Defined.

(** Instantiation 3 (key-band pointwise end form): NatLe 1 n and
    NatLe (2*n) m give w(n,m) <= 2^n * rho^(m-2n) -- pure pointwise
    face: the peak tier at 2n composed with the pure geometric key-band
    rate, the pointwise premise of the window transfer. *)
Theorem lnt3_wpt_band : forall (n m : nat), NatLe 1 n -> NatLe (2 * n) m ->
  QleT' (lnw_wterm n m)
        (q_pow (2 # 1)%Q n * q_pow (3 # 4)%Q (m - 2 * n))%Q.
Proof.
  intros n m Hn Hm.
  assert (HmP : (2 * n <= m)%nat) by (apply NatLe_drop_le; exact Hm).
  assert (Hkey : NatLe (2 * n * (2 * n + 2)) ((2 * n + 1) * (2 * n + 5)))
    by (apply (lnt2_key_of_ge n (2 * n)); apply NatLe_refl).
  pose proof (lnt2_wterm_pow_pure n (2 * n) (m - 2 * n) Hkey) as Hp.
  replace (2 * n + (m - 2 * n)) with m in Hp by lia.
  apply (qleT'_trans (lnw_wterm n m)
          (lnw_wterm n (2 * n) * q_pow (3 # 4)%Q (m - 2 * n))%Q
          (q_pow (2 # 1)%Q n * q_pow (3 # 4)%Q (m - 2 * n))%Q).
  - exact Hp.
  - apply (qleT'_mult_compat_r (lnw_wterm n (2 * n)) (q_pow (2 # 1)%Q n)
             (q_pow (3 # 4)%Q (m - 2 * n)) (lnt_pow_pos_le (m - 2 * n))).
    apply lnw_wterm_peak. exact Hn.
Defined.

(** Instantiation 4 (window sum, the M*B form landed): NatLe 1 n and
    NatLe (2*n) (M+1) give sum_{i<d} w(n,M+1+i) <= d*2^n*rho^(SM-2n) --
    the explicit-count d transfer of the pointwise tail band (a distinct
    transfer face from the geometric tail form 4*w(n,M+1)). *)
Theorem lnt3_wtail_window : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
        ((Z.of_nat d # 1)
           * (q_pow (2 # 1)%Q n * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)))%Q.
Proof.
  intros n M d Hn HM.
  assert (HMP : (2 * n <= M + 1)%nat) by (apply NatLe_drop_le; exact HM).
  apply lnt3_sum_bmax. intros i Hi.
  assert (Hp2 : QleT' 0 (q_pow (2 # 1)%Q n)).
  { apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
    apply lnt_pow2_pos. }
  apply (qleT'_trans (lnw_wterm n (M + Datatypes.S i))
          (q_pow (2 # 1)%Q n * q_pow (3 # 4)%Q (M + Datatypes.S i - 2 * n))%Q
          (q_pow (2 # 1)%Q n * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
  - apply lnt3_wpt_band; [exact Hn | apply NatLe_lift; lia].
  - apply (qleT'_mult_compat_l
             (q_pow (3 # 4)%Q (M + Datatypes.S i - 2 * n))
             (q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))
             (q_pow (2 # 1)%Q n) Hp2).
    apply lnt3_rho_pow_anti. apply NatLe_lift. lia.
Defined.

(** Instantiation 5 (layer-2 main theorem, full container transfer):
    NatLe 1 n and NatLe (2*n) (M+1) give S_{M+d} := sum_{k<=M+d} w(n,k)
    <= SM*2^n + d*2^n*rho^(SM-2n) -- the explicit composition of the
    head window (peak transfer) and the tail window (key-band transfer),
    complementary to the relative additive gap form of the chain. *)
Theorem lnt3_wsum_band_total : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto (Datatypes.S (M + d)) (lnw_wterm n))
        ((Z.of_nat (Datatypes.S M) # 1) * q_pow (2 # 1)%Q n
         + (Z.of_nat d # 1)
             * (q_pow (2 # 1)%Q n * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)))%Q.
Proof.
  intros n M d Hn HM.
  apply (lnt_leT'_eq_l
    (sum_upto (Datatypes.S M) (lnw_wterm n)
       + sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))%Q
    (sum_upto (Datatypes.S (M + d)) (lnw_wterm n))
    ((Z.of_nat (Datatypes.S M) # 1) * q_pow (2 # 1)%Q n
     + (Z.of_nat d # 1)
         * (q_pow (2 # 1)%Q n * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n)))%Q).
  - apply lnt_QeqT_sym. apply lnt_sum_range.
  - apply qleT'_plus_compat.
    + apply lnt3_wsum_peak. exact Hn.
    + exact (lnt3_wtail_window n M d Hn HM).
Defined.

(** Numeric anchor (window-sum instance): n = 2, M = 5, d = 3 (band
    2n = 4 <= M+1 = 6 holds): sum_{i<3} w(2,6+i) <= 3*4*(9/16) = 27/4. *)
Theorem lnt3_anchor_wtail : QleT'
  (sum_upto 3 (fun i : nat => lnw_wterm 2 (5 + Datatypes.S i)))
  ((Z.of_nat 3 # 1) * (q_pow (2 # 1)%Q 2 * q_pow (3 # 4)%Q (6 - 4)))%Q.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 3. Layer 3: alternating split limb (remainder closing): *)
(* the container form of the 1/(1+t) = 1 - t/(1+t) recursion.    *)
(* ============================================================ *)

(** Core (alternating geometric split identity, zero hypotheses):
    1 == (1+a) * sum_{j<J} (-a)^j + (-a)^J -- the J-step finite
    container form of the alternating split recursion (an exact
    algebraic identity: no limits, no integration objects, and the
    discrete faithfulness is the identity itself). *)
Theorem lnt3_asplit_geo : forall (J : nat) (a : Q),
  QeqT 1%Q (((1 + a) * sum_upto J (fun j : nat => q_pow (Qopp a) j)
              + q_pow (Qopp a) J)%Q).
Proof.
  intros J a. induction J as [| J IHJ].
  - apply qeq_imp_qeqT. cbn [sum_upto q_pow]. ring.
  - cbn [sum_upto]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (Qopp a) J)).
    pose proof (qeqT_imp_qeq _ _ IHJ) as Heq.
    apply Qeq_trans with
      (y := ((1 + a) * sum_upto J (fun j : nat => q_pow (Qopp a) j)
              + q_pow (Qopp a) J)%Q).
    + exact Heq.
    + ring.
Defined.

(** Scalar transfer form: c == (1+a) * sum_{j<J} c*(-a)^j + c*(-a)^J --
    the split identity transferred along a Q scalar c (the linearity
    use point of the sum container). *)
Theorem lnt3_asplit_scaled : forall (J : nat) (a c : Q),
  QeqT c%Q (((1 + a) * sum_upto J (fun j : nat => c * q_pow (Qopp a) j)
              + c * q_pow (Qopp a) J)%Q).
Proof.
  intros J a c. induction J as [| J IHJ].
  - apply qeq_imp_qeqT. cbn [sum_upto q_pow]. ring.
  - cbn [sum_upto]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (Qopp a) J)).
    pose proof (qeqT_imp_qeq _ _ IHJ) as Heq.
    apply Qeq_trans with
      (y := ((1 + a) * sum_upto J (fun j : nat => c * q_pow (Qopp a) j)
              + c * q_pow (Qopp a) J)%Q).
    + exact Heq.
    + ring.
Defined.

(** Numeric anchor (split instance): J = 3, a = 1/2: 1 == (3/2)*(1 -
    1/2 + 1/4) + (-1/8) = 9/8 - 1/8. *)
Theorem lnt3_asplit_anchor :
  QeqT 1%Q (((1 + (1 # 2)%Q)
             * sum_upto 3 (fun j : nat => q_pow (Qopp (1 # 2)%Q) j)
             + q_pow (Qopp (1 # 2)%Q) 3)%Q).
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 4. Assumption audit and independent extraction.       *)
(* ============================================================ *)

Print Assumptions lnt3_nlt.
Print Assumptions lnt3_qscale_succ.
Print Assumptions lnt3_rho_pow_anti.
Print Assumptions lnt3_sum_bmax.
Print Assumptions lnt3_sum_bmax_wit.
Print Assumptions lnt3_sum_bmax_sig.
Print Assumptions lnt3_wsum_peak.
Print Assumptions lnt3_usum_peak.
Print Assumptions lnt3_wpt_band.
Print Assumptions lnt3_wtail_window.
Print Assumptions lnt3_wsum_band_total.
Print Assumptions lnt3_anchor_wtail.
Print Assumptions lnt3_asplit_geo.
Print Assumptions lnt3_asplit_scaled.
Print Assumptions lnt3_asplit_anchor.

From Stdlib Require Import Extraction.
Separate Extraction lnt3_nlt lnt3_qscale_succ lnt3_rho_pow_anti
  lnt3_sum_bmax lnt3_sum_bmax_wit lnt3_sum_bmax_sig lnt3_wsum_peak
  lnt3_usum_peak lnt3_wpt_band lnt3_wtail_window lnt3_wsum_band_total
  lnt3_anchor_wtail lnt3_asplit_geo lnt3_asplit_scaled lnt3_asplit_anchor.
