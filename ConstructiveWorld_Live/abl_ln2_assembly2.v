(* ========================================================================= *)
(* abl_ln2_assembly2 -- second-stage re-docking assembly of the ln 2        *)
(* irrationality chain: the Beta-weighted carrier family takes over the     *)
(* docking sites of the retired pole-series carrier.                        *)
(* Mission. Pin the carrier-head separation lns_bsum 1 0 vs lnr_psum 1 0    *)
(*            as a computable boolean witness; restate the true-carrier    *)
(*            limbs (packaging positivity, geometric and doubling tail      *)
(*            moduli, six-limb chain core); dock the identity-leg transfer, *)
(*            the supply x reorder bridge and the carrier x line-object    *)
(*            bridge; assemble the conditional whole-chain status with the *)
(*            two residual arguments carried explicitly.                  *)
(* Dependencies. S01_BaseRing S02_CauchyComplete S03_QExp; BeukersLists;   *)
(*            PsQReindex; RealIdentity; Ln2Bridge; abl_ln2_ireal,          *)
(*            abl_ln2_reorder, abl_ln2_reorder_assembly, abl_ln2_assembly; *)
(*            Stdlib QArith/Qabs/Arith/ZArith/Setoid/Extraction/Lia.       *)
(* References. abl_ln2_reorder_assembly / abl_ln2_assembly /               *)
(*            abl_ln2_ireal (carrier, docking, packaging precedents);      *)
(*            Beukers-type rational integral kernels with Pade            *)
(*            approximation for the irrationality of ln 2.                *)
(* Constructivity. All statement faces are Set-carried (Id, sigT, S01.And, *)
(*            QeqT, QltT, QleT', real_eq, real_lt, cauchy); the separation *)
(*            anchor is a computable boolean pin, not a Prop negation;     *)
(*            Prop reasoning (stdlib Qeq/Qle/Qlt steps) stays in proofs.   *)
(*            The single Qed lemma lnb3_qdiv_eq is a pure Prop bridge      *)
(*            (Qeq conclusion); Set-faced lemmas end Defined; vm_compute   *)
(*            appears only at the three concrete numeric pins.             *)
(* Build. rocq c -native-compiler no -q -Q <live root> ""                  *)
(*            abl_ln2_assembly2.v (sandbox directory as workdir).          *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith ZArith.ZArith.
From Stdlib Require Import Setoid Extraction Lia.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import BeukersLists PsQReindex RealIdentity Ln2Bridge.
Require Import abl_ln2_ireal abl_ln2_reorder abl_ln2_reorder_assembly.
Require Import abl_ln2_assembly.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0: carrier-head separation pin (computation witness).               *)
(*                                                                             *)
(* The true carrier head b(1,0) of the weighted series differs from the        *)
(* retired pole-series head u(1,0). QeqT x y pins the Qcompare boolean at      *)
(* true; the Set-carried disequality below pins it at false, computed on       *)
(* the two concrete rational heads.                                            *)
(* ============================================================ *)

Definition qneq_b (a b : Q) : Set :=
  Id (match Qcompare a b with
      | Eq => true
      | _ => false
      end) false.

Theorem lnb3_sep_carrier_pin : qneq_b (lns_bsum 1 0) (lnr_psum 1 0).
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 1: true-carrier limbs (positivity, tail moduli, chain core).        *)
(*                                                                             *)
(* lns_bsum p M is the partial sum of the Beta-binomial weighted series        *)
(* terms lnf_bterm p k; lnt_pterm p k is the corresponding plain-binomial      *)
(* term of the pole series. The tail moduli bound the absolute increments      *)
(* of the partial sums.                                                        *)
(* ============================================================ *)

Definition lnb3_gapb_bound (p M : nat) : Q :=
  (q_pow (2 # 1)%Q (Datatypes.S p) * q_pow (3 # 4)%Q (Datatypes.S M - 2 * p))%Q.
Definition lnb3_gap0_bound (M : nat) : Q :=
  ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q.

(* Strict positivity of the Real packaging: witness eps := (1/2) * b(p,0),
   fed by the head term positivity and the partial-sum monotonicity. *)
Theorem lnb3_Ireal_pack_pos : forall (Cb : forall p : nat, cauchy (lns_bsum p))
    (p : nat), real_lt real_zero (lns_Ibreal Cb p).
Proof.
  intros Cb p.
  assert (Hb0 : Qlt 0 (lnf_bterm p 0)) by (apply QltT_to_Qlt; apply lnf_bterm_pos).
  exists ((1 # 2)%Q * lnf_bterm p 0)%Q.
  split.
  - apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    + apply Qlt_alt. reflexivity.
    + exact Hb0.
  - exists 0%nat. intros k Hk.
    apply NatLe_drop in Hk.
    unfold lns_Ibreal, lnr_Ireal_pack, real_zero. cbn [projT1].
    assert (Ez : lns_bsum p k == (lns_bsum p k - 0)%Q) by ring.
    apply (lnr_qltT_transfer_r _ _ _ Ez).
    apply Qlt_to_QltT.
    apply (Qlt_le_trans ((1 # 2)%Q * lnf_bterm p 0)%Q (lnf_bterm p 0)
                        (lns_bsum p k)).
    + apply lnr_qhalf_lt. exact Hb0.
    + assert (Hhead : Qle (lnf_bterm p 0) (lns_bsum p 0)).
      { apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
        apply Qeq_sym. apply qeqT_imp_qeq. apply lns_bsum_head. }
      apply (Qle_trans (lnf_bterm p 0) (lns_bsum p 0) (lns_bsum p k) Hhead).
      apply QleT'_to_Qle. apply lns_bsum_mono. apply NatLe_lift. lia.
Defined.

(* Cross-multiplication criterion for Q equalities (Prop face):
   0 < b, 0 < d and a*d == c*b give a/b == c/d; both directions go
   through the QleT'-faced division lemma and Qle antisymmetry. *)
Lemma lnb3_qdiv_eq : forall a b c d : Q,
  Qlt 0 b -> Qlt 0 d -> (a * d)%Q == (c * b)%Q ->
  (a * Qinv b)%Q == (c * Qinv d)%Q.
Proof.
  intros a b c d Hb Hd H.
  apply Qle_antisym.
  - apply QleT'_to_Qle. apply lns_qdiv_le.
    + apply Qlt_to_QltT. exact Hb.
    + apply Qlt_to_QltT. exact Hd.
    + exact (qeq_le _ _ (qeq_imp_qeqT _ _ H)).
  - apply QleT'_to_Qle. apply lns_qdiv_le.
    + apply Qlt_to_QltT. exact Hd.
    + apply Qlt_to_QltT. exact Hb.
    + exact (qeq_le _ _ (qeq_imp_qeqT _ _ (Qeq_sym _ _ H))).
Qed.

(* Doubling identity at the p = 0 band: b(0,k) == 2 * u(0,k) for every k
   (bkC(k,0) = 1 and q_fact(0+k+1) = (k+1) * q_fact k reduce both sides
   to one fraction each; the cross-multiplication criterion closes it). *)
Lemma lnb3_bterm0_double : forall k : nat,
  QeqT (lnf_bterm 0 k) ((2 # 1)%Q * lnt_pterm 0 k)%Q.
Proof.
  intro k. apply qeq_imp_qeqT.
  unfold lnf_bterm, lnt_pterm, Qdiv.
  assert (Eb : forall j : nat, bkC j 0 = 1%nat)
    by (intro j; destruct j; reflexivity).
  rewrite Eb.
  assert (Ez1 : Z.of_nat 1 = 1%Z) by reflexivity.
  rewrite Ez1.
  replace (2 * 0 + k + 1) with (Datatypes.S k) by lia.
  replace (0 + k) with k by lia.
  assert (E0 : (q_fact 0)%Q == (1 # 1)%Q) by reflexivity.
  setoid_rewrite E0.
  setoid_rewrite (qeqT_imp_qeq _ _ (q_fact_succ k)).
  (* single-fraction normalization on both sides, then cross-multiply *)
  assert (EL : ((1 # 1)%Q * Qinv (q_pow (2 # 1)%Q k))
               * (((1 # 1)%Q * q_fact k)
                  * Qinv ((Z.of_nat (Datatypes.S k) # 1) * q_fact k))
               == (((1 # 1)%Q * (1 # 1)%Q) * q_fact k)
                  * Qinv (q_pow (2 # 1)%Q k
                          * ((Z.of_nat (Datatypes.S k) # 1) * q_fact k))).
  { setoid_rewrite Qinv_mult_distr. setoid_rewrite Qinv_mult_distr. ring. }
  assert (ER : ((2 # 1)%Q) * (((1 # 1)%Q)
               * Qinv ((Z.of_nat (Datatypes.S k) # 1)
                       * q_pow (2 # 1)%Q (Datatypes.S k)))
               == (((2 # 1)%Q * (1 # 1)%Q))
                  * Qinv ((Z.of_nat (Datatypes.S k) # 1)
                          * q_pow (2 # 1)%Q (Datatypes.S k))).
  { ring. }
  apply (Qeq_trans _ ((((1 # 1)%Q * (1 # 1)%Q) * q_fact k)
                      * Qinv (q_pow (2 # 1)%Q k
                              * ((Z.of_nat (Datatypes.S k) # 1) * q_fact k)))%Q).
  - exact EL.
  - apply (Qeq_trans _ ((((2 # 1)%Q * (1 # 1)%Q))
                        * Qinv ((Z.of_nat (Datatypes.S k) # 1)
                                * q_pow (2 # 1)%Q (Datatypes.S k)))%Q).
    + apply (lnb3_qdiv_eq
               (((1 # 1)%Q * (1 # 1)%Q) * q_fact k)
               (q_pow (2 # 1)%Q k
                * ((Z.of_nat (Datatypes.S k) # 1) * q_fact k))
               (((2 # 1)%Q * (1 # 1)%Q))
               ((Z.of_nat (Datatypes.S k) # 1)
                * q_pow (2 # 1)%Q (Datatypes.S k))).
      * apply Qmult_lt_0_compat.
        -- apply lnt_pow2_pos.
        -- apply Qmult_lt_0_compat.
           ++ apply QltT_to_Qlt. apply rx_Qlt_Z1.
              exact (proj1 (Nat2Z.inj_lt 0 (Datatypes.S k))
                       (Nat.lt_0_succ k)).
           ++ apply QltT_to_Qlt. apply q_fact_pos.
      * apply Qmult_lt_0_compat.
        -- apply QltT_to_Qlt. apply rx_Qlt_Z1.
           exact (proj1 (Nat2Z.inj_lt 0 (Datatypes.S k))
                    (Nat.lt_0_succ k)).
        -- apply lnt_pow2_pos.
      * setoid_rewrite (qeqT_imp_qeq _ _ (q_pow_succ (2 # 1)%Q k)). ring.
    + apply Qeq_sym. exact ER.
Defined.

(* Geometric-band modulus (p >= 1):
   |S_{M+d} - S_M| <= 2^(p+1) * (3/4)^(M+1-2p), via monotonicity, the
   positive-increment reading of Qabs, the range identity and the
   geometric tail bound. *)
Theorem lnb3_bsum_tail_dock : forall (p M d : nat),
  (1 <= p)%nat -> (2 * p <= M + 1)%nat ->
  QleT' (Qabs (lns_bsum p (M + d) - lns_bsum p M)%Q)
        (lnb3_gapb_bound p M).
Proof.
  intros p M d Hp HM.
  assert (Hmono : Qle (lns_bsum p M) (lns_bsum p (M + d))).
  { apply QleT'_to_Qle. apply lns_bsum_mono. apply NatLe_lift. lia. }
  assert (H0 : Qle 0 ((lns_bsum p (M + d) - lns_bsum p M)%Q)).
  { apply (Qle_trans 0%Q ((lns_bsum p M - lns_bsum p M)%Q)
                      ((lns_bsum p (M + d) - lns_bsum p M)%Q)).
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
    - apply (Qplus_le_compat (lns_bsum p M) (lns_bsum p (M + d))
                             (- lns_bsum p M)%Q (- lns_bsum p M)%Q
                             Hmono (Qle_refl ((- lns_bsum p M)%Q))). }
  apply Qle_to_QleT'.
  setoid_rewrite (Qabs_pos (lns_bsum p (M + d) - lns_bsum p M)%Q H0).
  setoid_rewrite (qeqT_imp_qeq _ _ (lns_bsum_range p M d)).
  apply (Qle_trans _ (sum_upto d (fun i : nat => lnf_bterm p (M + Datatypes.S i)))).
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
  - apply QleT'_to_Qle. apply lns_btail_geo.
    + apply NatLe_lift. lia.
    + apply NatLe_lift. lia.
Defined.

(* Doubling-band modulus (p = 0): |S_{M+d} - S_M| <= 8 * u(0,M+1), via the
   doubling identity term by term and the plain-term tail bound. *)
Theorem lnb3_bsum_tail_dock0 : forall (M d : nat),
  QleT' (Qabs (lns_bsum 0 (M + d) - lns_bsum 0 M)%Q)
        (lnb3_gap0_bound M).
Proof.
  intros M d.
  assert (Hmono : Qle (lns_bsum 0 M) (lns_bsum 0 (M + d))).
  { apply QleT'_to_Qle. apply lns_bsum_mono. apply NatLe_lift. lia. }
  assert (H0 : Qle 0 ((lns_bsum 0 (M + d) - lns_bsum 0 M)%Q)).
  { apply (Qle_trans 0%Q ((lns_bsum 0 M - lns_bsum 0 M)%Q)
                      ((lns_bsum 0 (M + d) - lns_bsum 0 M)%Q)).
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. ring.
    - apply (Qplus_le_compat (lns_bsum 0 M) (lns_bsum 0 (M + d))
                             (- lns_bsum 0 M)%Q (- lns_bsum 0 M)%Q
                             Hmono (Qle_refl ((- lns_bsum 0 M)%Q))). }
  assert (Ediff : (lns_bsum 0 (M + d) - lns_bsum 0 M)%Q
                  == sum_upto d (fun i : nat => lnf_bterm 0 (M + Datatypes.S i))).
  { setoid_rewrite (qeqT_imp_qeq _ _ (lns_bsum_range 0 M d)). ring. }
  assert (Edouble : sum_upto d (fun i : nat => lnf_bterm 0 (M + Datatypes.S i))
                    == ((2 # 1)%Q
                        * sum_upto d (fun i : nat => lnt_pterm 0 (M + Datatypes.S i)))%Q).
  { apply (Qeq_trans _ (sum_upto d
                        (fun i : nat => ((2 # 1)%Q * lnt_pterm 0 (M + Datatypes.S i))%Q))).
    - apply qeqT_imp_qeq. apply lnf_sum_ext. intro i.
      exact (lnb3_bterm0_double (M + Datatypes.S i)).
    - apply qeqT_imp_qeq.
      exact (lnf_sum_scale_l d (2 # 1)%Q
               (fun i : nat => lnt_pterm 0 (M + Datatypes.S i))). }
  assert (Ht : Qle (sum_upto d (fun i : nat => lnt_pterm 0 (M + Datatypes.S i)))
                   (((4 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q))
    by (apply QleT'_to_Qle; apply lnt_pterm_tail; lia).
  apply Qle_to_QleT'.
  setoid_rewrite (Qabs_pos (lns_bsum 0 (M + d) - lns_bsum 0 M)%Q H0).
  setoid_rewrite Ediff.
  setoid_rewrite Edouble.
  apply (Qle_trans _ (((2 # 1)%Q * ((4 # 1)%Q * lnt_pterm 0 (Datatypes.S M)))%Q)).
  - apply lnt_Qmult_le_compat_l.
    + apply Qlt_le_weak. apply QltT_to_Qlt. apply rx_Qlt_Z1. lia.
    + exact Ht.
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
    unfold lnb3_gap0_bound. ring.
Defined.

(* Six-limb chain core over the true carrier (Cauchy witness Cb explicit):
   (1)(2) the A/B integer models realize the two coefficient sequences,
   (3) the line objects match pointwise, (4) the true-carrier Real
   packaging is strictly positive, (5)(6) the two absolute-value tail
   moduli hold. *)
Theorem lnb3_supply_chain_core2 : forall (Cb : forall p : nat, cauchy (lns_bsum p)),
  sigT (fun A : nat -> Z =>
    sigT (fun B : nat -> Z =>
      And (forall n : nat, QeqT (lnr_lA n) ((A n) # 1)%Q)
        (And (forall n : nat, QeqT (lnr_lB n) ((B n) # 1)%Q)
          (And (forall n : nat, real_eq (lnr_lineL n) (ln2b_line A B n))
            (And (forall p : nat, real_lt real_zero (lns_Ibreal Cb p))
              (And (forall (p M d : nat),
                      (1 <= p)%nat -> (2 * p <= M + 1)%nat ->
                      QleT' (Qabs (lns_bsum p (M + d) - lns_bsum p M)%Q)
                            (lnb3_gapb_bound p M))
                   (forall (M d : nat),
                      QleT' (Qabs (lns_bsum 0 (M + d) - lns_bsum 0 M)%Q)
                            (lnb3_gap0_bound M)))))))).
Proof.
  intro Cb.
  exists lna_Amod. exists lna_Bmod. split.
  - apply lna_lA_z.
  - split.
    + apply lna_lB_z.
    + split.
      * intro n. apply lna_supply_pair_dock.
      * split.
        -- intro p. apply (lnb3_Ireal_pack_pos Cb).
        -- split.
           ++ intros p M d Hp HM. apply lnb3_bsum_tail_dock; assumption.
           ++ intros M d. apply lnb3_bsum_tail_dock0.
Defined.

(* Numeric anchor 1 (first doubling term): b(0,0) = 1. *)
Theorem lnb3_bterm00_anchor : QeqT (lnf_bterm 0 0) (1 # 1)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Numeric anchor 2 (two-head sum at p = 0): b(0,0) + b(0,1) = 5/4. *)
Theorem lnb3_bsum01_anchor : QeqT (lns_bsum 0 1) (5 # 4)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Anchor instance of the doubling-band modulus at M = 1. *)
Theorem lnb3_dock01_anchor : forall d : nat,
  QleT' (Qabs (lns_bsum 0 (1 + d) - lns_bsum 0 1)%Q) (lnb3_gap0_bound 1).
Proof. intro d. apply lnb3_bsum_tail_dock0. Defined.

(* Anchor instance of the geometric-band modulus at p = M = 1. *)
Theorem lnb3_dock11_anchor : forall d : nat,
  QleT' (Qabs (lns_bsum 1 (1 + d) - lns_bsum 1 1)%Q) (lnb3_gapb_bound 1 1).
Proof. intro d. apply lnb3_bsum_tail_dock; lia. Defined.

(* ============================================================ *)
(* Section 2: docking limbs (identity-leg transfer, bridges).                  *)
(* ============================================================ *)

(* Identity-leg transfer along the true carrier: any interface I that
   reads as the true-carrier packaging inherits the identity leg from it. *)
Theorem lnb3_leg_hook_true : forall (I : ri_Iface)
    (Cb : forall p : nat, cauchy (lns_bsum p)),
  (forall p : nat, real_eq (I p) (lnr_Ireal_pack (lns_bsum p) (Cb p))) ->
  ri_identity_leg (lns_Ibreal Cb) -> ri_identity_leg I.
Proof.
  intros I Cb HI Hleg. exact (lns_identity_leg_bterm_transfer I Cb HI Hleg).
Defined.

(* Supply x reorder bridge: from the supply remainder (a B-side witness
   with lower and upper limbs), the interface reading and the true-carrier
   identity leg, both the interface leg and the supply remainder itself
   are preserved on the assembly face. *)
Theorem lnb3_rem_reorder_bridge : forall (I : ri_Iface)
    (Cb : forall p : nat, cauchy (lns_bsum p)),
  lna_supply_rem' ->
  (forall p : nat, real_eq (I p) (lnr_Ireal_pack (lns_bsum p) (Cb p))) ->
  ri_identity_leg (lns_Ibreal Cb) ->
  And (ri_identity_leg I) lna_supply_rem'.
Proof.
  intros I Cb [B [Hlo Hup]] HI Hleg.
  split.
  - exact (lns_identity_leg_bterm_transfer I Cb HI Hleg).
  - exists B. split; assumption.
Defined.

(* Residual argument 2 (convolution identity): for every level n the
   true-carrier object equals the canonical A-face line object; stated
   here because the bridge below consumes it. *)
Definition lnb3_conv_slot : Set :=
  forall (Cb : forall p : nat, cauchy (lns_bsum p)) (n : nat),
    real_eq (lns_Ibreal Cb n) (ln2b_line lna_Aface lna_Bmod n).

(* Carrier x line-object bridge: given the convolution identity, the
   true-carrier object and the assembled line object coincide as reals. *)
Theorem lnb3_Ibreal_lineL_bridge : forall (Cb : forall p : nat, cauchy (lns_bsum p))
    (n : nat), lnb3_conv_slot -> real_eq (lns_Ibreal Cb n) (lnr_lineL n).
Proof.
  intros Cb n Hconv.
  apply (real_eq_trans (lns_Ibreal Cb n) (ln2b_line lna_Aface lna_Bmod n)
                       (lnr_lineL n)).
  - apply Hconv.
  - apply real_eq_sym. apply lna_supply_pair_dock_face.
Defined.

(* ============================================================ *)
(* Section 3: whole-chain status (conditional assembly).                       *)
(* ============================================================ *)

(* Residual argument 1 (theta upper limb): the supply-type upper bound
   |A_n*X - B_n| <= theta^n at the fixed theta model, stated explicitly. *)
Definition lnb3_theta_slot : Set :=
  ln2b_line_upper lna_Amod lna_Bmod lna_theta_mod.

(* Whole-chain status: from the true-carrier identity leg, the interface
   reading, the two residual arguments and the lower limb, everything
   conditional arrives: the interface leg, both tail moduli, the filled
   supply remainder and the carrier x line-object coincidence. *)
Theorem lnb3_chain_status : forall (Cb : forall p : nat, cauchy (lns_bsum p))
    (I : ri_Iface),
  ri_identity_leg (lns_Ibreal Cb) ->
  (forall p : nat, real_eq (I p) (lnr_Ireal_pack (lns_bsum p) (Cb p))) ->
  lnb3_theta_slot ->
  lnb3_conv_slot ->
  ln2b_line_lower lna_Amod lna_Bmod lna_clo_mod ->
  And (ri_identity_leg I)
    (And (forall (p M d : nat),
            (1 <= p)%nat -> (2 * p <= M + 1)%nat ->
            QleT' (Qabs (lns_bsum p (M + d) - lns_bsum p M)%Q)
                  (lnb3_gapb_bound p M))
      (And (forall (M d : nat),
              QleT' (Qabs (lns_bsum 0 (M + d) - lns_bsum 0 M)%Q)
                    (lnb3_gap0_bound M))
        (And lna_supply_rem'
             (forall n : nat, real_eq (lns_Ibreal Cb n) (lnr_lineL n))))).
Proof.
  intros Cb I Hleg HI Htheta Hconv Hlo.
  split.
  - exact (lns_identity_leg_bterm_transfer I Cb HI Hleg).
  - split.
    + exact lnb3_bsum_tail_dock.
    + split.
      * exact lnb3_bsum_tail_dock0.
      * split.
        -- exact (lna_supply_rem'_assemble (Hlo, Htheta)).
        -- intro n. exact (lnb3_Ibreal_lineL_bridge Cb n Hconv).
Defined.

(* ============================================================ *)
(* Extractable exits (the two tail moduli, computation interface).             *)
(* ============================================================ *)

Separate Extraction lnb3_gapb_bound lnb3_gap0_bound.

(* ============================================================ *)
(* Assumption audit: each output must report Closed under the global context.  *)
(* ============================================================ *)

Print Assumptions lnb3_sep_carrier_pin.
Print Assumptions lnb3_Ireal_pack_pos.
Print Assumptions lnb3_qdiv_eq.
Print Assumptions lnb3_bterm0_double.
Print Assumptions lnb3_bsum_tail_dock.
Print Assumptions lnb3_bsum_tail_dock0.
Print Assumptions lnb3_supply_chain_core2.
Print Assumptions lnb3_bterm00_anchor.
Print Assumptions lnb3_bsum01_anchor.
Print Assumptions lnb3_dock01_anchor.
Print Assumptions lnb3_dock11_anchor.
Print Assumptions lnb3_leg_hook_true.
Print Assumptions lnb3_rem_reorder_bridge.
Print Assumptions lnb3_Ibreal_lineL_bridge.
Print Assumptions lnb3_chain_status.
