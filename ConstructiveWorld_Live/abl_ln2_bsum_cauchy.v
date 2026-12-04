(* ===================================================================== *)
(* Module   : abl_ln2_bsum_cauchy                                        *)
(* Mission. Explicit Cauchy witness for the Beta-weighted ln 2 carrier:  *)
(*   the partial sums lns_bsum p M = sum_{k<S M} lnf_bterm p k satisfy   *)
(*   the Cauchy criterion. Tier p = 0: the shape identity lnf_bterm      *)
(*   0 k = 2*u(0,k) with the Archimedean rate 8*den(eps); tier p >= 1:   *)
(*   the power-of-two bridge 4*u(n,k) <= 2^(n+1)/(k+1) with the rate     *)
(*   2p + 2^(p+1)*den(eps). The witness packs the carrier into a Real    *)
(*   (sigT over cauchy) and transfers the identity leg along real_eq.    *)
(* Dependencies. S01_BaseRing (NatLe); S02_CauchyComplete (QeqT/QleT'/   *)
(*   QltT, cauchy, Real, real_eq); S03_QExp (sum_upto, q_pow);           *)
(*   BeukersLists (bkC); BeukersVariant; PsQReindex; RealIdentity;       *)
(*   abl_ln2_tail_bound (lnt_pterm, tail/bkC/pow/inverse/sum faces);     *)
(*   abl_ln2_ireal (order toolkit, lnr_Ireal_pack); abl_ln2_reorder      *)
(*   (lnf_bterm); abl_ln2_reorder_assembly (lns_bsum, range/mono/tail/   *)
(*   factorial/cross-multiplication faces, identity-leg transfer);       *)
(*   Stdlib QArith/Qabs/ZArith/Arith.Factorial/Lia/Extraction.           *)
(* References. Cauchy criterion for rational sequences; k!/(k+1)! =      *)
(*   1/(k+1); 2^{-k} = 2/2^{k+1}; bkC(n+k,n) <= 2^(n+k) gives            *)
(*   4*bkC(n+k,n) <= 2^(n+1)*2^(k+1).                                    *)
(* Constructivity. statement faces all Set-carried (QeqT/QleT'/QltT      *)
(*   leaves, NatLe hypotheses, sigT over nat with NatLe windows), zero   *)
(*   Prop statements; the Real carrier embeds sigT over the Set face     *)
(*   cauchy with zero Prop components (Prop-level Q-order reasoning is   *)
(*   confined to proof bodies); all closures Defined, no Qed;            *)
(*   vm_compute only on the numeric pins; extraction covers lnb2_N and   *)
(*   lnb2_Ireal; zero axioms, zero admits, zero classical logic.         *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                *)
(*   abl_ln2_bsum_cauchy.v (dependencies pre-compiled in the tree).      *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith.
From Stdlib Require Import Arith.Factorial ZArith.ZArith Lia Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import BeukersLists BeukersVariant PsQReindex RealIdentity.
Require Import abl_ln2_tail_bound abl_ln2_ireal abl_ln2_reorder.
Require Import abl_ln2_reorder_assembly.

Open Scope nat_scope.

(* ============================================================ *)
(* Section A: the explicit rate formula.                        *)
(* ============================================================ *)

(* The denominator of a positive fraction is at least 1 (Set face). *)
Lemma lnb2_den_ge1 : forall pd : positive, NatLe 1 (Z.to_nat (Z.pos pd)).
Proof.
  intro pd. apply NatLe_lift.
  assert (Hpd : (0 < Z.pos pd)%Z) by apply Pos2Z.is_pos.
  assert (H : (0 < Z.to_nat (Z.pos pd))%nat).
  { apply (proj1 (Z2Nat.inj_lt 0 (Z.pos pd) ltac:(lia) ltac:(lia))). exact Hpd. }
  lia.
Defined.

(* The rate formula: tier p = 0 gives N = 8*den(eps); tier p >= 1 gives
   N = 2p + 2^(p+1)*den(eps) (the 2p summand guards the window 2p <= K+4
   of the additive modulus). *)
Definition lnb2_N (p : nat) (eps : Q) : nat :=
  match p with
  | 0 => 8 * Z.to_nat (Z.pos (Qden eps))
  | Datatypes.S p' =>
      2 * Datatypes.S p'
        + 2 ^ Datatypes.S (Datatypes.S p') * Z.to_nat (Z.pos (Qden eps))
  end.

(* The 2p guard: 1 <= p gives 2*p <= N(p,eps). *)
Lemma lnb2_N_ge2p : forall (p : nat) (eps : Q),
  NatLe 1 p -> NatLe (2 * p) (lnb2_N p eps).
Proof.
  intros p eps Hp. pose proof (NatLe_drop _ _ Hp) as HpP.
  destruct p as [| p']; [lia |].
  destruct eps as [pn pd].
  pose proof (NatLe_drop _ _ (lnb2_den_ge1 pd)) as Hpd1.
  apply NatLe_lift. unfold lnb2_N. cbn [Qden]. lia.
Defined.

(* ============================================================ *)
(* Section B: the decidable cross-multiplication criterion for  *)
(* Q inverses (Qinv is not normalized; the cancellation runs    *)
(* through the tail-bound inverse lemma).                       *)
(* ============================================================ *)

Lemma lnb2_qfrac_eq : forall a b c d : Q,
  QltT 0 b -> QltT 0 d -> QeqT (a * d) (c * b) ->
  QeqT (a * Qinv b) (c * Qinv d).
Proof.
  intros a b c d Hb Hd H.
  pose proof (QltT_to_Qlt 0%Q b Hb) as HbQ.
  pose proof (QltT_to_Qlt 0%Q d Hd) as HdQ.
  pose proof (qeqT_imp_qeq _ _ H) as HQ.
  apply qeq_imp_qeqT.
  assert (Hb0 : ~ (b == 0%Q)).
  { intro Hz. symmetry in Hz. apply (Qlt_not_eq 0%Q b HbQ). exact Hz. }
  assert (Hd0 : ~ (d == 0%Q)).
  { intro Hz. symmetry in Hz. apply (Qlt_not_eq 0%Q d HdQ). exact Hz. }
  assert (Eb : (Qinv b * b)%Q == 1%Q)
    by (apply qeqT_imp_qeq; apply lnt_qinv_mul_cancel; exact Hb).
  assert (Ed : (Qinv d * d)%Q == 1%Q)
    by (apply qeqT_imp_qeq; apply lnt_qinv_mul_cancel; exact Hd).
  assert (Ed' : (d * Qinv d)%Q == 1%Q).
  { rewrite (Qmult_comm d (Qinv d)). exact Ed. }
  assert (EbT : QltT 0 (b * d)%Q).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat; assumption. }
  assert (Ebd : (Qinv (b * d) * (b * d))%Q == 1%Q)
    by (apply qeqT_imp_qeq; apply lnt_qinv_mul_cancel; exact EbT).
  assert (E1 : ((a * Qinv b) * (b * d))%Q == (a * d)%Q).
  { apply (Qeq_trans _ ((a * d) * (Qinv b * b))%Q).
    - ring.
    - rewrite Eb. ring. }
  assert (E2 : ((c * Qinv d) * (b * d))%Q == (c * b)%Q).
  { apply (Qeq_trans _ ((c * b) * (Qinv d * d))%Q).
    - ring.
    - rewrite Ed. ring. }
  assert (Ec : ((a * Qinv b) * (b * d))%Q == ((c * Qinv d) * (b * d))%Q)
    by (rewrite E1, E2; exact HQ).
  assert (EM : ((b * d) * Qinv (b * d))%Q == 1%Q).
  { rewrite (Qmult_comm (b * d) (Qinv (b * d))). exact Ebd. }
  apply (Qeq_trans _ (((a * Qinv b) * (b * d)) * Qinv (b * d))%Q).
  - apply (Qeq_trans _ ((a * Qinv b) * ((b * d) * Qinv (b * d)))%Q).
    + rewrite EM. symmetry. apply Qmult_1_r.
    + ring.
  - apply (Qeq_trans _ (((c * Qinv d) * (b * d)) * Qinv (b * d))%Q).
    + rewrite Ec. reflexivity.
    + apply (Qeq_trans _ ((c * Qinv d) * ((b * d) * Qinv (b * d)))%Q).
      * ring.
      * rewrite EM. apply Qmult_1_r.
Defined.

(* ============================================================ *)
(* Section C: the tier p = 0 shape identity.                    *)
(* ============================================================ *)

(* Factorial fraction: k!/(k+1)! = 1/(k+1). *)
Lemma lnb2_fact_frac : forall k : nat,
  QeqT ((q_fact 0 * q_fact (0 + k)) * Qinv (q_fact (2 * 0 + k + 1)))%Q
       (((1 # 1)%Q * Qinv ((Z.of_nat (Datatypes.S k) # 1)%Q))%Q).
Proof.
  intro k. apply qeq_imp_qeqT.
  assert (Ek : 0 + k = k) by reflexivity. rewrite Ek.
  rewrite (qeqT_imp_qeq _ _ (lns_qfact_Zofnat 0)).
  rewrite (qeqT_imp_qeq _ _ (lns_qfact_Zofnat k)).
  rewrite (qeqT_imp_qeq _ _ (lns_qfact_Zofnat (2 * 0 + k + 1))).
  assert (Ef : fact (2 * 0 + k + 1) = Datatypes.S k * fact k).
  { replace (2 * 0 + k + 1) with (Datatypes.S k) by lia. reflexivity. }
  rewrite Ef, Nat2Z.inj_mul.
  assert (Ef0 : fact 0 = 1%nat) by reflexivity. rewrite Ef0.
  change (Z.of_nat 1) with 1%Z.
  apply qeqT_imp_qeq. apply lnb2_qfrac_eq.
  - apply rx_Qlt_Z1.
    assert (H1 : (0 < Z.of_nat (Datatypes.S k))%Z)
      by (apply (proj1 (Nat2Z.inj_lt 0 (Datatypes.S k))); lia).
    assert (H2 : (0 < Z.of_nat (fact k))%Z)
      by (apply (proj1 (Nat2Z.inj_lt 0 (fact k))); apply lt_O_fact).
    nia.
  - apply rx_Qlt_Z1. lia.
  - apply qeq_imp_qeqT.
    unfold Qeq, Qmult. cbn [Qnum Qden Qmult Pos.mul].
    rewrite ?Z.mul_1_r, ?Pos.mul_1_r. ring.
Defined.

(* Power-of-two fraction: 2^{-k} = 2/2^{k+1}. *)
Lemma lnb2_pow2_frac : forall k : nat,
  QeqT (Qinv (q_pow (2 # 1)%Q k))
       (((2 # 1)%Q * Qinv (q_pow (2 # 1)%Q (Datatypes.S k)))%Q).
Proof.
  intro k. apply qeq_imp_qeqT.
  apply (Qeq_trans _ ((1 # 1)%Q * Qinv (q_pow (2 # 1)%Q k))%Q).
  - rewrite Qmult_1_l. reflexivity.
  - apply qeqT_imp_qeq.
    apply (lnb2_qfrac_eq (1 # 1)%Q (q_pow (2 # 1)%Q k) (2 # 1)%Q
                         (q_pow (2 # 1)%Q (Datatypes.S k))).
    + apply lnt_pow2_pos.
    + apply lnt_pow2_pos.
    + apply qeq_imp_qeqT. rewrite Qmult_1_l.
      apply qeqT_imp_qeq. apply q_pow_succ.
Defined.

(* The tier p = 0 shape reading: lnf_bterm 0 k = 2*u(0,k). *)
Lemma lnb2_b0_eq : forall k : nat,
  QeqT (lnf_bterm 0 k) ((2 # 1)%Q * lnt_pterm 0 k)%Q.
Proof.
  intro k. apply qeq_imp_qeqT.
  unfold lnf_bterm, lnt_pterm, Qdiv.
  pose proof (qeqT_imp_qeq _ _ (lnb2_fact_frac k)) as F1.
  pose proof (qeqT_imp_qeq _ _ (lnb2_pow2_frac k)) as F2.
  rewrite F1, F2.
  assert (Eb : bkC (0 + k) 0 = 1%nat).
  { replace (0 + k) with k by lia. destruct k as [| k']; reflexivity. }
  rewrite Eb.
  rewrite (Qinv_mult_distr ((Z.of_nat (Datatypes.S k) # 1)%Q)
                           (q_pow (2 # 1)%Q (Datatypes.S k))).
  ring.
Defined.

(* ============================================================ *)
(* Section D: additive moduli of the carrier partial sums.      *)
(* ============================================================ *)

(* Tier p = 0: S_(M+d) - S_M <= 8*u(0,S M). *)
Lemma lnb2_gap_mod0 : forall M d : nat,
  QleT' (lns_bsum 0 (M + d) - lns_bsum 0 M)%Q
        ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q.
Proof.
  intros M d. apply Qle_to_QleT'.
  pose proof (qeqT_imp_qeq _ _ (lns_bsum_range 0 M d)) as Hr.
  rewrite Qplus_comm in Hr.
  apply (Qle_trans _ (lns_bsum 0 M
                      + ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q
                      - lns_bsum 0 M)%Q).
  - apply (Qplus_le_compat (lns_bsum 0 (M + d))
                           (lns_bsum 0 M
                            + ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q)
                           (- lns_bsum 0 M) (- lns_bsum 0 M)).
    + apply (Qle_trans _ (sum_upto d (fun i : nat => lnf_bterm 0 (M + Datatypes.S i))
                          + lns_bsum 0 M)%Q).
      * apply lnr_qeq_le. exact Hr.
      * apply (Qle_trans _ (((8 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q
                            + lns_bsum 0 M)%Q).
        -- apply (Qplus_le_compat
                    (sum_upto d (fun i : nat => lnf_bterm 0 (M + Datatypes.S i)))
                    ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q
                    (lns_bsum 0 M) (lns_bsum 0 M)).
           ++ apply (Qle_trans _ (sum_upto d (fun i : nat =>
                                          (2 # 1)%Q * lnt_pterm 0 (M + Datatypes.S i)))%Q).
              ** apply QleT'_to_Qle. apply lnt_sum_le.
                 intros i Hi. apply qeq_le. apply lnb2_b0_eq.
              ** apply (Qle_trans _ ((2 # 1)%Q
                                     * sum_upto d (fun i : nat =>
                                                   lnt_pterm 0 (M + Datatypes.S i)))%Q).
                 --- apply lnr_qeq_le. apply qeqT_imp_qeq. apply lnt_sum_scale.
                 --- apply QleT'_to_Qle.
                     apply (lnt_leT'_eq_r _
                              ((2 # 1)%Q
                               * ((4 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q)%Q
                              ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q).
                     +++ apply qeq_imp_qeqT. ring.
                     +++ apply (qleT'_mult_compat_l
                                  (sum_upto d (fun i : nat =>
                                                lnt_pterm 0 (M + Datatypes.S i)))%Q
                                  ((4 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q
                                  (2 # 1)%Q).
                        ---- apply qltT_leT'. apply rx_Qlt_Z1. lia.
                        ---- exact (lnt_pterm_tail 0 M d
                                      (NatLe_lift (2 * 0) (M + 4) ltac:(lia))).
           ++ apply Qle_refl.
        -- apply lnr_qeq_le. ring.
    + apply Qle_refl.
  - apply lnr_qeq_le. ring.
Defined.

(* Tier p >= 1: S_(M+d) - S_M <= 4*u(n,S M) (window 2n <= M+4). *)
Lemma lnb2_gap_mod4 : forall n M d : nat,
  NatLe 1 n -> NatLe (2 * n) (M + 4) ->
  QleT' (lns_bsum n (M + d) - lns_bsum n M)%Q
        ((4 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q.
Proof.
  intros n M d Hn HM. apply Qle_to_QleT'.
  pose proof (qeqT_imp_qeq _ _ (lns_bsum_range n M d)) as Hr.
  rewrite Qplus_comm in Hr.
  apply (Qle_trans _ (lns_bsum n M
                      + ((4 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q
                      - lns_bsum n M)%Q).
  - apply (Qplus_le_compat (lns_bsum n (M + d))
                           (lns_bsum n M
                            + ((4 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q)
                           (- lns_bsum n M) (- lns_bsum n M)).
    + apply (Qle_trans _ (sum_upto d (fun i : nat => lnf_bterm n (M + Datatypes.S i))
                          + lns_bsum n M)%Q).
      * apply lnr_qeq_le. exact Hr.
      * apply (Qle_trans _ (((4 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q
                            + lns_bsum n M)%Q).
        -- apply (Qplus_le_compat
                    (sum_upto d (fun i : nat => lnf_bterm n (M + Datatypes.S i)))
                    ((4 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q
                    (lns_bsum n M) (lns_bsum n M)).
           ++ apply QleT'_to_Qle. apply lns_btail_pterm4; assumption.
           ++ apply Qle_refl.
        -- apply lnr_qeq_le. ring.
    + apply Qle_refl.
  - apply lnr_qeq_le. ring.
Defined.

(* ============================================================ *)
(* Section E: the polynomial power-of-two bridge.               *)
(* ============================================================ *)

(* 4*u(n,k) <= 2^(n+1)/(k+1) for 1 <= n and every k: the binomial
   bound bkC(n+k,n) <= 2^(n+k) multiplied by 4 gives
   4*bkC(n+k,n) <= 2^(n+1)*2^(k+1), and the cross-multiplication
   criterion reads it off without any window on k. *)
Theorem lnb2_pterm4_le : forall n k : nat,
  NatLe 1 n ->
  QleT' ((4 # 1)%Q * lnt_pterm n k)%Q
        ((Z.of_nat (2 ^ Datatypes.S n) # 1)%Q
         * Qinv ((Z.of_nat (Datatypes.S k) # 1)%Q))%Q.
Proof.
  intros n k Hn. pose proof (NatLe_drop _ _ Hn) as HnP.
  apply Qle_to_QleT'.
  apply (Qle_trans _ (((4 # 1)%Q * (Z.of_nat (bkC (n + k) n) # 1))%Q
                      * Qinv ((Z.of_nat (Datatypes.S k) # 1)
                              * (Z.of_nat (2 ^ Datatypes.S k) # 1)))%Q).
  - apply lnr_qeq_le.
    unfold lnt_pterm, Qdiv.
    rewrite (qeqT_imp_qeq _ _ (lnt_qpow_Zofnat (Datatypes.S k))).
    ring.
  - apply QleT'_to_Qle.
    apply (lns_qdiv_le
            (((4 # 1)%Q * (Z.of_nat (bkC (n + k) n) # 1))%Q)
            ((Z.of_nat (Datatypes.S k) # 1)%Q
             * (Z.of_nat (2 ^ Datatypes.S k) # 1)%Q)%Q
            (Z.of_nat (2 ^ Datatypes.S n) # 1)%Q
            (Z.of_nat (Datatypes.S k) # 1)%Q).
    + apply Qlt_to_QltT. apply Qmult_lt_0_compat.
      * apply QltT_to_Qlt. apply rx_Qlt_Z1. lia.
      * apply QltT_to_Qlt. apply rx_Qlt_Z1.
        apply (proj1 (Nat2Z.inj_lt 0 (2 ^ Datatypes.S k))).
        pose proof (NatLe_drop _ _ (lnt_pow2_ge1 (Datatypes.S k))). lia.
    + apply rx_Qlt_Z1. lia.
    + apply Qle_to_QleT'.
      assert (HZsk : (0 <= Z.of_nat (Datatypes.S k))%Z) by apply Nat2Z.is_nonneg.
      assert (Hbk : (bkC (n + k) n <= 2 ^ (n + k))%nat).
      { apply NatLe_drop. apply lnt_bkC_le_pow2. apply NatLe_lift. lia. }
      assert (Hpow : (2 ^ Datatypes.S n * 2 ^ Datatypes.S k
                      = 2 ^ (Datatypes.S n + Datatypes.S k))%nat)
        by (symmetry; apply Nat.pow_add_r).
      assert (H1 : (4 * bkC (n + k) n
                    <= 2 ^ Datatypes.S n * 2 ^ Datatypes.S k)%nat).
      { apply Nat.le_trans with (4 * 2 ^ (n + k))%nat.
        - apply Nat.mul_le_mono_l. exact Hbk.
        - rewrite Hpow.
          replace (Datatypes.S n + Datatypes.S k)
            with (Datatypes.S (Datatypes.S (n + k))) by lia.
          cbn [Nat.pow]. lia. }
      assert (HZ : (Z.of_nat (4 * bkC (n + k) n)
                    <= Z.of_nat (2 ^ Datatypes.S n * 2 ^ Datatypes.S k))%Z)
        by (apply Nat2Z.inj_le; exact H1).
      rewrite (Nat2Z.inj_mul 4 (bkC (n + k) n)) in HZ.
      change (Z.of_nat 4) with 4%Z in HZ.
      rewrite (Nat2Z.inj_mul (2 ^ Datatypes.S n) (2 ^ Datatypes.S k)) in HZ.
      assert (Eg : (Z.of_nat (2 ^ Datatypes.S n)
                    * (Z.of_nat (Datatypes.S k) * Z.of_nat (2 ^ Datatypes.S k))
                    = (Z.of_nat (2 ^ Datatypes.S n) * Z.of_nat (2 ^ Datatypes.S k))
                      * Z.of_nat (Datatypes.S k))%Z) by ring.
      unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
      rewrite ?Z.mul_1_r, ?Pos.mul_1_r.
      first [ nia
            | (rewrite Eg; apply Z.mul_le_mono_nonneg_r;
               [ exact HZsk | exact HZ ]) ].
Defined.

(* ============================================================ *)
(* Section F: the two vanish engines and their witness readouts. *)
(* ============================================================ *)

(* Tier p = 0: K >= 8*den(eps) gives 8*u(0,S K) < eps. *)
Theorem lnb2_vanish0 : forall eps : Q, QltT 0 eps ->
  forall K : nat, NatLe (lnb2_N 0 eps) K ->
  QltT ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S K)) eps.
Proof.
  intros [pn pd] Heps K HK.
  pose proof (QltT_to_Qlt 0%Q (pn # pd)%Q Heps) as Heps0.
  unfold Qlt in Heps0. cbn [Qnum Qden] in Heps0.
  assert (Hpn : (0 < pn)%Z) by lia.
  assert (Hpd : (0 < Z.pos pd)%Z) by apply Pos2Z.is_pos.
  pose proof (NatLe_drop _ _ (lnb2_den_ge1 pd)) as Hpd1.
  pose proof (NatLe_drop _ _ HK) as HKP.
  unfold lnb2_N in HKP. cbn [Qden] in HKP.
  apply Qlt_to_QltT.
  apply (lnr_qlt_transfer_l
          ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S K))%Q
          ((8 # 1)%Q
           * ((1 # 1)%Q
              * Qinv (((Z.of_nat (Datatypes.S (Datatypes.S K)))
                       * Z.of_nat (2 ^ Datatypes.S (Datatypes.S K))) # 1)%Q))%Q
          ((pn # pd)%Q)).
  { unfold lnt_pterm, Qdiv.
    rewrite (qeqT_imp_qeq _ _ (lnt_qpow_Zofnat (Datatypes.S (Datatypes.S K)))).
    assert (Eb : bkC (0 + Datatypes.S K) 0 = 1%nat) by reflexivity.
    rewrite Eb. apply Qeq_refl. }
  apply (lnr_qdiv_lt_intro_pre ((8 # 1)%Q) ((1 # 1)%Q) ((pn # pd)%Q)
           (((Z.of_nat (Datatypes.S (Datatypes.S K)))
             * Z.of_nat (2 ^ Datatypes.S (Datatypes.S K))) # 1)%Q).
  - apply QltT_to_Qlt. apply rx_Qlt_Z1.
    assert (HA : (0 < Z.of_nat (Datatypes.S (Datatypes.S K)))%Z)
      by (apply (proj1 (Nat2Z.inj_lt 0 (Datatypes.S (Datatypes.S K)))); lia).
    assert (HB : (1 <= Z.of_nat (2 ^ Datatypes.S (Datatypes.S K)))%Z).
    { apply (proj1 (Nat2Z.inj_le 1 (2 ^ Datatypes.S (Datatypes.S K)))).
      pose proof (NatLe_drop _ _ (lnt_pow2_ge1 (Datatypes.S (Datatypes.S K)))). lia. }
    nia.
  - unfold Qlt. cbn [Qnum Qden Qmult Pos.mul].
    rewrite ?Z.mul_1_r, ?Pos.mul_1_r.
    assert (H8n : (8 * Z.to_nat (Z.pos pd) + 2
                   <= Datatypes.S (Datatypes.S K))%nat) by lia.
    assert (H8 : (Z.of_nat (8 * Z.to_nat (Z.pos pd) + 2)
                  <= Z.of_nat (Datatypes.S (Datatypes.S K)))%Z)
      by (apply Nat2Z.inj_le; exact H8n).
    rewrite Nat2Z.inj_add in H8.
    rewrite (Nat2Z.inj_mul 8 (Z.to_nat (Z.pos pd))) in H8.
    rewrite (Z2Nat.id (Z.pos pd)) in H8 by lia.
    change (Z.of_nat 8) with 8%Z in H8.
    change (Z.of_nat 2) with 2%Z in H8.
    assert (HP : (1 <= Z.of_nat (2 ^ Datatypes.S (Datatypes.S K)))%Z).
    { apply (proj1 (Nat2Z.inj_le 1 (2 ^ Datatypes.S (Datatypes.S K)))).
      pose proof (NatLe_drop _ _ (lnt_pow2_ge1 (Datatypes.S (Datatypes.S K)))). lia. }
    assert (HPn : (1 <= pn)%Z) by lia.
    nia.
Defined.

(* Tier p >= 1: K >= 2p + 2^(p+1)*den(eps) gives 4*u(n,S K) < eps,
   through the power-of-two bridge of Section E. *)
Theorem lnb2_vanish4 : forall (n : nat) (eps : Q),
  NatLe 1 n -> QltT 0 eps ->
  forall K : nat, NatLe (lnb2_N n eps) K ->
  QltT ((4 # 1)%Q * lnt_pterm n (Datatypes.S K)) eps.
Proof.
  intros n eps Hn Heps K HK.
  pose proof (NatLe_drop _ _ Hn) as HnP.
  destruct n as [| n']; [lia |].
  destruct eps as [pn pd].
  pose proof (QltT_to_Qlt 0%Q (pn # pd)%Q Heps) as Heps0.
  unfold Qlt in Heps0. cbn [Qnum Qden] in Heps0.
  assert (Hpn : (0 < pn)%Z) by lia.
  assert (Hpd : (0 < Z.pos pd)%Z) by apply Pos2Z.is_pos.
  pose proof (NatLe_drop _ _ (lnb2_den_ge1 pd)) as Hpd1.
  pose proof (NatLe_drop _ _ HK) as HKP.
  unfold lnb2_N in HKP. cbn [Qden] in HKP.
  apply Qlt_to_QltT.
  apply (Qle_lt_trans
          ((4 # 1)%Q * lnt_pterm (Datatypes.S n') (Datatypes.S K))%Q
          ((Z.of_nat (2 ^ Datatypes.S (Datatypes.S n')) # 1)%Q
           * Qinv ((Z.of_nat (Datatypes.S (Datatypes.S K)) # 1)%Q))%Q
          ((pn # pd)%Q)).
  - apply QleT'_to_Qle. apply lnb2_pterm4_le. apply NatLe_lift. lia.
  - apply (lnr_qdiv_lt_intro_pre
             ((Z.of_nat (2 ^ Datatypes.S (Datatypes.S n')) # 1)%Q)
             ((1 # 1)%Q) ((pn # pd)%Q)
             ((Z.of_nat (Datatypes.S (Datatypes.S K)) # 1)%Q)).
    + apply QltT_to_Qlt. apply rx_Qlt_Z1. lia.
    + unfold Qlt. cbn [Qnum Qden Qmult Pos.mul].
      rewrite ?Z.mul_1_r, ?Pos.mul_1_r.
      assert (HZKn : (2 ^ Datatypes.S (Datatypes.S n')
                      * Z.to_nat (Z.pos pd) + 2
                      <= Datatypes.S (Datatypes.S K))%nat) by lia.
      assert (HZK : (Z.of_nat (2 ^ Datatypes.S (Datatypes.S n')
                                     * Z.to_nat (Z.pos pd) + 2)
                     <= Z.of_nat (Datatypes.S (Datatypes.S K)))%Z)
        by (apply Nat2Z.inj_le; exact HZKn).
      rewrite Nat2Z.inj_add in HZK.
      rewrite (Nat2Z.inj_mul (2 ^ Datatypes.S (Datatypes.S n'))
                             (Z.to_nat (Z.pos pd))) in HZK.
      rewrite (Z2Nat.id (Z.pos pd)) in HZK by lia.
      change (Z.of_nat 2) with 2%Z in HZK.
      assert (HPn : (1 <= pn)%Z) by lia.
      nia.
Defined.

(* Witness readout, tier p = 0: for every positive eps there is an
   explicit rate N with the modulus below eps past N. *)
Theorem lnb2_vanish0_sigT : forall eps : Q, QltT 0 eps ->
  sigT (fun N : nat => forall K : nat, NatLe N K ->
          QltT ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S K)) eps).
Proof.
  intros eps Heps. exists (lnb2_N 0 eps). intros K HK.
  apply lnb2_vanish0; assumption.
Defined.

(* Witness readout, tier p >= 1. *)
Theorem lnb2_vanish4_sigT : forall (n : nat) (eps : Q),
  NatLe 1 n -> QltT 0 eps ->
  sigT (fun N : nat => forall K : nat, NatLe N K ->
          QltT ((4 # 1)%Q * lnt_pterm n (Datatypes.S K)) eps).
Proof.
  intros n eps Hn Heps. exists (lnb2_N n eps). intros K HK.
  apply lnb2_vanish4; assumption.
Defined.

(* ============================================================ *)
(* Section G: the Cauchy witness, the Real packaging, and the   *)
(* identity leg.                                                *)
(* ============================================================ *)

(* The Cauchy property of the carrier: tier p = 0 through the 8*u
   modulus, tier p >= 1 through the 4*u modulus; in each tier the
   window |m - n| is split by the order of m and n and the modulus is
   transported across the monotone nonnegative absolute value. *)
Theorem lnb2_cauchy : forall p : nat, cauchy (lns_bsum p).
Proof.
  intro p. destruct p as [| p'].
  - (* tier p = 0 *)
    intros eps Heps. destruct eps as [pn pd].
    exists (lnb2_N 0 (pn # pd)%Q).
    intros m n Hm Hn.
    apply NatLe_drop in Hm. apply NatLe_drop in Hn.
    destruct (Nat.leb n m) eqn:Hleb.
    + apply Nat.leb_le in Hleb.
      assert (Hd : (m = n + (m - n))%nat) by lia.
      assert (Eabs : Qabs (lns_bsum 0 m - lns_bsum 0 n)%Q
                     == (lns_bsum 0 m - lns_bsum 0 n)%Q).
      { apply Qabs_pos.
        apply (Qle_trans _ (lns_bsum 0 n - lns_bsum 0 n)%Q).
        - apply lnr_qeq_le. ring.
        - apply (Qplus_le_compat (lns_bsum 0 n) (lns_bsum 0 m)
                                 (- lns_bsum 0 n)%Q (- lns_bsum 0 n)%Q).
          + apply QleT'_to_Qle. apply lns_bsum_mono.
            apply NatLe_lift. exact Hleb.
          + apply Qle_refl. }
      apply (lnr_qltT_transfer_l _ _ _ Eabs). rewrite Hd.
      apply Qlt_to_QltT.
      apply (Qle_lt_trans _ ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S n))%Q).
      * apply QleT'_to_Qle. apply lnb2_gap_mod0.
      * apply QltT_to_Qlt. apply lnb2_vanish0;
          [exact Heps | apply NatLe_lift; lia].
    + apply Nat.leb_gt in Hleb.
      assert (Hd : (n = m + (n - m))%nat) by lia.
      assert (Eabs : Qabs (lns_bsum 0 m - lns_bsum 0 n)%Q
                     == (lns_bsum 0 n - lns_bsum 0 m)%Q).
      { assert (Hmono : Qle (lns_bsum 0 m) (lns_bsum 0 n)).
        { apply QleT'_to_Qle. apply lns_bsum_mono.
          apply NatLe_lift. lia. }
        assert (Hneg : Qle (lns_bsum 0 m - lns_bsum 0 n)%Q 0%Q).
        { apply (Qle_trans _ (lns_bsum 0 n - lns_bsum 0 n)%Q).
          - apply (Qplus_le_compat (lns_bsum 0 m) (lns_bsum 0 n)
                                   (- lns_bsum 0 n)%Q (- lns_bsum 0 n)%Q).
            + exact Hmono.
            + apply Qle_refl.
          - apply lnr_qeq_le. ring. }
        apply Qeq_trans with (-(lns_bsum 0 m - lns_bsum 0 n)%Q).
        - apply Qabs_neg. exact Hneg.
        - ring. }
      apply (lnr_qltT_transfer_l _ _ _ Eabs). rewrite Hd.
      apply Qlt_to_QltT.
      apply (Qle_lt_trans _ ((8 # 1)%Q * lnt_pterm 0 (Datatypes.S m))%Q).
      * apply QleT'_to_Qle. apply lnb2_gap_mod0.
      * apply QltT_to_Qlt. apply lnb2_vanish0;
          [exact Heps | apply NatLe_lift; lia].
  - (* tier p >= 1 *)
    intros eps Heps. destruct eps as [pn pd].
    exists (lnb2_N (Datatypes.S p') (pn # pd)%Q).
    intros m n Hm Hn.
    apply NatLe_drop in Hm. apply NatLe_drop in Hn.
    assert (Hw : (2 * Datatypes.S p' <= n + 4)%nat
                 /\ (2 * Datatypes.S p' <= m + 4)%nat).
    { pose proof (NatLe_drop _ _
            (lnb2_N_ge2p (Datatypes.S p') (pn # pd)%Q
              (NatLe_lift 1 (Datatypes.S p') ltac:(lia)))). split; lia. }
    destruct (Nat.leb n m) eqn:Hleb.
    + apply Nat.leb_le in Hleb.
      assert (Hd : (m = n + (m - n))%nat) by lia.
      assert (Eabs : Qabs (lns_bsum (Datatypes.S p') m
                           - lns_bsum (Datatypes.S p') n)%Q
                     == (lns_bsum (Datatypes.S p') m
                         - lns_bsum (Datatypes.S p') n)%Q).
      { apply Qabs_pos.
        apply (Qle_trans _ (lns_bsum (Datatypes.S p') n
                            - lns_bsum (Datatypes.S p') n)%Q).
        - apply lnr_qeq_le. ring.
        - apply (Qplus_le_compat (lns_bsum (Datatypes.S p') n)
                                 (lns_bsum (Datatypes.S p') m)
                                 (- lns_bsum (Datatypes.S p') n)%Q
                                 (- lns_bsum (Datatypes.S p') n)%Q).
          + apply QleT'_to_Qle. apply lns_bsum_mono.
            apply NatLe_lift. exact Hleb.
          + apply Qle_refl. }
      apply (lnr_qltT_transfer_l _ _ _ Eabs). rewrite Hd.
      apply Qlt_to_QltT.
      apply (Qle_lt_trans _
              ((4 # 1)%Q * lnt_pterm (Datatypes.S p') (Datatypes.S n))%Q).
      * apply QleT'_to_Qle. apply lnb2_gap_mod4;
          [apply NatLe_lift; lia | apply NatLe_lift; lia].
      * apply QltT_to_Qlt. apply lnb2_vanish4;
          [apply NatLe_lift; lia | exact Heps | apply NatLe_lift; exact Hn].
    + apply Nat.leb_gt in Hleb.
      assert (Hd : (n = m + (n - m))%nat) by lia.
      assert (Eabs : Qabs (lns_bsum (Datatypes.S p') m
                           - lns_bsum (Datatypes.S p') n)%Q
                     == (lns_bsum (Datatypes.S p') n
                         - lns_bsum (Datatypes.S p') m)%Q).
      { assert (Hmono : Qle (lns_bsum (Datatypes.S p') m)
                            (lns_bsum (Datatypes.S p') n)).
        { apply QleT'_to_Qle. apply lns_bsum_mono.
          apply NatLe_lift. lia. }
        assert (Hneg : Qle (lns_bsum (Datatypes.S p') m
                            - lns_bsum (Datatypes.S p') n)%Q 0%Q).
        { apply (Qle_trans _ (lns_bsum (Datatypes.S p') n
                              - lns_bsum (Datatypes.S p') n)%Q).
          - apply (Qplus_le_compat (lns_bsum (Datatypes.S p') m)
                                   (lns_bsum (Datatypes.S p') n)
                                   (- lns_bsum (Datatypes.S p') n)%Q
                                   (- lns_bsum (Datatypes.S p') n)%Q).
            + exact Hmono.
            + apply Qle_refl.
          - apply lnr_qeq_le. ring. }
        apply Qeq_trans with (-(lns_bsum (Datatypes.S p') m
                                - lns_bsum (Datatypes.S p') n)%Q).
        - apply Qabs_neg. exact Hneg.
        - ring. }
      apply (lnr_qltT_transfer_l _ _ _ Eabs). rewrite Hd.
      apply Qlt_to_QltT.
      apply (Qle_lt_trans _
              ((4 # 1)%Q * lnt_pterm (Datatypes.S p') (Datatypes.S m))%Q).
      * apply QleT'_to_Qle. apply lnb2_gap_mod4;
          [apply NatLe_lift; lia | apply NatLe_lift; lia].
      * apply QltT_to_Qlt. apply lnb2_vanish4;
          [apply NatLe_lift; lia | exact Heps | apply NatLe_lift; exact Hm].
Defined.

(* The carrier packaged as a Real: the Cauchy witness is exactly the
   theorem above. *)
Definition lnb2_Ireal (p : nat) : Real :=
  lnr_Ireal_pack (lns_bsum p) (lnb2_cauchy p).

(* The packaging does not change the pointwise reading. *)
Lemma lnb2_Ireal_proj : forall (p k : nat),
  QeqT (projT1 (lnb2_Ireal p) k) (lns_bsum p k).
Proof. intros p k. apply qeq_imp_qeqT. reflexivity. Defined.

(* The identity leg transfers along real_eq: any Real family pointwise
   real_eq to the packaging inherits the identity leg, with the Cauchy
   witness taken from this file. *)
Theorem lnb2_identity_leg_bterm_closed : forall (I : ri_Iface),
  (forall p : nat, real_eq (I p) (lnb2_Ireal p)) ->
  ri_identity_leg (fun p : nat => lnb2_Ireal p) ->
  ri_identity_leg I.
Proof.
  intros I HI Hleg.
  exact (lns_identity_leg_bterm_transfer I lnb2_cauchy HI Hleg).
Defined.

(* ============================================================ *)
(* Section H: numeric pins (concrete eps = 1/1000).             *)
(* ============================================================ *)

(* Rate readout, tier p = 1: N = 2*1 + 2^2*1000 = 4002. *)
Theorem lnb2_N1_anchor : NatLe (lnb2_N 1 (1 # 1000)%Q) 4002.
Proof. vm_compute. reflexivity. Defined.

(* Rate readout, tier p = 0: N = 8*1000 = 8000. *)
Theorem lnb2_N0_anchor : NatLe (lnb2_N 0 (1 # 1000)%Q) 8000.
Proof. vm_compute. reflexivity. Defined.

(* Modulus pin at the tier p = 1 rate: 4*u(1,4003) < 1/1000. *)
Theorem lnb2_modulus_anchor :
  QltT ((4 # 1)%Q * lnt_pterm 1 4003)%Q ((1 # 1000)%Q).
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Extraction (Set-layer witness faces).                        *)
(* ============================================================ *)

Separate Extraction lnb2_N lnb2_Ireal.

(* ============================================================ *)
(* Assumption audit: each statement must report Closed under    *)
(* the global context.                                          *)
(* ============================================================ *)

Print Assumptions lnb2_den_ge1.
Print Assumptions lnb2_N_ge2p.
Print Assumptions lnb2_qfrac_eq.
Print Assumptions lnb2_fact_frac.
Print Assumptions lnb2_pow2_frac.
Print Assumptions lnb2_b0_eq.
Print Assumptions lnb2_gap_mod0.
Print Assumptions lnb2_gap_mod4.
Print Assumptions lnb2_pterm4_le.
Print Assumptions lnb2_vanish0.
Print Assumptions lnb2_vanish4.
Print Assumptions lnb2_vanish0_sigT.
Print Assumptions lnb2_vanish4_sigT.
Print Assumptions lnb2_cauchy.
Print Assumptions lnb2_Ireal_proj.
Print Assumptions lnb2_identity_leg_bterm_closed.
Print Assumptions lnb2_N1_anchor.
Print Assumptions lnb2_N0_anchor.
Print Assumptions lnb2_modulus_anchor.
