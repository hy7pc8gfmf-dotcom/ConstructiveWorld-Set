(* ===================================================================== *)
(* Module   : abl_ln2_reorder_assembly                                   *)
(* Mission. Carrier reorientation for the ln 2 irrationality series: the *)
(*   unweighted pole sums converge to 2^(n+1) q_n - p_n, not the I_n     *)
(*   reading; the true carrier is the Beta-weighted family lnf_bterm     *)
(*   n k = C(n+k,n)/2^k * B(n+k+1,n+1), series c_n ln 2 - r_n.           *)
(*   Assembled: partial sums lns_bsum, head pin 1/6, decidable separation*)
(*   pin vs the unweighted head 1/2; rectangular and coefficient-weighted*)
(*   finite swaps at the Beta family; factorial domination 2(k+1) n!     *)
(*   (n+k)! <= (2n+k+1)! giving lnf_bterm <= lnt_pterm, the tail faces   *)
(*   4 u(n,S M) and 2^(n+1) (3/4)^(S M - 2n), the rearrangement-error    *)
(*   limb, and the identity-leg transfer on the Beta-carried Real        *)
(*   packaging (Cauchy witness explicit; open: witness, finite-M         *)
(*   identity, j < n relocation).                                        *)
(* Dependencies. S01_BaseRing (NatLe, Id, lift/drop), S02_CauchyComplete *)
(*   (QeqT/QleT'/QltT, cauchy, Real, real_eq, real_eq_trans), S03_QExp   *)
(*   (sum_upto, q_pow, q_fact), BeukersLists, BeukersVariant, PsQReindex,*)
(*   RealIdentity, abl_ln2_tail_bound, abl_ln2_ireal (lnr_psum,          *)
(*   lnr_Ireal_pack), abl_ln2_reorder (lnf_bterm, swaps, tails);         *)
(*   Stdlib QArith/ZArith/Arith.Factorial/Lia/Extraction.                *)
(* References. Beta integral B(n+k+1,n+1) = n!(n+k)!/(2n+k+1)!; swap and *)
(*   tail machinery of the unweighted sibling in abl_ln2_reorder.        *)
(* Constructivity. Statement faces all Set-carried (QeqT/QleT'/QltT      *)
(*   leaves, NatLe hypotheses, Id bool pins): zero Prop statements; the  *)
(*   Real carrier embeds sigT over the Set face cauchy, zero Prop        *)
(*   components; all closures Defined (no Qed), vm_compute on pins,      *)
(*   extraction limited to lns_bsum; zero axioms, zero admits.           *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                *)
(*   abl_ln2_reorder_assembly.v (dependencies pre-compiled).             *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import Arith.Arith Arith.Factorial Lia.
From Stdlib Require Import Setoid Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import BeukersLists BeukersVariant PsQReindex RealIdentity.
Require Import abl_ln2_tail_bound abl_ln2_ireal abl_ln2_reorder.

Open Scope nat_scope.

(* ============================================================ *)
(* Section A: the Beta-weighted (true-family) partial sums.     *)
(* ============================================================ *)

(* The corrected carrier: lns_bsum p M = sum_{k<S M} lnf_bterm p k. *)
Definition lns_bsum (p M : nat) : Q :=
  sum_upto (Datatypes.S M) (lnf_bterm p).

(* Every weighted term is nonnegative (Set face of the positivity atom). *)
Lemma lns_bterm_Qle0 : forall p k : nat, QleT' 0 (lnf_bterm p k).
Proof. intros p k. apply qltT_leT'. apply lnf_bterm_pos. Defined.

(* Head reading: lns_bsum p 0 = lnf_bterm p 0 = B(p+1, p+1). *)
Lemma lns_bsum_head : forall p : nat, QeqT (lns_bsum p 0) (lnf_bterm p 0).
Proof.
  intro p. apply qeq_imp_qeqT. unfold lns_bsum. cbn [sum_upto]. ring.
Defined.

(* Range split of the carrier partial sums (Cauchy-glue input). *)
Theorem lns_bsum_range : forall (p M d : nat),
  QeqT (lns_bsum p (M + d))
       (lns_bsum p M
          + sum_upto d (fun i : nat => lnf_bterm p (M + Datatypes.S i)))%Q.
Proof. intros p M d. unfold lns_bsum. exact (lnt_sum_range d M (lnf_bterm p)). Defined.

(* Partial-sum monotonicity: m <= k gives lns_bsum p m <= lns_bsum p k. *)
Lemma lns_bsum_mono : forall p m k : nat,
  NatLe m k -> QleT' (lns_bsum p m) (lns_bsum p k).
Proof.
  intros p m k H. pose proof (NatLe_drop _ _ H) as HP.
  assert (Hk : (k = m + (k - m))%nat) by lia.
  remember (k - m)%nat as d eqn:Hd. subst k. clear Hd H HP.
  induction d as [| d IH].
  - replace (m + 0) with m by lia. apply qleT'_refl.
  - replace (m + Datatypes.S d) with (Datatypes.S (m + d)) by lia.
    unfold lns_bsum in IH |- *. cbn [sum_upto].
    apply (qleT'_trans _ (sum_upto (m + d) (lnf_bterm p)
                          + lnf_bterm p (m + d))%Q).
    + exact IH.
    + apply qleT'_plus_nonneg_rT. apply lns_bterm_Qle0.
Defined.

(* Numeric anchor 1: the weighted head term lns_bsum 1 0 = B(2,2) = 1/6. *)
Theorem lns_bsum10_anchor : QeqT (lns_bsum 1 0) (1 # 6)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Numeric anchor 2: the first two terms 1/6 + 1/12 = 1/4. *)
Theorem lns_bsum11_anchor : QeqT (lns_bsum 1 1) (1 # 4)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Decidable separation pin: the weighted carrier head differs from the
   unweighted carrier head; the boolean Q equality computes to false.
   (1/6 vs 1/2: the migration face routed through the unweighted
   packaging is thereby disqualified.) *)
Theorem lns_sep_old_carrier :
  Id (Qeq_bool (lns_bsum 1 0) (lnr_psum 1 0)) false.
Proof. vm_compute. exact id_refl. Defined.

(* ============================================================ *)
(* Section B: finite rearrangement at the Beta family.          *)
(* ============================================================ *)

(* Two-argument rectangular swap, instance of the generic finite
   Fubini machine at lnf_bterm. *)
Theorem lns_bswap_rect : forall (M N : nat),
  QeqT (sum_upto M (fun i => sum_upto N (fun j => lnf_bterm i j)))
       (sum_upto N (fun j => sum_upto M (fun i => lnf_bterm i j))).
Proof. intros M N. exact (lnf_fubini_T M N (fun i j => lnf_bterm i j)). Defined.

(* Coefficient-weighted swap: Laurent index j over [0,J) outside, pole
   order k over [0,M) inside; the identity holds for any family. *)
Theorem lns_bv_bswap : forall (n J M : nat),
  QeqT (sum_upto J (fun j => (bv_c n j * sum_upto M (fun k => lnf_bterm (j - n) k))%Q))
       (sum_upto M (fun k => sum_upto J (fun j => (bv_c n j * lnf_bterm (j - n) k)%Q))).
Proof.
  intros n J M.
  exact (lnf_swap_scale J M (fun j : nat => bv_c n j)
                         (fun j k : nat => lnf_bterm (j - n) k)).
Defined.

(* Numeric anchor 3: the n = 1, J = 3, M = 2 rectangle, computed. *)
Theorem lns_bv_bswap_anchor :
  QeqT (sum_upto 3 (fun j => (bv_c 1 j * sum_upto 2 (fun k => lnf_bterm (j - 1) k))%Q))
       (sum_upto 2 (fun k => sum_upto 3 (fun j => (bv_c 1 j * lnf_bterm (j - 1) k)%Q))).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section C: factorial domination and the two tail faces.      *)
(* ============================================================ *)

(* nat core: 2(k+1) n! (n+k)! <= (2n+k+1)! for 1 <= n, by induction on
   n; the step composes the predecessor instance with the multiplicative
   window (n+2)(n+k+2) <= (2n+k+3)(2n+k+2). *)
Lemma lns_fact_dom : forall n k : nat,
  NatLe 1 n ->
  NatLe (2 * Datatypes.S k * fact n * fact (n + k))
        (fact (2 * n + k + 1)).
Proof.
  intros n k Hn. pose proof (NatLe_drop _ _ Hn) as HnP. clear Hn.
  apply NatLe_lift. revert HnP.
  induction n as [| n IH]; intro HnP.
  - lia.
  - destruct n as [| n'].
    + (* total index 1 *)
      replace (Datatypes.S 0 + k) with (Datatypes.S k) by lia.
      replace (2 * Datatypes.S 0 + k + 1)
        with (Datatypes.S (Datatypes.S (Datatypes.S k))) by lia.
      assert (Ha : fact (Datatypes.S 0) = Datatypes.S 0 * fact 0) by reflexivity.
      assert (Hb : fact (Datatypes.S k) = Datatypes.S k * fact k) by reflexivity.
      assert (Hc : fact (Datatypes.S (Datatypes.S (Datatypes.S k)))
                 = Datatypes.S (Datatypes.S (Datatypes.S k))
                   * fact (Datatypes.S (Datatypes.S k))) by reflexivity.
      assert (Hd : fact (Datatypes.S (Datatypes.S k))
                 = Datatypes.S (Datatypes.S k) * fact (Datatypes.S k))
        by reflexivity.
      rewrite Ha, Hb, Hc, Hd, Hb.
      assert (E3 : Datatypes.S 0 * fact 0 = 1) by reflexivity.
      rewrite E3.
      assert (Hbd : (2 * Datatypes.S k
                    <= Datatypes.S (Datatypes.S k)
                       * Datatypes.S (Datatypes.S (Datatypes.S k)))%nat) by nia.
      assert (E0 : (2 * Datatypes.S k * 1 * (Datatypes.S k * fact k)
                  = (2 * Datatypes.S k) * (Datatypes.S k * fact k))%nat) by ring.
      assert (E0' : (Datatypes.S (Datatypes.S (Datatypes.S k))
                   * (Datatypes.S (Datatypes.S k) * (Datatypes.S k * fact k))
                   = (Datatypes.S (Datatypes.S k)
                      * Datatypes.S (Datatypes.S (Datatypes.S k)))
                     * (Datatypes.S k * fact k))%nat) by ring.
      rewrite E0, E0'.
      apply Nat.mul_le_mono_r. exact Hbd.
    + (* total index S (S n'); the predecessor instance applies at S n' *)
      replace (Datatypes.S (Datatypes.S n') + k)
        with (Datatypes.S (Datatypes.S n' + k)) by lia.
      replace (2 * Datatypes.S (Datatypes.S n') + k + 1)
        with (Datatypes.S (Datatypes.S (2 * Datatypes.S n' + k + 1))) by lia.
      assert (Hf1 : fact (Datatypes.S (Datatypes.S n'))
                  = Datatypes.S (Datatypes.S n') * fact (Datatypes.S n'))
        by reflexivity.
      assert (Hf2 : fact (Datatypes.S (Datatypes.S n' + k))
                  = Datatypes.S (Datatypes.S n' + k) * fact (Datatypes.S n' + k))
        by reflexivity.
      assert (Hf3 : fact (Datatypes.S (Datatypes.S (2 * Datatypes.S n' + k + 1)))
                  = Datatypes.S (Datatypes.S (2 * Datatypes.S n' + k + 1))
                    * fact (Datatypes.S (2 * Datatypes.S n' + k + 1)))
        by reflexivity.
      assert (Hf4 : fact (Datatypes.S (2 * Datatypes.S n' + k + 1))
                  = Datatypes.S (2 * Datatypes.S n' + k + 1)
                    * fact (2 * Datatypes.S n' + k + 1))
        by reflexivity.
      rewrite Hf1, Hf2, Hf3, Hf4.
      assert (IHk : (2 * Datatypes.S k * fact (Datatypes.S n')
                   * fact (Datatypes.S n' + k)
                   <= fact (2 * Datatypes.S n' + k + 1))%nat)
        by (apply IH; lia).
      assert (Haux : (Datatypes.S (Datatypes.S n')
                    * Datatypes.S (Datatypes.S n' + k)
                    <= Datatypes.S (Datatypes.S (2 * Datatypes.S n' + k + 1))
                       * Datatypes.S (2 * Datatypes.S n' + k + 1))%nat) by nia.
      assert (E1 : (2 * Datatypes.S k
                  * (Datatypes.S (Datatypes.S n') * fact (Datatypes.S n'))
                  * (Datatypes.S (Datatypes.S n' + k)
                     * fact (Datatypes.S n' + k))
                  = (2 * Datatypes.S k * fact (Datatypes.S n')
                     * fact (Datatypes.S n' + k))
                    * (Datatypes.S (Datatypes.S n')
                       * Datatypes.S (Datatypes.S n' + k)))%nat) by ring.
      assert (E2 : (Datatypes.S (Datatypes.S (2 * Datatypes.S n' + k + 1))
                  * (Datatypes.S (2 * Datatypes.S n' + k + 1)
                     * fact (2 * Datatypes.S n' + k + 1))
                  = fact (2 * Datatypes.S n' + k + 1)
                    * (Datatypes.S (Datatypes.S (2 * Datatypes.S n' + k + 1))
                       * Datatypes.S (2 * Datatypes.S n' + k + 1)))%nat) by ring.
      rewrite E1, E2.
      exact (Nat.mul_le_mono _ _ _ _ IHk Haux).
Defined.

(* q_fact in Z-image form (the factorial bridge). *)
Lemma lns_qfact_Zofnat : forall m : nat,
  QeqT (q_fact m) ((Z.of_nat (fact m) # 1)%Q).
Proof.
  induction m as [| m IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [q_fact]. rewrite (qeqT_imp_qeq _ _ IH).
    change (fact (Datatypes.S m)) with (Datatypes.S m * fact m)%nat.
    rewrite Nat2Z.inj_mul.
    unfold Qeq, Qmult. cbn [Qnum Qden Qmult Pos.mul]. ring.
Defined.

(* Cross-multiplication criterion for one-fraction inequalities:
   0 < b, 0 < d and a*d <= c*b give a/b <= c/d (Set faces). *)
Lemma lns_qdiv_le : forall a b c d : Q,
  QltT 0 b -> QltT 0 d -> QleT' (a * d) (c * b) ->
  QleT' (a * Qinv b) (c * Qinv d).
Proof.
  intros a b c d Hb Hd Hab.
  assert (Eb : (Qinv b * b)%Q == 1%Q)
    by (apply qeqT_imp_qeq; apply lnt_qinv_mul_cancel; exact Hb).
  assert (Ed : (Qinv d * d)%Q == 1%Q)
    by (apply qeqT_imp_qeq; apply lnt_qinv_mul_cancel; exact Hd).
  assert (E1 : ((a * Qinv b) * (b * d))%Q == (a * d)%Q).
  { transitivity ((a * d) * (Qinv b * b))%Q.
    - ring.
    - rewrite Eb. ring. }
  assert (E2 : ((c * Qinv d) * (b * d))%Q == (c * b)%Q).
  { transitivity ((c * b) * (Qinv d * d))%Q.
    - ring.
    - rewrite Ed. ring. }
  apply (lnt_qle_mul_cancel_r (a * Qinv b) (c * Qinv d) (b * d)).
  - apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    + apply QltT_to_Qlt. exact Hb.
    + apply QltT_to_Qlt. exact Hd.
  - apply (lnt_leT'_eq_l (a * d) ((a * Qinv b) * (b * d))
             ((c * Qinv d) * (b * d))).
    + apply qeq_imp_qeqT. apply Qeq_sym. exact E1.
    + apply (lnt_leT'_eq_r (a * d) (c * b) ((c * Qinv d) * (b * d))).
      * apply qeq_imp_qeqT. apply Qeq_sym. exact E2.
      * exact Hab.
Defined.

(* The termwise domination bridge: lnf_bterm n k <= lnt_pterm n k for
   1 <= n. Both sides are merged into single fractions and compared by
   the cross-multiplication criterion; the core is the nat fact_dom
   inequality multiplied by the nonnegative factor bkC * 2^k. *)
Theorem lns_bdom : forall n k : nat,
  NatLe 1 n -> QleT' (lnf_bterm n k) (lnt_pterm n k).
Proof.
  intros n k Hn. pose proof (NatLe_drop _ _ Hn) as HnP.
  assert (EL : lnf_bterm n k
               == (((Z.of_nat (bkC (n + k) n) # 1)
                    * ((Z.of_nat (fact n) # 1) * (Z.of_nat (fact (n + k)) # 1)))
                   * Qinv ((Z.of_nat (2 ^ k) # 1)
                           * (Z.of_nat (fact (2 * n + k + 1)) # 1)))%Q).
  { unfold lnf_bterm, Qdiv.
    rewrite (qeqT_imp_qeq _ _ (lns_qfact_Zofnat n)).
    rewrite (qeqT_imp_qeq _ _ (lns_qfact_Zofnat (n + k))).
    rewrite (qeqT_imp_qeq _ _ (lns_qfact_Zofnat (2 * n + k + 1))).
    rewrite (qeqT_imp_qeq _ _ (lnt_qpow_Zofnat k)).
    rewrite Qinv_mult_distr. ring. }
  assert (ER : lnt_pterm n k
               == ((Z.of_nat (bkC (n + k) n) # 1)
                   * Qinv ((Z.of_nat (Datatypes.S k) # 1)
                           * (Z.of_nat (2 ^ Datatypes.S k) # 1)))%Q).
  { unfold lnt_pterm, Qdiv.
    rewrite (qeqT_imp_qeq _ _ (lnt_qpow_Zofnat (Datatypes.S k))). reflexivity. }
  apply (lnt_leT'_eq_l ((Z.of_nat (bkC (n + k) n) # 1)
                          * ((Z.of_nat (fact n) # 1) * (Z.of_nat (fact (n + k)) # 1))
                          * Qinv ((Z.of_nat (2 ^ k) # 1)
                                  * (Z.of_nat (fact (2 * n + k + 1)) # 1))%Q)
                       (lnf_bterm n k) (lnt_pterm n k)).
  - apply qeq_imp_qeqT. apply Qeq_sym. exact EL.
  - apply (lnt_leT'_eq_r ((Z.of_nat (bkC (n + k) n) # 1)
                            * ((Z.of_nat (fact n) # 1) * (Z.of_nat (fact (n + k)) # 1))
                            * Qinv ((Z.of_nat (2 ^ k) # 1)
                                    * (Z.of_nat (fact (2 * n + k + 1)) # 1))%Q)
                         ((Z.of_nat (bkC (n + k) n) # 1)
                          * Qinv ((Z.of_nat (Datatypes.S k) # 1)
                                  * (Z.of_nat (2 ^ Datatypes.S k) # 1))%Q)
                         (lnt_pterm n k)).
    + apply qeq_imp_qeqT. apply Qeq_sym. exact ER.
    + apply (lns_qdiv_le _ _ _ _).
      * apply Qlt_to_QltT. apply Qmult_lt_0_compat.
        -- apply QltT_to_Qlt. apply rx_Qlt_Z1.
           apply (proj1 (Nat2Z.inj_lt 0 (2 ^ k))).
           pose proof (NatLe_drop _ _ (lnt_pow2_ge1 k)) as Hp2. lia.
        -- apply QltT_to_Qlt. apply rx_Qlt_Z1.
           apply (proj1 (Nat2Z.inj_lt 0 (fact (2 * n + k + 1)))).
           apply lt_O_fact.
      * apply Qlt_to_QltT. apply Qmult_lt_0_compat.
        -- apply QltT_to_Qlt. apply rx_Qlt_Z1. lia.
        -- apply QltT_to_Qlt. apply rx_Qlt_Z1.
           apply (proj1 (Nat2Z.inj_lt 0 (2 ^ Datatypes.S k))).
           pose proof (NatLe_drop _ _ (lnt_pow2_ge1 (Datatypes.S k))) as Hp3. lia.
      * apply Qle_to_QleT'.
        assert (Hc0 : (Z.of_nat (2 * Datatypes.S k * fact n * fact (n + k))
                       <= Z.of_nat (fact (2 * n + k + 1)))%Z).
        { apply (proj1 (Nat2Z.inj_le (2 * Datatypes.S k * fact n * fact (n + k))
                                     (fact (2 * n + k + 1)))).
          apply NatLe_drop. apply lns_fact_dom. exact Hn. }
        rewrite !Nat2Z.inj_mul in Hc0.
        assert (Hnn : (0 <= Z.of_nat (2 * Datatypes.S k * fact n * fact (n + k)))%Z)
          by (apply (proj1 (Nat2Z.inj_le 0
                 (2 * Datatypes.S k * fact n * fact (n + k)))); lia).
        rewrite !Nat2Z.inj_mul in Hnn.
        unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
        change (Z.of_nat (2 ^ Datatypes.S k)) with (Z.of_nat (2 * 2 ^ k)).
        rewrite Nat2Z.inj_mul.
        rewrite !Z.mul_1_r.
        assert (Hbp : (0 <= Z.of_nat (bkC (n + k) n) * Z.of_nat (2 ^ k))%Z)
          by (apply Z.mul_nonneg_nonneg; apply Nat2Z.is_nonneg).
        assert (Eg : (Z.of_nat (bkC (n + k) n)
                      * (Z.of_nat (fact n) * Z.of_nat (fact (n + k)))
                      * (Z.of_nat (Datatypes.S k)
                         * (Z.of_nat 2 * Z.of_nat (2 ^ k)))
                      = (Z.of_nat (bkC (n + k) n) * Z.of_nat (2 ^ k))
                        * (Z.of_nat 2 * Z.of_nat (Datatypes.S k)
                           * Z.of_nat (fact n) * Z.of_nat (fact (n + k))))%Z) by ring.
        assert (Eg' : (Z.of_nat (bkC (n + k) n)
                      * (Z.of_nat (2 ^ k) * Z.of_nat (fact (2 * n + k + 1)))
                      = (Z.of_nat (bkC (n + k) n) * Z.of_nat (2 ^ k))
                        * Z.of_nat (fact (2 * n + k + 1)))%Z) by ring.
        rewrite Eg, Eg'.
        apply Z.mul_le_mono_nonneg.
        -- exact Hbp.
        -- apply Z.le_refl.
        -- exact Hnn.
        -- exact Hc0.
Defined.

(* Tail face one: sum_{i<d} lnf_bterm n (M+1+i) <= 4 * u(n, S M),
   through the termwise domination and the pole-window tail bound. *)
Theorem lns_btail_pterm4 : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 4) ->
  QleT' (sum_upto d (fun i : nat => lnf_bterm n (M + Datatypes.S i)))
        ((4 # 1)%Q * lnt_pterm n (Datatypes.S M))%Q.
Proof.
  intros n M d Hn HM.
  apply (qleT'_trans _ (sum_upto d (fun i : nat => lnt_pterm n (M + Datatypes.S i)))).
  - apply lnt_sum_le. intros i Hi. apply lns_bdom. exact Hn.
  - exact (lnt_pterm_tail n M d HM).
Defined.

(* Tail face two (geometric): sum_{i<d} lnf_bterm n (M+1+i)
   <= 2^(n+1) * (3/4)^(S M - 2n), through the termwise domination and
   the pole tail gap. *)
Theorem lns_btail_geo : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto d (fun i : nat => lnf_bterm n (M + Datatypes.S i)))
        ((q_pow (2 # 1)%Q (Datatypes.S n)
          * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
Proof.
  intros n M d Hn HM.
  apply (qleT'_trans _ (sum_upto d (fun i : nat => lnt_pterm n (M + Datatypes.S i)))).
  - apply lnt_sum_le. intros i Hi. apply lns_bdom. exact Hn.
  - apply lnf_pole_tail_gap; assumption.
Defined.

(* ============================================================ *)
(* Section D: the weighted rearrangement-error limb.            *)
(* ============================================================ *)

(* Sum_j b_j * (Beta-family tail) <= (sum_j b_j) * 2^(n+1) * (3/4)^(SM-2n):
   the common-factor reading moves the bound to the limbwise form and
   the transport lemma carries the geometric tail per limb. *)
Theorem lns_bgap_limb : forall (n J M d : nat) (b : nat -> Q),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  (forall j : nat, NatLe (Datatypes.S j) J -> QleT' 0 (b j)) ->
  QleT' (sum_upto J (fun j => (b j
                      * sum_upto d (fun i : nat => lnf_bterm n
                                                    (M + Datatypes.S i)))%Q))
        ((sum_upto J b)
         * (q_pow (2 # 1)%Q (Datatypes.S n)
            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
Proof.
  intros n J M d b Hn HM Hb.
  apply (lnt_leT'_eq_r
    (sum_upto J (fun j => (b j
                   * sum_upto d (fun i : nat => lnf_bterm n
                                                 (M + Datatypes.S i)))%Q))
    (sum_upto J (fun j => (b j
                   * (q_pow (2 # 1)%Q (Datatypes.S n)
                      * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q))
    ((sum_upto J b)
     * (q_pow (2 # 1)%Q (Datatypes.S n)
        * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q).
  - apply lnf_sum_scale_r.
  - apply (lnf_tail_transport b
             (fun j => sum_upto d (fun i : nat => lnf_bterm n
                                                   (M + Datatypes.S i)))
             (fun j => (q_pow (2 # 1)%Q (Datatypes.S n)
                        * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)
             J Hb).
    intros j Hj. apply lns_btail_geo; assumption.
Defined.

(* ============================================================ *)
(* Section E: the identity leg on the corrected carrier.        *)
(* ============================================================ *)

(* The transfer restated on the Beta-carried packaging: a Real family
   pointwise equal to the packaging of lns_bsum (with its Cauchy witness
   Cb taken as an explicit argument) inherits the identity leg. *)
Theorem lns_identity_leg_bterm_transfer : forall (I : ri_Iface)
    (Cb : forall p : nat, cauchy (lns_bsum p)),
  (forall p : nat, real_eq (I p) (lnr_Ireal_pack (lns_bsum p) (Cb p))) ->
  ri_identity_leg (fun p : nat => lnr_Ireal_pack (lns_bsum p) (Cb p)) ->
  ri_identity_leg I.
Proof.
  intros I Cb HI Hleg n.
  apply (real_eq_trans (I n) (lnr_Ireal_pack (lns_bsum n) (Cb n)) (ri_lineabs n)).
  - apply HI.
  - apply Hleg.
Defined.

(* The corrected carrier as a Real (explicitly typed packaging). *)
Definition lns_Ibreal (Cb : forall p : nat, cauchy (lns_bsum p)) (p : nat) : Real :=
  lnr_Ireal_pack (lns_bsum p) (Cb p).

(* Pointwise reading: the packaging does not change the reading. *)
Lemma lns_Ibreal_proj : forall (Cb : forall p : nat, cauchy (lns_bsum p))
    (p k : nat), QeqT (projT1 (lns_Ibreal Cb p) k) (lns_bsum p k).
Proof. intros Cb p k. apply qeq_imp_qeqT. reflexivity. Defined.

(* ============================================================ *)
(* Extractability witness (concrete carrier definition).        *)
(* ============================================================ *)

Separate Extraction lns_bsum.

(* ============================================================ *)
(* Assumption audit: every statement must report Closed.        *)
(* ============================================================ *)

Print Assumptions lns_bterm_Qle0.
Print Assumptions lns_bsum_head.
Print Assumptions lns_bsum_range.
Print Assumptions lns_bsum_mono.
Print Assumptions lns_bsum10_anchor.
Print Assumptions lns_bsum11_anchor.
Print Assumptions lns_sep_old_carrier.
Print Assumptions lns_bswap_rect.
Print Assumptions lns_bv_bswap.
Print Assumptions lns_bv_bswap_anchor.
Print Assumptions lns_fact_dom.
Print Assumptions lns_qfact_Zofnat.
Print Assumptions lns_qdiv_le.
Print Assumptions lns_bdom.
Print Assumptions lns_btail_pterm4.
Print Assumptions lns_btail_geo.
Print Assumptions lns_bgap_limb.
Print Assumptions lns_identity_leg_bterm_transfer.
Print Assumptions lns_Ibreal_proj.
