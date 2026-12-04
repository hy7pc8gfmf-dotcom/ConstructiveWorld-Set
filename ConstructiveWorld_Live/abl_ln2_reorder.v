(* ===================================================================== *)
(* Module   : abl_ln2_reorder                                            *)
(* Mission. Discrete Fubini for the ln 2 series: finite double-sum swap  *)
(*   over sum_upto (QeqT) with coefficient-extraction corollary; carrier *)
(*   instances: lnt_pterm n k = C(n+k,n)*1/((k+1)2^(k+1)), the binomial  *)
(*   x pole rectangular swap, partial-sum range split, Beta-weighted     *)
(*   family lnf_bterm (positivity, pin lnf_bterm 1 0 = 1/6, decidable    *)
(*   separation pin Qeq_bool (lnt_pterm 1 0) (lnf_bterm 1 0) = false);   *)
(*   error limbs: tail-gap canceler, nonneg-coefficient transport, pole  *)
(*   / sharp-weight tails 2^(n+1) resp. 2^(n+3) * (3/4)^(S M - 2n).      *)
(* Dependencies. S01_BaseRing (Id, NatLe, lift/drop), S02_CauchyComplete *)
(*   (QeqT/QleT'/QltT bridges, real_eq), S03_QExp (sum_upto, q_pow,      *)
(*   q_fact, q_fact_pos), BeukersLists (bkC, bkC_pos), BeukersVariant    *)
(*   (bv_c), abl_ln2_tail_bound (lnt_pterm, lnt_sum_le/range,            *)
(*   lnt_leT'_eq_l/r, lnt_gap_geo, lnt_pow2_pos, lnt_QeqT_sym),          *)
(*   abl_ln2_sharp_weight (lnw_wterm, lnw_wgap_geo), abl_ln2_ireal       *)
(*   (lnr_psum, lnr_Ireal, lnr_identity_leg_transfer), RealIdentity      *)
(*   (ri_Iface, ri_identity_leg); Stdlib QArith/ZArith/Lia.              *)
(* References. Finite-sum Fubini by inner induction; reordering skeleton *)
(*   of A_n x_M' - B_n finite identities; weighted sum = 2^(n+1) q_n     *)
(*   ln 2 - r_n via B(n+k+1,n+1) factorials; tails C_n (3/4)^(SM-2n).    *)
(* Constructivity. All statement faces are Set-carried: QeqT/QleT'/QltT  *)
(*   leaves, NatLe hypotheses, Id bool pins; zero Prop statements; the   *)
(*   Qeq generic face is folded into the QeqT main form and the former   *)
(*   Prop separation anchor is restated as the decidable pin; Prop       *)
(*   reasoning stays inside proof bodies; every lemma closes Defined     *)
(*   (transparent), zero opaque closures / axioms / admits; vm_compute   *)
(*   on pins only.                                                       *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" abl_ln2_reorder.v *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Lia.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import BeukersLists BeukersVariant RealIdentity.
Require Import abl_ln2_tail_bound abl_ln2_sharp_weight abl_ln2_ireal.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 1: the generic finite double-sum swap (discrete       *)
(*   Fubini). sum_upto N f = f 0 + ... + f (N-1), with           *)
(*   sum_upto 0 f = 0 and sum_upto (S N) f = sum_upto N f + f N. *)
(* ============================================================ *)

(* Pointwise extensionality for finite sums. *)
Lemma lnf_sum_ext : forall (N : nat) (f g : nat -> Q),
  (forall i : nat, QeqT (f i) (g i)) -> QeqT (sum_upto N f) (sum_upto N g).
Proof.
  intros N f g H. apply qeq_imp_qeqT. induction N as [| N IH].
  - cbn [sum_upto]. ring.
  - cbn [sum_upto]. rewrite IH. rewrite (qeqT_imp_qeq _ _ (H N)). ring.
Defined.

(* The zero function sums to zero. *)
Lemma lnf_sum_zero : forall N : nat, QeqT (sum_upto N (fun _ : nat => 0%Q)) 0%Q.
Proof.
  intros N. apply qeq_imp_qeqT. induction N as [| N IH].
  - cbn [sum_upto]. ring.
  - cbn [sum_upto]. rewrite IH. ring.
Defined.

(* Inner zero-width sums vanish (the nil step of the swap). *)
Lemma lnf_sum_zero_gen : forall (N : nat) (f : nat -> nat -> Q),
  QeqT (sum_upto N (fun j : nat => sum_upto 0 (fun i : nat => f i j))) 0%Q.
Proof.
  intros N f. apply qeq_imp_qeqT. induction N as [| N IH].
  - cbn [sum_upto]. ring.
  - cbn [sum_upto]. rewrite IH. ring.
Defined.

(* Sums distribute over pointwise addition. *)
Lemma lnf_sum_plus : forall (N : nat) (f g : nat -> Q),
  QeqT (sum_upto N (fun i : nat => (f i + g i)%Q))
       (sum_upto N f + sum_upto N g)%Q.
Proof.
  intros N f g. apply qeq_imp_qeqT. induction N as [| N IH].
  - cbn [sum_upto]. ring.
  - cbn [sum_upto]. rewrite IH. ring.
Defined.

(* Left constant extraction (library form lnt_sum_scale). *)
Lemma lnf_sum_scale_l : forall (N : nat) (c : Q) (f : nat -> Q),
  QeqT (sum_upto N (fun i : nat => (c * f i)%Q)) (c * sum_upto N f)%Q.
Proof. intros N c f. exact (lnt_sum_scale N c f). Defined.

(* Right constant extraction. *)
Lemma lnf_sum_scale_r : forall (N : nat) (f : nat -> Q) (c : Q),
  QeqT (sum_upto N (fun i : nat => (f i * c)%Q)) (sum_upto N f * c)%Q.
Proof.
  intros N f c. apply qeq_imp_qeqT. induction N as [| N IH].
  - cbn [sum_upto]. ring.
  - cbn [sum_upto]. rewrite IH. ring.
Defined.

(* Main piece of this layer: the finite double-sum swap, by inner  *)
(* induction on M (nil step: zero-width inner sums; cons step: sum *)
(* distribution).                                                  *)
Theorem lnf_fubini_T : forall (M N : nat) (f : nat -> nat -> Q),
  QeqT (sum_upto M (fun i => sum_upto N (fun j => f i j)))
       (sum_upto N (fun j => sum_upto M (fun i => f i j))).
Proof.
  intros M N f. apply qeq_imp_qeqT. revert N f.
  induction M as [| m IH]; intros N f.
  - apply Qeq_sym. exact (qeqT_imp_qeq _ _ (lnf_sum_zero_gen N f)).
  - change (sum_upto (Datatypes.S m)
              (fun i : nat => sum_upto N (fun j : nat => f i j)))
      with (sum_upto m (fun i : nat => sum_upto N (fun j : nat => f i j))
            + sum_upto N (fun j : nat => f m j))%Q.
    rewrite (IH N f).
    change (sum_upto N
              (fun j : nat => sum_upto (Datatypes.S m) (fun i : nat => f i j)))
      with (sum_upto N (fun j : nat => sum_upto m (fun i : nat => f i j)
                                                   + f m j))%Q.
    apply Qeq_sym.
    exact (qeqT_imp_qeq _ _ (lnf_sum_plus N
               (fun j : nat => sum_upto m (fun i : nat => f i j))
               (fun j : nat => f m j))).
Defined.

(* Corollary: coefficient extraction across the swap -- the     *)
(* coefficient family stays outside, the summed family inside.  *)
Theorem lnf_swap_scale : forall (J M : nat) (c : nat -> Q) (g : nat -> nat -> Q),
  QeqT (sum_upto J (fun j => (c j * sum_upto M (fun k => g j k))%Q))
       (sum_upto M (fun k => sum_upto J (fun j => (c j * g j k)%Q))).
Proof.
  intros J M c g. apply qeq_imp_qeqT.
  transitivity (sum_upto J (fun j => sum_upto M (fun k => (c j * g j k)%Q)))%Q.
  - apply qeqT_imp_qeq. apply lnf_sum_ext. intro i.
    apply lnt_QeqT_sym. apply lnf_sum_scale_l.
  - exact (qeqT_imp_qeq _ _ (lnf_fubini_T J M (fun j k : nat => (c j * g j k)%Q))).
Defined.

(* Numeric anchor 1: the 3 x 2 pole rectangle swap, vm_compute pin. *)
Theorem lnf_anchor_fubini :
  QeqT (sum_upto 3 (fun i => sum_upto 2 (fun k => lnt_pterm i k)))
       (sum_upto 2 (fun k => sum_upto 3 (fun i => lnt_pterm i k))).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 2: carrier instances over the pole family.           *)
(* ============================================================ *)

(* The ln 2 series step core: c_k = 1/((k+1) * 2^(k+1)). *)
Definition lnf_ln2core (k : nat) : Q :=
  ((1 # 1)%Q / ((Z.of_nat (Datatypes.S k) # 1)
                * q_pow (2 # 1)%Q (Datatypes.S k)))%Q.

(* The (n,k) factorization of the pole term:                     *)
(*   lnt_pterm n k = C(n+k,n) * c_k,                             *)
(* the termwise hand-off point of the pole expansion.            *)
Theorem lnf_pterm_core : forall n k : nat,
  QeqT (lnt_pterm n k)
       ((Z.of_nat (bkC (n + k) n) # 1) * lnf_ln2core k)%Q.
Proof.
  intros n k. apply qeq_imp_qeqT.
  unfold lnt_pterm, lnf_ln2core, Qdiv. ring.
Defined.

(* Rectangular swap of the binomial coefficients against the pole *)
(* family: grouped by Laurent index (left) or by pole order       *)
(* (right); the swap holds for any family.                        *)
Theorem lnf_bv_pole_swap : forall (n J M : nat),
  QeqT (sum_upto J (fun j => (bv_c n j * sum_upto M (fun k => lnt_pterm (j - n) k))%Q))
       (sum_upto M (fun k => sum_upto J (fun j => (bv_c n j * lnt_pterm (j - n) k)%Q))).
Proof.
  intros n J M.
  exact (lnf_swap_scale J M (fun j : nat => bv_c n j)
                         (fun j k : nat => lnt_pterm (j - n) k)).
Defined.

(* Numeric anchor 2: the n = 1, J = 3, M = 2 coefficient rectangle. *)
Theorem lnf_anchor_bv_swap :
  QeqT (sum_upto 3 (fun j => (bv_c 1 j * sum_upto 2 (fun k => lnt_pterm (j - 1) k))%Q))
       (sum_upto 2 (fun k => sum_upto 3 (fun j => (bv_c 1 j * lnt_pterm (j - 1) k)%Q))).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Range split of the carrier partial sums (Cauchy-glue input). *)
Theorem lnf_psum_range : forall (n M d : nat),
  QeqT (lnr_psum n (M + d))
       (lnr_psum n M
          + sum_upto d (fun i : nat => lnt_pterm n (M + Datatypes.S i)))%Q.
Proof. intros n M d. exact (lnt_sum_range d M (lnt_pterm n)). Defined.

(* The Beta-weighted family of the I_n reading:                   *)
(*   lnf_bterm n k = C(n+k,n)/2^k * B(n+k+1, n+1)                 *)
(* with the Beta integral in factorial form (q_fact).             *)
Definition lnf_bterm (n k : nat) : Q :=
  (((Z.of_nat (bkC (n + k) n) # 1) / q_pow (2 # 1)%Q k) *
   ((q_fact n * q_fact (n + k)) / q_fact (2 * n + k + 1)))%Q.

(* Every weighted term is strictly positive. *)
Theorem lnf_bterm_pos : forall n k : nat, QltT 0 (lnf_bterm n k).
Proof.
  intros n k. apply Qlt_to_QltT. unfold lnf_bterm, Qdiv.
  apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat.
    + assert (HbP : (1 <= bkC (n + k) n)%nat)
        by (apply NatLe_drop; apply bkC_pos; apply NatLe_lift; lia).
      assert (Hz : (0 <= Z.of_nat (bkC (n + k) n))%Z) by apply Nat2Z.is_nonneg.
      unfold Qlt. cbn [Qnum Qden Qmult Pos.mul]. lia.
    + apply Qinv_lt_0_compat. apply QltT_to_Qlt. apply lnt_pow2_pos.
  - apply Qmult_lt_0_compat.
    + apply Qmult_lt_0_compat; apply QltT_to_Qlt; apply q_fact_pos.
    + apply Qinv_lt_0_compat. apply QltT_to_Qlt. apply q_fact_pos.
Defined.

(* Numeric anchor 3: the weighted head term lnf_bterm 1 0 = 1/6. *)
Theorem lnf_anchor_bterm10 : QeqT (lnf_bterm 1 0) (1 # 6)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Machine separation of the two families at (1,0): the unweighted *)
(* head term is 1/2, the weighted one is 1/6, so the decidable Q   *)
(* equality pin computes to false. (The Prop Not-face is derivable *)
(* from this pin via the stdlib Qeq_bool_neq lemma.)               *)
Theorem lnf_sep_carrier_bterm :
  Id (Qeq_bool (lnt_pterm 1 0) (lnf_bterm 1 0)) false.
Proof. vm_compute. exact id_refl. Defined.

(* Identity-leg transfer along real_eq: any Real family pointwise  *)
(* equal to lnr_Ireal inherits the identity leg proven there; the  *)
(* swap machinery of this piece manufactures the leg premise.      *)
Theorem lnf_reorder_leg_conditional : forall (I : ri_Iface),
  (forall p : nat, real_eq (I p) (lnr_Ireal p)) ->
  ri_identity_leg lnr_Ireal -> ri_identity_leg I.
Proof. intros I HI Hleg. exact (lnr_identity_leg_transfer I HI Hleg). Defined.

(* ============================================================ *)
(* Section 3: error limbs.                                      *)
(* ============================================================ *)

(* Tail-gap canceler: from the prefix inequality                 *)
(*   sum_{k<S(M+d)} f k <= sum_{k<S M} f k + G                    *)
(* read off the tail bound sum_{i<d} f (M+1+i) <= G: the QeqT    *)
(* premise moves the left side along the range-split equality *)
(* and the common prefix is cancelled in one step.               *)
Lemma lnf_range_gap_cancel : forall (f : nat -> Q) (M d : nat) (G : Q),
  QleT' (sum_upto (Datatypes.S (M + d)) f)
        (sum_upto (Datatypes.S M) f + G)%Q ->
  QleT' (sum_upto d (fun i : nat => f (M + Datatypes.S i))) G.
Proof.
  intros f M d G Hg.
  pose proof (lnt_sum_range d M f) as Hr.
  apply Qle_to_QleT'.
  apply (proj1 (Qplus_le_r
                  (sum_upto d (fun i : nat => f (M + Datatypes.S i))) G
                  (sum_upto (Datatypes.S M) f))).
  exact (QleT'_to_Qle _ _ (lnt_leT'_eq_l _ _ _ Hr Hg)).
Defined.

(* Termwise transport: nonnegative coefficients times per-limb   *)
(* bounds sum to the product bound.                              *)
Theorem lnf_tail_transport : forall (c : nat -> Q) (T E : nat -> Q) (J : nat),
  (forall j : nat, NatLe (Datatypes.S j) J -> QleT' 0 (c j)) ->
  (forall j : nat, NatLe (Datatypes.S j) J -> QleT' (T j) (E j)) ->
  QleT' (sum_upto J (fun j => (c j * T j)%Q))
        (sum_upto J (fun j => (c j * E j)%Q)).
Proof.
  intros c T E J Hc HE. apply lnt_sum_le. intros i Hi.
  apply qleT'_mult_compat_l.
  - apply Hc. exact Hi.
  - apply HE. exact Hi.
Defined.

(* Pole-face tail gap (tail-only form):                          *)
(*   sum_{i<d} u(n, M+1+i) <= 2^(n+1) * (3/4)^(S M - 2n).        *)
Theorem lnf_pole_tail_gap : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto d (fun i : nat => lnt_pterm n (M + Datatypes.S i)))
        ((q_pow (2 # 1)%Q (Datatypes.S n)
          * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
Proof.
  intros n M d Hn HM.
  apply (lnf_range_gap_cancel (fun k : nat => lnt_pterm n k) M d).
  apply lnt_gap_geo; assumption.
Defined.

(* Pole-face reordering error limb: coefficients against per-limb *)
(* pole tails. The geometric tier applies limbwise through the    *)
(* two window hypotheses (limbs below the pole tier carry a       *)
(* rational constant and enter a different bound).                *)
Theorem lnf_pole_limb : forall (n J M d : nat) (b : nat -> Q),
  (forall j : nat, NatLe (Datatypes.S j) J -> NatLe 1 (j - n)) ->
  (forall j : nat, NatLe (Datatypes.S j) J -> NatLe (2 * (j - n)) (M + 1)) ->
  (forall j : nat, NatLe (Datatypes.S j) J -> QleT' 0 (b j)) ->
  QleT' (sum_upto J (fun j => (b j
                      * sum_upto d (fun i => lnt_pterm (j - n)
                                                    (M + Datatypes.S i)))%Q))
        (sum_upto J (fun j => (b j
                      * (q_pow (2 # 1)%Q (Datatypes.S (j - n))
                         * q_pow (3 # 4)%Q (Datatypes.S M - 2 * (j - n)))%Q)%Q)).
Proof.
  intros n J M d b Hw1 Hw2 Hb.
  apply (lnf_tail_transport b
           (fun j : nat => sum_upto d (fun i : nat => lnt_pterm (j - n)
                                                     (M + Datatypes.S i)))
           (fun j : nat => (q_pow (2 # 1)%Q (Datatypes.S (j - n))
                            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * (j - n)))%Q)
           J Hb).
  intros j Hj. apply lnf_pole_tail_gap.
  - apply Hw1. exact Hj.
  - apply Hw2. exact Hj.
Defined.

(* Sharp-weight tail gap (tail-only form):                       *)
(*   sum_{i<d} w(n, M+1+i) <= 2^(n+3) * (3/4)^(S M - 2n).        *)
Theorem lnf_wtail_geo : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto d (fun i : nat => lnw_wterm n (M + Datatypes.S i)))
        ((q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
          * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q).
Proof.
  intros n M d Hn HM.
  apply (lnf_range_gap_cancel (fun k : nat => lnw_wterm n k) M d).
  apply lnw_wgap_geo; assumption.
Defined.

(* Sharp-weight reordering error limb (final form): the total    *)
(* coefficient mass absorbs the uniform geometric constant.      *)
Theorem lnf_wgap_limb : forall (n J M d : nat) (b : nat -> Q),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  (forall j : nat, NatLe (Datatypes.S j) J -> QleT' 0 (b j)) ->
  QleT' (sum_upto J (fun j => (b j
                      * sum_upto d (fun i => lnw_wterm n
                                                    (M + Datatypes.S i)))%Q))
        ((sum_upto J b)
         * (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
            * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
Proof.
  intros n J M d b Hn HM Hb.
  apply (lnt_leT'_eq_r
    (sum_upto J (fun j => (b j
                   * sum_upto d (fun i => lnw_wterm n
                                                 (M + Datatypes.S i)))%Q))
    (sum_upto J (fun j => (b j
                   * (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
                      * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q))
    ((sum_upto J b)
     * (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
        * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q).
  - apply lnf_sum_scale_r.
  - apply (lnf_tail_transport b
             (fun j : nat => sum_upto d (fun i : nat => lnw_wterm n
                                                   (M + Datatypes.S i)))
             (fun j : nat => (q_pow (2 # 1)%Q
                          (Datatypes.S (Datatypes.S (Datatypes.S n)))
                        * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)
             J Hb).
    intros j Hj. apply lnf_wtail_geo; assumption.
Defined.

(* ============================================================ *)
(* Extractability witnesses (concrete carrier definitions).     *)
(* ============================================================ *)

From Stdlib Require Import Extraction.
Separate Extraction lnf_ln2core lnf_bterm.

(* ============================================================ *)
(* Assumption audit: each piece theorem must report Closed.     *)
(* ============================================================ *)

Print Assumptions lnf_sum_ext.
Print Assumptions lnf_sum_zero.
Print Assumptions lnf_sum_zero_gen.
Print Assumptions lnf_sum_plus.
Print Assumptions lnf_sum_scale_l.
Print Assumptions lnf_sum_scale_r.
Print Assumptions lnf_fubini_T.
Print Assumptions lnf_swap_scale.
Print Assumptions lnf_anchor_fubini.
Print Assumptions lnf_pterm_core.
Print Assumptions lnf_bv_pole_swap.
Print Assumptions lnf_anchor_bv_swap.
Print Assumptions lnf_psum_range.
Print Assumptions lnf_bterm_pos.
Print Assumptions lnf_anchor_bterm10.
Print Assumptions lnf_sep_carrier_bterm.
Print Assumptions lnf_reorder_leg_conditional.
Print Assumptions lnf_range_gap_cancel.
Print Assumptions lnf_tail_transport.
Print Assumptions lnf_pole_tail_gap.
Print Assumptions lnf_pole_limb.
Print Assumptions lnf_wtail_geo.
Print Assumptions lnf_wgap_limb.
