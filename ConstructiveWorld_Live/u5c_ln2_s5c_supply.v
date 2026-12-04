(* ========================================================================= *)
(* Module   : u5c_ln2_s5c_supply                                            *)
(* Mission. Supply-side convergence of the ln2 chain: canonical numerator   *)
(*            A_n := 2^(n+1)*q~_n (central Delannoy, 3^n <= q~_n), the      *)
(*            factorial core, the Z-fraction read-outs of clo_n and         *)
(*            lnf_bterm n 0, the bound clo_n <= lnf_bterm n 0, the strict   *)
(*            separation clo_n < the true-family carrier of lns_bsum, and  *)
(*            the assembly s5c_supply_inhabited: the s4f_rho squeeze plus  *)
(*            the budget face |line_n| <= 4^n*(7/40)^n suffice for         *)
(*            u5c_ln2i_pade_supply X.                                       *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete (Real carrier, QeqT/     *)
(*            QltT/QleT', real_lt/real_le/real_eq), S03_QExp,              *)
(*            SumInvFactEscape, BeukersLists, u5c_ln2_gap2_bridge,         *)
(*            u5c_ln2_assembly, u5c_ln2_seam4, u5c_ln2_s4fill,             *)
(*            u5c_ln2_witness, u5c_ln2_theta_slot, abl_ln2_reorder,        *)
(*            abl_ln2_reorder_assembly, abl_ln2_bsum_cauchy; Stdlib        *)
(*            QArith/ZArith/Arith/Factorial/Lia.                           *)
(* References. The baseline piece of the same name in the source tree      *)
(*            (identical statement inventory); canonical theta 4/5;        *)
(*            q~_n = central Delannoy numbers via bk_Qn_ge_3pow_nat.       *)
(* Constructivity. All statement faces are Set-carried: predicate positions *)
(*            use only decidable Set forms (QeqT/QltT/QleT', real_lt/      *)
(*            real_le/real_eq, sigT); s5c_qdiv_le is restated in Set form  *)
(*            (body via lns_qdiv_le); nat/Z arithmetic helper faces are    *)
(*            ordinary Props (precedent u5c_ln2_wfact_pos). No Qed: every  *)
(*            proof ends Defined; vm_compute only on concrete numeric      *)
(*            pins; zero axioms, admits, or classical logic.               *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                  *)
(*            u5c_ln2_s5c_supply.v (dependency .vo files pre-seeded).      *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import SumInvFactEscape.
Require Import BeukersLists.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_assembly.
Require Import u5c_ln2_seam4.
Require Import u5c_ln2_s4fill.
Require Import u5c_ln2_witness.
Require Import u5c_ln2_theta_slot.
Require Import abl_ln2_reorder.
Require Import abl_ln2_reorder_assembly.
Require Import abl_ln2_bsum_cauchy.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith Arith.Factorial.
From Stdlib Require Import Lia.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0. The canonical numerator and the head-limb positivity       *)
(* (Delannoy discrete core)                                              *)
(* ============================================================ *)

Lemma s5c_fact_pos : forall m : nat, (0 < fact m)%nat.
Proof.
  induction m as [| m IH].
  - simpl. lia.
  - simpl. nia.
Defined.

(* Power lower bound (nat-layer atom): 1 <= b^n whenever 1 <= b. *)
Lemma s5c_pow_ge1 : forall (b n : nat), (1 <= b)%nat -> (1 <= b ^ n)%nat.
Proof.
  intros b n Hb. induction n as [| n IH].
  - cbn [Nat.pow]. lia.
  - cbn [Nat.pow]. lia.
Defined.

(* Canonical numerator: A_n := 2^(n+1) * q~_n, the numerator side of the *)
(* RunAlive normalization 2^(n+1)*q~_n*X - 2^(n+1)*p_n; q~_n is the      *)
(* central Delannoy number carried by bk_Qn_qtilde.                      *)
Definition s5c_lna (n : nat) : Z :=
  Z.of_nat (2 ^ Datatypes.S n * bk_Qn_qtilde n).

(* Head-limb discharge: 0 < A_n, composed from 3^n <= q~_n              *)
(* (bk_Qn_ge_3pow_nat, read out as a nat order by NatLe_drop) and        *)
(* 2^(n+1) >= 2.                                                         *)
Theorem s5c_canA_pos : forall n : nat, QltT 0 ((s5c_lna n) # 1)%Q.
Proof.
  intro n. apply Qlt_to_QltT. unfold Qlt, s5c_lna. cbn [Qnum Qden].
  pose proof (NatLe_drop _ _ (bk_Qn_ge_3pow_nat n)) as H1.
  assert (H2 : (1 <= 3)%nat) by lia.
  pose proof (s5c_pow_ge1 3 n H2) as H3.
  assert (H4 : (1 <= 2)%nat) by lia.
  pose proof (s5c_pow_ge1 2 (Datatypes.S n) H4) as H5.
  assert (Hz : (Z.of_nat 0 < Z.of_nat (2 ^ Datatypes.S n * bk_Qn_qtilde n))%Z)
    by (apply Nat2Z.inj_lt; nia).
  lia.
Defined.

(* Positivity transfer to Qabs (direct carrier for the Qabs face of the  *)
(* head limb).                                                           *)
Lemma s5c_abs_posT : forall q : Q, QltT 0 q -> QltT 0 (Qabs q).
Proof.
  intros q Hq. apply Qlt_to_QltT.
  pose proof (QltT_to_Qlt 0 q Hq) as Hq'.
  destruct q as [n d].
  unfold Qlt, Qabs in Hq' |- *. cbn [Qnum Qden] in Hq' |- *.
  lia.
Defined.

(* Head limb (Qabs form). *)
Theorem s5c_canA_abs_pos : forall n : nat, QltT 0 (Qabs ((s5c_lna n) # 1)%Q).
Proof. intro n. apply s5c_abs_posT. apply s5c_canA_pos. Defined.

(* ============================================================ *)
(* Section 1. The factorial core of the clo witness and                  *)
(* clo_n <= lnf_bterm n 0                                                *)
(* ============================================================ *)

(* wfact is fact (definitionally parallel recursion). *)
Lemma s5c_wfact_Zeq : forall n : nat,
  Z.of_nat (u5c_ln2_wfact n) = Z.of_nat (fact n).
Proof.
  induction n as [| n IH]. reflexivity.
  cbn [u5c_ln2_wfact fact]. rewrite !Nat2Z.inj_mul, IH. reflexivity.
Defined.

(* The Z value of Pos.of_succ_nat (of_succ_nat (S k) folds definitionally *)
(* to the Pos.succ shape).                                                *)
Lemma s5c_pos_succ_Z : forall k : nat,
  (Z.pos (Pos.of_succ_nat k) = Z.of_nat (Datatypes.S k))%Z.
Proof.
  induction k as [| k IH].
  - reflexivity.
  - cbn [Pos.of_succ_nat]. rewrite Pos2Z.inj_succ. rewrite IH.
    rewrite (Nat2Z.inj_succ (Datatypes.S k)). reflexivity.
Defined.

(* Z bridge for the positive factorial wfactp. *)
Lemma s5c_wfactp_Zeq : forall n : nat,
  QeqT ((Z.pos (u5c_ln2_wfactp n)) # 1)%Q ((Z.of_nat (fact n)) # 1)%Q.
Proof.
  induction n as [| n IH].
  - apply qeq_imp_qeqT. reflexivity.
  - assert (Hzp : (Z.pos (u5c_ln2_wfactp (Datatypes.S n))
                    = Z.of_nat (fact (Datatypes.S n)))%Z).
    { cbn [u5c_ln2_wfactp fact]. rewrite Pos2Z.inj_mul, s5c_pos_succ_Z.
      assert (IHq2 : (Z.pos (u5c_ln2_wfactp n) = Z.of_nat (fact n))%Z).
      { pose proof (qeqT_imp_qeq _ _ IH) as H. unfold Qeq in H.
        cbn [Qnum Qden Qmult] in H. rewrite !Z.mul_1_r in H. exact H. }
      rewrite IHq2, (Nat2Z.inj_mul (Datatypes.S n) (fact n)). reflexivity. }
    apply qeq_imp_qeqT. unfold Qeq. cbn [Qnum Qden Qmult].
    rewrite Hzp. reflexivity.
Defined.

(* nat-core inequality: n! * (2n)! * (2n+1)! <= (n!)^2 * (3n+1)!
   (induction step: 2n+2 / 2n+3 unfold along fact(2n+1) and 3n+4 along
   fact(3n+1); after the rewrite fact(2n+1) = (2n+1) * fact(2n) a single
   polynomial certificate remains). *)
Lemma s5c_nat_core : forall n : nat,
  (fact n * fact (2 * n) * fact (2 * n + 1)
     <= fact n * fact n * fact (3 * n + 1))%nat.
Proof.
  induction n as [| n IH].
  - simpl. lia.
  - assert (HE : (fact (2 * n + 1) = Datatypes.S (2 * n) * fact (2 * n))%nat).
    { replace (2 * n + 1)%nat with (Datatypes.S (2 * n))%nat by lia.
      reflexivity. }
    replace (2 * Datatypes.S n + 1)%nat
      with (Datatypes.S (Datatypes.S (2 * n + 1)))%nat by lia.
    replace (2 * Datatypes.S n)%nat
      with (Datatypes.S (2 * n + 1))%nat by lia.
    replace (3 * Datatypes.S n + 1)%nat
      with (Datatypes.S (Datatypes.S (Datatypes.S (3 * n + 1))))%nat by lia.
    cbn [fact] in IH |- *.
    rewrite HE in IH |- *.
    (* Induction synthesis: the goal is coefficient products times IH on
       both sides; the coefficient inequality and IH are discharged
       separately, then rearranged. *)
    assert (Hm : (Datatypes.S n * Datatypes.S (2 * n + 1) * Datatypes.S (2 * n + 1)
                    * Datatypes.S (Datatypes.S (2 * n + 1)) * Datatypes.S (2 * n)
                    * (fact n * fact (2 * n) * (Datatypes.S (2 * n) * fact (2 * n)))
                  <= (Datatypes.S n * Datatypes.S n
                       * Datatypes.S (Datatypes.S (Datatypes.S (3 * n + 1)))
                       * Datatypes.S (Datatypes.S (3 * n + 1))
                       * Datatypes.S (3 * n + 1)
                       * (fact n * fact n * fact (3 * n + 1))))%nat).
    { apply Nat.mul_le_mono.
      - nia.
      - exact IH. }
    nia.
Defined.

(* Q division is multiplication by Qinv (the definitional face). *)
Lemma s5c_qdiv_mult : forall p q : Q, QeqT (p / q) (p * Qinv q).
Proof. intros p q. apply qeq_imp_qeqT. unfold Qdiv. reflexivity. Defined.

(* Q fraction order: a / b <= c / d from a * d <= c * b, in Set form
   (double one-sided multiplication, Qinv kept abstract throughout;
   body via the landed Set-form carrier lns_qdiv_le). *)
Lemma s5c_qdiv_le : forall a b c d : Q,
  QltT 0 b -> QltT 0 d -> QleT' (a * d) (c * b) -> QleT' (a / b) (c / d).
Proof.
  intros a b c d Hb Hd Hab.
  exact (lns_qdiv_le a b c d Hb Hd Hab).
Defined.

(* Denominator-positive bridges: the 1/1 division form and the qmake *)
(* division form.                                                     *)
Lemma s5c_qone_div : QeqT ((1 # 1) / 1)%Q (1 # 1)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma s5c_qmake_div : forall (A : Z) (p : positive),
  QeqT ((A # p)%Q) (((A # 1) / ((Z.pos p) # 1))%Q).
Proof.
  intros A p. apply qeq_imp_qeqT. unfold Qdiv, Qinv, Qeq.
  simpl. ring.
Defined.

Lemma s5c_qdiv_den : forall (N : Z) (p : positive) (z : Z),
  QeqT ((Z.pos p) # 1)%Q ((z # 1)%Q) ->
  QeqT ((N # 1) / ((Z.pos p) # 1))%Q ((N # 1) / ((z # 1))%Q).
Proof.
  intros N p z H. apply qeq_imp_qeqT. unfold Qdiv. apply Qmult_comp.
  - apply Qeq_refl.
  - pose proof (qeqT_imp_qeq _ _ H) as Hq.
    unfold Qeq in Hq. cbn [Qnum Qden Qmult] in Hq.
    rewrite !Z.mul_1_r in Hq. rewrite <- Hq. reflexivity.
Defined.

Lemma s5c_qeqT_mult_r : forall c a b : Q, QeqT a b -> QeqT (a * c) (b * c).
Proof.
  intros c a b H. apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ H) as Hq.
  apply (Qmult_comp a b Hq c c (Qeq_refl c)).
Defined.

(* Numerator congruence: QeqT a b -> QeqT (a / q) (b / q) (pure chain of
   s5c_qdiv_mult / s5c_qeqT_mult_r over the p * Qinv q face of Qdiv). *)
Lemma s5c_qdiv_num_compat : forall a b q : Q, QeqT a b -> QeqT (a / q) (b / q).
Proof.
  intros a b q H.
  apply (gap2_qeqT_trans _ (b * Qinv q)).
  - apply (gap2_qeqT_trans _ (a * Qinv q)).
    + apply s5c_qdiv_mult.
    + apply (s5c_qeqT_mult_r _ _ _ H).
  - apply qeq_imp_qeqT. apply (Qeq_sym _ _ (qeqT_imp_qeq _ _ (s5c_qdiv_mult b q))).
Defined.

(* clo bridge: clo_n == (n! * (2n)!) / (3n+1)! as a Z-fraction division. *)
Lemma s5c_clo_form : forall n : nat,
  QeqT (u5c_ln2_clo_witness n)
       (((Z.of_nat (fact n * fact (2 * n))) # 1) /
        ((Z.of_nat (fact (3 * n + 1))) # 1))%Q.
Proof.
  intro n.
  assert (Hnum : QeqT (((Z.of_nat (u5c_ln2_wfact n) * Z.of_nat (u5c_ln2_wfact (2 * n))) # 1)%Q)
                       (((Z.of_nat (fact n * fact (2 * n))) # 1)%Q)).
  { apply qeq_imp_qeqT.
    rewrite (s5c_wfact_Zeq n), (s5c_wfact_Zeq (2 * n)).
    rewrite (Nat2Z.inj_mul (fact n) (fact (2 * n))). reflexivity. }
  apply (gap2_qeqT_trans _ (((Z.of_nat (u5c_ln2_wfact n) * Z.of_nat (u5c_ln2_wfact (2 * n))) # 1) /
           ((Z.pos (u5c_ln2_wfactp (3 * n + 1))) # 1))%Q).
  - apply s5c_qmake_div.
  - apply (gap2_qeqT_trans _ (((Z.of_nat (u5c_ln2_wfact n) * Z.of_nat (u5c_ln2_wfact (2 * n))) # 1) /
           ((Z.of_nat (fact (3 * n + 1))) # 1))%Q).
    + apply (s5c_qdiv_den _ _ _ (s5c_wfactp_Zeq (3 * n + 1))).
    + apply (s5c_qdiv_num_compat _ _ _ Hnum).
Defined.

(* lnf head-term bridge: lnf_bterm n 0 == ((n!)^2) / (2n+1)! as a
   Z-fraction division (the bkC diagonal read out through id_eq_SI, then
   the q_fact bridges close it step by step). *)
Lemma s5c_lnf0_form : forall n : nat,
  QeqT (lnf_bterm n 0)
       ((((1 # 1) / 1) * (((Z.of_nat (fact n) # 1) * (Z.of_nat (fact n) # 1)) /
          ((Z.of_nat (fact (2 * n + 1))) # 1)))%Q).
Proof.
  intro n. unfold lnf_bterm.
  replace (n + 0)%nat with n by lia.
  replace (2 * n + 0 + 1)%nat with (2 * n + 1)%nat by lia.
  rewrite (id_eq_SI nat (bkC n n) 1%nat (bkC_diag n)).
  cbn [q_pow].
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (sif_qfact_Z n)).
  rewrite (qeqT_imp_qeq _ _ (sif_qfact_Z (2 * n + 1))).
  reflexivity.
Defined.

(* The 1/1 factor of the lnf_bterm n 0 read-out is inert. *)
Lemma s5c_one_factor : forall M : Q, QeqT (((1 # 1) / 1) * M) M.
Proof.
  intro M. apply (gap2_qeqT_trans _ (1 * M)).
  - apply (s5c_qeqT_mult_r _ _ _ s5c_qone_div).
  - apply qeq_imp_qeqT. apply (Qmult_1_l M).
Defined.

(* Main inequality: clo_n <= lnf_bterm n 0. *)
Theorem s5c_clo_le_bterm0 : forall n : nat,
  QleT' (u5c_ln2_clo_witness n) (lnf_bterm n 0).
Proof.
  intro n.
  pose proof (s5c_clo_form n) as Hcf.
  pose proof (s5c_lnf0_form n) as Hlf.
  pose proof (s5c_one_factor
                (((Z.of_nat (fact n) # 1) * (Z.of_nat (fact n) # 1)) /
                 ((Z.of_nat (fact (2 * n + 1))) # 1))%Q) as Hof.
  assert (HlfM : QeqT (lnf_bterm n 0)
                       (((Z.of_nat (fact n) # 1) * (Z.of_nat (fact n) # 1)) /
                        ((Z.of_nat (fact (2 * n + 1))) # 1))%Q).
  { exact (gap2_qeqT_trans _ _ _ Hlf Hof). }
  apply (qleT'_trans _ (((Z.of_nat (fact n * fact (2 * n))) # 1) /
          ((Z.of_nat (fact (3 * n + 1))) # 1))%Q).
  - apply qeq_leT'. exact Hcf.
  - apply (qleT'_trans _ (((Z.of_nat (fact n) # 1) * (Z.of_nat (fact n) # 1)) /
              ((Z.of_nat (fact (2 * n + 1))) # 1))%Q).
    + apply (s5c_qdiv_le ((Z.of_nat (fact n * fact (2 * n))) # 1)
              ((Z.of_nat (fact (3 * n + 1))) # 1)
              (((Z.of_nat (fact n) # 1) * (Z.of_nat (fact n) # 1))%Q)
              ((Z.of_nat (fact (2 * n + 1))) # 1)).
      * apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden].
        assert (Hz : (Z.of_nat 0 < Z.of_nat (fact (3 * n + 1)))%Z)
          by (apply Nat2Z.inj_lt; apply s5c_fact_pos).
        lia.
      * apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden].
        assert (Hz : (Z.of_nat 0 < Z.of_nat (fact (2 * n + 1)))%Z)
          by (apply Nat2Z.inj_lt; apply s5c_fact_pos).
        lia.
      * apply Qle_to_QleT'.
        assert (Hz : (Z.of_nat (fact n * fact (2 * n) * fact (2 * n + 1))
                       <= Z.of_nat (fact n * fact n * fact (3 * n + 1)))%Z)
          by (apply Nat2Z.inj_le; apply s5c_nat_core).
        assert (E1 : (Z.of_nat (fact n * fact (2 * n) * fact (2 * n + 1))
                       = Z.of_nat (fact n * fact (2 * n)) *
                         Z.of_nat (fact (2 * n + 1)))%Z)
          by (rewrite !Nat2Z.inj_mul; reflexivity).
        assert (E2 : (Z.of_nat (fact n * fact n * fact (3 * n + 1))
                       = Z.of_nat (fact n * fact n) *
                         Z.of_nat (fact (3 * n + 1)))%Z)
          by (rewrite !Nat2Z.inj_mul; reflexivity).
        assert (E0 : (Z.of_nat (fact n * fact n)
                       = Z.of_nat (fact n) * Z.of_nat (fact n))%Z)
          by (rewrite Nat2Z.inj_mul; reflexivity).
        unfold Qle, Qmult. cbn [Qnum Qden Qmult].
        rewrite E1, E2, E0 in Hz. nia.
    + apply qeq_leT'.
      apply (qeq_imp_qeqT _ _ (Qeq_sym _ _ (qeqT_imp_qeq _ _ HlfM))).
Defined.

(* ============================================================ *)
(* Section 2. The lower limb: clo_n < the true-family carrier            *)
(* (separation amount lnf_bterm n 1)                                     *)
(* ============================================================ *)

(* 0 < t implies x < x + t (QltT form). *)
Lemma s5c_ltT_add_r : forall x t : Q, QltT 0 t -> QltT x (x + t).
Proof.
  intros x t Ht.
  pose proof (QltT_to_Qlt 0 t Ht) as Hq.
  pose proof (proj2 (Qplus_lt_l 0 t x) Hq) as Hq2.
  apply (qltT_eq_compat_r (x + t)%Q (t + x)%Q x).
  - apply qeq_imp_qeqT. ring.
  - apply (qltT_eq_compat_l (0 + x)%Q x (t + x)).
    + apply qeq_imp_qeqT. ring.
    + apply Qlt_to_QltT. exact Hq2.
Defined.

(* 0 <= s implies 0 < t + s (QltT / QleT' composition). *)
Lemma s5c_ltT_plus_leT0 : forall t s : Q, QltT 0 t -> QleT' 0 s -> QltT 0 (t + s).
Proof.
  intros t s Ht Hs.
  apply (qltT_eq_compat_l (0 + 0)%Q 0 (t + s)).
  - apply qeq_imp_qeqT. ring.
  - apply (qltT_plus_leT'_ltT 0 t 0 s).
    + exact Ht.
    + exact Hs.
Defined.

(* Lower limb: clo_n < the true-family carrier (monotone partial sums of *)
(* the true family, domination by the first two terms, and the strictly  *)
(* positive separation amount). *)
Theorem s5c_clo_lt_carrier : forall n : nat,
  real_lt (real_const (u5c_ln2_clo_witness n))
          (u5c_lns_Ibreal lns_bsum lnb2_cauchy n).
Proof.
  intro n. unfold real_lt.
  exists (lnf_bterm n 1). split.
  - apply lnf_bterm_pos.
  - exists 2%nat. intros k Hk.
    change (projT1 (real_const (u5c_ln2_clo_witness n)) k)
      with (u5c_ln2_clo_witness n).
    unfold u5c_lns_Ibreal, u5c_lnr_Ireal_pack. cbn [projT1].
    pose proof (s5c_clo_le_bterm0 n) as Hclo.
    pose proof (lnf_bterm_pos n 2) as Hpos2.
    pose proof (lns_bsum_mono n 2 k Hk) as Hge2.
    assert (H2eq : lns_bsum n 2
                   == (lnf_bterm n 0 + lnf_bterm n 2 + lnf_bterm n 1)%Q).
    { unfold lns_bsum. cbn [sum_upto]. ring. }
    assert (Hclt : QltT (u5c_ln2_clo_witness n)
                        (lnf_bterm n 0 + lnf_bterm n 2)%Q).
    { apply (qltT_leT'_ltT (u5c_ln2_clo_witness n)
               (u5c_ln2_clo_witness n + lnf_bterm n 2)%Q).
      - apply s5c_ltT_add_r. exact Hpos2.
      - apply qleT'_plus_compat. exact Hclo. apply qleT'_refl. }
    pose proof (QltT_to_Qlt _ _ Hclt) as Hclt'.
    pose proof (proj2 (Qplus_lt_l _ _ (lnf_bterm n 1)) Hclt') as Hb'.
    assert (HB : QltT (u5c_ln2_clo_witness n + lnf_bterm n 1)%Q
                      (lnf_bterm n 0 + lnf_bterm n 2 + lnf_bterm n 1)%Q).
    { apply Qlt_to_QltT. exact Hb'. }
    assert (HC : QltT (u5c_ln2_clo_witness n + lnf_bterm n 1)%Q (lns_bsum n k)).
    { apply (qltT_leT'_ltT _ (lnf_bterm n 0 + lnf_bterm n 2 + lnf_bterm n 1)%Q).
      - exact HB.
      - apply (qleT'_trans _ (lns_bsum n 2)).
        + apply qeq_leT'.
          apply (qeq_imp_qeqT _ _
                   (Qeq_sym _ _ (qeqT_imp_qeq _ _ (qeq_imp_qeqT _ _ H2eq)))).
        + exact Hge2. }
    pose proof (QltT_to_Qlt _ _ HC) as Hcc.
    pose proof (proj2 (Qplus_lt_l _ _ ((- u5c_ln2_clo_witness n)%Q)) Hcc) as Hd.
    apply (qltT_eq_compat_l
             ((u5c_ln2_clo_witness n + lnf_bterm n 1)
               + (- u5c_ln2_clo_witness n))%Q
             (lnf_bterm n 1)
             (lns_bsum n k - u5c_ln2_clo_witness n)%Q).
    + apply qeq_imp_qeqT. field.
    + apply Qlt_to_QltT. exact Hd.
Defined.

(* ============================================================ *)
(* Section 3. The five-layer supply convergence assembly                 *)
(* ============================================================ *)

Theorem s5c_supply_inhabited :
  forall (X : Real) (Bmod : nat -> Z),
    (forall n : nat, forall eps : Q, QltT 0 eps ->
       sigT (fun N : nat => forall k : nat, NatLe N k ->
               QltT (Qabs (s4f_rho X s5c_lna Bmod n k)) eps)) ->
    (forall n : nat,
       real_le (u5c_ln2b_line X s5c_lna Bmod n)
               (real_const (q_pow (4 # 1)%Q n * q_pow (7 # 40)%Q n))) ->
    u5c_ln2i_pade_supply X.
Proof.
  intros X Bmod Hrho Hbudget.
  apply (u5c_gap2_bridge X s5c_lna Bmod u5c_ln2_clo_witness (4 # 5)%Q
           (u5c_lns_Ibreal lns_bsum lnb2_cauchy)).
  unfold u5c_gap2_slot.
  split.
  - exact gap2_theta_45_lt1.
  - split.
    + intro n. apply s5c_canA_abs_pos.
    + split.
      * intro n. apply u5c_ln2_witness_pos.
      * split.
        -- intro n. exact (s4f_content X s5c_lna Bmod n (Hrho n)).
        -- split.
           ++ intro n. exact (inl (s5c_clo_lt_carrier n)).
           ++ intro n.
              exact (u5c_ln2_theta_slot_face_of_budget X s5c_lna Bmod
                       (u5c_lns_Ibreal lns_bsum lnb2_cauchy)
                       (fun n0 : nat => s4f_content X s5c_lna Bmod n0 (Hrho n0))
                       Hbudget n).
Defined.

(* ============================================================ *)
(* Section 4. RunAlive numeric anchors (exact Q evaluation at fixed      *)
(* small arguments)                                                      *)
(* ============================================================ *)

Theorem s5c_runalive_clo2 :
  QltT (u5c_ln2_clo_witness 2) (lnf_bterm 2 0).
Proof. vm_compute. reflexivity. Defined.

Theorem s5c_runalive_sep13 :
  QltT (lnf_bterm 1 1) (lns_bsum 1 3 - u5c_ln2_clo_witness 1)%Q.
Proof. vm_compute. reflexivity. Defined.

Theorem s5c_runalive_budget2 :
  QleT' (lns_bsum 2 20) (q_pow (7 # 10)%Q 2).
Proof. vm_compute. reflexivity. Defined.

Theorem s5c_runalive_q2 :
  QeqT (Z.of_nat (bk_Qn_qtilde 2) # 1)%Q (13 # 1)%Q.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 5. Extraction and assumption audit                            *)
(* ============================================================ *)

Separate Extraction u5c_ln2_clo_witness s5c_lna.

Print Assumptions s5c_fact_pos.
Print Assumptions s5c_pow_ge1.
Print Assumptions s5c_canA_pos.
Print Assumptions s5c_abs_posT.
Print Assumptions s5c_canA_abs_pos.
Print Assumptions s5c_wfact_Zeq.
Print Assumptions s5c_pos_succ_Z.
Print Assumptions s5c_wfactp_Zeq.
Print Assumptions s5c_nat_core.
Print Assumptions s5c_qdiv_mult.
Print Assumptions s5c_qdiv_le.
Print Assumptions s5c_qone_div.
Print Assumptions s5c_qmake_div.
Print Assumptions s5c_qdiv_den.
Print Assumptions s5c_qeqT_mult_r.
Print Assumptions s5c_qdiv_num_compat.
Print Assumptions s5c_one_factor.
Print Assumptions s5c_clo_form.
Print Assumptions s5c_lnf0_form.
Print Assumptions s5c_clo_le_bterm0.
Print Assumptions s5c_ltT_add_r.
Print Assumptions s5c_ltT_plus_leT0.
Print Assumptions s5c_clo_lt_carrier.
Print Assumptions s5c_supply_inhabited.
Print Assumptions s5c_runalive_clo2.
Print Assumptions s5c_runalive_sep13.
Print Assumptions s5c_runalive_budget2.
Print Assumptions s5c_runalive_q2.
