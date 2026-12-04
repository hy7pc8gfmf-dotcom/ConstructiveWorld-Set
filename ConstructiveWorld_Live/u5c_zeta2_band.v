(* ===================================================================== *)
(* Module   : u5c_zeta2_band                                             *)
(* Mission. Window-free pointwise cap for the zeta(2) line: with Wt n j   *)
(*   := zb2_term n j * (j+1) * (j+2), prove forall m j, 8 <= m ->         *)
(*   Wt (S m) j <= (1/10)^(m+1). Route = same-column cross-step transfer: *)
(*   row-ratio identity Wt(S n,k)*(2n+k+2)^2(2n+k+3)^2 ==                 *)
(*   Wt(n,k)*(n+1)(n+k+1)^3 (Pascal step identity C(n+k+1,S n)*(S n) =    *)
(*   C(n+k,n)*(n+k+1) cubed); transfer inequality 10*(n+1)(n+k+1)^3 <=    *)
(*   (2n+k+2)^2(2n+k+3)^2 on n >= 2, k <= S n; cap step cap(n,k) ->       *)
(*   cap(S n,k); whole-row induction, base n = 9, right edge fall chain.  *)
(* Dependencies. S01_BaseRing (NatLe/NatLe_lift/NatLe_drop);              *)
(*   S02_CauchyComplete (QeqT/QleT'/QltT and Q bridges); S03_QExp         *)
(*   (q_fact/q_pow); BeukersLists (bkC); abl_z2_itg_carrier (zb2_term);   *)
(*   u5c_zeta2_gapA; u5c_zeta2_a1_sign (zb2_ia_natpos_lt/ge,              *)
(*   zb2_ia_natpos_ltP, zb2_ia_cancel_rP); u5c_zeta2_sup (zb2_sup_Wt,     *)
(*   zb2_sup_qeq_cancel_r, zb2_sup_P4_lt, zb2_sup_fall_chain);            *)
(*   u5c_zeta2_sup2 (Pascal bridge, q_fact positivity, tenth-power        *)
(*   inverse, m = 8 window); Stdlib QArith/ZArith/Arith/Lia/Setoid.       *)
(* References. Beukers, Bull. London Math. Soc. 11 (1979), series         *)
(*   estimate; same-column decay ratio bounded by 1 on the whole band.    *)
(* Constructivity. All seven statements are Set-carried on the decidable  *)
(*   boolean-identity faces QeqT/QleT'/NatLe; zero Prop components in     *)
(*   any carrier (no sigT forms); nat hypotheses enter statements only    *)
(*   as NatLe and are dropped inside proof bodies via NatLe_drop; the     *)
(*   helper zb2b_natq_ge0 is a proof-side Prop bridge only; every item    *)
(*   is closed Defined (zero Qed); zero axioms, zero admits, zero         *)
(*   classical logic.                                                     *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                 *)
(*   u5c_zeta2_band.v (dependency .vo files pre-seeded in the same root). *)
(* ===================================================================== *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp BeukersLists.
Require Import abl_z2_itg_carrier.
Require Import u5c_zeta2_gapA u5c_zeta2_a1_sign u5c_zeta2_sup u5c_zeta2_sup2.

Open Scope Q_scope.

(* ===================================================================== *)
(* Section 1: Pascal step identity bkC(n+k+1,S n)*(S n) == bkC(n+k,n)*(n+k+1) *)
(* ===================================================================== *)

Lemma zb2b_step1 : forall n k : nat,
  QeqT ((Z.of_nat (bkC (n + k + 1) (Datatypes.S n)) # 1) * (Z.of_nat (Datatypes.S n) # 1))
       ((Z.of_nat (bkC (n + k) n) # 1) * (Z.of_nat (n + k + 1) # 1)).
Proof.
  intros n k.
  pose proof (zb2s2_qfact_bkC_bridge (Datatypes.S n + k) (Datatypes.S n)
               (NatLe_lift (Datatypes.S n) (Datatypes.S n + k) ltac:(lia))) as HB1T.
  pose proof (qeqT_imp_qeq _ _ HB1T) as HB1.
  replace (Datatypes.S n + k - Datatypes.S n)%nat with k%nat in HB1 by lia.
  replace (Datatypes.S n + k)%nat with (n + k + 1)%nat in HB1 by lia.
  pose proof (zb2s2_qfact_bkC_bridge (n + k) n (NatLe_lift n (n + k) ltac:(lia))) as HB0T.
  pose proof (qeqT_imp_qeq _ _ HB0T) as HB0.
  replace (n + k - n)%nat with k%nat in HB0 by lia.
  assert (QS1' : q_fact (Datatypes.S n) == (Z.of_nat (Datatypes.S n) # 1) * q_fact n) by reflexivity.
  assert (QSk1 : q_fact (n + k + 1) == (Z.of_nat (n + k + 1) # 1) * q_fact (n + k)).
  { replace (n + k + 1)%nat with (Datatypes.S (n + k))%nat by lia. reflexivity. }
  pose proof (zb2s2_qfact_pos (Datatypes.S n)) as Hpa.
  pose proof (zb2s2_qfact_pos n) as Hpb.
  pose proof (zb2s2_qfact_pos k) as Hpc.
  assert (HWposT : QltT 0 ((q_fact (Datatypes.S n) * (q_fact n * q_fact k))%Q)).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. exact Hpa.
    - apply Qmult_lt_0_compat.
      + apply QltT_to_Qlt. exact Hpb.
      + apply QltT_to_Qlt. exact Hpc. }
  apply (zb2_sup_qeq_cancel_r _ _ _ HWposT).
  apply qeq_imp_qeqT.
  assert (HregL : ((Z.of_nat (bkC (n + k + 1) (Datatypes.S n)) # 1)
                   * (Z.of_nat (Datatypes.S n) # 1)
                   * (q_fact (Datatypes.S n) * (q_fact n * q_fact k)))
                == ((q_fact (Datatypes.S n) * q_fact k
                     * (Z.of_nat (bkC (n + k + 1) (Datatypes.S n)) # 1))
                    * ((Z.of_nat (Datatypes.S n) # 1) * q_fact n))) by ring.
  rewrite HregL, <- HB1.
  assert (HregR : ((Z.of_nat (bkC (n + k) n) # 1) * (Z.of_nat (n + k + 1) # 1)
                   * (q_fact (Datatypes.S n) * (q_fact n * q_fact k)))
                == ((Z.of_nat (n + k + 1) # 1)
                    * (q_fact (Datatypes.S n)
                       * ((q_fact n * q_fact k)
                          * (Z.of_nat (bkC (n + k) n) # 1))))) by ring.
  rewrite HregR, <- HB0, QSk1, QS1'. ring.
Defined.

(* ===================================================================== *)
(* Section 2: same-column row-ratio identity                              *)
(* ===================================================================== *)

Theorem zb2b_row_ratio : forall n k : nat,
  QeqT (zb2_sup_Wt (Datatypes.S n) k
        * ((Z.of_nat (2 * n + k + 2) # 1) * (Z.of_nat (2 * n + k + 2) # 1)
           * (Z.of_nat (2 * n + k + 3) # 1) * (Z.of_nat (2 * n + k + 3) # 1)))
       (zb2_sup_Wt n k
        * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (n + k + 1) # 1)
           * (Z.of_nat (n + k + 1) # 1) * (Z.of_nat (n + k + 1) # 1))).
Proof.
  intros n k.
  pose proof (zb2b_step1 n k) as P1T.
  pose proof (qeqT_imp_qeq _ _ P1T) as P1.
  pose proof (zb2s2_qfact_pos (2 * n + k + 3)) as Hp33.
  pose proof (zb2s2_qfact_pos (2 * n + k + 1)) as Hp31.
  pose proof (QltT_to_Qlt _ _ Hp33) as Hp33p.
  pose proof (QltT_to_Qlt _ _ Hp31) as Hp31p.
  assert (Hne33 : ~ (q_fact (2 * n + k + 3) == 0)%Q).
  { intro Heq. rewrite Heq in Hp33p. exact (Qlt_irrefl 0 Hp33p). }
  assert (Hne31 : ~ (q_fact (2 * n + k + 1) == 0)%Q).
  { intro Heq. rewrite Heq in Hp31p. exact (Qlt_irrefl 0 Hp31p). }
  assert (HQDposT : QltT 0 ((q_fact (2 * n + k + 3)
                             * (q_fact (2 * n + k + 3)
                                * (q_fact (2 * n + k + 1) * q_fact (2 * n + k + 1))))%Q)).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. exact Hp33.
    - apply Qmult_lt_0_compat.
      + apply QltT_to_Qlt. exact Hp33.
      + apply Qmult_lt_0_compat.
        * apply QltT_to_Qlt. exact Hp31.
        * apply QltT_to_Qlt. exact Hp31. }
  unfold zb2_sup_Wt, zb2_term, Qdiv.
  replace (Datatypes.S n + k + Datatypes.S n + 1)%nat with (2 * n + k + 3)%nat by lia.
  replace (n + k + n + 1)%nat with (2 * n + k + 1)%nat by lia.
  replace (Datatypes.S n + k)%nat with (n + k + 1)%nat by lia.
  apply (zb2_sup_qeq_cancel_r _ _ _ HQDposT).
  apply qeq_imp_qeqT.
  assert (HP33 : (q_fact (2 * n + k + 3) * / q_fact (2 * n + k + 3))%Q == 1%Q)
    by (apply Qmult_inv_r; exact Hne33).
  assert (HP31 : (q_fact (2 * n + k + 1) * / q_fact (2 * n + k + 1))%Q == 1%Q)
    by (apply Qmult_inv_r; exact Hne31).
  assert (QS1' : q_fact (Datatypes.S n) == (Z.of_nat (Datatypes.S n) # 1) * q_fact n) by reflexivity.
  assert (QS1'' : q_fact (n + k + 1) == (Z.of_nat (n + k + 1) # 1) * q_fact (n + k)).
  { replace (n + k + 1)%nat with (Datatypes.S (n + k))%nat by lia. reflexivity. }
  assert (QS32 : q_fact (2 * n + k + 2)
              == (Z.of_nat (2 * n + k + 2) # 1) * q_fact (2 * n + k + 1)).
  { replace (2 * n + k + 2)%nat with (Datatypes.S (2 * n + k + 1))%nat by lia.
    reflexivity. }
  assert (QS33 : q_fact (2 * n + k + 3)
              == (Z.of_nat (2 * n + k + 3) # 1)
                 * ((Z.of_nat (2 * n + k + 2) # 1) * q_fact (2 * n + k + 1))).
  { replace (2 * n + k + 3)%nat with (Datatypes.S (2 * n + k + 2))%nat by lia.
    cbn [q_fact]. rewrite QS32. reflexivity. }
  transitivity
    ((Z.of_nat (bkC (n + k + 1) (Datatypes.S n)) # 1)
     * ((q_fact (2 * n + k + 3) * / q_fact (2 * n + k + 3))
        * ((q_fact (2 * n + k + 3) * / q_fact (2 * n + k + 3))
           * (q_fact (n + k + 1)
              * ((q_fact (n + k + 1)
                  * ((q_fact (Datatypes.S n)
                     * ((q_fact (Datatypes.S n)
                        * (((Z.of_nat (Datatypes.S k) # 1) * (Z.of_nat (k + 2) # 1))
                           * (((Z.of_nat (2 * n + k + 2) # 1)
                               * ((Z.of_nat (2 * n + k + 2) # 1)
                                  * ((Z.of_nat (2 * n + k + 3) # 1)
                                     * (Z.of_nat (2 * n + k + 3) # 1))))
                              * (q_fact (2 * n + k + 1) * q_fact (2 * n + k + 1)))))))))))))).
  { ring. }
  rewrite HP33.
  symmetry.
  transitivity
    ((Z.of_nat (bkC (n + k) n) # 1)
     * ((q_fact (2 * n + k + 1) * / q_fact (2 * n + k + 1))
        * ((q_fact (2 * n + k + 1) * / q_fact (2 * n + k + 1))
           * ((q_fact (n + k) * (q_fact (n + k) * (q_fact n * q_fact n)))
              * ((Z.of_nat (Datatypes.S k) # 1)
                 * ((Z.of_nat (k + 2) # 1)
                    * ((Z.of_nat (Datatypes.S n) # 1)
                       * (((Z.of_nat (n + k + 1) # 1)
                           * ((Z.of_nat (n + k + 1) # 1) * (Z.of_nat (n + k + 1) # 1)))
                          * (q_fact (2 * n + k + 3) * q_fact (2 * n + k + 3)))))))))).
  { ring. }
  rewrite QS1'', QS1', QS33, HP31.
  transitivity
    ((((((((Z.of_nat (bkC (n + k) n) # 1) * (Z.of_nat (n + k + 1) # 1)) * (Z.of_nat (n + k + 1) # 1)) * (Z.of_nat (n + k + 1) # 1)) * (Z.of_nat (Datatypes.S n) # 1)) * (Z.of_nat (Datatypes.S k) # 1)) * (Z.of_nat (k + 2) # 1))
    * (((Z.of_nat (2 * n + k + 2) # 1) * ((Z.of_nat (2 * n + k + 2) # 1) * ((Z.of_nat (2 * n + k + 3) # 1) * (Z.of_nat (2 * n + k + 3) # 1)))) * ((q_fact (n + k)) * ((q_fact (n + k)) * ((q_fact n) * (q_fact n)))) * ((q_fact (2 * n + k + 1)) * (q_fact (2 * n + k + 1))))).
  { ring. }
  rewrite <- P1. ring.
Defined.

(* ===================================================================== *)
(* Section 3: transfer inequality (tightest at k = n+1, gap               *)
(*   (n+1)^2*(n^2+56n+64) > 0), stated on the NatLe carrier.              *)
(* ===================================================================== *)

Theorem zb2b_T : forall n k : nat,
  NatLe 2 n -> NatLe k (Datatypes.S n) ->
  NatLe (10 * (n + 1) * (n + k + 1) * (n + k + 1) * (n + k + 1))
        ((2 * n + k + 2) * (2 * n + k + 2) * (2 * n + k + 3) * (2 * n + k + 3)).
Proof.
  intros n k Hn Hk.
  pose proof (NatLe_drop _ _ Hn) as HnP.
  pose proof (NatLe_drop _ _ Hk) as HkP.
  apply NatLe_lift.
  remember (Datatypes.S n - k)%nat as u eqn:Eu.
  assert (Hub : (k + u = Datatypes.S n)%nat) by lia.
  assert (Hle : (u <= Datatypes.S n)%nat) by lia.
  remember (n - 2)%nat as v eqn:Ev.
  assert (Hvb : (n = 2 + v)%nat) by lia.
  subst n.
  assert (Hk2 : k = (Datatypes.S (2 + v) - u)%nat) by lia.
  subst k.
  nia.
Defined.

(* Prop-face read-out of the natural-quantity leaf, proof-side bridge only. *)
Lemma zb2b_natq_ge0 : forall k : nat, 0 <= (Z.of_nat k # 1)%Q.
Proof.
  intro k. apply QleT'_to_Qle. apply zb2_ia_natpos_ge.
Defined.

(* ===================================================================== *)
(* Section 4: cap step cap(n,k) -> cap(S n,k)                             *)
(* ===================================================================== *)

Theorem zb2b_transfer : forall n k : nat,
  NatLe 2 n -> NatLe k (Datatypes.S n) ->
  QleT' (zb2_sup_Wt n k * (Z.of_nat (10 ^ n) # 1)) 1%Q ->
  QleT' (zb2_sup_Wt (Datatypes.S n) k * (Z.of_nat (10 ^ Datatypes.S n) # 1)) 1%Q.
Proof.
  intros n k Hn Hk Hcap.
  pose proof (NatLe_drop _ _ Hn) as HnP.
  pose proof (NatLe_drop _ _ Hk) as HkP.
  pose proof (qeqT_imp_qeq _ _ (zb2b_row_ratio n k)) as Hrr.
  pose proof (zb2b_T n k Hn Hk) as HT.
  pose proof (NatLe_drop _ _ HT) as HTP.
  assert (HTQ : ((Z.of_nat 10 # 1)
                 * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (n + k + 1) # 1)
                    * (Z.of_nat (n + k + 1) # 1) * (Z.of_nat (n + k + 1) # 1)))
              <= ((Z.of_nat (2 * n + k + 2) # 1) * (Z.of_nat (2 * n + k + 2) # 1)
                  * (Z.of_nat (2 * n + k + 3) # 1) * (Z.of_nat (2 * n + k + 3) # 1))%Q).
  { unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
    assert (Hz : (Z.of_nat 10
                  * (Z.of_nat (Datatypes.S n)
                     * (Z.of_nat (n + k + 1)
                        * (Z.of_nat (n + k + 1) * Z.of_nat (n + k + 1))))
               <= Z.of_nat (2 * n + k + 2)
                  * (Z.of_nat (2 * n + k + 2)
                     * (Z.of_nat (2 * n + k + 3) * Z.of_nat (2 * n + k + 3))))%Z).
    { rewrite <- !Nat2Z.inj_mul. apply (proj1 (Nat2Z.inj_le _ _)). nia. }
    nia. }
  assert (EP : (Z.of_nat (10 ^ Datatypes.S n) # 1)
            == (Z.of_nat 10 # 1) * (Z.of_nat (10 ^ n) # 1)).
  { replace (10 ^ Datatypes.S n)%nat with (10 * 10 ^ n)%nat by (cbn [Nat.pow]; lia).
    unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. rewrite Nat2Z.inj_mul. lia. }
  assert (HMM2pos : (0 < ((Z.of_nat (2 * n + k + 2) # 1) * (Z.of_nat (2 * n + k + 2) # 1)
                          * (Z.of_nat (2 * n + k + 3) # 1)
                          * (Z.of_nat (2 * n + k + 3) # 1))%Q)).
  { apply QltT_to_Qlt. apply zb2_sup_P4_lt; apply zb2_ia_natpos_lt; lia. }
  assert (HMM2ne : ~ (((Z.of_nat (2 * n + k + 2) # 1) * (Z.of_nat (2 * n + k + 2) # 1)
                       * (Z.of_nat (2 * n + k + 3) # 1)
                       * (Z.of_nat (2 * n + k + 3) # 1)) == 0)%Q).
  { intro Heq. rewrite Heq in HMM2pos. exact (Qlt_irrefl 0 HMM2pos). }
  apply Qle_to_QleT'.
  apply (zb2_ia_cancel_rP
          (zb2_sup_Wt (Datatypes.S n) k * (Z.of_nat (10 ^ Datatypes.S n) # 1)) 1%Q
          ((Z.of_nat (2 * n + k + 2) # 1) * (Z.of_nat (2 * n + k + 2) # 1)
           * (Z.of_nat (2 * n + k + 3) # 1) * (Z.of_nat (2 * n + k + 3) # 1)) HMM2pos).
  assert (HE1 : ((zb2_sup_Wt (Datatypes.S n) k * (Z.of_nat (10 ^ Datatypes.S n) # 1))
                 * ((Z.of_nat (2 * n + k + 2) # 1) * (Z.of_nat (2 * n + k + 2) # 1)
                    * (Z.of_nat (2 * n + k + 3) # 1) * (Z.of_nat (2 * n + k + 3) # 1)))
             == ((zb2_sup_Wt (Datatypes.S n) k
                  * ((Z.of_nat (2 * n + k + 2) # 1) * (Z.of_nat (2 * n + k + 2) # 1)
                     * (Z.of_nat (2 * n + k + 3) # 1) * (Z.of_nat (2 * n + k + 3) # 1)))
                 * (Z.of_nat (10 ^ Datatypes.S n) # 1))) by ring.
  rewrite HE1, EP, Hrr.
  assert (HE2 : (((zb2_sup_Wt n k
                   * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (n + k + 1) # 1)
                      * (Z.of_nat (n + k + 1) # 1) * (Z.of_nat (n + k + 1) # 1)))
                  * ((Z.of_nat 10 # 1) * (Z.of_nat (10 ^ n) # 1))))
             == ((zb2_sup_Wt n k * (Z.of_nat (10 ^ n) # 1))
                 * ((Z.of_nat 10 # 1)
                    * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (n + k + 1) # 1)
                       * (Z.of_nat (n + k + 1) # 1) * (Z.of_nat (n + k + 1) # 1))))) by ring.
  rewrite HE2.
  apply (Qle_trans _ (1%Q * ((Z.of_nat 10 # 1)
                             * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (n + k + 1) # 1)
                                * (Z.of_nat (n + k + 1) # 1) * (Z.of_nat (n + k + 1) # 1))))).
  - apply Qmult_le_compat_r.
    + apply QleT'_to_Qle. exact Hcap.
    + apply Qmult_le_0_compat.
      * apply zb2b_natq_ge0.
      * apply Qmult_le_0_compat.
        -- apply Qmult_le_0_compat.
           ++ apply Qmult_le_0_compat.
              ** apply zb2b_natq_ge0.
              ** apply zb2b_natq_ge0.
           ++ apply zb2b_natq_ge0.
        -- apply zb2b_natq_ge0.
  - rewrite !Qmult_1_l. exact HTQ.
Defined.

(* ===================================================================== *)
(* Section 5: whole-row cap for 9 <= n                                    *)
(* ===================================================================== *)

Theorem zb2b_cap_row : forall n : nat, NatLe 9 n ->
  forall j : nat, QleT' (zb2_sup_Wt n j * (Z.of_nat (10 ^ n) # 1)) 1%Q.
Proof.
  intro n. induction n as [| n IH]; intro Hn.
  - pose proof (NatLe_drop _ _ Hn) as HnP. exfalso. lia.
  - pose proof (NatLe_drop _ _ Hn) as HnP.
    destruct (Nat.eq_dec n 8) as [H8 | Hne].
    + subst n. intro j.
      replace (Datatypes.S 8)%nat with 9%nat by lia.
      pose proof (zb2s2_Hpw_window_m8 j) as HW.
      pose proof (zb2s2_tenth_inv 8) as HTI.
      replace (Datatypes.S 8)%nat with 9%nat in HTI by lia.
      pose proof (qeqT_imp_qeq _ _ HTI) as HTIq.
      apply Qle_to_QleT'.
      apply (Qle_trans (zb2_sup_Wt 9 j * (Z.of_nat (10 ^ 9) # 1))
                       (((1 # 10) * q_pow (1 # 10) 8) * (Z.of_nat (10 ^ 9) # 1)) 1%Q).
      * apply Qmult_le_compat_r.
        -- apply QleT'_to_Qle. exact HW.
        -- apply zb2b_natq_ge0.
      * rewrite <- HTIq. apply Qle_refl.
    + assert (Hn9 : (9 <= n)%nat) by lia.
      assert (H9n : NatLe 9 n) by (apply NatLe_lift; lia).
      assert (H2n : NatLe 2 n) by (apply NatLe_lift; lia).
      intro j.
      destruct (le_lt_dec j (Datatypes.S n)) as [Hjle | Hjgt].
      * apply (zb2b_transfer n j H2n (NatLe_lift _ _ Hjle) (IH H9n j)).
      * apply Qle_to_QleT'.
        assert (Hd : j = (Datatypes.S n + (j - Datatypes.S n))%nat) by lia.
        pose proof (zb2_sup_fall_chain (Datatypes.S n) (j - Datatypes.S n) ltac:(lia)) as Hfc.
        rewrite <- Hd in Hfc.
        pose proof (zb2b_transfer n (Datatypes.S n) H2n (NatLe_refl (Datatypes.S n))
                     (IH H9n (Datatypes.S n))) as HcapSn.
        apply (Qle_trans (zb2_sup_Wt (Datatypes.S n) j * (Z.of_nat (10 ^ Datatypes.S n) # 1))
                         (zb2_sup_Wt (Datatypes.S n) (Datatypes.S n)
                          * (Z.of_nat (10 ^ Datatypes.S n) # 1)) 1%Q).
        -- apply Qmult_le_compat_r;
           [apply QleT'_to_Qle; exact Hfc | apply zb2b_natq_ge0].
        -- apply QleT'_to_Qle. exact HcapSn.
Defined.

Theorem zb2b_cap : forall n k : nat, NatLe 9 n ->
  QleT' (zb2_sup_Wt n k * (Z.of_nat (10 ^ n) # 1)) 1%Q.
Proof.
  intros n k Hn. apply (zb2b_cap_row n Hn k).
Defined.

(* ===================================================================== *)
(* Section 6: closed form Wt (S m) j <= (1/10)^(m+1) for 8 <= m           *)
(* ===================================================================== *)

Theorem zb2b_Hpw_closed : forall m j : nat, NatLe 8 m ->
  QleT' (zb2_sup_Wt (Datatypes.S m) j) ((1 # 10) * q_pow (1 # 10) m).
Proof.
  intros m j Hm. pose proof (NatLe_drop _ _ Hm) as HmP.
  destruct (Nat.eq_dec m 8) as [H8 | Hne].
  - subst m. replace (Datatypes.S 8)%nat with 9%nat by lia.
    apply (zb2s2_Hpw_window_m8 j).
  - assert (Hm9 : (9 <= m)%nat) by lia.
    pose proof (zb2b_cap_row (Datatypes.S m)
                 (NatLe_lift 9 (Datatypes.S m) ltac:(lia)) j) as Hcap.
    pose proof (zb2s2_tenth_inv m) as HTI.
    pose proof (qeqT_imp_qeq _ _ HTI) as HTIq.
    apply Qle_to_QleT'.
    apply (zb2_ia_cancel_rP (zb2_sup_Wt (Datatypes.S m) j) ((1 # 10) * q_pow (1 # 10) m)
             (Z.of_nat (10 ^ Datatypes.S m) # 1)).
    + apply zb2_ia_natpos_ltP.
      assert (Hnz : (10 ^ Datatypes.S m <> 0)%nat) by (apply Nat.pow_nonzero; lia).
      lia.
    + apply (Qle_trans (zb2_sup_Wt (Datatypes.S m) j * (Z.of_nat (10 ^ Datatypes.S m) # 1)) 1%Q
               (((1 # 10) * q_pow (1 # 10) m) * (Z.of_nat (10 ^ Datatypes.S m) # 1))).
      * apply QleT'_to_Qle. exact Hcap.
      * rewrite <- HTIq. apply Qle_refl.
Defined.

(* Assumption audit: every theorem of this module. *)

Print Assumptions zb2b_natq_ge0.
Print Assumptions zb2b_step1.
Print Assumptions zb2b_row_ratio.
Print Assumptions zb2b_T.
Print Assumptions zb2b_transfer.
Print Assumptions zb2b_cap_row.
Print Assumptions zb2b_cap.
Print Assumptions zb2b_Hpw_closed.
