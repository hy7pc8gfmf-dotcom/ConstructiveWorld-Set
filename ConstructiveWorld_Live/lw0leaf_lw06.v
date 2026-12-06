(* ========================================================================= *)
(* Module   : lw0leaf_lw06                                                   *)
(* Mission. Tail-restricted slot bounds for the rational pair separation:    *)
(*   sine slot bounds imposed from a stage M0 on yield a cutoff M together   *)
(*   with |pair(q) - K(q)| <= |F(q)|*t + |F'(q)|*s + eps for every m >= M,   *)
(*   plus tail-stable sine and derivative slot bounds at large stages.       *)
(* Dependencies. lw0leaf_lw05 (leibsep_pair_slack_bound); Stdlib QArith,     *)
(*   Qabs, Qminmax, Lia, ZArith; S01_BaseRing, S02_CauchyComplete,           *)
(*   S03_QExp, S10_KVQuantTrig, PiEnvelope, UpReqIrrationalCriterion,        *)
(*   UpReqAltSumPos, LW2TrigBridge, LW0MLicBridge, LW0PiIrrational.          *)
(* References. The pair separation module LW0LeibSeparation.v, source lines  *)
(*   1661-1885.                                                              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> "" -Q <leaf dir> "" *)
(*   lw0leaf_lw06.v                                                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import Lia ZArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import UpReqIrrationalCriterion.
Require Import UpReqAltSumPos.
Require Import LW2TrigBridge.
Require Import LW0MLicBridge.
Require Import LW0PiIrrational.
Require Export lw0leaf_lw05.
(* ============================================================ *)
(* Section 1. Tail-restricted slot forms for the pair separation bound.      *)
(*                                                                          *)
(* Uniform slot bounds, one s for |sigma_m(q)| and one t for |sigma'_m(q)+1| *)
(* valid at every stage m, already force s >= |q| and t >= 2 at stage 1,     *)
(* while the Niven polynomial F_n and its derivative grow like factorials    *)
(* in n: |F_2(1)| = 11 = 4!/2! - 1, |F'_2(1)| = 6, and the leading           *)
(* coefficient of F_n = sum_k (-1)^k f_n^(2k) carries (2n)!/n!, so the gap   *)
(* left by O(1) slot values plus super-exponential suppression widens with   *)
(* n and the uniform form cannot separate. The working form reads the slots  *)
(* only at large m, where each slot bound may be taken as a prescribed       *)
(* small margin delta'. Here sigma_m is the sine partial polynomial          *)
(* lw0_sin_qp m, F is the auxiliary polynomial lw0_F of the Niven            *)
(* denominator, and K is the integer part lw0_K. Three pieces:               *)
(*   B  leibsep_G4c_pair_slack_window_from: slot bounds imposed from some    *)
(*      stage M0 on turn eps > 0 into a cutoff M such that at every          *)
(*      m >= M the pair slack is at most |F(q)|*t + |F'(q)|*s + eps.         *)
(*   C  leibsep_sin_qp_tail_stable: whenever 2*|q|^2 <= (2j+1)*(2j+2) for    *)
(*      all j >= M, the sine slot satisfies                                  *)
(*      |sigma_{M+D}(q)| <= |sigma_M(q)| + 2*|q|^(2M+1)/(2M+1)!.             *)
(*   C' leibsep_cos_qp_deriv_tail_stable: the matching derivative bound      *)
(*      |sigma'_{M+D}(q)+1| <= |sigma'_M(q)+1| + 2*|q|^(2M)/(2M)!, with the  *)
(*      tail exponent 2*M (not 2*M+1) on the cosine side.                    *)
(* ============================================================ *)

(* ===== Section 2. Piece B: the pair slack window with slots read from stage M0 on ===== *)
Lemma leibsep_G4c_pair_slack_window_from : forall (q : Q) (n : nat) (s t : Q) (M0 : nat),
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M : nat => forall m : nat, NatLe M m ->
    QleT' (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * t
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * s
           + eps)%Q).
Proof.
  intros q n s t M0 Hs Ht eps Heps.
  destruct (lw0_pitB_pair_rtail_vanish q n eps Heps) as [Mt HMt].
  exists (Nat.max M0 Mt). intros m Hm.
  pose proof (NatLe_drop (Nat.max M0 Mt) m Hm) as Hmax.
  assert (HmM0 : (M0 <= m)%nat).
  { apply (Nat.le_trans M0 (Nat.max M0 Mt) m (Nat.le_max_l M0 Mt) Hmax). }
  assert (HmMt : (Mt <= m)%nat).
  { apply (Nat.le_trans Mt (Nat.max M0 Mt) m (Nat.le_max_r M0 Mt) Hmax). }
  pose proof (leibsep_pair_slack_bound q n m) as HB.
  apply (qleT'_trans
          (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * Qabs (qpoly_eval (lw0_sin_qp m) q)
           + Qabs (lw0_pitB_pair_rtail q n m))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * t
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * s
           + eps)).
  - exact HB.
  - apply (qleT'_trans
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * Qabs (qpoly_eval (lw0_sin_qp m) q)
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * t
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * s
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * t
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * s
             + eps)).
    + apply qleT'_plus_compat.
      * apply qleT'_plus_compat.
        -- exact (lw0_qcompat_l
                    (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q
                           + (1 # 1)%Q))
                    t
                    (Qabs (qpoly_eval
                             (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)
                             q))
                    (Ht m HmM0)
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))).
        -- exact (lw0_qcompat_l
                    (Qabs (qpoly_eval (lw0_sin_qp m) q))
                    s
                    (Qabs (qpoly_eval
                             (qpoly_deriv
                                (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n))
                             q))
                    (Hs m HmM0)
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))).
      * apply qleT'_refl.
    + apply qleT'_plus_compat.
      * apply qleT'_refl.
      * apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
        exact (HMt m (NatLe_lift _ _ HmMt)).
Defined.

(* ===== Section 3. Piece C: sine slot tail stability, the slot supply for large stages ===== *)
Lemma leibsep_sin_qp_tail_stable : forall (q : Q) (M D : nat),
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  QleT' (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q))
        (Qabs (qpoly_eval (lw0_sin_qp M) q)
         + 2 * (q_pow (Qabs q) (Datatypes.S (2 * M))
                / q_fact (Datatypes.S (2 * M)))%Q)%Q.
Proof.
  intros q M D Hr.
  pose proof (lw0_pitB_conv_sin_tail q M D Hr) as Htail.
  assert (Htri : QleT' (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q))
                       (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                              - qpoly_eval (lw0_sin_qp M) q)%Q
                        + Qabs (qpoly_eval (lw0_sin_qp M) q))).
  { apply Qle_to_QleT'.
    assert (Ht2 : Qle (Qabs ((qpoly_eval (lw0_sin_qp (M + D)) q
                              - qpoly_eval (lw0_sin_qp M) q)%Q
                             + qpoly_eval (lw0_sin_qp M) q))
                      (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                             - qpoly_eval (lw0_sin_qp M) q)%Q
                       + Qabs (qpoly_eval (lw0_sin_qp M) q)))
      by apply Qabs_triangle.
    assert (Heq : (qpoly_eval (lw0_sin_qp (M + D)) q
                   - qpoly_eval (lw0_sin_qp M) q)%Q
                  + qpoly_eval (lw0_sin_qp M) q
                  == qpoly_eval (lw0_sin_qp (M + D)) q) by ring.
    rewrite Heq in Ht2. exact Ht2. }
  assert (Hbrg : QleT' (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                              - qpoly_eval (lw0_sin_qp M) q)%Q)
                       (Qabs (sin_partial (M + D) q - sin_partial M q))).
  { apply qeq_leT'. apply qeq_imp_qeqT.
    rewrite (lw0_sin_qp_eval (M + D) q). rewrite (lw0_sin_qp_eval M q).
    reflexivity. }
  assert (Hswap : QleT' (Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                              - qpoly_eval (lw0_sin_qp M) q)%Q
                        + Qabs (qpoly_eval (lw0_sin_qp M) q))
                       (Qabs (qpoly_eval (lw0_sin_qp M) q)
                        + Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                               - qpoly_eval (lw0_sin_qp M) q)%Q)).
  { apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hstep : QleT' (Qabs (qpoly_eval (lw0_sin_qp M) q)
                         + Qabs (qpoly_eval (lw0_sin_qp (M + D)) q
                                - qpoly_eval (lw0_sin_qp M) q)%Q)
                        (Qabs (qpoly_eval (lw0_sin_qp M) q)
                         + 2 * (q_pow (Qabs q) (Datatypes.S (2 * M))
                                / q_fact (Datatypes.S (2 * M)))%Q)).
  { apply qleT'_plus_compat.
    - apply qleT'_refl.
    - exact (qleT'_trans _ _ _ Hbrg Htail). }
  exact (qleT'_trans _ _ _ Htri (qleT'_trans _ _ _ Hswap Hstep)).
Defined.

(* ===== Section 4. Piece C': cosine derivative slot tail stability, tail exponent 2*M ===== *)
Lemma leibsep_cos_qp_deriv_tail_stable : forall (q : Q) (M D : nat),
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q + (1 # 1)%Q))
        (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q + (1 # 1)%Q)
         + 2 * (q_pow (Qabs q) (2 * M) / q_fact (2 * M))%Q)%Q.
Proof.
  intros q M D Hr.
  pose proof (lw0_pitB_conv_cos_tail q M D Hr) as Htail.
  apply (qleT'_trans
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q + (1 # 1)%Q))
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                 - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)%Q
           + Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q + (1 # 1)%Q))
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q + (1 # 1)%Q)
           + 2 * (q_pow (Qabs q) (2 * M) / q_fact (2 * M))%Q)%Q).
  - apply Qle_to_QleT'.
    assert (Heq2 : Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                         + (1 # 1)%Q)
                   == Qabs ((qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                             - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)
                            + (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q
                               + (1 # 1)%Q))%Q)
      by (apply Qabs_wd; ring).
    rewrite Heq2. apply Qabs_triangle.
  - assert (Hbrg : QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                              - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)%Q)
                           (Qabs (cos_partial (M + D) q - cos_partial M q))).
    { apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite (lw0_sin_qp_deriv_eval (M + D) q).
      rewrite (lw0_sin_qp_deriv_eval M q). reflexivity. }
    assert (Hswap : QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                              - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)%Q
                        + Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q
                                + (1 # 1)%Q))
                       (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q
                              + (1 # 1)%Q)
                        + Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (M + D))) q
                               - qpoly_eval (qpoly_deriv (lw0_sin_qp M)) q)%Q)).
    { apply qeq_leT'. apply qeq_imp_qeqT. ring. }
    apply (qleT'_trans _ _ _ Hswap).
    apply qleT'_plus_compat.
    + apply qleT'_refl.
    + exact (qleT'_trans _ _ _ Hbrg Htail).
Defined.

(* Export check: the three new pieces of this module. *)
Check leibsep_G4c_pair_slack_window_from.
Check leibsep_sin_qp_tail_stable.
Check leibsep_cos_qp_deriv_tail_stable.

(* Assumption check: every new piece must report Closed under the global context. *)
Print Assumptions leibsep_G4c_pair_slack_window_from.
Print Assumptions leibsep_sin_qp_tail_stable.
Print Assumptions leibsep_cos_qp_deriv_tail_stable.

