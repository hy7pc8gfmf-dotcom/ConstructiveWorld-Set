(* ========================================================================= *)
(* Mission:        The BBP series face for the third layer, in pure Q: the   *)
(*                 residue series S_j = sum_k 16^(-k)/(8k+j) for j = 1, 4,   *)
(*                 5, 6; the combination B = 4*S1 - 2*S4 - S5 - S6 with      *)
(*                 explicit Q brackets of width converging to zero           *)
(*                 (geometric and geometric-times-harmonic tail bounds);     *)
(*                 the main eps-N theorem bbp_identity carried by Set; the   *)
(*                 16-adic coefficient face bbp_half_face_id (the exact      *)
(*                 term-level rearrangement between an atan series face      *)
(*                 and a 16-block face at every cutoff); and the explicit    *)
(*                 conditional interface bbp_pi4_conditional_agreement       *)
(*                 transferring the eps-N agreement with the Machin face     *)
(*                 of pn3_atan_series under its stated numerical premise.    *)
(* Dependencies:   C0_SetOrderQ; pn3_atan_series (atan_part, sgn, qpow_nat,  *)
(*                 natQ and Qabs toolkits); Stdlib Bool, PeanoNat, NArith,   *)
(*                 ZArith, QArith, Qabs, Qminmax, Lia, Lqa.                  *)
(* References:     Bailey-Borwein-Plouffe, Math. Comp. 66 (1997) 903-913     *)
(*                 (the base-16 spigot series for pi).                       *)
(* Constructivity: Zero assumption imports; statement faces are QleS/QltS/QeqS and       *)
(*                 QleS/QltS/QeqS and prod over Set; symbolic induction      *)
(*                 over nat-indexed Q recursions; closed numeric segments    *)
(*                 discharged by vm_compute on small indices only.  The      *)
(*                 transcendental step identifying the BBP limit with the    *)
(*                 Machin limit is not discharged here: it appears only as   *)
(*                 the explicit numerical premise of                         *)
(*                 bbp_pi4_conditional_agreement, so the theorem set         *)
(*                 remains unconditional and premise-free.  All proofs Defined.*)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox root> "" pn3_bbp_formula.v                  *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn3_atan_series.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.

Open Scope Q_scope.

(* ---------------------------------------------------------------- *)
(* Section A.  Powers of 16, natQ scaling, constant premises          *)
(* ---------------------------------------------------------------- *)

Definition q16 (K : nat) : Q := qpow_nat (16#1) K.

Lemma q16_succ : forall K : nat, QeqS (q16 (S K)) (q16 K * (16#1)).
Proof.
  intro K. unfold q16.
  replace (S K)%nat with (K + 1)%nat by lia.
  apply qeqS_intro.
  rewrite (qeqS_imp _ _ (qpow_nat_mul (16#1) K 1)).
  cbn [qpow_nat]. ring.
Defined.

Lemma q16_pos : forall K : nat, QltS 0 (q16 K).
Proof.
  induction K as [|K IH].
  - apply qltS_of_lt. unfold Qlt, q16, qpow_nat. simpl. lia.
  - apply qltS_of_lt.
    apply (Qlt_trans 0 (q16 K) (q16 (S K))).
    + exact (qltS_imp _ _ IH).
    + rewrite (qeqS_imp _ _ (q16_succ K)).
      assert (E2 : q16 K * (16#1) == q16 K + q16 K * (15#1))
        by ring.
      rewrite E2.
      assert (Hgt : (0 < q16 K * (15#1))%Q).
      { apply Qmult_lt_0_compat.
        - exact (qltS_imp _ _ IH).
        - unfold Qlt. simpl. lia. }
      lra.
Defined.

Lemma q16_inv_succ : forall K : nat, QeqS (Qinv (q16 (S K))) (Qinv (q16 K) * (1#16)).
Proof.
  intro K. apply qeqS_intro.
  rewrite (qeqS_imp _ _ (q16_succ K)).
  rewrite Qinv_mult_distr.
  assert (E16 : Qinv (16#1) == (1#16)) by (vm_compute; reflexivity).
  rewrite E16. reflexivity.
Defined.

Lemma qlt_inv_pos : forall x : Q, (0 < x)%Q -> (0 < Qinv x)%Q.
Proof.
  intros x Hx. destruct x as [xn xd].
  assert (Hxd : (0 < Z.pos xd)%Z) by lia.
  unfold Qlt in Hx. simpl in Hx.
  destruct xn as [ | p | p].
  - exfalso. lia.
  - simpl. apply (proj2 (Z.compare_lt_iff 0 (Z.pos xd)) Hxd).
  - exfalso. lia.
Defined.

Lemma q16_inv_pos : forall K : nat, QltS 0 (Qinv (q16 K)).
Proof.
  intro K. apply qltS_of_lt. apply qlt_inv_pos.
  exact (qltS_imp _ _ (q16_pos K)).
Defined.

Lemma q16_mono_add : forall (K d : nat), QleS (q16 K) (q16 (K + d)).
Proof.
  intros K d. induction d as [|d IH].
  - replace (K + 0)%nat with K by lia. apply qleS_intro. apply Qle_refl.
  - replace (K + S d)%nat with (S (K + d))%nat by lia.
    apply qleS_intro.
    apply (Qle_trans _ (q16 (K + d))).
    + exact (qleS_imp _ _ IH).
    + rewrite (qeqS_imp _ _ (q16_succ (K + d))).
      apply (Qle_trans _ (q16 (K + d) * (1#1))).
      * apply (Qeq_le_helper (q16 (K + d)) (q16 (K + d) * (1#1))
                 (Qeq_sym _ _ (Qmult_1_r (q16 (K + d))))).
      * assert (Hc : (0 <= q16 (K + d))%Q).
        { apply (Qlt_le_weak 0 (q16 (K + d))
                   (qltS_imp _ _ (q16_pos (K + d)))). }
        assert (H16 : ((1#1) <= (16#1))%Q) by (unfold Qle; simpl; lia).
        exact (qle_mult_l_le (q16 (K + d)) (1#1) (16#1) Hc H16).
Defined.

Lemma q16_mono : forall K1 K2 : nat, (K1 <= K2)%nat -> QleS (q16 K1) (q16 K2).
Proof.
  intros K1 K2 H.
  assert (Hd : K2 = (K1 + (K2 - K1))%nat) by lia.
  rewrite Hd. apply q16_mono_add.
Defined.

Fixpoint pow2n (L : nat) : nat :=
  match L return nat with
  | 0%nat => 1%nat
  | S L'%nat => 2%nat * pow2n L'
  end.

Lemma pow2n_pos : forall L : nat, (1 <= pow2n L)%nat.
Proof.
  induction L as [|L IH].
  - simpl. lia.
  - simpl. lia.
Defined.

Lemma natQ_8 : forall n : nat, QeqS (natQ (8 * n)) ((8#1) * natQ n).
Proof.
  intro n. apply qeqS_intro. unfold natQ, inject_Z.
  rewrite Nat2Z.inj_mul. unfold Qeq. simpl. ring.
Defined.

Lemma natQ_inv_8 : forall n : nat, (1 <= n)%nat ->
  QeqS (Qinv (natQ (8 * n))) ((1#8) * Qinv (natQ n)).
Proof.
  intros n Hn. apply qeqS_intro.
  rewrite (qeqS_imp _ _ (natQ_8 n)).
  rewrite Qinv_mult_distr.
  assert (E8 : Qinv (8#1) == (1#8)) by (vm_compute; reflexivity).
  rewrite E8. reflexivity.
Defined.

Lemma qpos_4 : QleS 0 4.
Proof. apply qleS_intro. unfold Qle. simpl. lia. Defined.

Lemma qpos_2 : QleS 0 2.
Proof. apply qleS_intro. unfold Qle. simpl. lia. Defined.

Lemma qpos_1 : QleS 0 1.
Proof. apply qleS_intro. unfold Qle. simpl. lia. Defined.

Lemma qabs_comb_gen : forall (c1 c2 c3 c4 u1 u2 u3 u4 : Q),
  QleS 0 c1 -> QleS 0 c2 -> QleS 0 c3 -> QleS 0 c4 ->
  QleS (Qabs (c1 * u1 - c2 * u2 - c3 * u3 - c4 * u4))
       (c1 * Qabs u1 + c2 * Qabs u2 + c3 * Qabs u3 + c4 * Qabs u4).
Proof.
  intros c1 c2 c3 c4 u1 u2 u3 u4 H1 H2 H3 H4.
  pose proof (qabs_mult_ge0 c1 u1 H1) as M1.
  pose proof (qabs_mult_ge0 c2 u2 H2) as M2.
  pose proof (qabs_mult_ge0 c3 u3 H3) as M3.
  pose proof (qabs_mult_ge0 c4 u4 H4) as M4.
  pose proof (qabs_sum4 (c1 * u1) (- (c2 * u2)) (- (c3 * u3)) (- (c4 * u4))) as S4.
  apply qleS_intro. unfold Qminus.
  pose proof (qleS_imp _ _ S4) as S4'.
  pose proof (Qeq_le_helper (Qabs (c1 * u1)) (c1 * Qabs u1)
               (qeqS_imp _ _ M1)) as HA1.
  pose proof (Qeq_le_helper (Qabs (- (c2 * u2))) (c2 * Qabs u2)
               (qeqS_imp _ _ (qeqS_trans _ _ _ (Qabs_opp_S (c2 * u2)) M2))) as HA2.
  pose proof (Qeq_le_helper (Qabs (- (c3 * u3))) (c3 * Qabs u3)
               (qeqS_imp _ _ (qeqS_trans _ _ _ (Qabs_opp_S (c3 * u3)) M3))) as HA3.
  pose proof (Qeq_le_helper (Qabs (- (c4 * u4))) (c4 * Qabs u4)
               (qeqS_imp _ _ (qeqS_trans _ _ _ (Qabs_opp_S (c4 * u4)) M4))) as HA4.
  lra.
Defined.

(* ---------------------------------------------------------------- *)
(* Section B.  The residue series S_j and its tail bounds             *)
(* ---------------------------------------------------------------- *)

Fixpoint bbp_S (j K : nat) : Q :=
  match K return Q with
  | 0%nat => Qinv (natQ j)
  | S K'%nat => bbp_S j K' + Qinv (q16 (S K')) * Qinv (natQ (8 * (S K') + j))
  end.

Fixpoint bbp_seg (j K M : nat) : Q :=
  match M return Q with
  | 0%nat => 0
  | S M'%nat => bbp_seg j K M' + Qinv (q16 (K + S M')) * Qinv (natQ (8 * (K + S M') + j))
  end.

Lemma bbp_seg_pos : forall j K M : nat, (1 <= j)%nat -> QleS 0 (bbp_seg j K M).
Proof.
  intros j K M Hj. induction M as [|M IH].
  - apply qleS_intro. unfold Qle. simpl. lia.
  - cbn [bbp_seg]. apply qleS_intro.
    pose proof (qleS_imp _ _ IH) as IH'.
    assert (Ht : (0 <= Qinv (q16 (K + S M))
                    * Qinv (natQ (8 * (K + S M) + j)))%Q).
    { apply Qmult_le_0_compat.
      - apply (Qlt_le_weak 0 (Qinv (q16 (K + S M)))
                 (qltS_imp _ _ (q16_inv_pos (K + S M)))).
      - assert (Hn : (1 <= 8 * (K + S M) + j)%nat) by lia.
        apply (Qlt_le_weak 0 (Qinv (natQ (8 * (K + S M) + j)))
                 (qltS_imp _ _ (natQ_inv_pos (8 * (K + S M) + j) Hn))). }
    lra.
Defined.

Lemma bbp_S_diff : forall (j K M : nat),
  QeqS (bbp_S j (K + M) - bbp_S j K) (bbp_seg j K M).
Proof.
  intros j K M. induction M as [|M IH].
  - replace (K + 0)%nat with K by lia.
    apply qeqS_intro. cbn [bbp_seg]. ring.
  - replace (K + S M)%nat with (S (K + M))%nat by lia.
    pose proof (qeqS_imp _ _ IH) as E.
    apply qeqS_intro.
    apply (Qeq_trans _ ((bbp_S j (K + M)
                          + Qinv (q16 (S (K + M)))
                              * Qinv (natQ (8 * S (K + M) + j)))
                        - bbp_S j K) _).
    + reflexivity.
    + apply (Qeq_trans _ ((bbp_S j (K + M) - bbp_S j K)
                            + Qinv (q16 (S (K + M)))
                                * Qinv (natQ (8 * S (K + M) + j))) _).
      * set (T := Qinv (q16 (S (K + M)))
                   * Qinv (natQ (8 * S (K + M) + j))).
        ring.
      * rewrite E.
        replace (S (K + M))%nat with (K + S M)%nat by lia.
        reflexivity.
Defined.

Fixpoint g16 (M : nat) : Q :=
  match M return Q with
  | 0%nat => 0
  | S M'%nat => g16 M' + Qinv (q16 M')
  end.

Lemma g16_geom : forall M : nat, QeqS (g16 M * (15#16)) (1 - Qinv (q16 M)).
Proof.
  induction M as [|M IH].
  - apply qeqS_intro. simpl [g16 q16 qpow_nat]. vm_compute. reflexivity.
  - simpl [g16]. apply qeqS_intro.
    rewrite (Qmult_plus_distr_l (g16 M) (Qinv (q16 M)) (15#16)).
    pose proof (qeqS_imp _ _ IH) as E. rewrite E.
    rewrite (qeqS_imp _ _ (q16_inv_succ M)).
    ring.
Defined.

Lemma g16_bound : forall M : nat, QleS (g16 M) (16#15).
Proof.
  intro M.
  assert (Hc : QltS 0 (15#16)) by (apply qltS_of_lt; unfold Qlt; simpl; lia).
  apply (qle_mul_cancel_r (g16 M) (16#15) (15#16) Hc).
  apply qleS_intro.
  pose proof (qeqS_imp _ _ (g16_geom M)) as E. rewrite E.
  assert (HX : 0 <= Qinv (q16 M)) by (apply Qlt_le_weak; exact (qltS_imp _ _ (q16_inv_pos M))).
  assert (Eeq : (16#15) * (15#16) == 1) by (vm_compute; reflexivity).
  rewrite Eeq. lra.
Defined.

Lemma bbp_seg_g16 : forall j K M : nat, (1 <= j)%nat ->
  QleS (bbp_seg j K M) (Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)) * g16 M).
Proof.
  intros j K M Hj. induction M as [|M IH].
  - apply qleS_intro. simpl [bbp_seg g16]. rewrite Qmult_0_r. apply Qle_refl.
  - simpl [bbp_seg g16].
    apply qleS_intro.
    apply (Qle_trans _
      (Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)) * g16 M
       + (Qinv (q16 (S K)) * Qinv (q16 M)) * Qinv (natQ (8 * (S K) + j)))).
    + apply Qplus_le_compat.
      * exact (qleS_imp _ _ IH).
      * assert (Esplit2 : QeqS (Qinv (q16 (K + S M)))
                               (Qinv (q16 (S K)) * Qinv (q16 M))).
        { unfold q16. replace (K + S M)%nat with ((S K) + M)%nat by lia.
          apply qeqS_intro.
          rewrite (qeqS_imp _ _ (qpow_nat_mul (16#1) (S K) M)).
          rewrite Qinv_mult_distr. reflexivity. }
        rewrite (qeqS_imp _ _ Esplit2).
        apply (qle_mult_l_le (Qinv (q16 (S K)) * Qinv (q16 M))
                 (Qinv (natQ (8 * (K + S M) + j)))
                 (Qinv (natQ (8 * (S K) + j)))).
        -- apply Qmult_le_0_compat.
           ++ apply (Qlt_le_weak 0 (Qinv (q16 (S K)))
                       (qltS_imp _ _ (q16_inv_pos (S K)))).
           ++ apply (Qlt_le_weak 0 (Qinv (q16 M))
                       (qltS_imp _ _ (q16_inv_pos M))).
        -- assert (Hn1 : (1 <= 8 * S K + j)%nat) by lia.
           assert (Hn2 : (8 * S K + j <= 8 * (K + S M) + j)%nat) by lia.
           exact (qleS_imp _ _ (natQ_inv_antitone (8 * S K + j)
                    (8 * (K + S M) + j) Hn1 Hn2)).
    + assert (Egroup : Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)) * (g16 M + Qinv (q16 M))
                    == Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)) * g16 M
                       + (Qinv (q16 (S K)) * Qinv (q16 M)) * Qinv (natQ (8 * (S K) + j)))
        by ring.
      rewrite <- Egroup. apply Qle_refl.
Defined.

Definition tB (j K : nat) : Q :=
  (16#15) * Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)).

Lemma bbp_seg_le : forall j K M : nat, (1 <= j)%nat -> QleS (bbp_seg j K M) (tB j K).
Proof.
  intros j K M Hj. unfold tB.
  assert (Ecomm : Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)) * (16#15)
               == (16#15) * Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)))
    by ring.
  apply qleS_intro.
  apply (Qle_trans _ (Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)) * g16 M)).
  - exact (qleS_imp _ _ (bbp_seg_g16 j K M Hj)).
  - apply (Qle_trans _ (Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)) * (16#15))).
    + apply (qle_mult_l_le (Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)))
               (g16 M) (16#15)).
      * apply Qmult_le_0_compat.
        -- apply (Qlt_le_weak 0 (Qinv (q16 (S K)))
                    (qltS_imp _ _ (q16_inv_pos (S K)))).
        -- assert (Hn : (1 <= 8 * S K + j)%nat) by lia.
           apply (Qlt_le_weak 0 (Qinv (natQ (8 * (S K) + j)))
                    (qltS_imp _ _ (natQ_inv_pos (8 * (S K) + j) Hn))).
      * exact (qleS_imp _ _ (g16_bound M)).
    + rewrite Ecomm. apply Qle_refl.
Defined.

(* The geometric tail bound: the remainder of S_j past cutoff K is at   *)
(* most (16/15) * 16^(-(K+1)) / (8(K+1)+j).                            *)
Lemma bbp_S_tail : forall (j K J : nat), (1 <= j)%nat -> (K <= J)%nat ->
  QleS (Qabs (bbp_S j J - bbp_S j K)) (tB j K).
Proof.
  intros j K J Hj H.
  assert (HJ : J = (K + (J - K))%nat) by lia.
  pose proof (qeqS_imp _ _ (bbp_S_diff j K (J - K))) as Ed.
  rewrite <- HJ in Ed.
  apply (qleS_comp_r (Qabs (bbp_S j J - bbp_S j K))
                     (Qabs (bbp_seg j K (J - K)))
                     (tB j K)).
  - exact (QeqS_Qabs_comp _ _ (qeqS_intro _ _ Ed)).
  - apply (qleS_comp_r (Qabs (bbp_seg j K (J - K)))
                       (bbp_seg j K (J - K)) (tB j K)).
    + exact (qeqS_intro _ _
               (qabs_eq_id (bbp_seg j K (J - K))
                  (bbp_seg_pos j K (J - K) Hj))).
    + exact (bbp_seg_le j K (J - K) Hj).
Defined.

(* ---------------------------------------------------------------- *)
(* Section C.  Integer harmonic sum and the mixed geometric-times-    *)
(*   harmonic tail bound                                              *)
(* ---------------------------------------------------------------- *)

Fixpoint harm_sum (K : nat) : Q :=
  match K return Q with
  | 0%nat => 0
  | S K'%nat => harm_sum K' + Qinv (natQ (S K'))
  end.

Lemma harm_shift_le : forall A B : nat,
  QleS (harm_sum (A + B) - harm_sum A) (natQ B * Qinv (natQ (S A))).
Proof.
  intros A B. induction B as [|B IH].
  - replace (A + 0)%nat with A by lia.
    apply qleS_intro. simpl [harm_sum].
    assert (Er : natQ 0 * Qinv (natQ (S A)) == 0).
    { assert (E0 : natQ 0 == 0) by (vm_compute; reflexivity).
      rewrite E0. ring. }
    rewrite Er.
    assert (Hs : harm_sum A - harm_sum A == 0) by ring.
    rewrite Hs. apply Qle_refl.
  - replace (A + S B)%nat with (S (A + B))%nat by lia.
    pose proof (qleS_imp _ _ IH) as E.
    assert (ED : QleS (Qinv (natQ (S (A + B)))) (Qinv (natQ (S A)))).
    { apply natQ_inv_antitone; lia. }
    pose proof (qleS_imp _ _ ED) as ED'.
    pose proof (qeqS_imp _ _ (natQ_succ B)) as EnS.
    apply qleS_intro.
    apply (Qle_trans _ ((harm_sum (A + B) + Qinv (natQ (S (A + B))))
                          - harm_sum A)).
    + exact (Qeq_le_helper (harm_sum (S (A + B)) - harm_sum A)
               ((harm_sum (A + B) + Qinv (natQ (S (A + B)))) - harm_sum A)
               (Qeq_refl _)).
    
    + set (T := Qinv (natQ (S (A + B)))).
      apply (Qle_trans _ ((harm_sum (A + B) - harm_sum A) + T)).
      * assert (Er : (harm_sum (A + B) + T) - harm_sum A
                     == (harm_sum (A + B) - harm_sum A) + T) by ring.
        exact (Qeq_le_helper _ _ Er).
      * rewrite EnS.
        rewrite (Qmult_plus_distr_l (natQ B) 1 (Qinv (natQ (S A)))).
        rewrite Qmult_1_l.
        apply Qplus_le_compat.
        -- exact E.
        -- exact ED'.
Defined.

Lemma qle_mult_r_le : forall a b c : Q, Qle 0 c -> Qle a b -> Qle (a * c) (b * c).
Proof.
  intros a b c Hc H.
  apply (Qle_trans _ (c * a)).
  - exact (Qeq_le_helper (a * c) (c * a) (Qmult_comm a c)).
  - apply (Qle_trans _ (c * b)).
    + exact (qle_mult_l_le c a b Hc H).
    + exact (Qeq_le_helper (c * b) (b * c) (Qmult_comm c b)).
Defined.

Lemma natQ_ratio_le1 : forall n : nat, (1 <= n)%nat -> QleS (natQ n * Qinv (natQ (S n))) 1.
Proof.
  intros n Hn.
  assert (Hle : QleS (natQ n) (natQ (S n))).
  { apply qleS_intro. unfold natQ, inject_Z, Qle in *. simpl in *. lia. }
  assert (Hsn : (1 <= S n)%nat) by lia.
  apply qleS_intro.
  apply (Qle_trans _ (natQ (S n) * Qinv (natQ (S n)))).
  - exact (qle_mult_r_le (natQ n) (natQ (S n)) (Qinv (natQ (S n)))
             (Qlt_le_weak 0 (Qinv (natQ (S n)))
                (qltS_imp _ _ (natQ_inv_pos (S n) Hsn)))
             (qleS_imp _ _ Hle)).
  - exact (Qeq_le_helper (natQ (S n) * Qinv (natQ (S n))) 1
             (Qmult_inv_r (natQ (S n))
                (fun Hzz => natQ_neq0 (S n) Hsn Hzz))).
Defined.

Lemma qeq_of_eq : forall x y : Q, x = y -> Qeq x y.
Proof.
  intros x y H. rewrite <- H. reflexivity.
Defined.

Lemma harm_dyadic : forall L : nat, QleS (harm_sum (pow2n L)) (natQ (S L)).
Proof.
  induction L as [|L IH].
  - apply qleS_intro. simpl [pow2n harm_sum natQ]. vm_compute. discriminate.
  - apply qleS_intro.
    assert (Hsplit : pow2n (S L) = (pow2n L + pow2n L)%nat) by (simpl; lia).
    apply (Qle_trans _ (harm_sum (pow2n L + pow2n L))).
    + exact (Qeq_le_helper _ _
               (qeq_of_eq _ _ (f_equal harm_sum Hsplit))).
    + assert (Eadd : harm_sum (pow2n L + pow2n L)
                  == harm_sum (pow2n L)
                     + (harm_sum (pow2n L + pow2n L) - harm_sum (pow2n L)))
        by ring.
      rewrite Eadd.
      pose proof (qleS_imp _ _ IH) as IH'.
      pose proof (qleS_imp _ _ (harm_shift_le (pow2n L) (pow2n L))) as E.
      pose proof (qleS_imp _ _ (natQ_ratio_le1 (pow2n L) (pow2n_pos L))) as Hr.
      pose proof (qeqS_imp _ _ (natQ_succ (S L))) as EnS.
      rewrite EnS. lra.
Defined.

Lemma harm_mono_add : forall (A d : nat), QleS (harm_sum A) (harm_sum (A + d)).
Proof.
  intros A d. induction d as [|d IH].
  - replace (A + 0)%nat with A by lia. apply qleS_intro. apply Qle_refl.
  - replace (A + S d)%nat with (S (A + d))%nat by lia.
    cbn [harm_sum]. apply qleS_intro.
    apply (Qle_trans _ (harm_sum (A + d) + Qinv (natQ (S (A + d))))).
    + apply (Qle_trans _ (harm_sum (A + d))).
      * exact (qleS_imp _ _ IH).
      * assert (Hn : (1 <= S (A + d))%nat) by lia.
        pose proof (Qlt_le_weak 0 (Qinv (natQ (S (A + d))))
                      (qltS_imp _ _ (natQ_inv_pos (S (A + d)) Hn))) as Ht.
        apply (Qle_trans _ (harm_sum (A + d) + 0)).
        -- exact (Qeq_le_helper (harm_sum (A + d))
                    (harm_sum (A + d) + 0)
                    (Qeq_sym _ _ (Qplus_0_r (harm_sum (A + d))))).
        -- exact (Qplus_le_compat (harm_sum (A + d)) (harm_sum (A + d)) 0
                    (Qinv (natQ (S (A + d))))
                    (Qle_refl (harm_sum (A + d))) Ht).
    + exact (Qeq_le_helper _ _ (Qeq_refl _)).
Defined.

Lemma harm_mono : forall A B : nat, (A <= B)%nat -> QleS (harm_sum A) (harm_sum B).
Proof.
  intros A B H.
  assert (Hd : B = (A + (B - A))%nat) by lia.
  rewrite Hd. apply harm_mono_add.
Defined.

Lemma qleS_transS : forall x y z : Q, QleS x y -> QleS y z -> QleS x z.
Proof.
  intros x y z H1 H2.
  apply qleS_intro.
  pose proof (qleS_imp _ _ H1) as H1'. pose proof (qleS_imp _ _ H2) as H2'.
  exact (Qle_trans x y z H1' H2').
Defined.

Lemma harm_gen : forall L K : nat, (K <= pow2n L)%nat -> QleS (harm_sum K) (natQ (S L)).
Proof.
  intros L K H.
  exact (qleS_transS (harm_sum K) (harm_sum (pow2n L)) (natQ (S L))
           (harm_mono K (pow2n L) H) (harm_dyadic L)).
Defined.

Lemma harm_sum_pos : forall K : nat, QleS 0 (harm_sum K).
Proof.
  induction K as [|K IH].
  - apply qleS_intro. unfold Qle. simpl. lia.
  - cbn [harm_sum]. apply qleS_intro.
    pose proof (qleS_imp _ _ IH) as IH'.
    assert (Hn : (1 <= S K)%nat) by lia.
    pose proof (Qlt_le_weak 0 (Qinv (natQ (S K)))
                  (qltS_imp _ _ (natQ_inv_pos (S K) Hn))) as Ht.
    lra.
Defined.

Fixpoint hseg (K M : nat) : Q :=
  match M return Q with
  | 0%nat => 0
  | S M'%nat => hseg K M' + Qinv (natQ (S K + M'))
  end.

Lemma hseg_eq : forall K M : nat, QeqS (hseg K M) (harm_sum (K + M) - harm_sum K).
Proof.
  intros K M. induction M as [|M IH].
  - replace (K + 0)%nat with K by lia.
    apply qeqS_intro. simpl [hseg]. ring.
  - simpl [hseg].
    replace (K + S M)%nat with (S (K + M))%nat by lia.
    simpl [harm_sum].
    apply qeqS_intro.
    pose proof (qeqS_imp _ _ IH) as E. rewrite E. ring.
Defined.

Lemma bbp_seg_harm : forall j K M : nat, (1 <= j)%nat ->
  QleS (bbp_seg j K M) (Qinv (q16 (S K)) * ((1#8) * hseg K M)).
Proof.
  intros j K M Hj. induction M as [|M IH].
  - cbn [bbp_seg hseg]. apply qleS_intro.
    rewrite Qmult_0_r. rewrite Qmult_0_r. apply Qle_refl.
  - cbn [bbp_seg]. cbn [hseg]. apply qleS_intro.
    assert (Hle : (S K <= K + S M)%nat) by lia.
    assert (Hn0 : (1 <= 8 * (K + S M) + j)%nat) by lia.
    assert (EP : Qinv (q16 (K + S M)) * Qinv (natQ (8 * (K + S M) + j))
              <= Qinv (q16 (S K)) * ((1#8) * Qinv (natQ (S K + M)))).
    { apply (Qle_trans _ (Qinv (q16 (S K)) * Qinv (natQ (8 * (K + S M) + j)))).
      - rewrite (Qmult_comm (Qinv (q16 (K + S M)))
                  (Qinv (natQ (8 * (K + S M) + j)))).
        rewrite (Qmult_comm (Qinv (q16 (S K)))
                  (Qinv (natQ (8 * (K + S M) + j)))).
        apply (qle_mult_l_le (Qinv (natQ (8 * (K + S M) + j)))
                 (Qinv (q16 (K + S M))) (Qinv (q16 (S K)))).
        + apply (Qlt_le_weak 0 (Qinv (natQ (8 * (K + S M) + j)))
                   (qltS_imp _ _ (natQ_inv_pos (8 * (K + S M) + j) Hn0))).
        + exact (qleS_imp _ _
                   (qinv_antitone (q16 (S K)) (q16 (K + S M))
                      (q16_pos (S K)) (q16_mono (S K) (K + S M) Hle))).
      - apply (Qle_trans _ (Qinv (q16 (S K)) * Qinv (natQ (8 * (S K + M))))).
        + apply (qle_mult_l_le (Qinv (q16 (S K)))
                   (Qinv (natQ (8 * (K + S M) + j))) (Qinv (natQ (8 * (S K + M))))).
          * apply (Qlt_le_weak 0 (Qinv (q16 (S K)))
                     (qltS_imp _ _ (q16_inv_pos (S K)))).
          * assert (Hn1 : (1 <= 8 * (S K + M))%nat) by lia.
            assert (Hn2 : (8 * (S K + M) <= 8 * (K + S M) + j)%nat) by lia.
            exact (qleS_imp _ _
                     (natQ_inv_antitone (8 * (S K + M)) (8 * (K + S M) + j)
                        Hn1 Hn2)).
        + assert (Hm1 : (1 <= S K + M)%nat) by lia.
          rewrite (qeqS_imp _ _ (natQ_inv_8 (S K + M) Hm1)).
          apply Qle_refl. }
    apply (Qle_trans _ (Qinv (q16 (S K)) * ((1#8) * hseg K M)
                          + Qinv (q16 (K + S M)) * Qinv (natQ (8 * (K + S M) + j)))).
    + apply Qplus_le_compat.
      * exact (qleS_imp _ _ IH).
      * apply Qle_refl.
    + apply (Qle_trans _
      (Qinv (q16 (S K)) * ((1#8) * hseg K M)
       + Qinv (q16 (S K)) * ((1#8) * Qinv (natQ (S K + M))))).
      * apply Qplus_le_compat.
        -- apply Qle_refl.
        -- exact EP.
      * assert (Egroup : Qinv (q16 (S K)) * ((1#8) * (hseg K M + Qinv (natQ (S K + M))))
                    == Qinv (q16 (S K)) * ((1#8) * hseg K M)
                       + Qinv (q16 (S K)) * ((1#8) * Qinv (natQ (S K + M))))
          by ring.
        exact (Qeq_le_helper _ _
                 (Qeq_sym _ _ Egroup)).
Defined.

(* The mixed geometric-times-harmonic tail bound: with the J-th index   *)
(* capped by the dyadic bound 2^L, the remainder of S_j past K is at    *)
(* most (1/8) * 16^(-(K+1)) * (1 + L).                                 *)
Lemma bbp_S_tail_harm : forall (j K L J : nat),
  (1 <= j)%nat -> (K <= J)%nat -> (J <= pow2n L)%nat ->
  QleS (Qabs (bbp_S j J - bbp_S j K))
       ((1#8) * Qinv (q16 (S K)) * natQ (S L)).
Proof.
  intros j K L J Hj HJ HL.
  assert (HJr : J = (K + (J - K))%nat) by lia.
  pose proof (qeqS_imp _ _ (bbp_S_diff j K (J - K))) as Ed.
  rewrite <- HJr in Ed.
  apply (qleS_comp_r (Qabs (bbp_S j J - bbp_S j K))
                     (Qabs (bbp_seg j K (J - K)))
                     ((1#8) * Qinv (q16 (S K)) * natQ (S L))).
  - exact (QeqS_Qabs_comp _ _ (qeqS_intro _ _ Ed)).
  - apply (qleS_transS (Qabs (bbp_seg j K (J - K)))
             (Qinv (q16 (S K)) * ((1#8) * hseg K (J - K)))
             ((1#8) * Qinv (q16 (S K)) * natQ (S L))).
    + exact (qleS_comp_r (Qabs (bbp_seg j K (J - K)))
               (bbp_seg j K (J - K))
               (Qinv (q16 (S K)) * ((1#8) * hseg K (J - K)))
               (qeqS_intro _ _
                  (qabs_eq_id (bbp_seg j K (J - K))
                     (bbp_seg_pos j K (J - K) Hj)))
               (bbp_seg_harm j K (J - K) Hj)).
    + assert (Hhseg : QleS (hseg K (J - K)) (natQ (S L))).
      { pose proof (qeqS_imp _ _ (hseg_eq K (J - K))) as Eh.
        assert (Hz : harm_sum (K + (J - K)) == harm_sum J)
          by (rewrite <- HJr; reflexivity).
        pose proof (Qeq_le_helper _ _ Hz) as Hzle.
        pose proof (qleS_imp _ _ (harm_gen L J HL)) as Hgen.
        pose proof (qleS_imp _ _ (harm_sum_pos K)) as HK0.
        apply qleS_intro. lra. }
      apply (qleS_comp_r (Qinv (q16 (S K)) * ((1#8) * hseg K (J - K)))
               ((1#8) * Qinv (q16 (S K)) * hseg K (J - K))
               ((1#8) * Qinv (q16 (S K)) * natQ (S L))).
      * exact (qeqS_intro _ _
                 (Qeq_trans _ _ _
                    (Qmult_assoc (Qinv (q16 (S K))) (1#8) (hseg K (J - K)))
                    (qmult_pair_comp (Qinv (q16 (S K)) * (1#8))
                       ((1#8) * Qinv (q16 (S K))) (hseg K (J - K))
                       (hseg K (J - K))
                       (Qmult_comm (Qinv (q16 (S K))) (1#8))
                       (Qeq_refl (hseg K (J - K)))))).
      * assert (HApos : Qle 0 (Qinv (q16 (S K)))).
        { apply (Qlt_le_weak 0 (Qinv (q16 (S K)))
                   (qltS_imp _ _ (q16_inv_pos (S K)))). }
        assert (H18pos : Qle 0 (1#8)).
        { unfold Qle. simpl. lia. }
        exact (qleS_of_le ((1#8) * Qinv (q16 (S K)) * hseg K (J - K))
                 ((1#8) * Qinv (q16 (S K)) * natQ (S L))
                 (qle_mult_l_le ((1#8) * Qinv (q16 (S K)))
                    (hseg K (J - K)) (natQ (S L))
                    (Qmult_le_0_compat (1#8) (Qinv (q16 (S K))) H18pos HApos)
                    (qleS_imp _ _ Hhseg))).
Defined.

(* ---------------------------------------------------------------- *)
(* Section D.  The combination B and the main eps-N theorem           *)
(* ---------------------------------------------------------------- *)

Definition bbp_B (K : nat) : Q :=
  4 * bbp_S 1 K - 2 * bbp_S 4 K - bbp_S 5 K - bbp_S 6 K.

Definition bbp_width (K : nat) : Q :=
  4 * tB 1 K + 2 * tB 4 K + tB 5 K + tB 6 K.

Lemma tB_pos : forall j K : nat, (1 <= j)%nat -> QleS 0 (tB j K).
Proof.
  intros j K Hj. apply qleS_intro. unfold tB. apply Qmult_le_0_compat.
  - apply (Qlt_le_weak 0 ((16#15) * Qinv (q16 (S K)))).
    apply Qmult_lt_0_compat.
    + unfold Qlt. simpl. lia.
    + exact (qltS_imp _ _ (q16_inv_pos (S K))).
  - apply (Qlt_le_weak 0 (Qinv (natQ (8 * (S K) + j)))).
    assert (Hn : (1 <= 8 * (S K) + j)%nat) by lia.
    exact (qltS_imp _ _ (natQ_inv_pos (8 * (S K) + j) Hn)).
Defined.

Lemma tB_posS : forall j K : nat, (1 <= j)%nat -> QltS 0 (tB j K).
Proof.
  intros j K Hj. apply qltS_of_lt. unfold tB.
  apply (Qmult_lt_0_compat ((16#15) * Qinv (q16 (S K))) (Qinv (natQ (8 * (S K) + j)))).
  - apply (Qmult_lt_0_compat (16#15) (Qinv (q16 (S K)))).
    + unfold Qlt. simpl. lia.
    + exact (qltS_imp _ _ (q16_inv_pos (S K))).
  - assert (Hn : (1 <= 8 * (S K) + j)%nat) by lia.
    exact (qltS_imp _ _ (natQ_inv_pos (8 * (S K) + j) Hn)).
Defined.

Lemma bbp_width_pos : forall K : nat, QleS 0 (bbp_width K).
Proof.
  intro K. apply qleS_intro. unfold bbp_width.
  assert (Hj1 : (1 <= 1)%nat) by lia.
  assert (Hj4 : (1 <= 4)%nat) by lia.
  assert (Hj5 : (1 <= 5)%nat) by lia.
  assert (Hj6 : (1 <= 6)%nat) by lia.
  pose proof (qleS_imp _ _ (tB_pos 1 K Hj1)) as A1.
  pose proof (qleS_imp _ _ (tB_pos 4 K Hj4)) as A4.
  pose proof (qleS_imp _ _ (tB_pos 5 K Hj5)) as A5.
  pose proof (qleS_imp _ _ (tB_pos 6 K Hj6)) as A6.
  lra.
Defined.

Lemma bbp_width_posS : forall K : nat, QltS 0 (bbp_width K).
Proof.
  intro K. apply qltS_of_lt. unfold bbp_width.
  assert (Hj1 : (1 <= 1)%nat) by lia.
  pose proof (qltS_imp _ _ (tB_posS 1 K Hj1)) as A1.
  assert (Hj4 : (1 <= 4)%nat) by lia.
  assert (Hj5 : (1 <= 5)%nat) by lia.
  assert (Hj6 : (1 <= 6)%nat) by lia.
  pose proof (qleS_imp _ _ (tB_pos 4 K Hj4)) as A4.
  pose proof (qleS_imp _ _ (tB_pos 5 K Hj5)) as A5.
  pose proof (qleS_imp _ _ (tB_pos 6 K Hj6)) as A6.
  lra.
Defined.

Lemma tB_step : forall j K : nat, (1 <= j)%nat -> QleS (tB j (S K)) ((1#16) * tB j K).
Proof.
  intros j K Hj.
  assert (Hn1 : (1 <= 8 * (S K) + j)%nat) by lia.
  assert (Hn2 : (8 * (S K) + j <= 8 * (S (S K)) + j)%nat) by lia.
  assert (Hc0 : Qle 0 ((16#15) * (Qinv (q16 (S K)) * (1#16)))).
  { apply Qmult_le_0_compat.
    - unfold Qle. simpl. lia.
    - apply Qmult_le_0_compat.
      + apply (Qlt_le_weak 0 (Qinv (q16 (S K)))
                 (qltS_imp _ _ (q16_inv_pos (S K)))).
      + unfold Qle. simpl. lia. }
  apply (qleS_comp_r (tB j (S K))
                     ((16#15) * (Qinv (q16 (S K)) * (1#16))
                        * Qinv (natQ (8 * (S (S K)) + j)))
                     ((1#16) * tB j K)).
  - apply qeqS_intro.
    exact (qmult_pair_comp ((16#15) * Qinv (q16 (S (S K))))
              ((16#15) * (Qinv (q16 (S K)) * (1#16)))
              (Qinv (natQ (8 * (S (S K)) + j)))
              (Qinv (natQ (8 * (S (S K)) + j)))
              (qmult_pair_comp (16#15) (16#15)
                 (Qinv (q16 (S (S K))))
                 (Qinv (q16 (S K)) * (1#16))
                 (Qeq_refl (16#15))
                 (qeqS_imp _ _ (q16_inv_succ (S K))))
              (Qeq_refl (Qinv (natQ (8 * (S (S K)) + j))))).
  - apply qleS_intro.
    apply (Qle_trans _
             ((16#15) * (Qinv (q16 (S K)) * (1#16))
                * Qinv (natQ (8 * (S K) + j)))).
    + exact (qle_mult_l_le ((16#15) * (Qinv (q16 (S K)) * (1#16)))
                  (Qinv (natQ (8 * (S (S K)) + j)))
                  (Qinv (natQ (8 * (S K) + j)))
                  Hc0
                  (qleS_imp _ _ (natQ_inv_antitone (8 * (S K) + j)
                                    (8 * (S (S K)) + j) Hn1 Hn2))).
    + assert (E2 : (1#16) * ((16#15) * Qinv (q16 (S K)) * Qinv (natQ (8 * (S K) + j)))
               == ((16#15) * (Qinv (q16 (S K)) * (1#16)))
                    * Qinv (natQ (8 * (S K) + j)))
        by ring.
      exact (Qeq_le_helper _ _ (Qeq_sym _ _ E2)).
Defined.

Lemma bbp_width_step : forall K : nat, QleS (bbp_width (S K)) ((1#16) * bbp_width K).
Proof.
  intro K. apply qleS_intro. unfold bbp_width.
  assert (Hj1 : (1 <= 1)%nat) by lia.
  assert (Hj4 : (1 <= 4)%nat) by lia.
  assert (Hj5 : (1 <= 5)%nat) by lia.
  assert (Hj6 : (1 <= 6)%nat) by lia.
  pose proof (qleS_imp _ _ (tB_step 1 K Hj1)) as T1.
  pose proof (qleS_imp _ _ (tB_step 4 K Hj4)) as T4.
  pose proof (qleS_imp _ _ (tB_step 5 K Hj5)) as T5.
  pose proof (qleS_imp _ _ (tB_step 6 K Hj6)) as T6.
  lra.
Defined.

Lemma bbp_width_dec : forall K : nat, QleS (bbp_width K) (Qinv (q16 K) * bbp_width 0).
Proof.
  induction K as [|K IH].
  - assert (E1 : Qinv (q16 0) == 1).
    { unfold q16, qpow_nat. vm_compute. reflexivity. }
    apply qleS_intro. rewrite E1. apply Qle_refl.
  - apply (qleS_transS (bbp_width (S K))
             ((1#16) * bbp_width K)
             (Qinv (q16 (S K)) * bbp_width 0)).
    + exact (bbp_width_step K).
    + apply qleS_intro.
      rewrite (qeqS_imp _ _ (q16_inv_succ K)).
      assert (Escale : Qinv (q16 K) * (1#16) * bbp_width 0
                   == (1#16) * (Qinv (q16 K) * bbp_width 0))
        by ring.
      rewrite Escale.
      pose proof (qleS_imp _ _ IH) as E. lra.
Defined.

(* ---------------------------------------------------------------- *)
(* Section E.  The combination B and the main eps-N theorem           *)
(* ---------------------------------------------------------------- *)

Lemma bbp_B_tail : forall (K J : nat), (K <= J)%nat ->
  QleS (Qabs (bbp_B J - bbp_B K)) (bbp_width K).
Proof.
  intros K J H.
  apply (qleS_comp_r (Qabs (bbp_B J - bbp_B K))
                     (Qabs (4 * (bbp_S 1 J - bbp_S 1 K)
                              - 2 * (bbp_S 4 J - bbp_S 4 K)
                              - 1 * (bbp_S 5 J - bbp_S 5 K)
                              - 1 * (bbp_S 6 J - bbp_S 6 K)))
                     (bbp_width K)).
  - apply QeqS_Qabs_comp. apply qeqS_intro.
    unfold bbp_B. ring.
  - apply qleS_intro.
    apply (Qle_trans _
      (4 * Qabs (bbp_S 1 J - bbp_S 1 K) + 2 * Qabs (bbp_S 4 J - bbp_S 4 K)
       + 1 * Qabs (bbp_S 5 J - bbp_S 5 K) + 1 * Qabs (bbp_S 6 J - bbp_S 6 K))).
    + exact (qleS_imp _ _
               (qabs_comb_gen 4 2 1 1
                  (bbp_S 1 J - bbp_S 1 K) (bbp_S 4 J - bbp_S 4 K)
                  (bbp_S 5 J - bbp_S 5 K) (bbp_S 6 J - bbp_S 6 K)
                  qpos_4 qpos_2 qpos_1 qpos_1)).
    + unfold bbp_width.
      assert (Hj1 : (1 <= 1)%nat) by lia.
      assert (Hj4 : (1 <= 4)%nat) by lia.
      assert (Hj5 : (1 <= 5)%nat) by lia.
      assert (Hj6 : (1 <= 6)%nat) by lia.
      pose proof (qleS_imp _ _ (bbp_S_tail 1 K J Hj1 H)) as A1.
      pose proof (qleS_imp _ _ (bbp_S_tail 4 K J Hj4 H)) as A4.
      pose proof (qleS_imp _ _ (bbp_S_tail 5 K J Hj5 H)) as A5.
      pose proof (qleS_imp _ _ (bbp_S_tail 6 K J Hj6 H)) as A6.
      lra.
Defined.

Definition bbp_center (K : nat) : Q := bbp_B K.

(* Main theorem, eps-N form carried by Set: for every cutoff K, every    *)
(* later partial sum B_J stays within the explicit Q bracket             *)
(* [B_K - width K, B_K + width K]; the bracket width contracts by the    *)
(* factor 1/16 per step; and the width is positive.                      *)
Theorem bbp_identity : forall K : nat,
  prod (forall J : nat, (K <= J)%nat -> QleS (Qabs (bbp_B J - bbp_B K)) (bbp_width K))
       (prod (QleS (bbp_width (S K)) ((1#16) * bbp_width K))
             (prod (QleS 0 (bbp_width K)) (QltS 0 (bbp_width K)))).
Proof.
  intro K. split.
  - intros J HJ. apply bbp_B_tail. exact HJ.
  - split.
    + exact (bbp_width_step K).
    + split.
      * exact (bbp_width_pos K).
      * exact (bbp_width_posS K).
Defined.

(* ---------------------------------------------------------------- *)
(* Section F.  The 16-adic coefficient face for the atan(1/2) series  *)
(* ---------------------------------------------------------------- *)

Fixpoint bbp_half_face (K : nat) : Q :=
  match K return Q with
  | 0%nat => 4 * Qinv (natQ 2) - Qinv (natQ 6)
  | S K'%nat =>
      bbp_half_face K'
      + Qinv (q16 (S K'))
        * (4 * Qinv (natQ (8 * (S K') + 2)) - Qinv (natQ (8 * (S K') + 6)))
  end.

Lemma qpow_half_4K : forall K : nat, QeqS (qpow_nat (1#2) (4*K)) (Qinv (q16 K)).
Proof.
  induction K as [|K IH].
  - apply qeqS_intro. simpl [qpow_nat q16]. vm_compute. reflexivity.
  - replace (4*(S K))%nat with ((4*K)+4)%nat by lia.
    apply qeqS_intro.
    rewrite (qeqS_imp _ _ (qpow_nat_mul (1#2) (4*K) 4)).
    rewrite (qeqS_imp _ _ IH).
    assert (E4 : qpow_nat (1#2) 4 == Qinv (16#1))
      by (vm_compute; reflexivity).
    rewrite E4.
    rewrite <- Qinv_mult_distr.
    rewrite <- (qeqS_imp _ _ (q16_succ K)).
    reflexivity.
Defined.

Lemma qpow_half_5 : forall K : nat, QeqS (qpow_nat (1#2) (4*K+5)) (Qinv (q16 (S K)) * (1#2)).
Proof.
  intro K. replace (4*K+5)%nat with (4*(S K)+1)%nat by lia.
  apply qeqS_intro.
  rewrite (qeqS_imp _ _ (qpow_nat_mul (1#2) (4*(S K)) 1)).
  rewrite (qeqS_imp _ _ (qpow_half_4K (S K))).
  cbn [qpow_nat]. ring.
Defined.

Lemma qpow_half_7 : forall K : nat, QeqS (qpow_nat (1#2) (4*K+7)) (Qinv (q16 (S K)) * (1#8)).
Proof.
  intro K.
  replace (4*K+7)%nat with ((4*(S K)+1)+2)%nat by lia.
  apply qeqS_intro.
  rewrite (qeqS_imp _ _ (qpow_nat_mul (1#2) (4*(S K)+1) 2)).
  replace (4*(S K)+1)%nat with (4*K+5)%nat by lia.
  rewrite (qeqS_imp _ _ (qpow_half_5 K)).
  assert (E2 : qpow_nat (1#2) 2 == (1#2) * (1#2))
    by (vm_compute; reflexivity).
  rewrite E2. ring.
Defined.

(* Exact rearrangement identity: the (2K+2)-term of the atan(1/2) series   *)
(* pairs with its (2K+3)-neighbor into the K-th 16-block carrying the      *)
(* residues 2 and 6 with weights 4 and -1, so both sides of the Machin-    *)
(* style half face agree as Q formal power series at every cutoff.         *)
Theorem bbp_half_face_id : forall K : nat,
  QeqS (4 * atan_part (1#2) (2*K+1)) (bbp_half_face K).
Proof.
  induction K as [|K IH].
  - apply qeqS_intro. vm_compute. reflexivity.
  - apply qeqS_intro. cbn [bbp_half_face].
    replace (2*(S K)+1)%nat with (S (S (2*K+1)))%nat by lia.
    cbn [atan_part].
    replace ((2*K+1)+1)%nat with (S (2*K+1))%nat by lia.
    cbn [atan_part].
    rewrite (Qmult_plus_distr_r 4
              (atan_part (1#2) (2*K+1) + atan_term (1#2) (S (2*K+1)))
              (atan_term (1#2) (S (S (2*K+1))))).
    rewrite (Qmult_plus_distr_r 4 (atan_part (1#2) (2*K+1))
              (atan_term (1#2) (S (2*K+1)))).
    pose proof (qeqS_imp _ _ IH) as E. rewrite E.
    pose proof (qeqS_imp _ _ (atan_term_form (1#2) (S (2*K+1)))) as E2.
    pose proof (qeqS_imp _ _ (atan_term_form (1#2) (S (S (2*K+1))))) as E3.
    rewrite E2, E3.
    rewrite (qeqS_imp _ _
               (qeqS_intro _ _
                  (Qeq_trans _ _ _
                     (qeqS_imp _ _ (sgn_S (2*K+1)))
                     (qeqS_imp _ _
                        (QeqS_Qopp_comp (sgn (2*K+1)) (-1) (sgn_odd K)))))).
    rewrite (qeqS_imp _ _
               (qeqS_intro _ _
                  (Qeq_trans _ _ _
                     (qeqS_imp _ _ (sgn_sS (2*K+1)))
                     (qeqS_imp _ _ (sgn_odd K))))).
    replace (2*(S (2*K+1))+1)%nat with (4*K+5)%nat by lia.
    replace (2*(S (S (2*K+1)))+1)%nat with (4*K+7)%nat by lia.
    rewrite (qeqS_imp _ _ (qpow_half_5 K)).
    rewrite (qeqS_imp _ _ (qpow_half_7 K)).
    assert (Hn5 : (1 <= 4*K+5)%nat) by lia.
    assert (Hn7 : (1 <= 4*K+7)%nat) by lia.
    rewrite (qeqS_imp _ _ (natQ_inv_half (4*K+5) Hn5)).
    rewrite (qeqS_imp _ _ (natQ_inv_half (4*K+7) Hn7)).
    replace (2*(4*K+5))%nat with (8*K+10)%nat by lia.
    replace (2*(4*K+7))%nat with (8*K+14)%nat by lia.
    replace (8*(S K)+2)%nat with (8*K+10)%nat by lia.
    replace (8*(S K)+6)%nat with (8*K+14)%nat by lia.
    ring.
Defined.

(* ---------------------------------------------------------------- *)
(* Section G.  The conditional eps-N agreement with the Machin face    *)
(* ---------------------------------------------------------------- *)

(* Explicit transfer interface.  The numerical premise                    *)
(* |B_K0 - pi4_part K0| small together with the width premise is the      *)
(* arctan-addition-class identity between the two series faces; it is     *)
(* stated, not discharged.  Under it, the eps-N agreement follows.        *)
Theorem bbp_pi4_conditional_agreement : forall (K0 : nat) (eps : Q),
  QltS 0 eps ->
  QleS (bbp_width K0 + Qabs (bbp_B K0 - pi4_part K0)) eps ->
  forall K1 : nat, (K0 <= K1)%nat -> QleS (Qabs (bbp_B K1 - pi4_part K0)) eps.
Proof.
  intros K0 eps Heps Hp K1 HK.
  assert (HT : QleS (Qabs (bbp_B K1 - bbp_B K0)) (bbp_width K0))
    by (apply bbp_B_tail; exact HK).
  apply qleS_intro.
  apply (Qle_trans _ (Qabs (bbp_B K1 - bbp_B K0) + Qabs (bbp_B K0 - pi4_part K0))).
  - destruct (qabs_split (bbp_B K1 - pi4_part K0)) as [[Hd1 Hd2]|[Hd1 Hd2]].
    + rewrite (qeqS_imp _ _ Hd2).
      pose proof (qleS_imp _ _ (qabs_ge_self (bbp_B K1 - bbp_B K0))) as G1.
      pose proof (qleS_imp _ _ (qabs_ge_self (bbp_B K0 - pi4_part K0))) as G2.
      pose proof (qleS_imp _ _ HT) as HT'.
      pose proof (qleS_imp _ _ Hp) as Hp'.
      lra.
    + rewrite (qeqS_imp _ _ Hd2).
      pose proof (qleS_imp _ _ (qabs_ge_opp (bbp_B K1 - bbp_B K0))) as G1.
      pose proof (qleS_imp _ _ (qabs_ge_opp (bbp_B K0 - pi4_part K0))) as G2.
      pose proof (qleS_imp _ _ HT) as HT'.
      pose proof (qleS_imp _ _ Hp) as Hp'.
      lra.
  - pose proof (qleS_imp _ _
          (Qabs_triangle_S (bbp_B K1 - bbp_B K0) (bbp_B K0 - pi4_part K0))) as T1.
    pose proof (qleS_imp _ _ HT) as HT'.
    pose proof (qleS_imp _ _ Hp) as Hp'.
    lra.
Defined.

(* ---------------------------------------------------------------- *)
(* Section H.  Closed numeric instances (small indices only)           *)
(* ---------------------------------------------------------------- *)

Lemma bbp_S_1_2_val : QeqS (bbp_S 1 2) (39449#39168).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma bbp_S_4_2_val : QeqS (bbp_S 4 2) (3923#15360).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma bbp_S_5_2_val : QeqS (bbp_S 5 2) (71633#349440).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma bbp_S_6_2_val : QeqS (bbp_S 6 2) (20261#118272).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma bbp_B_2_val : QeqS (bbp_B 2) (615863723#196035840).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma harm_sum_4_val : QeqS (harm_sum 4) (25#12).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma bbp_width_0_val : QeqS (bbp_width 0) (622#12285).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma bbp_half_face_1_val : QeqS (bbp_half_face 1) (6229#3360).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* Print the assumption audit of the main faces of this leaf. *)
Print Assumptions bbp_S_tail.
Print Assumptions bbp_S_tail_harm.
Print Assumptions bbp_identity.
Print Assumptions bbp_half_face_id.
Print Assumptions bbp_pi4_conditional_agreement.

