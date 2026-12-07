(* ===============================================================================================*)
(* Mission. prove the assembly theorem of the SL1 topology: the lcm band at base B, the Phi-window*)
(* band at base C from the offset N, and the exact division planb4_LZn = planb4_L / planb4_Phi    *)
(* jointly yield the L_n band at base B / C.  Every premise is a Set-carried certificate; the two *)
(* heavy band certificates are not supplied here and enter as premises. The Q-side toolkit (power *)
(* step, monotonicity, power division, inverse monotonicity) is built from the stdlib Q lemmas.   *)
(* Inventory: 1 Theorem + 11 lemmas + 1 anchor example, all Defined.                              *)
(* Dependencies. S02_CauchyComplete (QltT/QleT/QeqT bridges), planb4_g1_witness (planb4_L,        *)
(* planb4_Phi, planb4_LZn), sl1_phase_faces (the three band faces), sl1_phi_divides_L             *)
(* (sl1_lzn_exact and the positivity faces), piu_zz_padic_clearing (Bid/BidT), S01_BaseRing (Not);*)
(* stdlib QArith, ZArith, Qpower, List, Lia, QArith.Qring (field normalizer, auxiliary identity   *)
(* only).                                                                                         *)
(* References. SL12 statement draft section 1 (joint topology); survey volume sections 4.1/5      *)
(* (budget coupling; integer pairing B = 65, C = 34/25, B/C = 1625/34 <= 48).                     *)
(* Constructivity. every statement face is Set-typed with no Prop atom in any statement or        *)
(* premise: Q identities via QeqT, Q order via QltT/QleT, non-zero premises via Not over QeqT, the*)
(* Z identity premise via Bid. Zero axioms, zero admits, no classical logic; Prop derivations stay*)
(* inside proof bodies, which all end in Defined; vm_compute touches only the concrete anchor pin *)
(* and two closed contradictory identities.                                                       *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> with an empty logical name, on         *)
(* sl1_lzn_assembly.v with the dependencies seeded.                                               *)
(* ===============================================================================================*)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Qpower List.
From Stdlib Require Import QArith.Qring.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import piu_zz_padic_clearing.
Require Import planb4_g1_witness.
Require Import sl1_phase_faces.
Require Import sl1_phi_divides_L.

(* the padic-clearing module leaves the integer scope on top; rational
   arithmetic notation is restored locally for this file only *)
Local Open Scope Q_scope.

(* ==== Section 0: the head positivity anchor ==== *)

(* planb4_L 1 = 12 > 0, machine-checked; anchors the base positivity
   of B through the lcm face at n = 1. *)
Example sl1_L1_pos :
  S02_CauchyComplete.QltT 0 (inject_Z (Z.abs (planb4_L 1))).
Proof. vm_compute. reflexivity. Defined.

(* ==== Section 1: Q-side power toolkit ==== *)

Lemma sl1_qpower_1 : forall x : Q, S02_CauchyComplete.QeqT (Qpower x 1) x.
Proof. intros x. apply S02_CauchyComplete.qeq_imp_qeqT. reflexivity. Defined.

(* a strictly positive rational is not zero: the non-zero premise is the
   Set-sorted negation of the decidable Q identity *)
Lemma sl1_qneq0_of_qltT0 :
  forall x : Q,
    S02_CauchyComplete.QltT 0 x ->
    Not (S02_CauchyComplete.QeqT x 0).
Proof.
  intros x Hx0.
  exact (S02_CauchyComplete.qltT_not_eq_zero x Hx0).
Defined.

Lemma sl1_qpower_step :
  forall (x : Q) (k : nat),
    Not (S02_CauchyComplete.QeqT x 0) ->
    S02_CauchyComplete.QeqT
      (Qpower x (Z.of_nat (Datatypes.S k)))
      (Qpower x (Z.of_nat k) * x).
Proof.
  intros x k Hx.
  assert (Hx' : ~ (x == 0)%Q).
  { intro Hz. destruct (Hx (S02_CauchyComplete.qeq_imp_qeqT x 0 Hz)). }
  apply S02_CauchyComplete.qeq_imp_qeqT.
  rewrite Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat k)) with (Z.of_nat k + 1)%Z by lia.
  rewrite (Qpower_plus x (Z.of_nat k) 1 Hx').
  rewrite (S02_CauchyComplete.qeqT_imp_qeq _ _ (sl1_qpower_1 x)).
  reflexivity.
Defined.

Lemma sl1_qpower_pos_of_pos :
  forall (x : Q) (k : nat),
    S02_CauchyComplete.QltT 0 x ->
    S02_CauchyComplete.QltT 0 (Qpower x (Z.of_nat k)).
Proof.
  intros x k Hx. induction k as [|k IH].
  - pose proof (S02_CauchyComplete.qeq_ltT 1 (Qpower x (Z.of_nat 0))) as Hq.
    apply Hq.
    + reflexivity.
    + exact S02_CauchyComplete.qltT_0_1.
  - pose proof (S02_CauchyComplete.qeq_ltT
                  (Qpower x (Z.of_nat k) * x)
                  (Qpower x (Z.of_nat (Datatypes.S k)))) as Hq.
    apply Hq.
    + apply S02_CauchyComplete.qeq_imp_qeqT.
      symmetry.
      apply S02_CauchyComplete.qeqT_imp_qeq.
      exact (sl1_qpower_step x k (sl1_qneq0_of_qltT0 x Hx)).
    + apply S02_CauchyComplete.qmult_ltT_0_compat; assumption.
Defined.

Lemma sl1_qpower_neq0 :
  forall (x : Q) (k : nat),
    Not (S02_CauchyComplete.QeqT x 0) ->
    Not (S02_CauchyComplete.QeqT (Qpower x (Z.of_nat k)) 0).
Proof.
  intros x k Hx. induction k as [|k IH].
  - intro Hz. vm_compute in Hz. inversion Hz.
  - intro Hz.
    apply (False_rect Empty_set).
    apply S02_CauchyComplete.qeqT_imp_qeq in Hz.
    rewrite (S02_CauchyComplete.qeqT_imp_qeq _ _
               (sl1_qpower_step x k Hx)) in Hz.
    apply Qmult_integral in Hz.
    destruct Hz as [H1 | H2].
    + destruct (IH (S02_CauchyComplete.qeq_imp_qeqT _ _ H1)).
    + destruct (Hx (S02_CauchyComplete.qeq_imp_qeqT x 0 H2)).
Defined.

Lemma sl1_qpower_le_mono :
  forall (u v : Q) (k : nat),
    S02_CauchyComplete.QltT 0 u ->
    S02_CauchyComplete.QleT' u v ->
    S02_CauchyComplete.QleT'
      (Qpower u (Z.of_nat k)) (Qpower v (Z.of_nat k)).
Proof.
  intros u v k Hu Huv.
  assert (Hv : S02_CauchyComplete.QltT 0 v)
    by (apply (S02_CauchyComplete.qltT_leT'_ltT 0 u v); assumption).
  induction k as [|k IH].
  - apply S02_CauchyComplete.qeq_leT'. reflexivity.
  - apply S02_CauchyComplete.qleT'_trans
      with (Qpower u (Z.of_nat k) * u).
    + apply S02_CauchyComplete.qeq_leT'.
      apply sl1_qpower_step.
      intro Hz. exact (sl1_qneq0_of_qltT0 u Hu Hz).
    + apply S02_CauchyComplete.qleT'_trans
        with (Qpower v (Z.of_nat k) * u).
      * apply S02_CauchyComplete.qleT'_mult_compat_r.
        -- apply S02_CauchyComplete.qltT_leT'. exact Hu.
        -- exact IH.
      * apply S02_CauchyComplete.qleT'_trans
          with (Qpower v (Z.of_nat k) * v).
        -- apply S02_CauchyComplete.qleT'_mult_compat_l.
           ++ apply S02_CauchyComplete.qltT_leT'.
              apply sl1_qpower_pos_of_pos. exact Hv.
           ++ exact Huv.
        -- apply S02_CauchyComplete.qeq_leT'.
           apply S02_CauchyComplete.qeq_imp_qeqT.
           symmetry.
           apply S02_CauchyComplete.qeqT_imp_qeq.
           exact (sl1_qpower_step v k (sl1_qneq0_of_qltT0 v Hv)).
Defined.

(* ==== Section 2: Q-side inverse toolkit ==== *)

Lemma sl1_qinv_pos :
  forall z : Q,
    S02_CauchyComplete.QltT 0 z -> S02_CauchyComplete.QltT 0 (/ z).
Proof.
  intros z H.
  apply S02_CauchyComplete.Qlt_to_QltT.
  apply Qinv_lt_0_compat.
  apply S02_CauchyComplete.QltT_to_Qlt. exact H.
Defined.

Lemma sl1_qmul_div_cancel :
  forall x y : Q,
    Not (S02_CauchyComplete.QeqT x 0) ->
    Not (S02_CauchyComplete.QeqT y 0) ->
    S02_CauchyComplete.QeqT (y * / (x * y)) (/ x).
Proof.
  intros x y Hx Hy.
  assert (Hx' : ~ (x == 0)%Q).
  { intro Hz. destruct (Hx (S02_CauchyComplete.qeq_imp_qeqT x 0 Hz)). }
  assert (Hy' : ~ (y == 0)%Q).
  { intro Hz. destruct (Hy (S02_CauchyComplete.qeq_imp_qeqT y 0 Hz)). }
  apply S02_CauchyComplete.qeq_imp_qeqT.
  assert (Hprem : x * (y * / (x * y)) == x * / x).
  { rewrite Qmult_assoc.
    rewrite (Qmult_inv_r (x * y))
      by (intro Hz; apply Qmult_integral in Hz;
          destruct Hz as [H1 | H2];
          [ contradiction | contradiction ]).
    rewrite (Qmult_inv_r x) by exact Hx'.
    reflexivity. }
  exact (proj1 (Qmult_inj_l (y * / (x * y)) (/ x) x Hx') Hprem).
Defined.

Lemma sl1_qinv_le :
  forall x y : Q,
    S02_CauchyComplete.QltT 0 x ->
    S02_CauchyComplete.QltT 0 y ->
    S02_CauchyComplete.QleT' y x ->
    S02_CauchyComplete.QleT' (/ x) (/ y).
Proof.
  intros x y Hx Hy Hyx.
  assert (Hxy0 : S02_CauchyComplete.QltT 0 (x * y)).
  { apply S02_CauchyComplete.qmult_ltT_0_compat; assumption. }
  assert (Hm : S02_CauchyComplete.QleT' 0 (/ (x * y))).
  { apply S02_CauchyComplete.qltT_leT'.
    apply sl1_qinv_pos.
    exact Hxy0. }
  apply S02_CauchyComplete.qleT'_trans with (y * / (x * y)).
  - apply S02_CauchyComplete.qeq_leT'.
    apply S02_CauchyComplete.qeq_imp_qeqT.
    symmetry.
    apply S02_CauchyComplete.qeqT_imp_qeq.
    exact (sl1_qmul_div_cancel x y
             (sl1_qneq0_of_qltT0 x Hx) (sl1_qneq0_of_qltT0 y Hy)).
  - apply S02_CauchyComplete.qleT'_trans with (x * / (x * y)).
    + apply S02_CauchyComplete.qleT'_mult_compat_r.
      * exact Hm.
      * exact Hyx.
    + apply S02_CauchyComplete.qeq_leT'.
      apply S02_CauchyComplete.qeq_imp_qeqT.
      rewrite (Qmult_comm x y).
      apply S02_CauchyComplete.qeqT_imp_qeq.
      exact (sl1_qmul_div_cancel y x
               (sl1_qneq0_of_qltT0 y Hy) (sl1_qneq0_of_qltT0 x Hx)).
Defined.

(* ==== Section 3: the power-division identity (auxiliary field
       identity, bookkeeping normalizer) ==== *)

Lemma sl1_qdiv_mul_eq :
  forall a b c d : Q,
    Not (S02_CauchyComplete.QeqT c 0) ->
    Not (S02_CauchyComplete.QeqT d 0) ->
    S02_CauchyComplete.QeqT
      ((a / c) * (b / d)) ((a * b) / (c * d)).
Proof.
  intros a b c d Hc Hd.
  assert (Hc' : ~ (c == 0)%Q).
  { intro Hz. destruct (Hc (S02_CauchyComplete.qeq_imp_qeqT c 0 Hz)). }
  assert (Hd' : ~ (d == 0)%Q).
  { intro Hz. destruct (Hd (S02_CauchyComplete.qeq_imp_qeqT d 0 Hz)). }
  apply S02_CauchyComplete.qeq_imp_qeqT.
  field.
  split.
  - exact Hd'.
  - exact Hc'.
Defined.

Lemma sl1_qpower_div_eq :
  forall (B C : Q) (k : nat),
    Not (S02_CauchyComplete.QeqT B 0) ->
    Not (S02_CauchyComplete.QeqT C 0) ->
    S02_CauchyComplete.QeqT
      (Qpower (B / C) (Z.of_nat k))
      (Qpower B (Z.of_nat k) / Qpower C (Z.of_nat k)).
Proof.
  intros B C k HB HC.
  apply S02_CauchyComplete.qeq_imp_qeqT.
  assert (HB' : ~ (B == 0)%Q).
  { intro Hz. destruct (HB (S02_CauchyComplete.qeq_imp_qeqT B 0 Hz)). }
  assert (HC' : ~ (C == 0)%Q).
  { intro Hz. destruct (HC (S02_CauchyComplete.qeq_imp_qeqT C 0 Hz)). }
  assert (HBC : ~ (B / C == 0)%Q).
  { intro Hz.
    unfold Qdiv in Hz.
    apply Qmult_integral in Hz.
    destruct Hz as [H1 | H2].
    - contradiction.
    - assert (Hc1 : (C * / C == 1)%Q) by (apply Qmult_inv_r; exact HC').
      rewrite H2 in Hc1.
      rewrite Qmult_0_r in Hc1.
      vm_compute in Hc1. inversion Hc1. }
  assert (HBC' : Not (S02_CauchyComplete.QeqT (B / C) 0)).
  { intro Hz. destruct (HBC (S02_CauchyComplete.qeqT_imp_qeq (B / C) 0 Hz)). }
  induction k as [|k IH].
  - reflexivity.
  - rewrite (S02_CauchyComplete.qeqT_imp_qeq _ _
               (sl1_qpower_step (B / C) k HBC')).
    rewrite (S02_CauchyComplete.qeqT_imp_qeq _ _
               (sl1_qpower_step B k HB)).
    rewrite (S02_CauchyComplete.qeqT_imp_qeq _ _
               (sl1_qpower_step C k HC)).
    rewrite IH.
    exact (S02_CauchyComplete.qeqT_imp_qeq _ _
             (sl1_qdiv_mul_eq (Qpower B (Z.of_nat k)) B
                (Qpower C (Z.of_nat k)) C
                (sl1_qpower_neq0 C k HC) HC)).
Defined.

(* ==== Section 4: injectivity bridge ==== *)

(* the forward direction: a Set-carried Z identity maps to the Q identity;
   the reverse direction is sl1_inject_Z_eq *)
Lemma sl1_inject_Z_of_eq :
  forall a b : Z,
    Bid Z a b -> S02_CauchyComplete.QeqT (inject_Z a) (inject_Z b).
Proof.
  intros a b H. destruct H.
  apply S02_CauchyComplete.qeq_imp_qeqT. apply Qeq_refl.
Defined.

(* ==== Section 5: the assembly theorem (the SL1 conditional core) === *)

Theorem sl1_lzn_from_bands :
  forall (B C : Q) (N : nat),
    sl1_lcm_pow_bound_face B ->
    S02_CauchyComplete.QltT 0 C ->
    sl1_phi_pow_lower_from N C ->
    sl1_lzn_pow_bound_from N (B / C).
Proof.
  intros B C N Hcm Hc0 Hph n Hn.
  assert (HCn0 : S02_CauchyComplete.QltT 0 (Qpower C (Z.of_nat n)))
    by (apply sl1_qpower_pos_of_pos; exact Hc0).
  assert (HPhi0 : S02_CauchyComplete.QltT 0 (inject_Z (planb4_Phi n)))
    by apply sl1_phi_pos.
  assert (HB1lt : S02_CauchyComplete.QltT 0 (Qpower B (Z.of_nat 1))).
  { apply (S02_CauchyComplete.qltT_leT'_ltT 0
             (inject_Z (Z.abs (planb4_L 1))) (Qpower B (Z.of_nat 1))).
    - exact sl1_L1_pos.
    - apply Hcm. }
  assert (HBpos : S02_CauchyComplete.QltT 0 B).
  { pose proof (S02_CauchyComplete.qeq_ltT (Qpower B (Z.of_nat 1)) B) as Hq.
    apply Hq.
    - exact (sl1_qpower_1 B).
    - exact HB1lt. }
  assert (HBne : Not (S02_CauchyComplete.QeqT B 0))
    by exact (sl1_qneq0_of_qltT0 B HBpos).
  assert (HCne : Not (S02_CauchyComplete.QeqT C 0))
    by exact (sl1_qneq0_of_qltT0 C Hc0).
  assert (HBn0 : (0 <= Qpower B (Z.of_nat n))%Q).
  { apply S02_CauchyComplete.QleT'_to_Qle.
    apply S02_CauchyComplete.qleT'_trans
      with (inject_Z (Z.abs (planb4_L n))).
    - apply sl1_abs_L_nonneg.
    - apply Hcm. }
  assert (HabsL : S02_CauchyComplete.QeqT
                    (inject_Z (Z.abs (planb4_L n)))
                    (inject_Z (planb4_L n))).
  { apply sl1_inject_Z_of_eq.
    apply Bid_intro.
    apply Z.abs_eq.
    pose proof (sl1_lcm_ge1 n) as Hb.
    apply BidT_elim in Hb.
    apply (proj1 (Z.leb_le 1 (planb4_L n))) in Hb.
    lia. }
  assert (HLle : (inject_Z (planb4_L n) <= Qpower B (Z.of_nat n))%Q).
  { apply S02_CauchyComplete.QleT'_to_Qle.
    apply S02_CauchyComplete.qleT'_trans
      with (inject_Z (Z.abs (planb4_L n))).
    - apply S02_CauchyComplete.qeq_leT'.
      apply S02_CauchyComplete.qeq_imp_qeqT.
      symmetry.
      apply S02_CauchyComplete.qeqT_imp_qeq.
      exact HabsL.
    - apply Hcm. }
  assert (HCle : (Qpower C (Z.of_nat n) <= inject_Z (planb4_Phi n))%Q)
    by (apply S02_CauchyComplete.QleT'_to_Qle; apply Hph; exact Hn).
  assert (Hinv : (/ inject_Z (planb4_Phi n)
                   <= / Qpower C (Z.of_nat n))%Q).
  { apply S02_CauchyComplete.QleT'_to_Qle.
    apply sl1_qinv_le.
    - exact HPhi0.
    - exact HCn0.
    - apply S02_CauchyComplete.Qle_to_QleT'. exact HCle. }
  assert (Hinv0 : (0 <= / inject_Z (planb4_Phi n))%Q).
  { apply S02_CauchyComplete.QleT'_to_Qle.
    apply S02_CauchyComplete.qltT_leT'.
    apply sl1_qinv_pos. exact HPhi0. }
  assert (HabsZ : S02_CauchyComplete.QeqT
                    (inject_Z (Z.abs (planb4_LZn n)))
                    (inject_Z (planb4_LZn n))).
  { apply sl1_inject_Z_of_eq.
    apply Bid_intro.
    apply Z.abs_eq.
    pose proof (sl1_lzn_ge1 n) as Hb.
    apply BidT_elim in Hb.
    apply (proj1 (Z.leb_le 1 (planb4_LZn n))) in Hb.
    lia. }
  apply S02_CauchyComplete.Qle_to_QleT'.
  rewrite (S02_CauchyComplete.qeqT_imp_qeq _ _
             (sl1_qpower_div_eq B C n HBne HCne)).
  rewrite (S02_CauchyComplete.qeqT_imp_qeq _ _ HabsZ).
  rewrite (S02_CauchyComplete.qeqT_imp_qeq _ _ (sl1_lzn_exact n)).
  unfold Qdiv.
  apply Qle_trans
    with (Qpower B (Z.of_nat n) * / inject_Z (planb4_Phi n)).
  - apply Qmult_le_compat_r.
    + exact HLle.
    + exact Hinv0.
  - rewrite (Qmult_comm (Qpower B (Z.of_nat n))
                        (/ inject_Z (planb4_Phi n))).
    rewrite (Qmult_comm (Qpower B (Z.of_nat n))
                        (/ Qpower C (Z.of_nat n))).
    apply Qmult_le_compat_r.
    + exact Hinv.
    + exact HBn0.
Defined.

(* ==== Section 6: assumption audit, one line per named proof face ==== *)

Print Assumptions sl1_L1_pos.
Print Assumptions sl1_qpower_1.
Print Assumptions sl1_qneq0_of_qltT0.
Print Assumptions sl1_qpower_step.
Print Assumptions sl1_qpower_pos_of_pos.
Print Assumptions sl1_qpower_neq0.
Print Assumptions sl1_qpower_le_mono.
Print Assumptions sl1_qinv_pos.
Print Assumptions sl1_qmul_div_cancel.
Print Assumptions sl1_qinv_le.
Print Assumptions sl1_qdiv_mul_eq.
Print Assumptions sl1_qpower_div_eq.
Print Assumptions sl1_inject_Z_of_eq.
Print Assumptions sl1_lzn_from_bands.
