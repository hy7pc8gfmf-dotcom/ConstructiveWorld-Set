(* Mission. Wall bridge/pin face of the closure.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith ZArith Arith Lia.
Require Import cwb_cp89_lnkit.
Require Import leaf_constants.
Require Import cp89c_s6_leaf_fseg_upper.
Require Import cp89c_s6_leaf_fseg_upper_data.
Require Import cwb_wall_cp89_pin.

(* keep the kernel and the algebra tactics from walking the 9700-event *)
(* grid while they handle the scan atom: the segment leaf's own opacity *)
(* declaration does not persist across modules, so it is restored here *)
Local Opaque events_scaled cp89f_scan cp89f_sum_cu cp89f_walk.

Local Open Scope Q_scope.

(* the certified upper-sum family at the wall grid, function-bounded form *)
Definition cp89w41_psi_ub (n : nat) : Q := psiN (4 * n).

(* the segment leaf reads a natural value at Q grain through its qN carrier *)
Lemma cp89w41_qN_nat : forall m : nat,
  QeqT (cp89_data_qN (N.of_nat m)) ((Z.of_nat m # 1)%Q).
Proof.
  intro m. apply qeq_imp_qeqT.
  unfold cp89_data_qN, Qeq. cbn [Qnum Qden].
  rewrite ?Pos.mul_1_r, ?Z.mul_1_r, nat_N_Z. reflexivity.
Qed.

(* Qeq respects the boolean order carrier on the upper argument *)
Lemma cp89w41_qle_bool_refine : forall x y y' : Q,
  y == y' -> Qle_bool x y = true -> Qle_bool x y' = true.
Proof.
  intros x y y' Hy Hb.
  apply (proj2 (Qle_bool_iff x y')).
  apply (proj1 (Qle_bool_iff x y)) in Hb.
  unfold Qle, Qeq in *. cbn [Qnum Qden] in *.
  assert (Hd0 : (0 < Z.pos (Qden y'))%Z) by apply Pos2Z.is_pos.
  assert (HdY : (0 < Z.pos (Qden y))%Z) by apply Pos2Z.is_pos.
  pose proof (proj1 (Z.mul_le_mono_pos_r
                (Qnum x * Z.pos (Qden y)) (Qnum y * Z.pos (Qden x))
                (Z.pos (Qden y')) Hd0) Hb) as H1.
  apply (proj2 (Z.mul_le_mono_pos_r
                (Qnum x * Z.pos (Qden y')) (Qnum y' * Z.pos (Qden x))
                (Z.pos (Qden y)) HdY)).
  nia.
Qed.

(* the two large-nat range pins, graded through the boolean carrier *)
Lemma cp89w41_4x3001_ge_114 : (114 <= 4 * 3001)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.

Lemma cp89w41_4x25000_le_1e5 : (4 * 25000 <= 100000)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.

(* the Z forms of the two pins *)
Lemma cp89w41_pin_c41u_Z :
  (Qnum Lplus_cert * 52 < 54 * Z.pos (Qden Lplus_cert))%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma cp89w41_pin_6ln2_Z :
  (54 * Z.pos (Qden ln2_lo) < 78 * Qnum ln2_lo)%Z.
Proof. vm_compute. reflexivity. Qed.

(* the segment face lifted off the leaf: the running sum at 4n stays *)
(* below 54*n/13 *)
Lemma cp89w41_fseg_54_13 : forall n : nat, (3001 <= n)%nat -> (n < 25000)%nat ->
  QltT (cp89w41_psi_ub n) ((Z.of_nat (54 * n) # 13)%Q).
Proof.
  intros n Hlo Hhi.
  assert (Hseg : cp89f_upper_ok (4 * n) = true).
  { apply psi_upper_finite_segment.
    - apply Nat.le_trans with (4 * 3001)%nat.
      + exact cp89w41_4x3001_ge_114.
      + pose proof (Nat.mul_le_mono_l 3001 n 4 Hlo). exact H.
    - apply Nat.lt_le_trans with (4 * 25000)%nat.
      + assert (H04 : (0 < 4)%nat) by lia.
        pose proof (proj1 (Nat.mul_lt_mono_pos_l 4 n (25000%nat) H04) Hhi) as Hm.
        exact Hm.
      + exact cp89w41_4x25000_le_1e5. }
  pose proof (cp89w41_qN_nat (4 * n)) as Hq.
  unfold cp89f_upper_ok in Hseg.
  assert (Hscale : (Lplus_cert * Qmake (Z.of_N (N.of_nat (4 * n))) xH
                    == Qmake (Qnum Lplus_cert * Z.of_nat (4 * n))
                           (Qden Lplus_cert))%Q).
  { unfold Qeq, Qmult, cp89_data_qN, Lplus_cert. cbn [Qnum Qden].
    rewrite ?Pos.mul_1_r, ?Z.mul_1_r, nat_N_Z. reflexivity. }
  pose proof (cp89w41_qle_bool_refine _ _ _ Hscale Hseg) as Hseg2.
  apply (proj1 (Qle_bool_iff _ _)) in Hseg2.
  unfold psiN, Qle in Hseg2. cbn [Qnum Qden] in Hseg2.
  unfold cp89w41_psi_ub, psiN. apply qlt_imp_qltT.
  unfold Qlt. cbn [Qnum Qden].
  rewrite Nat2Z.inj_mul in Hseg2 |- *.
  assert (Hz4 : Z.of_nat 4 = 4%Z) by reflexivity.
  rewrite Hz4 in Hseg2.
  assert (Hz54 : Z.of_nat 54 = 54%Z) by reflexivity.
  rewrite Hz54.
  assert (HnZ : (0 < Z.of_nat n)%Z) by lia.
  assert (HdL : (0 < Z.pos (Qden Lplus_cert))%Z) by apply Pos2Z.is_pos.
  assert (HdT : (0 < Z.pos cp89_data_two40pos)%Z) by apply Pos2Z.is_pos.
  pose proof cp89w41_pin_c41u_Z as Hpin.
  assert (H13 : (0 < 13)%Z) by lia.
  assert (HnZT : (0 < Z.of_nat n * Z.pos cp89_data_two40pos)%Z)
    by (apply Z.mul_pos_pos; assumption).
  assert (HA : (Z.of_N (cp89f_scan events_scaled (N.of_nat (4 * n)))
                * Z.pos (Qden Lplus_cert) * 13
                <= (Qnum Lplus_cert * (4 * Z.of_nat n)
                    * Z.pos cp89_data_two40pos) * 13)%Z).
  { exact (proj1 (Z.mul_le_mono_pos_r
              (Z.of_N (cp89f_scan events_scaled (N.of_nat (4 * n)))
                * Z.pos (Qden Lplus_cert))
              (Qnum Lplus_cert * (4 * Z.of_nat n)
                * Z.pos cp89_data_two40pos) 13 H13) Hseg2). }
  assert (HB : (Qnum Lplus_cert * 52 * (Z.of_nat n * Z.pos cp89_data_two40pos)
                < 54 * Z.pos (Qden Lplus_cert)
                  * (Z.of_nat n * Z.pos cp89_data_two40pos))%Z).
  { exact (proj1 (Z.mul_lt_mono_pos_r (Z.of_nat n * Z.pos cp89_data_two40pos)
              (Qnum Lplus_cert * 52) (54 * Z.pos (Qden Lplus_cert)) HnZT) Hpin). }
  assert (HC : ((Qnum Lplus_cert * (4 * Z.of_nat n)
                 * Z.pos cp89_data_two40pos) * 13
                = Qnum Lplus_cert * 52
                  * (Z.of_nat n * Z.pos cp89_data_two40pos))%Z) by ring.
  rewrite HC in HA.
  assert (HE1 : ((Z.of_N (cp89f_scan events_scaled (N.of_nat (4 * n)))
                  * Z.pos (Qden Lplus_cert)) * 13
                 = (Z.of_N (cp89f_scan events_scaled (N.of_nat (4 * n))) * 13)
                   * Z.pos (Qden Lplus_cert))%Z) by ring.
  rewrite HE1 in HA.
  assert (HE2 : (54 * Z.pos (Qden Lplus_cert)
                 * (Z.of_nat n * Z.pos cp89_data_two40pos)
                 = (54 * Z.of_nat n * Z.pos cp89_data_two40pos)
                   * Z.pos (Qden Lplus_cert))%Z) by ring.
  rewrite HE2 in HB.
  assert (HD : ((Z.of_N (cp89f_scan events_scaled (N.of_nat (4 * n))) * 13)
                * Z.pos (Qden Lplus_cert)
                < (54 * Z.of_nat n * Z.pos cp89_data_two40pos)
                  * Z.pos (Qden Lplus_cert))%Z).
  { exact (Z.le_lt_trans _ _ _ HA HB). }
  exact (proj2 (Z.mul_lt_mono_pos_r (Z.pos (Qden Lplus_cert))
            (Z.of_N (cp89f_scan events_scaled (N.of_nat (4 * n))) * 13)
            (54 * Z.of_nat n * Z.pos cp89_data_two40pos) HdL) HD).
Qed.

(* the budget face: the running sum at 4n stays below 6*ln2_lo*n *)
Lemma cp89w41_fseg_budget : forall n : nat, (3001 <= n)%nat -> (n < 25000)%nat ->
  QltT (cp89w41_psi_ub n) (6 * ln2_lo * (Z.of_nat n # 1)%Q).
Proof.
  intros n Hlo Hhi.
  assert (H54 := cp89w41_fseg_54_13 n Hlo Hhi).
  apply qltT_imp_lt in H54.
  pose proof (qltT_imp_lt _ _ cwbw_pin_54_13_lt_6ln2) as Hpin.
  assert (HnZpos : (0 < (Z.of_nat n # 1)%Q)%Q).
  { unfold Qlt. cbn [Qnum Qden]. rewrite ?Z.mul_1_r. lia. }
  assert (Hscale : ((Z.of_nat (54 * n) # 13)%Q
                    == ((54 # 13)%Q * (Z.of_nat n # 1)%Q))%Q).
  { unfold Qmult, Qeq. cbn [Qnum Qden]. rewrite Nat2Z.inj_mul.
    rewrite ?Pos.mul_1_r, ?Z.mul_1_r. reflexivity. }
  rewrite Hscale in H54.
  pose proof (Qmult_lt_compat_r _ _ _ HnZpos Hpin) as Hm.
  apply qlt_imp_qltT.
  exact (Qlt_trans _ _ _ H54 Hm).
Qed.

Print Assumptions cp89w41_fseg_54_13.
Print Assumptions cp89w41_fseg_budget.
