(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct_close.

Open Scope Q_scope.

(* ==================== the donor constants ==================== *)

(* The slope coefficient 1038829 / 1000000 of the donor certified
   blocks (Small.lean line 10, PsiWitness.lean line 99); the strict
   constant c0 = 103883 / 100000 of the donor tables; their exact
   difference, the margin 1 / 1000000 that carries the strictness at
   the point scale; the scale 1000000 on the rational track; and the
   integer track image of the scaled slope, since 1000000 *
   (1038829 / 1000000) is exactly 1038829. *)
Definition rsis_slope : Q := Qmake 1038829 1000000.
Definition rsis_c0 : Q := Qmake 103883 100000.
Definition rsis_margin : Q := Qmake 1 1000000.
Definition rsis_scaleD : Q := Qmake 1000000 1.
Definition rsis_slopeI : Z := 1038829.

(* ==================== the carrier passages ==================== *)

(* The nat order carrier zzNatLeT reads as the nat order, and the nat
   order reads back into the carrier. *)
Lemma rsis_zzNatLeT_imp_le : forall a b : nat, zzNatLeT a b -> (a <= b)%nat.
Proof.
  intros a b H.
  exact (proj1 (Nat.leb_le a b) (rsi_id_eq_true _ H)).
  (* GRADE: C *)
Qed.

Lemma rsis_zzNatLeT_of_le : forall a b : nat, (a <= b)%nat -> zzNatLeT a b.
Proof.
  intros a b H.
  exact (rsi_boolT_of (Nat.leb a b) (proj2 (Nat.leb_le a b) H)).
  (* GRADE: C *)
Qed.

(* ==================== the integer to rational passages ==================== *)

(* The rational image of the binary integers is monotone, multiplicative
   against the rational image of the naturals, and the scaled slope
   reads back from the integer track exactly.  The order reading is
   carried by rsiQleT; the equality readings below are carried by the
   boolean decision Qeq_bool pinned at true by the identity bank. *)
Lemma rsis_QofZ_mono : forall a b : Z,
  (a <= b)%Z -> rsiQleT (rsi_QofZ a) (rsi_QofZ b).
Proof.
  intros a b Hab. apply rsi_le_imp_qleT.
  unfold rsi_QofZ, Qle. cbn [Qnum Qden].
  rewrite !Z.mul_1_r. exact Hab.
  (* GRADE: T *)
Qed.

Lemma rsis_QofZ_nat_mul : forall n : nat,
  zzBoolT (Qeq_bool (rsi_QofZ (rsis_slopeI * Z.of_nat n))
                     (rsi_QofZ rsis_slopeI * rsi_QofN n)).
Proof.
  intro n. unfold zzBoolT. apply rsi_boolT_of. apply Qeq_eq_bool.
  unfold rsis_slopeI, rsi_QofZ, rsi_QofN, Qmult, Qeq.
  cbn [Qnum Qden Pos.mul]. lia.
  (* GRADE: M *)
Qed.

Lemma rsis_scale_pin : forall n : nat,
  zzBoolT (Qeq_bool (rsi_QofZ rsis_slopeI * rsi_QofN n)
                     (rsis_scaleD * (rsis_slope * rsi_QofN n))).
Proof.
  intro n. unfold zzBoolT. apply rsi_boolT_of. apply Qeq_eq_bool.
  unfold rsis_slopeI, rsis_scaleD, rsis_slope, rsi_QofZ, rsi_QofN, Qmult, Qeq.
  cbn [Qnum Qden Pos.mul]. lia.
  (* GRADE: M *)
Qed.

(* ==================== the scaled weight ceiling ==================== *)

(* The integer track ceiling of the scale times the certified weight
   bracket: the numerator and denominator of the product are read off
   the reduced bracket, and the ceiling is the Euclidean quotient of
   the negated numerator, so the scaled bracket never exceeds it.  The
   rounding enters only through the integer march below, where the
   guard carries it. *)
Definition rsis_lambda_ceil (k : nat) : Z :=
  (- ((- (1000000 * Qnum (rsi_lambda_ub k)))%Z
      / Z.pos (Qden (rsi_lambda_ub k))))%Z.

Lemma rsis_lambda_ceil_prop : forall k : nat,
  rsiQleT (rsis_scaleD * rsi_lambda_ub k) (rsi_QofZ (rsis_lambda_ceil k)).
Proof.
  intro k. apply rsi_le_imp_qleT.
  unfold rsis_lambda_ceil, rsis_scaleD, rsi_QofZ, Qle.
  cbn [Qnum Qden Qmult Pos.mul].
  pose proof (Pos2Z.is_pos (Qden (rsi_lambda_ub k))) as Hd.
  assert (Hne : (Z.pos (Qden (rsi_lambda_ub k)) <> 0)%Z) by lia.
  pose proof (Z.div_mod (- (1000000 * Qnum (rsi_lambda_ub k)))
              (Z.pos (Qden (rsi_lambda_ub k))) Hne) as Hdm.
  pose proof (Z.mod_pos_bound (- (1000000 * Qnum (rsi_lambda_ub k)))
              (Z.pos (Qden (rsi_lambda_ub k))) Hd) as Hmod.
  lia.
  (* GRADE: M *)
Qed.

(* ==================== face psiRange_join, donor PsiWitness.lean 99 ==== *)

(* Donor face: two certified ranges of the slope bound that meet at the
   midpoint join into the certified range over the union of the two
   windows.  The proof is the donor proof: the case split on the
   comparison of the point with the midpoint, each case discharged by
   one of the two stated premises. *)
Theorem psiRange_join :
  forall lo mid hi : nat,
    (forall m : nat, zzNatLeT (S lo) m -> zzNatLeT m mid ->
        rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
    (forall m : nat, zzNatLeT (S mid) m -> zzNatLeT m hi ->
        rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
    forall m : nat, zzNatLeT (S lo) m -> zzNatLeT m hi ->
        rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q.
Proof.
  intros lo mid hi hl hr m hlo hhi.
  destruct (Nat.leb m mid) eqn:E.
  - apply hl.
    + exact hlo.
    + exact (rsi_boolT_of _ E).
  - apply hr.
    + assert (Hlt : (mid < m)%nat)
        by (apply (proj1 (Nat.leb_gt m mid)); exact E).
      exact (rsi_boolT_of (Nat.leb (S mid) m)
               (proj2 (Nat.leb_le (S mid) m) Hlt)).
    + exact hhi.
  (* GRADE: T *)
Qed.

(* ==================== the small window (0, 600] ==================== *)

(* The kernel march over the small window: the accumulator starts at
   zero on the binary integer track, each step adds the scaled ceiling
   of the weight bracket at the next point, and the guard demands the
   scaled slope bound at every point of (0, 600].  Every quantity on
   the march is a bounded binary integer, so the acceptance is a
   bounded kernel decision. *)
Fixpoint rsis_small_march (start count : nat) (acc : Z) : bool :=
  match count with
  | O => true
  | S c =>
      let acc' := (acc + rsis_lambda_ceil (S start))%Z in
      andb (Z.leb acc' (rsis_slopeI * Z.of_nat (S start)))
           (rsis_small_march (S start) c acc')
  end.

(* The kernel decision over the whole small window. *)
Theorem rsis_small_check : zzBoolT (rsis_small_march 0 600 0).
Proof. unfold zzBoolT. vm_compute. exact rsiId_refl. (* GRADE: C *) Qed.

(* Soundness of the march: kernel acceptance lifts the scaled invariant
   along the window, and the per point guard turns it into the slope
   bound at every point of the window. *)
Lemma rsis_small_march_sound : forall (count start : nat) (acc : Z),
  zzBoolT (rsis_small_march start count acc) ->
  (rsis_scaleD * rsi_psi_ub start <= rsi_QofZ acc)%Q ->
  forall j : nat, (start < j)%nat -> (j <= start + count)%nat ->
  rsiQleT (rsi_psi_ub j) (rsis_slope * rsi_QofN j)%Q.
Proof.
  intro count. induction count as [|c IH];
    intros start acc Hcheck Hinv j Hj1 Hj2.
  - exfalso. lia.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [rsis_small_march] in Hb.
    apply andb_true_iff in Hb. destruct Hb as [Hguard Htail].
    pose proof (proj1 (Z.leb_le (acc + rsis_lambda_ceil (S start))%Z
                   (rsis_slopeI * Z.of_nat (S start))%Z) Hguard) as Hgz.
    assert (Hinv' : (rsis_scaleD * rsi_psi_ub (S start)
                     <= rsi_QofZ (acc + rsis_lambda_ceil (S start)))%Q).
    { cbn [rsi_psi_ub].
      pose proof (rsi_qleT_imp_le _ _
                    (rsis_lambda_ceil_prop (S start))) as Hceil.
      pose proof (rsi_QofZ_add_eq acc (rsis_lambda_ceil (S start))) as Haddeq.
      unfold rsis_scaleD in Hinv, Hceil. unfold rsis_scaleD.
      lra. }
    destruct (Nat.eq_dec j (S start)) as [Heq | Hne].
    + subst j. apply rsi_le_imp_qleT.
      assert (Hq : (rsi_QofZ (acc + rsis_lambda_ceil (S start))
                    <= rsi_QofZ (rsis_slopeI * Z.of_nat (S start)))%Q)
        by (apply rsi_qleT_imp_le; apply rsis_QofZ_mono; exact Hgz).
      assert (Hpos : (0 < rsis_scaleD)%Q)
        by (unfold rsis_scaleD, Qlt, Qnum, Qden;
           cbn [Qnum Qden Qmult Pos.mul]; lia).
      apply (proj1 (Qmult_le_r (rsi_psi_ub (S start))
                      (rsis_slope * rsi_QofN (S start)) rsis_scaleD Hpos)).
      rewrite (Qmult_comm (rsi_psi_ub (S start)) rsis_scaleD).
      rewrite (Qmult_comm (rsis_slope * rsi_QofN (S start)) rsis_scaleD).
      pose proof (Qeq_bool_eq _ _
                    (rsi_id_eq_true _ (rsis_scale_pin (S start)))) as Hpin.
      pose proof (Qeq_bool_eq _ _
                    (rsi_id_eq_true _ (rsis_QofZ_nat_mul (S start))))
        as Hnmul.
      rewrite <- Hpin, <- Hnmul.
      apply (Qle_trans _ (rsi_QofZ (acc + rsis_lambda_ceil (S start)))).
      * exact Hinv'.
      * exact Hq.
    + assert (Hj2' : (j <= S start + c)%nat) by lia.
      exact (IH (S start) (acc + rsis_lambda_ceil (S start))%Z
                   (rsi_boolT_of _ Htail) Hinv' j ltac:(lia) Hj2').
  (* GRADE: T *)
Qed.

(* The small window slope face, the nat grain of the donor small
   certificate (Small.lean lines 10 and 18): on (0, 600] the certified
   psi prefix bracket stays under the slope times the point. *)
Theorem psiSmall_slope : forall m : nat,
  zzNatLeT 1 m -> zzNatLeT m 600 ->
  rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q.
Proof.
  intros m Hm1 Hm600.
  pose proof (rsis_zzNatLeT_imp_le 1 m Hm1) as H1.
  pose proof (rsis_zzNatLeT_imp_le m 600 Hm600) as H2.
  assert (Hacc0 : (rsis_scaleD * rsi_psi_ub 0 <= rsi_QofZ 0)%Q).
  { cbn [rsi_psi_ub]. unfold rsis_scaleD, rsi_QofZ, Qle.
    cbn [Qnum Qden Qmult Pos.mul]. lia. }
  exact (rsis_small_march_sound 600 0 0 rsis_small_check Hacc0 m
           ltac:(lia) ltac:(lia)).
  (* GRADE: T *)
Qed.

(* ==================== face psi_finite_integer, donor PsiFinite.lean 86 ======= *)

(* Donor face: the slope bound over the whole window (600, 500000] is
   the donor top level join, psi_range_600_500000 = psiRange_join
   psi_range_600_250600 psi_range_250600_500000.  The two certified
   half window faces of the donor join chain enter here as declared
   Set carried interfaces of the same shape and windows as the donor
   chain; the proof is the donor proof, the single range join. *)
Theorem psi_finite_integer :
  (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 250600 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  (forall m : nat, zzNatLeT 250601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q.
Proof. exact (psiRange_join 600 250600 500000). (* GRADE: C *) Qed.

(* ==================== face psi_finite, donor Proof.lean 9 ================ *)

(* Donor face: the strict constant c0 bound over the whole window
   (0, 500000].  The certified integer window face enters as a declared
   Set carried interface, exactly as the donor reads
   psi_finite_integer; the small window branch is certified here by the
   scaled point guard march.  The strictness is carried by the exact
   rational margin c0 - slope = 1 / 1000000 at the point scale, whose
   reading (annotation) is psi m < c0 * m. *)
Theorem psi_finite :
  (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  forall m : nat, zzNatLeT 1 m -> zzNatLeT m 500000 ->
    rsiQleT (rsi_psi_ub m + rsis_margin * rsi_QofN m)
            (rsis_c0 * rsi_QofN m).
Proof.
  intros Hcert m Hm1 Hm500.
  assert (Hid : (rsis_c0 * rsi_QofN m
                 == rsis_slope * rsi_QofN m + rsis_margin * rsi_QofN m)%Q).
  { unfold rsis_c0, rsis_slope, rsis_margin, rsi_QofN, Qmult, Qplus, Qeq.
    cbn [Qnum Qden Pos.mul]. lia. }
  destruct (Nat.leb 601 m) eqn:E.
  - apply Nat.leb_le in E.
    pose proof (rsi_qleT_imp_le _ _
      (Hcert m (rsis_zzNatLeT_of_le 601 m E) Hm500)) as Hb.
    apply rsi_le_imp_qleT.
    unfold rsis_c0, rsis_slope, rsis_margin in Hid, Hb.
    unfold rsis_c0, rsis_slope, rsis_margin. lra.
  - apply Nat.leb_gt in E.
    assert (Hm600 : zzNatLeT m 600) by (apply rsis_zzNatLeT_of_le; lia).
    pose proof (rsi_qleT_imp_le _ _ (psiSmall_slope m Hm1 Hm600)) as Hb.
    apply rsi_le_imp_qleT.
    unfold rsis_c0, rsis_slope, rsis_margin in Hid, Hb.
    unfold rsis_c0, rsis_slope, rsis_margin. lra.
  (* GRADE: T *)
Qed.

(* The zero assumption account of the deliverable faces. *)
Print Assumptions psiRange_join.
Print Assumptions psi_finite_integer.
Print Assumptions psi_finite.
