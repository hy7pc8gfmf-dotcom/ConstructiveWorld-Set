(* ========================================================================= *)
(* Mission.        Constructive two-digit witness generator for base-b       *)
(*                 digit streams of monomorphic Cauchy reals carrying an     *)
(*                 irrationality-measure separation witness, with explicit   *)
(*                 N-level run-length bound and magic-free extraction.       *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia) and C0_SetOrderQ,              *)
(*                 C0_DigitStream.                                           *)
(* References.     Bugeaud, Distribution modulo one and Diophantine          *)
(*                 Approximation (run-length bounds from mu-bounds);         *)
(*                 ConstructiveWorld-Set architecture specification.         *)
(* Constructivity. Zero axioms, zero Prop declarations or fields, zero       *)
(*                 Obj.magic patterns, all definitions and proofs Defined.   *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox> "" pn1_witness.v                           *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia.
Require Import C0_SetOrderQ C0_DigitStream.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Boolean Carrier Bridge Helpers                                         *)
(* ------------------------------------------------------------------------- *)

Lemma pwle_intro : forall x y : N, (x <= y)%N -> NleS x y.
Proof.
  intros x y H. unfold NleS.
  destruct (N.leb x y) eqn:E; [exact (booleq_refl true) |].
  exfalso. apply N.leb_le in H. rewrite H in E. discriminate E.
Defined.

Lemma pwle_elim : forall x y : N, NleS x y -> (x <= y)%N.
Proof.
  intros x y H. apply N.leb_le. destruct H. reflexivity.
Defined.

Lemma pweq_intro : forall x y : N, x = y -> NeqS x y.
Proof.
  intros x y H. unfold NeqS.
  destruct (N.eqb x y) eqn:E; [exact (booleq_refl true) |].
  exfalso. apply N.eqb_eq in H. rewrite H in E. discriminate E.
Defined.

(* ------------------------------------------------------------------------- *)
(* 2. Rational Arithmetic and Power Auxiliary Lemmas                         *)
(* ------------------------------------------------------------------------- *)

Lemma pw_Qmult_lt_r : forall x y z : Q, x < y -> 0 < z -> x * z < y * z.
Proof.
  intros x y z Hxy Hz. apply Qmult_lt_compat_r; [exact Hz | exact Hxy].
Defined.

Lemma pw_Qmult_lt_l : forall z x y : Q, 0 < z -> x < y -> z * x < z * y.
Proof.
  intros z x y Hz Hxy.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_lt_compat_r; [exact Hz | exact Hxy].
Defined.

Lemma pw_Qmult_le_r : forall x y z : Q, x <= y -> 0 <= z -> x * z <= y * z.
Proof.
  intros x y z Hxy Hz. apply Qmult_le_compat_r; [exact Hxy | exact Hz].
Defined.

Lemma pw_Qmult_le_l : forall z x y : Q, 0 <= z -> x <= y -> z * x <= z * y.
Proof.
  intros z x y Hz Hxy.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; [exact Hxy | exact Hz].
Defined.

Lemma pw_Qdiv_lt_r : forall a b c : Q, 0 < c -> a / c < b -> a < b * c.
Proof.
  intros a b c Hc H.
  assert (Hm : (a / c) * c < b * c) by (exact (pw_Qmult_lt_r _ _ _ H Hc)).
  assert (Hnz : ~ c == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Hc).
  rewrite (Qmult_comm (a / c) c), (Qmult_div_r a c Hnz) in Hm.
  exact Hm.
Defined.

Lemma pw_Qlt_div_l : forall a b c : Q, 0 < c -> a < b / c -> a * c < b.
Proof.
  intros a b c Hc H.
  assert (Hm : a * c < (b / c) * c) by (exact (pw_Qmult_lt_r _ _ _ H Hc)).
  assert (Hnz : ~ c == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Hc).
  rewrite (Qmult_comm (b / c) c), (Qmult_div_r b c Hnz) in Hm.
  exact Hm.
Defined.

Lemma pw_Qmult_lt_cancel_l : forall c x y : Q, 0 < c -> c * x < c * y -> x < y.
Proof.
  intros c x y Hc Hlt.
  destruct (Qlt_le_dec x y) as [H | Hge]; [exact H |].
  exfalso.
  assert (Hcg : c * y <= c * x)
    by (exact (pw_Qmult_le_l c y x (Qlt_le_weak _ _ Hc) Hge)).
  exact (Qlt_not_le _ _ Hlt Hcg).
Defined.

Lemma pw_Qmult_lt_cancel_r : forall x y c : Q, 0 < c -> x * c < y * c -> x < y.
Proof.
  intros x y c Hc Hlt.
  destruct (Qlt_le_dec x y) as [H | Hge]; [exact H |].
  exfalso.
  assert (Hcg : y * c <= x * c)
    by (exact (pw_Qmult_le_r y x c Hge (Qlt_le_weak _ _ Hc))).
  exact (Qlt_not_le _ _ Hlt Hcg).
Defined.

Lemma pw_Qpow_N_proper : forall (u v : Q) (t : N), u == v -> Qpow_N u t == Qpow_N v t.
Proof.
  intros u v t Huv. unfold Qpow_N. rewrite Huv. reflexivity.
Defined.

Lemma pw_Qpow_N_mul : forall (u v : Q) (t : N),
  Qpow_N (u * v) t == Qpow_N u t * Qpow_N v t.
Proof.
  intros u v t. destruct t as [| tp]; [reflexivity |].
  change (Qpower_positive (u * v) tp == Qpower_positive u tp * Qpower_positive v tp).
  apply Qmult_power_positive.
Defined.

Lemma pw_Qpow_N_one : forall t : N, Qpow_N 1 t == 1.
Proof.
  intro t. destruct t as [| tp]; [reflexivity |].
  change (Qpower_positive 1 tp == 1).
  induction tp using Pos.peano_ind; [reflexivity |].
  rewrite <- Pos.add_1_r, Qpower_plus_positive.
  change (Qpower_positive 1 1) with 1.
  rewrite IHtp. ring.
Defined.

Lemma pw_pow_le_mono : forall (u v : Q) (t : N),
  0 <= u -> u <= v -> Qpow_N u t <= Qpow_N v t.
Proof.
  intros u v t Hu0 Huv.
  assert (Hv0 : 0 <= v) by (exact (Qle_trans _ _ _ Hu0 Huv)).
  destruct t as [| tp].
  - unfold Qpow_N. simpl. apply Qle_refl.
  - change (Qpower_positive u tp <= Qpower_positive v tp).
    induction tp using Pos.peano_ind.
    + simpl. exact Huv.
    + rewrite <- Pos.add_1_r, !Qpower_plus_positive.
      change (Qpower_positive u 1) with u.
      change (Qpower_positive v 1) with v.
      apply Qle_trans with (Qpower_positive u tp * v).
      * apply pw_Qmult_le_l; [apply Qpower_pos_positive; exact Hu0 | exact Huv].
      * apply pw_Qmult_le_r; [exact IHtp | exact Hv0].
Defined.

Lemma pw_pow_lt_mono : forall (u v : Q) (t : N),
  0 <= u -> u < v -> (1 <= t)%N -> Qpow_N u t < Qpow_N v t.
Proof.
  intros u v t Hu0 Huv Ht.
  assert (Hv0 : 0 < v) by (exact (Qle_lt_trans _ _ _ Hu0 Huv)).
  destruct t as [| tp]; [exfalso; lia |].
  clear Ht.
  change (Qpower_positive u tp < Qpower_positive v tp).
  induction tp using Pos.peano_ind.
  - simpl. exact Huv.
  - rewrite <- Pos.add_1_r, !Qpower_plus_positive.
    change (Qpower_positive u 1) with u.
    change (Qpower_positive v 1) with v.
    apply Qle_lt_trans with (Qpower_positive u tp * v).
    + apply pw_Qmult_le_l; [apply Qpower_pos_positive; exact Hu0 | apply Qlt_le_weak; exact Huv].
    + apply pw_Qmult_lt_r; [exact IHtp | exact Hv0].
Defined.

Lemma pw_shiftl_pow : forall m : N, Z.pos (Pos.shiftl 1%positive m) = (2 ^ Z.of_N m)%Z.
Proof.
  intros [| p]; [reflexivity |].
  unfold Pos.shiftl, Z.of_N.
  induction p using Pos.peano_ind; [reflexivity |].
  rewrite Pos.iter_succ, Pos2Z.inj_xO, IHp, Pos2Z.inj_succ, Z.pow_succ_r by lia.
  lia.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Explicit N-Level Run-Length Bound and Bounded Digit Scanner            *)
(* ------------------------------------------------------------------------- *)

Definition runlength_bound (alpha tau : N) (c0 : Q) (N0 : N) : N :=
  ((N0 + 1) * ((alpha + tau - 1) / tau)%N + N.pos (Pos.size (Qden c0)) + 1)%N.

Definition imw_bound_fn (x : QReal) (IM : IrratMeasureWitness x) (N0 : N) : N :=
  runlength_bound (imw_alpha x IM) (imw_tau x IM) (imw_c0 x IM) N0.

Fixpoint scan_diff_N (f : N -> N) (d0 : N) (pos : N) (fuel : nat) : N * N :=
  match fuel with
  | O => (pos, f pos)
  | S fuel' =>
      let d := f pos in
      if N.eqb d d0 then scan_diff_N f d0 (N.succ pos) fuel'
      else (pos, d)
  end.

Definition nextDiffDigit (f : N -> N) (bound_fn : N -> N) (N0 : nat) : nat * nat :=
  let n0 := N.of_nat N0 in
  let d0 := f n0 in
  let fuel := N.to_nat (bound_fn n0) in
  let res := scan_diff_N f d0 n0 fuel in
  (N.to_nat (fst res), N.to_nat (snd res)).

Definition nextDiffDigit_imw
  (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x)
  : nat -> nat * nat :=
  nextDiffDigit
    (DigitStream b x (irrat_measure_to_nonbadic b Hb x IM))
    (imw_bound_fn x IM).

Record DiffDigitWitness (f : N -> N) (N0 B : N) : Set := mkDiffDigitWitness {
  ddw_pos   : N;
  ddw_digit : N;
  ddw_ge    : NleS N0 ddw_pos;
  ddw_le    : NleS ddw_pos (N0 + B)%N;
  ddw_val   : NeqS (f ddw_pos) ddw_digit;
  ddw_diff  : BoolEq (N.eqb ddw_digit (f N0)) false
}.

(* ------------------------------------------------------------------------- *)
(* 4. Scanner Correctness                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma scan_diff_N_bounds :
  forall (f : N -> N) (d0 : N) (fuel : nat) (pos : N),
    let res := scan_diff_N f d0 pos fuel in
    prod (NleS pos (fst res))
      (prod (NleS (fst res) (pos + N.of_nat fuel)%N)
            (NeqS (f (fst res)) (snd res))).
Proof.
  intros f d0 fuel.
  induction fuel as [| fuel' IH]; intro pos.
  - cbn [scan_diff_N fst snd].
    split; [apply pwle_intro; lia |].
    split; [apply pwle_intro; lia |].
    apply pweq_intro. reflexivity.
  - cbn [scan_diff_N].
    destruct (N.eqb (f pos) d0) eqn:Eqd.
    + destruct (IH (N.succ pos)) as [Hge [Hle Hval]].
      pose proof (pwle_elim _ _ Hge) as Pge.
      pose proof (pwle_elim _ _ Hle) as Ple.
      split; [apply pwle_intro; lia |].
      split; [apply pwle_intro; lia | exact Hval].
    + cbn [fst snd].
      split; [apply pwle_intro; lia |].
      split; [apply pwle_intro; lia |].
      apply pweq_intro. reflexivity.
Defined.

Lemma scan_diff_N_all_eq :
  forall (f : N -> N) (d0 : N) (fuel : nat) (pos : N),
    N.eqb (snd (scan_diff_N f d0 pos fuel)) d0 = true ->
    forall j : N, (j <= N.of_nat fuel)%N -> f (pos + j)%N = d0.
Proof.
  intros f d0 fuel.
  induction fuel as [| fuel' IH]; intros pos Htrue j Hj.
  - cbn [scan_diff_N snd] in Htrue. apply N.eqb_eq in Htrue.
    assert (Hj0 : j = 0%N) by lia.
    subst j. rewrite N.add_0_r. exact Htrue.
  - cbn [scan_diff_N] in Htrue.
    destruct (N.eqb (f pos) d0) eqn:Eqd.
    + destruct (N.eq_dec j 0%N) as [Hj0 | Hjnz].
      * subst j. rewrite N.add_0_r. apply N.eqb_eq. exact Eqd.
      * assert (Hpred : (pos + j = N.succ pos + (j - 1))%N) by lia.
        rewrite Hpred.
        apply (IH (N.succ pos) Htrue (j - 1)%N).
        lia.
    + cbn [snd] in Htrue. rewrite Eqd in Htrue. discriminate Htrue.
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. Scaled Floor Recurrence and Constant-Run Identity                      *)
(* ------------------------------------------------------------------------- *)

Lemma scaled_floor_step :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N),
    scaled_floor b x W (N.succ n) =
    (Z.of_N b * scaled_floor b x W n + Z.of_N (digit_at b x W n))%Z.
Proof.
  intros b x W n.
  pose proof (nbw_base_ge2 b x W) as Hb. hyp_Nle Hb Pb.
  set (k0 := nbw_prec b n (nbw_gap b x W n)).
  set (k1 := nbw_prec b (N.succ n) (nbw_gap b x W (N.succ n))).
  set (k := N.max k0 k1).
  assert (Hk0 : NleS k0 k) by (apply pwle_intro; unfold k; apply N.le_max_l).
  assert (Hk1 : NleS k1 k) by (apply pwle_intro; unfold k; apply N.le_max_r).
  destruct (digit_stream_interval_invariant b x W n k Hk0) as [Hlo0 Hhi0].
  destruct (digit_stream_interval_invariant b x W (N.succ n) k Hk1) as [Hlo1 Hhi1].
  hyp_Qlt Hlo0 Plo0. hyp_Qlt Hhi1 Phi1.
  set (Bn := Qpow_N (inject_Z (Z.of_N b)) n) in *.
  set (Bn1 := Qpow_N (inject_Z (Z.of_N b)) (N.succ n)) in *.
  assert (HBn_pos : 0 < Bn)
    by (unfold Bn; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
  assert (HBn1_pos : 0 < Bn1)
    by (unfold Bn1; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
  assert (Hb_qpos : 0 < inject_Z (Z.of_N b))
    by (unfold Qlt, inject_Z; simpl; lia).
  assert (Hsucc : Bn1 == Bn * inject_Z (Z.of_N b)).
  { unfold Bn1, Bn. apply Qeq_bool_iff.
    destruct (Qpow_N_succ (inject_Z (Z.of_N b)) n). reflexivity. }
  assert (Hm0lt : inject_Z (scaled_floor b x W n) < qr_approx x k * Bn)
    by (exact (pw_Qdiv_lt_r _ _ _ HBn_pos Plo0)).
  assert (HU3 : inject_Z (Z.of_N b * scaled_floor b x W n) < qr_approx x k * Bn1).
  { assert (Hmul : inject_Z (Z.of_N b) * inject_Z (scaled_floor b x W n)
                   < inject_Z (Z.of_N b) * (qr_approx x k * Bn))
      by (exact (pw_Qmult_lt_l _ _ _ Hb_qpos Hm0lt)).
    assert (HR : inject_Z (Z.of_N b) * (qr_approx x k * Bn) == qr_approx x k * Bn1)
      by (rewrite Hsucc; ring).
    rewrite <- inject_Z_mult, HR in Hmul. exact Hmul. }
  assert (HU4 : qr_approx x k * Bn1 < inject_Z (scaled_floor b x W (N.succ n) + 1))
    by (exact (pw_Qlt_div_l _ _ _ HBn1_pos Phi1)).
  assert (HU5 : inject_Z (Z.of_N b * scaled_floor b x W n)
                < inject_Z (scaled_floor b x W (N.succ n) + 1))
    by (exact (Qlt_trans _ _ _ HU3 HU4)).
  assert (Hnonneg : (0 <= scaled_floor b x W (N.succ n)
                     - Z.of_N b * scaled_floor b x W n)%Z).
  { unfold Qlt, inject_Z in HU5. cbn [Qnum Qden] in HU5. lia. }
  unfold digit_at. rewrite Z2N.id by exact Hnonneg. lia.
Defined.

Lemma constant_run_identity_N :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (N0 d cnt : N),
    (forall j : N, (j < cnt)%N -> digit_at b x W (N0 + j)%N = d) ->
    ((Z.of_N b - 1) * scaled_floor b x W (N0 + cnt)%N =
     (Z.of_N b ^ Z.of_N cnt) * ((Z.of_N b - 1) * scaled_floor b x W N0 + Z.of_N d)
     - Z.of_N d)%Z.
Proof.
  intros b x W N0 d cnt.
  induction cnt as [| cnt' IH] using N.peano_ind; intro Hrun.
  - change (Z.of_N b ^ Z.of_N 0%N)%Z with 1%Z.
    rewrite N.add_0_r. ring.
  - assert (Hsub : forall j : N, (j < cnt')%N -> digit_at b x W (N0 + j)%N = d).
    { intros j Hj. apply Hrun. lia. }
    pose proof (IH Hsub) as HIH.
    assert (Hlast : digit_at b x W (N0 + cnt')%N = d).
    { apply Hrun. lia. }
    assert (Hidx : (N0 + N.succ cnt' = N.succ (N0 + cnt'))%N) by lia.
    rewrite Hidx, scaled_floor_step, Hlast.
    rewrite N2Z.inj_succ, Z.pow_succ_r by lia.
    assert (Hexpand : ((Z.of_N b - 1) * (Z.of_N b * scaled_floor b x W (N0 + cnt')%N
                                         + Z.of_N d))%Z =
                      (Z.of_N b * ((Z.of_N b - 1) * scaled_floor b x W (N0 + cnt')%N)
                       + (Z.of_N b - 1) * Z.of_N d)%Z) by ring.
    rewrite Hexpand, HIH. ring.
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. No Long Constant Run Under an Irrationality-Measure Witness            *)
(* ------------------------------------------------------------------------- *)

Lemma no_long_constant_run :
  forall (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x) (N0 : N),
    (forall j : N, (j < imw_bound_fn x IM N0)%N ->
       digit_at b x (irrat_measure_to_nonbadic b Hb x IM) (N0 + j)%N =
       digit_at b x (irrat_measure_to_nonbadic b Hb x IM) N0) ->
    False.
Proof.
  intros b Hb x IM N0 Hrun.
  set (W := irrat_measure_to_nonbadic b Hb x IM).
  set (L := imw_bound_fn x IM N0).
  set (d := digit_at b x W N0).
  pose proof (pwle_elim _ _ Hb) as Pb.
  set (alpha := imw_alpha x IM).
  set (tau := imw_tau x IM).
  set (c0 := imw_c0 x IM).
  set (E := ((alpha + tau - 1) / tau)%N).
  set (sd := N.pos (Pos.size (Qden c0))).
  set (bm1 := (b - 1)%N).
  pose proof (pwle_elim _ _ (imw_tau_pos x IM)) as Ptau.
  pose proof (imw_c0_pos x IM) as Hc0. hyp_Qlt Hc0 Pc0.
  pose proof (digit_at_range b x W N0) as Hdr. hyp_Nlt Hdr Pdlt.
  assert (Hb_qpos : 0 < inject_Z (Z.of_N b))
    by (unfold Qlt, inject_Z; simpl; lia).
  assert (Hbm1e : Z.of_N bm1 = (Z.of_N b - 1)%Z).
  { unfold bm1. rewrite N2Z.inj_sub by lia.
    change (Z.of_N 1%N) with 1%Z. reflexivity. }
  assert (Hnn2 : (0 <= Z.of_N b ^ Z.of_N N0)%Z) by (apply Z.pow_nonneg; lia).
  assert (Hnn3 : (0 <= Z.of_N b ^ Z.of_N L)%Z) by (apply Z.pow_nonneg; lia).
  assert (Hbsize : (Z.of_N b < 2 ^ Z.of_N (N.size b))%Z).
  { pose proof (N.size_gt b) as Hgt.
    apply N2Z.inj_lt in Hgt. rewrite N2Z.inj_pow in Hgt. exact Hgt. }
  assert (Halpha_le : (alpha <= E * tau)%N).
  { unfold E.
    pose proof (N.div_mod (alpha + tau - 1)%N tau ltac:(clear - Ptau; lia)) as Hdm.
    pose proof (N.mod_lt (alpha + tau - 1)%N tau ltac:(clear - Ptau; lia)) as Hml.
    rewrite N.mul_comm in Hdm. clear - Hdm Hml Ptau. lia. }
  assert (Hsd_ge1 : (1 <= sd)%N).
  { unfold sd, N.le. destruct (Pos.size (Qden c0)); simpl; discriminate. }
  assert (HL_ge2 : (2 <= L)%N).
  { unfold L, imw_bound_fn, runlength_bound. fold alpha tau c0 E sd.
    generalize ((N0 + 1) * E)%N. intro u. lia. }
  assert (HLsplit : (L - 1)%N = (sd + (N0 + 1) * E)%N).
  { unfold L, imw_bound_fn, runlength_bound. fold alpha tau c0 E sd.
    generalize ((N0 + 1) * E)%N sd. clear. intros u v. lia. }
  destruct (bm1 * N.pow b N0)%N as [| q] eqn:Eq_q.
  - exfalso.
    assert (Hgt0 : (0 < Z.of_N bm1 * Z.of_N b ^ Z.of_N N0)%Z).
    { assert (H2 : (0 < Z.of_N b ^ Z.of_N N0)%Z) by (apply Z.pow_pos_nonneg; lia).
      assert (H4 : (1 <= Z.of_N bm1)%Z) by (rewrite Hbm1e; lia).
      assert (H6 : (1 * Z.of_N b ^ Z.of_N N0 <= Z.of_N bm1 * Z.of_N b ^ Z.of_N N0)%Z)
        by (apply Z.mul_le_mono_nonneg_r; lia).
      rewrite Z.mul_1_l in H6. lia. }
    rewrite <- N2Z.inj_pow, <- N2Z.inj_mul, Eq_q in Hgt0. simpl in Hgt0. lia.
  - assert (HqZ : Z.pos q = (Z.of_N bm1 * Z.of_N b ^ Z.of_N N0)%Z).
    { change (Z.pos q) with (Z.of_N (N.pos q)).
      rewrite <- Eq_q, N2Z.inj_mul, N2Z.inj_pow. reflexivity. }
    set (BL := Qpow_N (inject_Z (Z.of_N b)) L).
    set (BLm1 := Qpow_N (inject_Z (Z.of_N b)) (L - 1)%N).
    set (BN0 := Qpow_N (inject_Z (Z.of_N b)) N0).
    set (BNL := Qpow_N (inject_Z (Z.of_N b)) (N0 + L)%N).
    set (Zq := inject_Z (Z.pos q)).
    pose proof (constant_run_identity_N b x W N0 d L Hrun) as Hid.
    set (m0 := scaled_floor b x W N0) in *.
    set (mL := scaled_floor b x W (N0 + L)%N) in *.
    set (p := ((Z.of_N b - 1) * m0 + Z.of_N d)%Z) in *.
    set (k_prec := nbw_prec b (N0 + L)%N (nbw_gap b x W (N0 + L)%N)).
    set (k_err := ((N0 + L + 1) * N.size b)%N).
    set (k := N.max k_prec k_err).
    assert (Hk_prec : NleS k_prec k) by (apply pwle_intro; unfold k; apply N.le_max_l).
    assert (HBL_pos : 0 < BL)
      by (unfold BL; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
    assert (HBLm1_pos : 0 < BLm1)
      by (unfold BLm1; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
    assert (HBN0_pos : 0 < BN0)
      by (unfold BN0; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
    assert (HBNL_pos : 0 < BNL)
      by (unfold BNL; apply Qpower_0_lt; unfold Qlt, inject_Z; simpl; lia).
    assert (HBN0_Z : BN0 == inject_Z (Z.of_N b ^ Z.of_N N0)%Z).
    { unfold BN0. apply Qeq_bool_iff.
      destruct (Qpow_N_inject_Z (Z.of_N b) N0). reflexivity. }
    assert (HBL_Z : BL == inject_Z (Z.of_N b ^ Z.of_N L)%Z).
    { unfold BL. apply Qeq_bool_iff.
      destruct (Qpow_N_inject_Z (Z.of_N b) L). reflexivity. }
    assert (HBNL_eq : BNL == BN0 * BL).
    { unfold BNL, BN0, BL. apply Qeq_bool_iff.
      destruct (Qpow_N_add (inject_Z (Z.of_N b)) N0 L). reflexivity. }
    assert (HBL_step : BL == BLm1 * inject_Z (Z.of_N b)).
    { unfold BL, BLm1.
      assert (HLsucc : L = N.succ (L - 1)%N) by lia.
      rewrite HLsucc at 1.
      apply Qeq_bool_iff.
      destruct (Qpow_N_succ (inject_Z (Z.of_N b)) (L - 1)%N). reflexivity. }
    assert (Hq_pos : 0 < Zq) by (unfold Zq, Qlt, inject_Z; simpl; lia).
    assert (Hq_Q : Zq == inject_Z (Z.of_N b - 1) * BN0).
    { unfold Zq. rewrite HqZ, Hbm1e, inject_Z_mult, HBN0_Z. reflexivity. }
    assert (Hkey : inject_Z (Z.of_N b - 1) * inject_Z mL ==
                   BL * inject_Z p - inject_Z (Z.of_N d)).
    { assert (Hk3 : ((Z.of_N b ^ Z.of_N L) * p - Z.of_N d =
                     (Z.of_N b ^ Z.of_N L) * p + (- Z.of_N d))%Z) by ring.
      rewrite <- inject_Z_mult, Hid, Hk3, inject_Z_plus, inject_Z_opp,
              inject_Z_mult, <- HBL_Z.
      reflexivity. }
    assert (Hq_M : Zq * inject_Z mL == BNL * inject_Z p - BN0 * inject_Z (Z.of_N d)).
    { assert (H1 : Zq * inject_Z mL == (inject_Z (Z.of_N b - 1) * inject_Z mL) * BN0)
        by (rewrite Hq_Q; ring).
      rewrite H1, Hkey, HBNL_eq. ring. }
    destruct (digit_stream_interval_invariant b x W (N0 + L)%N k Hk_prec)
      as [Hlo Hhi].
    hyp_Qlt Hlo Plo. hyp_Qlt Hhi Phi.
    fold mL BNL in Plo, Phi.
    assert (HloM : inject_Z mL < qr_approx x k * BNL)
      by (exact (pw_Qdiv_lt_r _ _ _ HBNL_pos Plo)).
    assert (HhiM : qr_approx x k * BNL < inject_Z (mL + 1))
      by (exact (pw_Qlt_div_l _ _ _ HBNL_pos Phi)).
    assert (HloQ : Zq * inject_Z mL < Zq * (qr_approx x k * BNL))
      by (exact (pw_Qmult_lt_l _ _ _ Hq_pos HloM)).
    assert (HhiQ : Zq * (qr_approx x k * BNL) < Zq * inject_Z (mL + 1))
      by (exact (pw_Qmult_lt_l _ _ _ Hq_pos HhiM)).
    assert (Hd_nn : 0 <= inject_Z (Z.of_N d))
      by (unfold Qle, inject_Z; simpl; lia).
    assert (Hd_le : inject_Z (Z.of_N d) <= inject_Z (Z.of_N b - 1)).
    { unfold Qle, inject_Z. simpl.
      apply N2Z.inj_lt in Pdlt. lia. }
    assert (Habs_lo : - (BN0 * inject_Z (Z.of_N b - 1)) <
                      (Zq * qr_approx x k - inject_Z p) * BNL).
    { assert (H1 : BNL * inject_Z p - BN0 * inject_Z (Z.of_N d) <
                   Zq * (qr_approx x k * BNL))
        by (rewrite <- Hq_M; exact HloQ).
      assert (H2 : - (BN0 * inject_Z (Z.of_N b - 1)) <= - (BN0 * inject_Z (Z.of_N d))).
      { apply Qopp_le_compat.
        exact (pw_Qmult_le_l BN0 _ _ (Qlt_le_weak _ _ HBN0_pos) Hd_le). }
      assert (H3 : (BNL * inject_Z p - BN0 * inject_Z (Z.of_N d)) + - (BNL * inject_Z p) <
                   Zq * (qr_approx x k * BNL) + - (BNL * inject_Z p))
        by (apply Qplus_lt_l; exact H1).
      assert (HL3 : (BNL * inject_Z p - BN0 * inject_Z (Z.of_N d)) + - (BNL * inject_Z p) ==
                    - (BN0 * inject_Z (Z.of_N d))) by ring.
      assert (HR3 : Zq * (qr_approx x k * BNL) + - (BNL * inject_Z p) ==
                    (Zq * qr_approx x k - inject_Z p) * BNL) by ring.
      rewrite HL3, HR3 in H3.
      exact (Qle_lt_trans _ _ _ H2 H3). }
    assert (Habs_hi : (Zq * qr_approx x k - inject_Z p) * BNL <
                      BN0 * inject_Z (Z.of_N b - 1)).
    { assert (H1 : Zq * inject_Z (mL + 1) ==
                   BNL * inject_Z p + BN0 * inject_Z (Z.of_N b - 1) - BN0 * inject_Z (Z.of_N d)).
      { rewrite inject_Z_plus, Qmult_plus_distr_r, Qmult_1_r, Hq_M, Hq_Q. ring. }
      rewrite H1 in HhiQ.
      assert (H2 : Zq * (qr_approx x k * BNL) + - (BNL * inject_Z p) <
                   (BNL * inject_Z p + BN0 * inject_Z (Z.of_N b - 1) - BN0 * inject_Z (Z.of_N d))
                   + - (BNL * inject_Z p))
        by (apply Qplus_lt_l; exact HhiQ).
      assert (HL2 : Zq * (qr_approx x k * BNL) + - (BNL * inject_Z p) ==
                    (Zq * qr_approx x k - inject_Z p) * BNL) by ring.
      assert (HR2 : (BNL * inject_Z p + BN0 * inject_Z (Z.of_N b - 1) - BN0 * inject_Z (Z.of_N d))
                    + - (BNL * inject_Z p) ==
                    BN0 * inject_Z (Z.of_N b - 1) + - (BN0 * inject_Z (Z.of_N d))) by ring.
      rewrite HL2, HR2 in H2.
      assert (H3 : BN0 * inject_Z (Z.of_N b - 1) + - (BN0 * inject_Z (Z.of_N d)) <=
                   BN0 * inject_Z (Z.of_N b - 1)).
      { rewrite <- (Qplus_0_r (BN0 * inject_Z (Z.of_N b - 1))) at 2.
        apply Qplus_le_r.
        change 0 with (- 0).
        apply Qopp_le_compat.
        rewrite <- (Qmult_0_r BN0).
        exact (pw_Qmult_le_l BN0 _ _ (Qlt_le_weak _ _ HBN0_pos) Hd_nn). }
      exact (Qlt_le_trans _ _ _ H2 H3). }
    assert (Habs_BNL : Qabs ((Zq * qr_approx x k - inject_Z p) * BNL) <
                       BN0 * inject_Z (Z.of_N b - 1)).
    { apply (proj2 (Qabs_Qlt_condition _ _)). split; [exact Habs_lo | exact Habs_hi]. }
    assert (HSa : Qabs (Zq * qr_approx x k - inject_Z p) * BL < inject_Z (Z.of_N b - 1)).
    { rewrite Qabs_Qmult, (Qabs_pos BNL (Qlt_le_weak _ _ HBNL_pos)), HBNL_eq in Habs_BNL.
      assert (HL : Qabs (Zq * qr_approx x k - inject_Z p) * (BN0 * BL) ==
                   BN0 * (Qabs (Zq * qr_approx x k - inject_Z p) * BL)) by ring.
      rewrite HL in Habs_BNL.
      exact (pw_Qmult_lt_cancel_l BN0 _ _ HBN0_pos Habs_BNL). }
    assert (HkeyZ : (Z.pos q * Z.of_N b ^ Z.of_N L <= 2 ^ Z.of_N k)%Z).
    { rewrite HqZ.
      assert (H1 : (Z.of_N bm1 * Z.of_N b ^ Z.of_N N0 * Z.of_N b ^ Z.of_N L
                    <= Z.of_N b ^ Z.of_N N0 * Z.of_N b ^ Z.of_N L * Z.of_N b)%Z).
      { assert (HL : (Z.of_N bm1 * Z.of_N b ^ Z.of_N N0 * Z.of_N b ^ Z.of_N L =
                      Z.of_N bm1 * (Z.of_N b ^ Z.of_N N0 * Z.of_N b ^ Z.of_N L))%Z) by ring.
        assert (HR : (Z.of_N b ^ Z.of_N N0 * Z.of_N b ^ Z.of_N L * Z.of_N b =
                      Z.of_N b * (Z.of_N b ^ Z.of_N N0 * Z.of_N b ^ Z.of_N L))%Z) by ring.
        rewrite HL, HR.
        apply Z.mul_le_mono_nonneg_r;
          [apply Z.mul_nonneg_nonneg; assumption | rewrite Hbm1e; lia]. }
      assert (H2 : (Z.of_N b ^ (Z.of_N N0 + Z.of_N L + 1) =
                    Z.of_N b ^ Z.of_N N0 * Z.of_N b ^ Z.of_N L * Z.of_N b)%Z).
      { rewrite !Z.pow_add_r by lia. rewrite Z.pow_1_r. reflexivity. }
      assert (Hexp : Z.of_N (N0 + L + 1)%N = (Z.of_N N0 + Z.of_N L + 1)%Z) by lia.
      assert (H3a : (Z.of_N b ^ (Z.of_N N0 + Z.of_N L + 1) <= 2 ^ Z.of_N k_err)%Z).
      { unfold k_err. rewrite N2Z.inj_mul, Hexp, Z.mul_comm, Z.pow_mul_r by lia.
        apply Z.pow_le_mono_l. lia. }
      assert (H4 : (2 ^ Z.of_N k_err <= 2 ^ Z.of_N k)%Z).
      { apply Z.pow_le_mono_r; [lia | apply N2Z.inj_le; unfold k; apply N.le_max_r]. }
      lia. }
    assert (HE1 : Zq * qpow2_neg k * BL <= 1).
    { assert (HZqBL : Zq * BL == inject_Z (Z.pos q * Z.of_N b ^ Z.of_N L)%Z).
      { unfold Zq. rewrite HBL_Z, <- inject_Z_mult. reflexivity. }
      assert (Hrg : Zq * qpow2_neg k * BL == (Zq * BL) * qpow2_neg k) by ring.
      rewrite Hrg, HZqBL.
      unfold qpow2_neg, Qle, Qmult, inject_Z. cbn [Qnum Qden].
      rewrite Pos.mul_1_l, pw_shiftl_pow.
      lia. }
    set (S := Qabs (Zq * qr_approx x k - inject_Z p) + Zq * qpow2_neg k).
    assert (HS_BLm1 : S * BLm1 < 1).
    { assert (Hsum_eq : inject_Z (Z.of_N b - 1) + 1 == inject_Z (Z.of_N b)).
      { unfold Qeq, Qplus, inject_Z. cbn [Qnum Qden]. lia. }
      assert (HSc : S * BL < inject_Z (Z.of_N b)).
      { unfold S. rewrite Qmult_plus_distr_l, <- Hsum_eq.
        apply Qplus_lt_le_compat; [exact HSa | exact HE1]. }
      rewrite HBL_step in HSc.
      assert (Hre : S * (BLm1 * inject_Z (Z.of_N b)) == (S * BLm1) * inject_Z (Z.of_N b)) by ring.
      rewrite Hre in HSc.
      rewrite <- (Qmult_1_l (inject_Z (Z.of_N b))) in HSc at 2.
      exact (pw_Qmult_lt_cancel_r _ _ _ Hb_qpos HSc). }
    assert (HS_nn : 0 <= S).
    { unfold S.
      assert (H1 : 0 <= Qabs (Zq * qr_approx x k - inject_Z p)) by apply Qabs_nonneg.
      pose proof (qpow2_neg_pos k) as Hq2. hyp_Qlt Hq2 Pq2.
      assert (H2 : 0 <= Zq * qpow2_neg k).
      { rewrite <- (Qmult_0_l (qpow2_neg k)).
        exact (pw_Qmult_le_r _ _ _ (Qlt_le_weak _ _ Hq_pos) (Qlt_le_weak _ _ Pq2)). }
      rewrite <- (Qplus_0_l 0). apply Qplus_le_compat; assumption. }
    assert (HS_BLm1_nn : 0 <= S * BLm1).
    { rewrite <- (Qmult_0_l BLm1).
      exact (pw_Qmult_le_r _ _ _ HS_nn (Qlt_le_weak _ _ HBLm1_pos)). }
    assert (HStau_lt1 : Qpow_N S tau * Qpow_N BLm1 tau < 1).
    { pose proof (pw_pow_lt_mono (S * BLm1) 1 tau HS_BLm1_nn HS_BLm1 Ptau) as Hpt.
      rewrite pw_Qpow_N_mul, pw_Qpow_N_one in Hpt. exact Hpt. }
    assert (Himw : Qpow_N c0 tau <= Qpow_N S tau * Qpow_N Zq alpha).
    { pose proof (imw_bound x IM q p k) as Him.
      apply Qle_bool_iff. destruct Him. reflexivity. }
    assert (HBLm1_tau_pos : 0 < Qpow_N BLm1 tau) by (apply Qpower_0_lt; exact HBLm1_pos).
    assert (Hq_alpha_pos : 0 < Qpow_N Zq alpha) by (apply Qpower_0_lt; exact Hq_pos).
    assert (Hcontra_lt : Qpow_N c0 tau * Qpow_N BLm1 tau < Qpow_N Zq alpha).
    { apply Qle_lt_trans with ((Qpow_N S tau * Qpow_N Zq alpha) * Qpow_N BLm1 tau).
      - exact (pw_Qmult_le_r _ _ _ Himw (Qlt_le_weak _ _ HBLm1_tau_pos)).
      - assert (Hre : (Qpow_N S tau * Qpow_N Zq alpha) * Qpow_N BLm1 tau ==
                      (Qpow_N S tau * Qpow_N BLm1 tau) * Qpow_N Zq alpha) by ring.
        rewrite Hre.
        rewrite <- (Qmult_1_l (Qpow_N Zq alpha)) at 2.
        exact (pw_Qmult_lt_r _ _ _ HStau_lt1 Hq_alpha_pos). }
    assert (Hc0_lb : 1 <= c0 * Qpow_N (inject_Z (Z.of_N b)) sd).
    { assert (Hpowb : Qpow_N (inject_Z (Z.of_N b)) sd ==
                      inject_Z (Z.of_N b ^ Z.of_N sd)%Z).
      { apply Qeq_bool_iff. destruct (Qpow_N_inject_Z (Z.of_N b) sd). reflexivity. }
      rewrite Hpowb.
      assert (Hcn : (1 <= Qnum c0)%Z) by (unfold Qlt in Pc0; simpl in Pc0; unfold c0; lia).
      assert (Hcd_lt : (Z.pos (Qden c0) < Z.of_N b ^ Z.of_N sd)%Z).
      { unfold sd.
        pose proof (Pos.size_gt (Qden c0)) as Hgt.
        apply Pos.ltb_lt in Hgt. rewrite Pos2Z.inj_ltb in Hgt.
        apply Z.ltb_lt in Hgt. rewrite Pos2Z.inj_pow in Hgt.
        assert (Hle2 : (2 ^ Z.pos (Pos.size (Qden c0)) <=
                        Z.of_N b ^ Z.pos (Pos.size (Qden c0)))%Z)
          by (apply Z.pow_le_mono_l; lia).
        exact (Z.lt_le_trans _ _ _ Hgt Hle2). }
      unfold Qle, Qmult, inject_Z. cbn [Qnum Qden].
      rewrite Pos.mul_1_r.
      assert (Hmul1 : (1 * Z.of_N b ^ Z.of_N sd <= Qnum c0 * Z.of_N b ^ Z.of_N sd)%Z)
        by (apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia | exact Hcn]).
      rewrite Z.mul_1_l in Hmul1.
      lia. }
    assert (HBLm1_split : BLm1 == Qpow_N (inject_Z (Z.of_N b)) sd *
                                  Qpow_N (inject_Z (Z.of_N b)) ((N0 + 1) * E)%N).
    { unfold BLm1. rewrite HLsplit.
      apply Qeq_bool_iff.
      destruct (Qpow_N_add (inject_Z (Z.of_N b)) sd ((N0 + 1) * E)%N). reflexivity. }
    assert (Hrhs_eq : Qpow_N c0 tau * Qpow_N BLm1 tau ==
                      Qpow_N (c0 * Qpow_N (inject_Z (Z.of_N b)) sd) tau *
                      Qpow_N (Qpow_N (inject_Z (Z.of_N b)) ((N0 + 1) * E)%N) tau).
    { rewrite (pw_Qpow_N_proper BLm1 _ tau HBLm1_split).
      rewrite (pw_Qpow_N_mul _ _ tau), (pw_Qpow_N_mul c0 _ tau).
      ring. }
    assert (Hge1 : 1 <= Qpow_N (c0 * Qpow_N (inject_Z (Z.of_N b)) sd) tau).
    { assert (Hu01 : 0 <= 1) by (unfold Qle; simpl; lia).
      pose proof (pw_pow_le_mono 1 (c0 * Qpow_N (inject_Z (Z.of_N b)) sd) tau Hu01 Hc0_lb) as Hp1.
      rewrite pw_Qpow_N_one in Hp1. exact Hp1. }
    assert (HBexp_nn : 0 <= Qpow_N (Qpow_N (inject_Z (Z.of_N b)) ((N0 + 1) * E)%N) tau).
    { apply Qpower_0_le. apply Qpower_0_le. unfold Qle, inject_Z; simpl; lia. }
    assert (HX2_eq : Qpow_N (Qpow_N (inject_Z (Z.of_N b)) ((N0 + 1) * E)%N) tau ==
                     inject_Z ((Z.of_N b ^ Z.of_N ((N0 + 1) * E)%N) ^ Z.of_N tau)%Z).
    { assert (Ha : Qpow_N (inject_Z (Z.of_N b)) ((N0 + 1) * E)%N ==
                   inject_Z (Z.of_N b ^ Z.of_N ((N0 + 1) * E)%N)%Z).
      { apply Qeq_bool_iff.
        destruct (Qpow_N_inject_Z (Z.of_N b) ((N0 + 1) * E)%N). reflexivity. }
      transitivity (Qpow_N (inject_Z (Z.of_N b ^ Z.of_N ((N0 + 1) * E)%N)%Z) tau).
      - apply pw_Qpow_N_proper. exact Ha.
      - apply Qeq_bool_iff.
        destruct (Qpow_N_inject_Z (Z.of_N b ^ Z.of_N ((N0 + 1) * E)%N)%Z tau).
        reflexivity. }
    assert (Hq_le_B : (Z.pos q ^ Z.of_N alpha
                       <= (Z.of_N b ^ Z.of_N ((N0 + 1) * E)%N) ^ Z.of_N tau)%Z).
    { rewrite HqZ.
      assert (Hpowb1 : (Z.of_N b ^ (Z.of_N N0 + 1) = Z.of_N b ^ Z.of_N N0 * Z.of_N b)%Z).
      { rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. reflexivity. }
      assert (Hq1 : (Z.of_N bm1 * Z.of_N b ^ Z.of_N N0 <= Z.of_N b ^ (Z.of_N N0 + 1))%Z).
      { rewrite Hpowb1, (Z.mul_comm (Z.of_N b ^ Z.of_N N0) (Z.of_N b)).
        apply Z.mul_le_mono_nonneg_r; [exact Hnn2 | rewrite Hbm1e; lia]. }
      assert (Hst1 : ((Z.of_N bm1 * Z.of_N b ^ Z.of_N N0) ^ Z.of_N alpha
                      <= (Z.of_N b ^ (Z.of_N N0 + 1)) ^ Z.of_N alpha)%Z).
      { apply Z.pow_le_mono_l.
        split; [apply Z.mul_nonneg_nonneg; [lia | exact Hnn2] | exact Hq1]. }
      assert (Hexp_le : ((Z.of_N N0 + 1) * Z.of_N alpha
                         <= Z.of_N ((N0 + 1) * E)%N * Z.of_N tau)%Z).
      { rewrite N2Z.inj_mul, N2Z.inj_add.
        change (Z.of_N 1%N) with 1%Z.
        assert (HR : ((Z.of_N N0 + 1) * Z.of_N E * Z.of_N tau =
                      (Z.of_N N0 + 1) * (Z.of_N E * Z.of_N tau))%Z) by ring.
        rewrite HR.
        apply Z.mul_le_mono_nonneg_l; [lia |].
        rewrite <- N2Z.inj_mul. apply N2Z.inj_le. exact Halpha_le. }
      assert (Hst2 : ((Z.of_N b ^ (Z.of_N N0 + 1)) ^ Z.of_N alpha
                      <= (Z.of_N b ^ Z.of_N ((N0 + 1) * E)%N) ^ Z.of_N tau)%Z).
      { rewrite <- !Z.pow_mul_r by lia.
        apply Z.pow_le_mono_r; [lia | exact Hexp_le]. }
      exact (Z.le_trans _ _ _ Hst1 Hst2). }
    assert (HQa : Qpow_N Zq alpha == inject_Z (Z.pos q ^ Z.of_N alpha)%Z).
    { unfold Zq. apply Qeq_bool_iff. destruct (Qpow_N_inject_Z (Z.pos q) alpha). reflexivity. }
    assert (Hcontra_ge : Qpow_N Zq alpha <= Qpow_N c0 tau * Qpow_N BLm1 tau).
    { rewrite Hrhs_eq.
      apply Qle_trans with (1 * Qpow_N (Qpow_N (inject_Z (Z.of_N b)) ((N0 + 1) * E)%N) tau).
      - rewrite Qmult_1_l, HQa, HX2_eq.
        unfold Qle, inject_Z. cbn [Qnum Qden]. lia.
      - exact (pw_Qmult_le_r _ _ _ Hge1 HBexp_nn). }
    exact (Qlt_not_le _ _ Hcontra_lt Hcontra_ge).
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Main Constructive Existential Theorem                                  *)
(* ------------------------------------------------------------------------- *)

Theorem infinite_two_digits :
  forall (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x) (N0 : N),
    DiffDigitWitness
      (DigitStream b x (irrat_measure_to_nonbadic b Hb x IM))
      N0
      (imw_bound_fn x IM N0).
Proof.
  intros b Hb x IM N0.
  set (W := irrat_measure_to_nonbadic b Hb x IM).
  set (f := DigitStream b x W).
  set (B := imw_bound_fn x IM N0).
  set (d0 := f N0).
  set (fuel := N.to_nat B).
  set (res := scan_diff_N f d0 N0 fuel).
  destruct (scan_diff_N_bounds f d0 fuel N0) as [Hge [Hle Hval]].
  fold res in Hge, Hle, Hval.
  assert (Hle' : NleS (fst res) (N0 + B)%N).
  { unfold fuel in Hle. rewrite N2Nat.id in Hle. exact Hle. }
  destruct (N.eqb (snd res) d0) eqn:Eqdiff.
  - exfalso. apply (no_long_constant_run b Hb x IM N0).
    intros j Hj.
    fold B in Hj.
    assert (Hjle : (j <= B)%N) by lia.
    apply (scan_diff_N_all_eq f d0 fuel N0 Eqdiff j).
    unfold fuel. rewrite N2Nat.id. exact Hjle.
  - refine (mkDiffDigitWitness f N0 B (fst res) (snd res) Hge Hle' Hval _).
    unfold d0 in Eqdiff. rewrite Eqdiff. exact (booleq_refl false).
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. kernel-closed audit                                                            *)
(* ------------------------------------------------------------------------- *)

Print Assumptions nextDiffDigit.
Print Assumptions nextDiffDigit_imw.
Print Assumptions infinite_two_digits.
