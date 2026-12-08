(* ========================================================================= *)
(* Mission:        Orbit-to-digit-stream bridge for base-16 shift orbits.    *)
(*                 For an explicit digit stream d with digits below the      *)
(*                 base, the shifted window reading of d at position n is    *)
(*                 the pointwise torus value of b^n * x_d: the exact         *)
(*                 identity orbit_read = window holds without hypotheses,    *)
(*                 and the residual err = window(K') - window(K) taken at a  *)
(*                 deeper reading is bracketed by 0 and b^(-K) * 17/15.      *)
(*                 Two record-level bridges convert, with explicit modulus   *)
(*                 and depth conversion, between the block-frequency carrier *)
(*                 and the orbit-equidistribution carrier for one stream, so *)
(*                 orbit_equidist_16_pi and normal_16_pi are equivalent.     *)
(*                 Any future non-trivial cancellation bound for the phase   *)
(*                 sums of h * b^n * x_d therefore translates, through this  *)
(*                 leaf, into a block-frequency theorem for d, and the       *)
(*                 converse holds as well; the attack surface has unique     *)
(*                 coordinates.                                              *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream + C0_EquidistNormal.                       *)
(* References:     Weyl equidistribution; Kuipers-Niederreiter, Uniform      *)
(*                 Distribution of Sequences (cylinder bridge); Borel on     *)
(*                 normal numbers; Bailey-Crandall orbit hypothesis.         *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, zero         *)
(*                 Obj.magic; every definition and proof ends in Defined.    *)
(*                 All statements are carried by the BoolEq-based QleS /     *)
(*                 QltS / QeqS / NleS / NltS Set carriers over N and Q.      *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" pn5_orbit_bridge.v                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Upstream registration.                                                    *)
(*                                                                           *)
(* (a) The base-16 digit extractor leaf pn3_hex_extractor has no green .vo   *)
(*     in this sandbox (no source either), so every statement here is        *)
(*     parameterized by an explicit digit stream d : N -> N carrying the     *)
(*     pure mathematical hypothesis that all digits lie below the base.      *)
(*     The Pi face instantiates d by the certified C0 extractor              *)
(*     DigitStream 16 pi Wpi; when the upstream extractor leaf lands, only   *)
(*     the instantiation section needs re-pointing.                          *)
(* (b) The normality carrier leaf pn2_normal_modulus has a source but no     *)
(*     green .vo in this sandbox; the single-digit faces below carry the     *)
(*     pn5_ prefix as local minimal definition forms mirroring the pn2       *)
(*     shapes, registered here for the pending upstream unification.         *)
(* (c) Attack-surface registration: a cancellation tool for the phase sums   *)
(*     over h * b^n * x_d yields, via orbit_phase_window_margin and          *)
(*     phase_fold_window_margin together with the two bridges below, a       *)
(*     block-frequency theorem for the digit stream d, and conversely;       *)
(*     there is exactly one coordinate system for attacking the base-16      *)
(*     normality of Pi on this carrier.                                      *)
(* ------------------------------------------------------------------------- *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import C0_EquidistNormal.

Open Scope Q_scope.

Definition nle_1_2 : NleS 1%N 2%N := booleq_refl true.
Definition nle_2_16 : NleS 2%N 16%N := booleq_refl true.
Definition nle_1_16 : NleS 1%N 16%N := booleq_refl true.

(* ------------------------------------------------------------------------- *)
(* 1. Small transport helpers                                                *)
(* ------------------------------------------------------------------------- *)

Lemma nlt_of_lt : forall (a c : N), (a < c)%N -> NltS a c.
Proof.
  intros a c H. unfold NltS.
  destruct (N.ltb a c) eqn:E; [exact (booleq_refl true) | exfalso].
  rewrite (proj2 (N.ltb_lt a c) H) in E. discriminate E.
Defined.

Lemma nltS_of_succ_le : forall (a b : N), NleS (N.succ a) b -> NltS a b.
Proof.
  intros a b H. hyp_Nle H P.
  unfold NltS. destruct (N.ltb a b) eqn:E; [exact (booleq_refl true) | exfalso].
  assert (Hlt : (a < b)%N) by lia.
  rewrite (proj2 (N.ltb_lt a b) Hlt) in E. discriminate E.
Defined.

Lemma nleS_of_le : forall (x y : N), (x <= y)%N -> NleS x y.
Proof.
  intros x y H. unfold NleS.
  destruct (N.leb x y) eqn:E; [exact (booleq_refl true) | exfalso].
  apply N.leb_gt in E. lia.
Defined.

Lemma qle_of_nle : forall (x y : N), NleS x y -> (inject_Z (Z.of_N x) <= inject_Z (Z.of_N y))%Q.
Proof.
  intros x y H. unfold Qle, inject_Z. cbn [Qnum Qden].
  assert (Hp : (x <= y)%N) by (apply N.leb_le; destruct H; reflexivity).
  pose proof (proj1 (N2Z.inj_le x y) Hp) as P. lia.
Defined.

Lemma qlt_of_nlt : forall (x y : N), NltS x y -> (inject_Z (Z.of_N x) < inject_Z (Z.of_N y))%Q.
Proof.
  intros x y H. unfold Qlt, inject_Z. cbn [Qnum Qden].
  assert (Hp : (x < y)%N) by (apply N.ltb_lt; destruct H; reflexivity).
  pose proof (proj1 (N2Z.inj_lt x y) Hp) as P. lia.
Defined.

Lemma QltS_leb_false : forall (x y : Q), QltS x y -> BoolEq (Qle_bool y x) false.
Proof.
  intros x y H.
  assert (Hb : negb (Qle_bool y x) = true) by (destruct H; reflexivity).
  destruct (Qle_bool y x).
  - discriminate Hb.
  - exact (booleq_refl false).
Defined.

Lemma qmul_nonneg : forall x y : Q, (0 <= x)%Q -> (0 <= y)%Q -> (0 <= x * y)%Q.
Proof.
  intros x y Hx Hy.
  assert (Ht : (0 * y <= x * y)%Q) by (apply Qmult_le_compat_r; [exact Hx | exact Hy]).
  rewrite Qmult_0_l in Ht. exact Ht.
Defined.

Lemma qmul_inv_cancel : forall c : Q, ~ c == 0 -> (c * ((1 # 1) / c) == 1)%Q.
Proof.
  intros c Hnz. unfold Qdiv.
  rewrite Qmult_assoc, Qmult_1_r. apply Qmult_inv_r. exact Hnz.
Defined.

Lemma qdiv_eq_from_mul : forall (x y c : Q),
  x * c == y -> ~ c == 0 -> x == y * ((1 # 1) / c).
Proof.
  intros x y c Hm Hnz.
  pose proof (qmul_inv_cancel c Hnz) as Hcin.
  rewrite <- Hm, <- Qmult_assoc, Hcin, Qmult_1_r. reflexivity.
Defined.

Lemma qdiv_mono_inj : forall (a c N0 : N), NleS 1%N N0 -> NleS a c ->
  (inject_Z (Z.of_N a) / inject_Z (Z.of_N N0)
   <= inject_Z (Z.of_N c) / inject_Z (Z.of_N N0))%Q.
Proof.
  intros a c N0 H1 H2.
  pose proof (qle_of_nle a c H2) as Za.
  assert (P0 : (0 < inject_Z (Z.of_N N0))%Q).
  { pose proof (qle_of_nle 1%N N0 H1) as P1.
    hyp_Nle H1 Hp1.
    unfold Qlt, inject_Z. cbn [Qnum Qden] in P1 |- *.
    pose proof (proj1 (N2Z.inj_le 1%N N0) Hp1) as Pz. lia. }
  assert (Pinv0 : (0 <= Qinv (inject_Z (Z.of_N N0)))%Q).
  { pose proof (Qinv_le_0_compat (inject_Z (Z.of_N N0)) (Qlt_le_weak 0%Q _ P0)) as H3. exact H3. }
  unfold Qdiv.
  apply Qmult_le_compat_r; [exact Za | exact Pinv0].
Defined.

Lemma pos_shiftl_pow2 : forall k : N, Z.pos (Pos.shiftl 1%positive k) = (2 ^ Z.of_N k)%Z.
Proof.
  intros [| p]; [reflexivity |].
  unfold Pos.shiftl, Z.of_N.
  induction p using Pos.peano_ind.
  - reflexivity.
  - rewrite Pos.iter_succ, Pos2Z.inj_xO, IHp, Pos2Z.inj_succ.
    rewrite Z.pow_succ_r by lia.
    lia.
Defined.

(* ------------------------------------------------------------------------- *)
(* 2. Reciprocal base powers and their order structure                       *)
(* ------------------------------------------------------------------------- *)

Definition qpowb_neg (b : N) (k : N) : Q := (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) k.

Lemma qpowN_inj_npow : forall (b K : N),
  QeqS (Qpow_N (inject_Z (Z.of_N b)) K) (inject_Z (Z.of_N (N.pow b K))).
Proof.
  intros b K.
  pose proof (Qpow_N_inject_Z (Z.of_N b) K) as H1. hyp_QeqS H1 P1.
  assert (P2 : (Z.of_N (N.pow b K) = (Z.of_N b) ^ (Z.of_N K))%Z) by apply N2Z.inj_pow.
  assert (Hq : (Qpow_N (inject_Z (Z.of_N b)) K == inject_Z (Z.of_N (N.pow b K)))%Q).
  { rewrite P1, P2. reflexivity. }
  goal_QeqS_from Hq.
Defined.

Lemma qpowb_neg_0 : forall b : N, QeqS (qpowb_neg b 0%N) 1.
Proof.
  intro b.
  assert (Hq : (qpowb_neg b 0%N == 1)%Q).
  { pose proof (Qpow_N_0 (inject_Z (Z.of_N b))) as H0. hyp_QeqS H0 P0.
    unfold qpowb_neg. rewrite P0. reflexivity. }
  goal_QeqS_from Hq.
Defined.

Lemma qpowb_neg_pos : forall (b k : N), NleS 1%N b -> QltS 0 (qpowb_neg b k).
Proof.
  intros b k Hb. hyp_Nle Hb Pb1.
  assert (Pbq : (0 < inject_Z (Z.of_N b))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hp : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) k)) by (apply Qpow_N_pos; goal_QltS_from Pbq).
  hyp_Qlt Hp Pp.
  assert (H : (0 < qpowb_neg b k)%Q).
  { apply (Qlt_shift_div_l 0%Q (1 # 1) (Qpow_N (inject_Z (Z.of_N b)) k)).
    - exact Pp.
    - rewrite Qmult_0_l. unfold Qlt. cbn [Qnum Qden]. lia. }
  goal_QltS_from H.
Defined.

Lemma qpowb_neg_step : forall (b k : N), NleS 1%N b ->
  QeqS (inject_Z (Z.of_N b) * qpowb_neg b (N.succ k)) (qpowb_neg b k).
Proof.
  intros b k Hb.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  assert (Pbq : (0 < inject_Z (Z.of_N b))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Pbnz : ~ inject_Z (Z.of_N b) == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Pbq).
  assert (Hcin : (inject_Z (Z.of_N b) * Qinv (inject_Z (Z.of_N b)) == 1)%Q)
    by (apply Qmult_inv_r; exact Pbnz).
  pose proof (Qpow_N_succ (inject_Z (Z.of_N b)) k) as Hps. hyp_QeqS Hps Pps.
  assert (Hq : (inject_Z (Z.of_N b) * qpowb_neg b (N.succ k) == qpowb_neg b k)%Q).
  { unfold qpowb_neg, Qdiv.
    rewrite Pps, Qinv_mult_distr.
    rewrite Qmult_1_l, Qmult_assoc.
    rewrite (Qmult_comm (inject_Z (Z.of_N b) * Qinv (Qpow_N (inject_Z (Z.of_N b)) k))
                        (Qinv (inject_Z (Z.of_N b)))).
    rewrite Qmult_assoc.
    rewrite (Qmult_comm (Qinv (inject_Z (Z.of_N b))) (inject_Z (Z.of_N b))).
    rewrite Hcin, !Qmult_1_l.
    reflexivity. }
  goal_QeqS_from Hq.
Defined.

Lemma qpowb_neg_cancel : forall (b m k : N), NleS 1%N b ->
  QeqS (Qpow_N (inject_Z (Z.of_N b)) m * qpowb_neg b (m + k)%N) (qpowb_neg b k).
Proof.
  intros b m.
  induction m as [| m IH] using N.peano_rect; intros k Hb.
  - pose proof (Qpow_N_0 (inject_Z (Z.of_N b))) as H0. hyp_QeqS H0 E0.
    assert (Eadd : (0 + k)%N = k%N) by lia.
    assert (Hq : (Qpow_N (inject_Z (Z.of_N b)) 0%N * qpowb_neg b (0 + k)%N == qpowb_neg b k)%Q).
    { rewrite E0, Eadd, Qmult_1_l. reflexivity. }
    goal_QeqS_from Hq.
  - pose proof (Qpow_N_succ (inject_Z (Z.of_N b)) m) as Hps. hyp_QeqS Hps Pps.
    assert (Eadd : (N.succ m + k)%N = N.succ (m + k)%N) by lia.
    assert (Eadd2 : (m + N.succ k)%N = N.succ (m + k)%N) by lia.
    pose proof (IH (N.succ k) Hb) as Hi. hyp_QeqS Hi Pi.
    pose proof (qpowb_neg_step b k Hb) as Hst. hyp_QeqS Hst Pst.
    assert (Hq : (Qpow_N (inject_Z (Z.of_N b)) (N.succ m)
                  * qpowb_neg b (N.succ m + k)%N == qpowb_neg b k)%Q).
    { rewrite Eadd, Pps, <- Qmult_assoc.
      hyp_QeqS (qpowb_neg_step b (m + k) Hb) Hstep. rewrite Hstep.
      hyp_QeqS (IH k Hb) IHp. rewrite <- IHp.
      reflexivity. }
    goal_QeqS_from Hq.
Defined.

Lemma qpowb_neg_step_anti : forall (b j : N), NleS 1%N b ->
  QleS (qpowb_neg b (N.succ j)) (qpowb_neg b j).
Proof.
  intros b j Hb.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  pose proof (qpowb_neg_step b j Hb) as Hs. hyp_QeqS Hs Ps.
  pose proof (qpowb_neg_pos b (N.succ j) Hb) as Hp. hyp_Qlt Hp Pp.
  assert (H : (qpowb_neg b (N.succ j) <= qpowb_neg b j)%Q).
  { rewrite <- Ps.
    apply (Qle_trans (qpowb_neg b (N.succ j))
                     (1 * qpowb_neg b (N.succ j))
                     (inject_Z (Z.of_N b) * qpowb_neg b (N.succ j))).
    - rewrite (Qmult_1_l (qpowb_neg b (N.succ j))). apply Qle_refl.
    - apply Qmult_le_compat_r.
      + exact (qle_of_nle 1%N b Hb).
      + exact (Qlt_le_weak 0%Q _ Pp). }
  goal_QleS_from H.
Defined.

Lemma qpowb_neg_anti : forall (b k m : N), NleS 1%N b -> NleS k m ->
  QleS (qpowb_neg b m) (qpowb_neg b k).
Proof.
  intros b k.
  induction m as [| m IH] using N.peano_rect; intros Hb Hle.
  - assert (E : k = 0%N) by (hyp_Nle Hle P; lia).
    rewrite E. apply QleS_refl.
  - destruct (NleS_dec k m) as [Hkm | Hgt].
    + apply (QleS_trans (qpowb_neg b (N.succ m)) (qpowb_neg b m) (qpowb_neg b k)).
      * apply qpowb_neg_step_anti; exact Hb.
      * exact (IH Hb Hkm).
    + assert (E : k = N.succ m) by (hyp_Nlt Hgt P; hyp_Nle Hle Pl; lia).
      rewrite E. apply QleS_refl.
Defined.
Lemma qpowb_neg_size_lt : forall (b : N) (e : Q), NleS 2%N b -> QltS 0 e ->
  QltS (qpowb_neg b (N.pos (Pos.size (Qden e)))) e.
Proof.
  intros b e Hb He.
  hyp_Nle Hb Pb1. hyp_Nle Hb Pb2.
  hyp_Qlt He Pe.
  pose proof (Pos.size_gt (Qden e)) as Hgt0.
  apply Pos.ltb_lt in Hgt0. rewrite Pos2Z.inj_ltb in Hgt0. apply Z.ltb_lt in Hgt0.
  rewrite Pos2Z.inj_pow in Hgt0.
  assert (He0 : (0 < Qnum e)%Z) by (unfold Qlt in Pe; cbn [Qnum Qden] in Pe; lia).
  pose proof (Pos2Z.is_pos (Qden e)) as Hdenpos.
  assert (Hnpow : forall j : N, (2 ^ j <= b ^ j)%N).
  { intro j.
    induction j as [| j IHj] using N.peano_ind.
    - simpl. lia.
    - rewrite (N.pow_succ_r' b j), (N.pow_succ_r' 2%N j).
      apply N.mul_le_mono; lia. }
  pose proof (Hnpow (N.pos (Pos.size (Qden e)))) as Hnpow.
  assert (HZ2b : (Z.of_N (2 ^ N.pos (Pos.size (Qden e))) <= Z.of_N (b ^ N.pos (Pos.size (Qden e))))%Z)
    by (apply (proj1 (N2Z.inj_le (2 ^ N.pos (Pos.size (Qden e))) (b ^ N.pos (Pos.size (Qden e))))); exact Hnpow).
  assert (HZb : (Z.of_N (b ^ N.pos (Pos.size (Qden e))) = (Z.of_N b) ^ (Z.of_N (N.pos (Pos.size (Qden e)))))%Z)
    by (apply N2Z.inj_pow).
  assert (HZdpos : Z.of_N (N.pos (Pos.size (Qden e))) = Z.pos (Pos.size (Qden e)))
    by (apply N2Z.inj_pos).
  rewrite HZdpos in HZb.
  assert (H2z : Z.of_N (2 ^ N.pos (Pos.size (Qden e)))
                  = (2 ^ Z.pos (Pos.size (Qden e)))%Z).
  { rewrite N2Z.inj_pow. reflexivity. }
  assert (HPowQ : QeqS (Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden e))))
                     (inject_Z ((Z.of_N b) ^ Z.of_N (N.pos (Pos.size (Qden e)))%Z))).
  { apply Qpow_N_inject_Z. }
  hyp_QeqS HPowQ HPowQp.
  rewrite HZdpos in HPowQp.
  assert (Hppos : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden e))))).
  { apply Qpow_N_pos. unfold QltS, inject_Z.
    destruct (Qle_bool (Z.of_N b # 1) 0) eqn:E2; [| exact (booleq_refl true)].
    exfalso. apply Qle_bool_iff in E2. unfold Qle in E2.
    cbn [Qnum Qden] in E2. lia. }
  assert (Pnz : ~ Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden e))) == 0).
  { apply Qnot_eq_sym. apply Qlt_not_eq. hyp_Qlt Hppos Hpp. exact Hpp. }
  assert (Pnonneg : QleS 0 (Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden e))))).
  { apply QltS_leS. exact Hppos. }
  assert (Hqbool : forall t u v : Q, u == v ->
            BoolEq (negb (Qle_bool t u)) (negb (Qle_bool t v))).
  { intros t u v Huv.
    pose proof Huv as Huw. unfold Qeq in Huw.
    assert (Huvle : (u <= v)%Q) by (unfold Qle; rewrite Huw; lia).
    assert (Hvule : (v <= u)%Q) by (unfold Qle; rewrite <- Huw; lia).
    destruct (Qle_bool t u) eqn:Eu; destruct (Qle_bool t v) eqn:Ev; try reflexivity.
    - exfalso. apply Qle_bool_iff in Eu.
      assert (Htv : (t <= v)%Q)
        by (apply (Qle_trans t u v); [exact Eu | exact Huvle]).
      rewrite (proj2 (Qle_bool_iff t v) Htv) in Ev. discriminate Ev.
    - exfalso. apply Qle_bool_iff in Ev.
      assert (Htu : (t <= u)%Q)
        by (apply (Qle_trans t v u); [exact Ev | exact Hvule]).
      rewrite (proj2 (Qle_bool_iff t u) Htu) in Eu. discriminate Eu. }
  assert (HXW : ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden e)))) ==
                ((1 # 1) / inject_Z ((Z.of_N b) ^ Z.pos (Pos.size (Qden e)))%Z)%Q).
  { unfold Qdiv. rewrite HPowQp. reflexivity. }
  unfold QltS, qpowb_neg.
  apply BoolEq_trans
    with (b2 := negb (Qle_bool e
            ((1 # 1) / inject_Z ((Z.of_N b) ^ Z.pos (Pos.size (Qden e)))%Z))).
  - apply (Hqbool e
             ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden e))))
             ((1 # 1) / inject_Z ((Z.of_N b) ^ Z.pos (Pos.size (Qden e)))%Z) HXW).
  - unfold Qdiv, inject_Z.
    destruct ((Z.of_N b) ^ Z.pos (Pos.size (Qden e)))%Z as [|p|p] eqn:HBp.
    + destruct (Qle_bool e (Qmult (1 # 1) (Qinv (Qmake 0%Z 1)))) eqn:E;
        [| exact (booleq_refl true)].
      exfalso. apply Qle_bool_iff in E. unfold Qle in E. simpl in E. lia.
    + destruct (Qle_bool e (Qmult (1 # 1) (Qinv (Qmake (Z.pos p) 1)))) eqn:E;
        [| exact (booleq_refl true)].
      exfalso.
      rewrite <- HZdpos in HBp.
      rewrite <- (N2Z.inj_pow b (N.pos (Pos.size (Qden e)))) in HBp.
      rewrite HBp in HZ2b.
      rewrite H2z in HZ2b.
      apply Qle_bool_iff in E. unfold Qle in E. simpl in E.
      nia.
    + exfalso.
      rewrite <- HZdpos in HBp.
      rewrite <- (N2Z.inj_pow b (N.pos (Pos.size (Qden e)))) in HBp.
      rewrite HBp in HZ2b.
      rewrite H2z in HZ2b.
      pose proof (Zlt_neg_0 p) as Hng. lia.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Digit-window fold and its bracket faces                                *)
(* ------------------------------------------------------------------------- *)

Definition dwin (b : N) (d : N -> N) (n K : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun k acc => acc + inject_Z (Z.of_N (d (n + N.succ k)%N)) * qpowb_neg b (N.succ k)) K.

Lemma dwin_0 : forall (b : N) (d : N -> N) (n : N), QeqS (dwin b d n 0%N) 0.
Proof.
  intros b d n.
  assert (Hq : (dwin b d n 0%N == 0)%Q) by reflexivity.
  goal_QeqS_from Hq.
Defined.

Lemma dwin_succ : forall (b : N) (d : N -> N) (n K : N),
  QeqS (dwin b d n (N.succ K))
       (dwin b d n K + inject_Z (Z.of_N (d (n + N.succ K)%N)) * qpowb_neg b (N.succ K)).
Proof.
  intros b d n K.
  assert (Hq : (dwin b d n (N.succ K)
              == dwin b d n K + inject_Z (Z.of_N (d (n + N.succ K)%N)) * qpowb_neg b (N.succ K))%Q)
    by (unfold dwin; rewrite N.peano_rect_succ; reflexivity).
  goal_QeqS_from Hq.
Defined.

(* Sharp telescoping tail between two reading depths.                        *)

Lemma dwin_tail_le : forall (b : N) (d : N -> N), (forall j : N, NltS (d j) b) ->
  NleS 1%N b -> forall (n K K' : N), NleS K K' ->
  QleS (dwin b d n K' - dwin b d n K) (qpowb_neg b K - qpowb_neg b K').
Proof.
  intros b d Hd Hb n K K'.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  revert K.
  induction K' as [| K'' IH] using N.peano_rect; intros K Hleq.
  - assert (E : K = 0%N) by (hyp_Nle Hleq P; lia).
    rewrite E.
    pose proof (dwin_0 b d n) as Hz. hyp_QeqS Hz Pw0.
    pose proof (qpowb_neg_0 b) as Hq0. hyp_QeqS Hq0 Pq0.
    assert (H : (dwin b d n 0%N - dwin b d n 0%N <= qpowb_neg b 0%N - qpowb_neg b 0%N)%Q).
    { rewrite Pw0, Pq0. lra. }
    goal_QleS_from H.
  - destruct (NleS_dec K K'') as [Hkm | Hkeq].
    + pose proof (IH K Hkm) as Pi. hyp_Qle Pi Pi'.
      pose proof (dwin_succ b d n K'') as Sw. hyp_QeqS Sw Pw.
      pose proof (Hd (n + N.succ K'')%N) as Hdj. hyp_Nlt Hdj Pdj.
      pose proof (qlt_of_nlt _ _ Hdj) as Pdq.
      pose proof (qpowb_neg_step b K'' Hb) as Hst. hyp_QeqS Hst Pst.
      pose proof (qpowb_neg_pos b (N.succ K'') Hb) as Hqp. hyp_Qlt Hqp Pqp.
      assert (Hd1 : (inject_Z (Z.of_N (d (n + N.succ K'')%N)) <= inject_Z (Z.of_N b) - 1)%Q)
        by (unfold Qle, Qminus, Qplus, Qopp, inject_Z; cbn [Qnum Qden]; lia).
      assert (Hd2 : (inject_Z (Z.of_N (d (n + N.succ K'')%N)) * qpowb_neg b (N.succ K'')
                     <= (inject_Z (Z.of_N b) - 1) * qpowb_neg b (N.succ K''))%Q).
      { apply Qmult_le_compat_r; [exact Hd1 | apply Qlt_le_weak; exact Pqp]. }
      assert (Hd3 : ((inject_Z (Z.of_N b) - 1) * qpowb_neg b (N.succ K'')
                     == qpowb_neg b K'' - qpowb_neg b (N.succ K''))%Q).
      { assert (Hr1 : ((inject_Z (Z.of_N b) - 1) * qpowb_neg b (N.succ K'')
                     == inject_Z (Z.of_N b) * qpowb_neg b (N.succ K'')
                       - qpowb_neg b (N.succ K''))%Q) by ring.
        rewrite Hr1, Pst. reflexivity. }
      rewrite Hd3 in Hd2.
      assert (H : (dwin b d n (N.succ K'') - dwin b d n K
                   <= qpowb_neg b K - qpowb_neg b (N.succ K''))%Q).
      { rewrite Pw. lra. }
      goal_QleS_from H.
    + assert (E : K = N.succ K'').
      { assert (P1 : (K'' < K)%N) by (apply N.ltb_lt; destruct Hkeq; reflexivity).
        assert (P2 : (K <= N.succ K'')%N) by (apply N.leb_le; destruct Hleq; reflexivity).
        lia. }
      rewrite E.
      assert (H : (dwin b d n (N.succ K'') - dwin b d n (N.succ K'')
                   <= qpowb_neg b (N.succ K'') - qpowb_neg b (N.succ K''))%Q) by lra.
      goal_QleS_from H.
Defined.

Lemma dwin_mono : forall (b : N) (d : N -> N), (forall j : N, NltS (d j) b) ->
  NleS 1%N b -> forall (n K K' : N), NleS K K' -> QleS (dwin b d n K) (dwin b d n K').
Proof.
  intros b d Hd Hb n K K'.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  revert K.
  induction K' as [| K'' IH] using N.peano_rect; intros K Hleq.
  - assert (E : K = 0%N) by (hyp_Nle Hleq P; lia).
    rewrite E. apply QleS_refl.
  - destruct (NleS_dec K K'') as [Hkm | Hkeq].
    + pose proof (IH K Hkm) as Pi. hyp_Qle Pi Pi'.
      pose proof (dwin_succ b d n K'') as Sw. hyp_QeqS Sw Pw.
      pose proof (Hd (n + N.succ K'')%N) as Hdj. hyp_Nlt Hdj Pdj.
      pose proof (qpowb_neg_pos b (N.succ K'') Hb) as Hqp. hyp_Qlt Hqp Pqp.
      assert (Hq0 : (0 <= inject_Z (Z.of_N (d (n + N.succ K'')%N)))%Q)
        by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
      pose proof (qmul_nonneg _ _ Hq0 (Qlt_le_weak 0%Q _ Pqp)) as Hd2.
      assert (H : (dwin b d n K <= dwin b d n (N.succ K''))%Q).
      { rewrite Pw. lra. }
      goal_QleS_from H.
    + assert (E : K = N.succ K'').
      { assert (P1 : (K'' < K)%N) by (apply N.ltb_lt; destruct Hkeq; reflexivity).
        assert (P2 : (K <= N.succ K'')%N) by (apply N.leb_le; destruct Hleq; reflexivity).
        lia. }
      rewrite E. apply QleS_refl.
Defined.

(* The orbit-window identity face: the residual between the deeper reading   *)
(* and the window at depth K is nonnegative and at most 16^(-K) * 17/15.     *)

Theorem orbit_window_identity : forall (b : N) (d : N -> N),
  (forall j : N, NltS (d j) b) -> NleS 1%N b ->
  forall (n K K' : N), NleS K K' ->
  prod (QleS 0 (dwin b d n K' - dwin b d n K))
       (QleS (dwin b d n K' - dwin b d n K) (qpowb_neg b K * (17 # 15))).
Proof.
  intros b d Hd Hb n K K' Hleq.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  pose proof (dwin_tail_le b d Hd Hb n K K' Hleq) as Ht. hyp_Qle Ht Ht'.
  pose proof (dwin_mono b d Hd Hb n K K' Hleq) as Hm. hyp_Qle Hm Hm'.
  pose proof (qpowb_neg_pos b K' Hb) as Hp. hyp_Qlt Hp Pp.
  pose proof (qpowb_neg_pos b K Hb) as Hq. hyp_Qlt Hq Hq'.
  pose proof (Qlt_le_weak 0%Q _ Hq') as Hqk.
  assert (Hlo : (0 <= dwin b d n K' - dwin b d n K)%Q) by lra.
  assert (Hhi : (dwin b d n K' - dwin b d n K <= qpowb_neg b K * (17 # 15))%Q) by lra.
  split; [goal_QleS_from Hlo | goal_QleS_from Hhi].
Defined.

Lemma dwin_lt1 : forall (b : N) (d : N -> N), (forall j : N, NltS (d j) b) ->
  NleS 1%N b -> forall (n K : N), QltS (dwin b d n K) 1.
Proof.
  intros b d Hd Hb n K.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  pose proof (dwin_tail_le b d Hd Hb n 0%N K (Nle_le_NleS 0%N K (N.le_0_l K))) as Ht.
  hyp_Qle Ht Ht'.
  pose proof (qpowb_neg_pos b K Hb) as Hp. hyp_Qlt Hp Pp.
  pose proof (dwin_0 b d n) as Hz. hyp_QeqS Hz Pw0.
  pose proof (qpowb_neg_0 b) as Hq0. hyp_QeqS Hq0 Pq0.
  assert (H : (dwin b d n K < 1)%Q) by lra.
  goal_QltS_from H.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. Window scaling, block fold, head fold                                  *)
(* ------------------------------------------------------------------------- *)

Definition pn5_block_val (b : N) (d : N -> N) (L n : N) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun i acc => (b * acc + d (n + N.succ i))%N) L.

Lemma pn5_block_val_succ : forall (b : N) (d : N -> N) (L n : N),
  NeqS (pn5_block_val b d (N.succ L) n) ((b * pn5_block_val b d L n + d (n + N.succ L))%N).
Proof.
  intros b d L n.
  assert (P : pn5_block_val b d (N.succ L) n
           = (b * pn5_block_val b d L n + d (n + N.succ L))%N).
  { unfold pn5_block_val. rewrite N.peano_rect_succ. reflexivity. }
  goal_NeqS_eq P.
Defined.

Lemma dwin_scale : forall (b : N) (d : N -> N) (n K : N), NleS 1%N b ->
  QeqS (dwin b d n K * Qpow_N (inject_Z (Z.of_N b)) K)
       (inject_Z (Z.of_N (pn5_block_val b d K n))).
Proof.
  intros b d n K Hb. hyp_Nle Hb Pb1.
  assert (Pbq : (0 < inject_Z (Z.of_N b))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Pbnz : ~ inject_Z (Z.of_N b) == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Pbq).
  revert Hb. induction K as [| K IH] using N.peano_rect; intro Hb.
  - pose proof (dwin_0 b d n) as Hz. hyp_QeqS Hz Pw0.
    pose proof (Qpow_N_0 (inject_Z (Z.of_N b))) as Hp0. hyp_QeqS Hp0 Pp0.
    assert (Hq : (dwin b d n 0%N * Qpow_N (inject_Z (Z.of_N b)) 0%N
                == inject_Z (Z.of_N (pn5_block_val b d 0%N n)))%Q).
    { rewrite Pw0, Pp0. cbn [pn5_block_val]. reflexivity. }
    goal_QeqS_from Hq.
  - pose proof (dwin_succ b d n K) as Sw. hyp_QeqS Sw Pw.
    pose proof (Qpow_N_succ (inject_Z (Z.of_N b)) K) as Hps. hyp_QeqS Hps Pps.
    pose proof (pn5_block_val_succ b d K n) as Sv. hyp_NeqS Sv Pv.
    pose proof (IH Hb) as Pi. hyp_QeqS Pi Pih.
    assert (PpkS : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) (N.succ K)))
      by (apply Qpow_N_pos; goal_QltS_from Pbq).
    hyp_Qlt PpkS PpkSp.
    assert (Ppnz : ~ Qpow_N (inject_Z (Z.of_N b)) (N.succ K) == 0)
      by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PpkSp).
    assert (Pqb : (qpowb_neg b (N.succ K) * Qpow_N (inject_Z (Z.of_N b)) (N.succ K) == 1)%Q).
    { unfold qpowb_neg, Qdiv.
      rewrite (Qmult_1_l (Qinv (Qpow_N (inject_Z (Z.of_N b)) (N.succ K)))).
      rewrite (Qmult_comm (Qinv (Qpow_N (inject_Z (Z.of_N b)) (N.succ K)))
                          (Qpow_N (inject_Z (Z.of_N b)) (N.succ K))).
      apply Qmult_inv_r. exact Ppnz. }
    assert (Hq : (dwin b d n (N.succ K) * Qpow_N (inject_Z (Z.of_N b)) (N.succ K)
                == inject_Z (Z.of_N (pn5_block_val b d (N.succ K) n)))%Q).
    { rewrite Pw, Pv.
      rewrite (N2Z.inj_add (b * pn5_block_val b d K n)%N (d (n + N.succ K)%N)).
      rewrite (N2Z.inj_mul b (pn5_block_val b d K n)).
      rewrite inject_Z_plus, inject_Z_mult.
      rewrite <- Pih.
      assert (Hr2 : ((dwin b d n K + inject_Z (Z.of_N (d (n + N.succ K)%N))
                     * qpowb_neg b (N.succ K))
                    * Qpow_N (inject_Z (Z.of_N b)) (N.succ K)
                 == dwin b d n K * Qpow_N (inject_Z (Z.of_N b)) (N.succ K)
                    + inject_Z (Z.of_N (d (n + N.succ K)%N))
                      * (qpowb_neg b (N.succ K)
                         * Qpow_N (inject_Z (Z.of_N b)) (N.succ K)))%Q) by ring.
      rewrite Hr2, Pqb, Qmult_1_r, Pps. ring. }
    goal_QeqS_from Hq.
Defined.

Definition head_fold (b : N) (d : N -> N) (n : N) : N :=
  N.peano_rect (fun _ => N) 0%N (fun k acc => (b * acc + d (N.succ k))%N) n.

Lemma head_fold_succ : forall (b : N) (d : N -> N) (n : N),
  NeqS (head_fold b d (N.succ n)) ((b * head_fold b d n + d (N.succ n))%N).
Proof.
  intros b d n.
  assert (P : head_fold b d (N.succ n) = (b * head_fold b d n + d (N.succ n))%N).
  { unfold head_fold. rewrite N.peano_rect_succ. reflexivity. }
  goal_NeqS_eq P.
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. Orbit reading: exact identity with the shifted window                  *)
(* ------------------------------------------------------------------------- *)

Definition orbit_read (b : N) (d : N -> N) (n K : N) : Q :=
  Qpow_N (inject_Z (Z.of_N b)) n * dwin b d 0%N (n + K)%N
  - inject_Z (Z.of_N (head_fold b d n)).

(* Shift coboundary: multiplying the window by the base moves the position.  *)
(* Pure re-indexing algebra; no digit hypothesis is needed.                  *)

Lemma dwin_shift_base : forall (b : N) (d : N -> N), NleS 1%N b -> forall (n K : N),
  QeqS (inject_Z (Z.of_N b) * dwin b d n (N.succ K))
       (inject_Z (Z.of_N (d (N.succ n))) + dwin b d (N.succ n) K).
Proof.
  intros b d Hb n.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  pose proof (qpowb_neg_0 b) as Hq0. hyp_QeqS Hq0 Pq0.
  induction K as [| K IH] using N.peano_rect.
  - pose proof (dwin_succ b d n 0%N) as Sw. hyp_QeqS Sw Pw1.
    assert (Eadd : (n + N.succ 0%N)%N = N.succ n%N) by lia.
    rewrite Eadd in Pw1.
    pose proof (dwin_0 b d n) as Hz. hyp_QeqS Hz Pw0.
    pose proof (dwin_0 b d (N.succ n)) as Hz2. hyp_QeqS Hz2 EwS.
    pose proof (qpowb_neg_cancel b 1%N 0%N Hb) as Hc. hyp_QeqS Hc Pc.
    assert (E1q : Qpow_N (inject_Z (Z.of_N b)) 1%N == inject_Z (Z.of_N b)) by reflexivity.
    assert (Eadd0 : (1 + 0)%N = 1%N) by lia.
    rewrite E1q, Eadd0 in Pc.
    rewrite Pq0 in Pc.
    assert (Hr : (inject_Z (Z.of_N b) * (dwin b d n 0%N
                  + inject_Z (Z.of_N (d (N.succ n))) * qpowb_neg b 1%N)
                 == inject_Z (Z.of_N (d (N.succ n))) + dwin b d (N.succ n) 0%N)%Q).
    { rewrite Pw0, EwS.
      assert (Hr2 : (inject_Z (Z.of_N b) * (0 + inject_Z (Z.of_N (d (N.succ n))) * qpowb_neg b 1%N)
                   == inject_Z (Z.of_N (d (N.succ n))) * (inject_Z (Z.of_N b) * qpowb_neg b 1%N))%Q)
        by ring.
      rewrite Hr2, Pc, Qmult_1_r, Qplus_0_r. reflexivity. }
    assert (Hq : (inject_Z (Z.of_N b) * dwin b d n (N.succ 0%N)
                == inject_Z (Z.of_N (d (N.succ n))) + dwin b d (N.succ n) 0%N)%Q).
    { rewrite Pw1. exact Hr. }
    goal_QeqS_from Hq.
  - pose proof (dwin_succ b d n (N.succ K)) as Sw. hyp_QeqS Sw Pw.
    pose proof (dwin_succ b d (N.succ n) K) as Sws. hyp_QeqS Sws Pws.
    pose proof (IH) as Hi. hyp_QeqS Hi Pih.
    pose proof (qpowb_neg_step b (N.succ K) Hb) as Hst. hyp_QeqS Hst Pst.
    assert (Eidx : (n + N.succ (N.succ K))%N = (N.succ n + N.succ K)%N) by lia.
    assert (Hr1 : (inject_Z (Z.of_N b) * (dwin b d n (N.succ K)
                   + inject_Z (Z.of_N (d (n + N.succ (N.succ K))%N))
                     * qpowb_neg b (N.succ (N.succ K)))
                == inject_Z (Z.of_N b) * dwin b d n (N.succ K)
                   + inject_Z (Z.of_N b) * (inject_Z (Z.of_N (d (n + N.succ (N.succ K))%N))
                                            * qpowb_neg b (N.succ (N.succ K))))%Q) by ring.
    assert (Hr2 : (inject_Z (Z.of_N b) * (inject_Z (Z.of_N (d (n + N.succ (N.succ K))%N))
                   * qpowb_neg b (N.succ (N.succ K)))
                == inject_Z (Z.of_N (d (n + N.succ (N.succ K))%N))
                   * (inject_Z (Z.of_N b) * qpowb_neg b (N.succ (N.succ K))))%Q) by ring.
    assert (Hq : (inject_Z (Z.of_N b) * dwin b d n (N.succ (N.succ K))
                == inject_Z (Z.of_N (d (N.succ n))) + dwin b d (N.succ n) (N.succ K))%Q).
    { rewrite Pw, Hr1, Pih, Hr2, Pst.
      rewrite <- Eidx in Pws.
      rewrite Pws. ring. }
    goal_QeqS_from Hq.
Defined.

(* The exact identity: the torus reading of b^n * x_d equals the shifted     *)
(* window reading, digit for digit.                                          *)

Theorem orbit_read_eq_win : forall (b : N) (d : N -> N), NleS 1%N b ->
  forall (n K : N), QeqS (orbit_read b d n K) (dwin b d n K).
Proof.
  intros b d Hb n.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  pose proof (qpowb_neg_0 b) as Hq0. hyp_QeqS Hq0 Pq0.
  induction n as [| n IH] using N.peano_rect; intro K.
  - assert (Hq : (orbit_read b d 0%N K == dwin b d 0%N K)%Q).
    { unfold orbit_read.
      pose proof (Qpow_N_0 (inject_Z (Z.of_N b))) as H0. hyp_QeqS H0 Ep0.
      assert (Eh0 : head_fold b d 0%N = 0%N) by reflexivity.
      assert (Eadd : (0 + K)%N = K%N) by lia.
      rewrite Ep0, Eh0, Eadd, Qmult_1_l.
      assert (Ez : inject_Z (Z.of_N 0%N) == 0%Q) by reflexivity.
      rewrite Ez. ring. }
    goal_QeqS_from Hq.
  - induction K as [| j IHj] using N.peano_rect.
    + assert (Hq : (orbit_read b d (N.succ n) 0%N == dwin b d (N.succ n) 0%N)%Q).
      { unfold orbit_read.
        pose proof (IH 0%N) as Hi0. hyp_QeqS Hi0 Pi0.
        assert (Ew0 : dwin b d n 0%N == 0%Q) by reflexivity.
        assert (Hp : (Qpow_N (inject_Z (Z.of_N b)) n * dwin b d 0%N n
                     == inject_Z (Z.of_N (head_fold b d n)))%Q).
        { pose proof Pi0 as Pi0c. unfold orbit_read in Pi0c.
          rewrite N.add_0_r in Pi0c.
          rewrite Ew0 in Pi0c.
          lra. }
        pose proof (dwin_succ b d 0%N n) as Pw. hyp_QeqS Pw Pw0'.
        rewrite N.add_0_l in Pw0'.
        pose proof (head_fold_succ b d n) as Ph. hyp_NeqS Ph Phv.
        assert (Phq : (inject_Z (Z.of_N (head_fold b d (N.succ n)))
                     == inject_Z (Z.of_N b) * inject_Z (Z.of_N (head_fold b d n))
                        + inject_Z (Z.of_N (d (N.succ n))))%Q).
        { rewrite Phv.
          rewrite (N2Z.inj_add (b * head_fold b d n)%N (d (N.succ n)%N)).
          rewrite (N2Z.inj_mul b (head_fold b d n)).
          rewrite inject_Z_plus, inject_Z_mult. reflexivity. }
        pose proof (qpowb_neg_cancel b (N.succ n) 0%N Hb) as Hc0. hyp_QeqS Hc0 Pc0.
        assert (Ec0 : (N.succ n + 0%N)%N = N.succ n%N) by lia.
        rewrite Ec0 in Pc0.
        rewrite Pq0 in Pc0.
        assert (Eps : Qpow_N (inject_Z (Z.of_N b)) (N.succ n)
                    == Qpow_N (inject_Z (Z.of_N b)) n * inject_Z (Z.of_N b))
          by (apply Qeq_bool_iff; destruct (Qpow_N_succ (inject_Z (Z.of_N b)) n); reflexivity).
        assert (Eadd : (N.succ n + 0%N)%N = N.succ n%N) by lia.
        rewrite Eadd.
        assert (EwS : dwin b d (N.succ n) 0%N == 0%Q) by reflexivity.
        assert (Hr : (Qpow_N (inject_Z (Z.of_N b)) (N.succ n) * dwin b d 0%N (N.succ n)
                    == inject_Z (Z.of_N b) * inject_Z (Z.of_N (head_fold b d n))
                       + inject_Z (Z.of_N (d (N.succ n))))%Q).
        { rewrite Pw0'.
          assert (Hr2 : (Qpow_N (inject_Z (Z.of_N b)) (N.succ n)
                         * (dwin b d 0%N n + inject_Z (Z.of_N (d (N.succ n)))
                            * qpowb_neg b (N.succ n))
                      == Qpow_N (inject_Z (Z.of_N b)) (N.succ n) * dwin b d 0%N n
                         + inject_Z (Z.of_N (d (N.succ n)))
                           * (Qpow_N (inject_Z (Z.of_N b)) (N.succ n)
                              * qpowb_neg b (N.succ n)))%Q) by ring.
          rewrite Hr2, Pc0, Qmult_1_r, <- Hp, Eps. ring. }
        rewrite Hr, Phq, EwS.
        assert (Hr3 : (inject_Z (Z.of_N b) * inject_Z (Z.of_N (head_fold b d n))
                       + inject_Z (Z.of_N (d (N.succ n)))
                       - (inject_Z (Z.of_N b) * inject_Z (Z.of_N (head_fold b d n))
                          + inject_Z (Z.of_N (d (N.succ n)))) == 0)%Q) by ring.
        rewrite Hr3. reflexivity. }
      goal_QeqS_from Hq.
    + assert (Hq : (orbit_read b d (N.succ n) (N.succ j)
                  == dwin b d (N.succ n) (N.succ j))%Q).
      { unfold orbit_read.
        pose proof (IH (N.succ j)) as HiK. hyp_QeqS HiK Pik.
        assert (Hpk : (Qpow_N (inject_Z (Z.of_N b)) n * dwin b d 0%N (n + N.succ j)%N
                     == inject_Z (Z.of_N (head_fold b d n))
                        + dwin b d n (N.succ j))%Q).
        { pose proof Pik as Pikc. unfold orbit_read in Pikc. lra. }
        pose proof (dwin_succ b d 0%N (n + N.succ j)%N) as Pw. hyp_QeqS Pw Pw'.
        rewrite N.add_0_l in Pw'.
        assert (Eadd : (N.succ n + N.succ j)%N = N.succ (n + N.succ j)%N) by lia.
        rewrite Eadd.
        pose proof (head_fold_succ b d n) as Ph. hyp_NeqS Ph Phv.
        assert (Phq : (inject_Z (Z.of_N (head_fold b d (N.succ n)))
                     == inject_Z (Z.of_N b) * inject_Z (Z.of_N (head_fold b d n))
                        + inject_Z (Z.of_N (d (N.succ n))))%Q).
        { rewrite Phv.
          rewrite (N2Z.inj_add (b * head_fold b d n)%N (d (N.succ n)%N)).
          rewrite (N2Z.inj_mul b (head_fold b d n)).
          rewrite inject_Z_plus, inject_Z_mult. reflexivity. }
        pose proof (dwin_shift_base b d Hb n j) as Hsb. hyp_QeqS Hsb Psb.
        pose proof (qpowb_neg_cancel b (N.succ n) (N.succ j) Hb) as Hcc. hyp_QeqS Hcc Pcc.
        rewrite Eadd in Pcc.
        pose proof (dwin_succ b d (N.succ n) j) as Pws. hyp_QeqS Pws Pws'.
        rewrite Eadd in Pws'.
        pose proof (Qpow_N_succ (inject_Z (Z.of_N b)) n) as Epsx. hyp_QeqS Epsx Pps.
        assert (Hr1 : (Qpow_N (inject_Z (Z.of_N b)) (N.succ n)
                       * dwin b d 0%N (N.succ (n + N.succ j)%N)
                    == inject_Z (Z.of_N b)
                       * (Qpow_N (inject_Z (Z.of_N b)) n * dwin b d 0%N (n + N.succ j)%N)
                       + inject_Z (Z.of_N (d (N.succ (n + N.succ j)%N)))
                         * (Qpow_N (inject_Z (Z.of_N b)) (N.succ n)
                            * qpowb_neg b (N.succ (n + N.succ j)%N)))%Q).
        { rewrite Pps, Pw'. ring. }
        assert (Hr2 : (Qpow_N (inject_Z (Z.of_N b)) (N.succ n)
                       * dwin b d 0%N (N.succ (n + N.succ j)%N)
                    == inject_Z (Z.of_N b)
                       * (inject_Z (Z.of_N (head_fold b d n)) + dwin b d n (N.succ j))
                       + inject_Z (Z.of_N (d (N.succ (n + N.succ j)%N)))
                         * qpowb_neg b (N.succ j))%Q).
        { rewrite Hr1, Pcc, Hpk. ring. }
        assert (Hr3 : (inject_Z (Z.of_N b)
                       * (inject_Z (Z.of_N (head_fold b d n)) + dwin b d n (N.succ j))
                       + inject_Z (Z.of_N (d (N.succ (n + N.succ j)%N))) * qpowb_neg b (N.succ j)
                       - (inject_Z (Z.of_N b) * inject_Z (Z.of_N (head_fold b d n))
                          + inject_Z (Z.of_N (d (N.succ n))))
                    == inject_Z (Z.of_N b) * dwin b d n (N.succ j)
                       + inject_Z (Z.of_N (d (N.succ (n + N.succ j)%N)))
                         * qpowb_neg b (N.succ j)
                       - inject_Z (Z.of_N (d (N.succ n))))%Q) by ring.
        rewrite Hr2, Phq, Pws', Hr3, Psb. ring. }
      goal_QeqS_from Hq.
Defined.


(* Cylinder indicator over a reading x: Set-boolean carrier for the         *)
(* cylinder [lo, hi).                                                        *)

Definition cyl_bool (lo hi x : Q) : bool :=
  andb (Qle_bool lo x) (negb (Qle_bool hi x)).

(* Cylinder indicator in the base-indexed form used by the bridges.          *)

Definition cyl_ind (b : N) (B L : N) (x : Q) : bool :=
  andb (Qle_bool (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L) x)
       (negb (Qle_bool (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L) x)).

(* Interval-count split: the count below hi decomposes into the count below *)
(* lo plus the count inside the cylinder [lo, hi).                           *)

Lemma count_lt_split : forall (u : N -> Q) (N0 : N) (lo hi : Q), QleS lo hi ->
  NeqS (count_lt u N0 hi)
       ((count_lt u N0 lo + peano_count (fun n => cyl_bool lo hi (u n)) N0)%N).
Proof.
  intros u N0 lo hi Hlh.
  assert (Plh : (lo <= hi)%Q) by (apply Qle_bool_iff; destruct Hlh; reflexivity).
  induction N0 as [| k IH] using N.peano_rect.
  - assert (Pz : count_lt u 0%N hi
              = (count_lt u 0%N lo + peano_count (fun n => cyl_bool lo hi (u n)) 0%N)%N)
      by reflexivity.
    goal_NeqS_eq Pz.
  - pose proof (count_lt_succ u k hi) as S1. hyp_NeqS S1 E1.
    pose proof (count_lt_succ u k lo) as S2. hyp_NeqS S2 E2.
    pose proof (peano_count_succ (fun n => cyl_bool lo hi (u n)) k) as S3. hyp_NeqS S3 E3.
    pose proof (IH) as Pi. hyp_NeqS Pi Epi.
    assert (P : count_lt u (N.succ k) hi
             = (count_lt u (N.succ k) lo
                + peano_count (fun n => cyl_bool lo hi (u n)) (N.succ k))%N).
    { rewrite E1, E2, E3, Epi.
      unfold cyl_bool.
      destruct (Qle_bool lo (u k)) eqn:Eb1; destruct (Qle_bool hi (u k)) eqn:Eb2;
        cbn [andb negb].
      - lia.
      - lia.
      - exfalso.
        assert (Hlt : (u k < lo)%Q).
        { destruct (Qlt_le_dec (u k) lo) as [Hc | Hc]; [exact Hc |].
          apply Qle_bool_iff in Hc. rewrite Hc in Eb1. discriminate Eb1. }
        apply Qle_bool_iff in Eb2.
        lra.
      - lia. }
    goal_NeqS_eq P.
Defined.

(* Endpoint discrepancies to cylinder frequency: the split identity turns    *)
(* two interval-count deviations into one cylinder-count deviation.          *)

Lemma count_split_freq : forall (u : N -> Q) (N0 : N) (lo hi delta : Q),
  NleS 1%N N0 -> QleS lo hi -> QleS 0 delta ->
  QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 hi)) / inject_Z (Z.of_N N0) - hi)) delta ->
  QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 lo)) / inject_Z (Z.of_N N0) - lo)) delta ->
  QleS (Qabs (inject_Z (Z.of_N (peano_count (fun n => cyl_bool lo hi (u n)) N0))
              / inject_Z (Z.of_N N0) - (hi - lo)))
       (2 * delta).
Proof.
  intros u N0 lo hi delta HN01 Hlh H0 H1 H2.
  assert (Plh : (lo <= hi)%Q) by (apply Qle_bool_iff; destruct Hlh; reflexivity).
  pose proof (count_lt_split u N0 lo hi Hlh) as Hsp. hyp_NeqS Hsp Esp.
  pose proof (injZ_add (count_lt u N0 lo)
              (peano_count (fun n => cyl_bool lo hi (u n)) N0)) as Hz1.
  hyp_QeqS Hz1 Hz1'.
  pose proof (Qdiv_add_distr_S (inject_Z (Z.of_N (count_lt u N0 lo)))
              (inject_Z (Z.of_N (peano_count (fun n => cyl_bool lo hi (u n)) N0)))
              (inject_Z (Z.of_N N0))) as Hq1. hyp_QeqS Hq1 Hq1'.
  assert (HchN : (inject_Z (Z.of_N (count_lt u N0 hi)) / inject_Z (Z.of_N N0)
                == (inject_Z (Z.of_N (count_lt u N0 lo))
                   + inject_Z (Z.of_N (peano_count (fun n => cyl_bool lo hi (u n)) N0)))
                  / inject_Z (Z.of_N N0))%Q).
  { rewrite Esp, Hz1'. reflexivity. }
  assert (Ht : (inject_Z (Z.of_N (count_lt u N0 hi)) / inject_Z (Z.of_N N0)
              == inject_Z (Z.of_N (count_lt u N0 lo)) / inject_Z (Z.of_N N0)
                 + inject_Z (Z.of_N (peano_count (fun n => cyl_bool lo hi (u n)) N0))
                 / inject_Z (Z.of_N N0))%Q) by (rewrite HchN, Hq1'; reflexivity).
  destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt u N0 hi)) / inject_Z (Z.of_N N0) - hi)
              delta H0 H1) as [H1lo H1hi].
  destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt u N0 lo)) / inject_Z (Z.of_N N0) - lo)
              delta H0 H2) as [H2lo H2hi].
  hyp_Qle H1lo H1lo'. hyp_Qle H1hi H1hi'.
  hyp_Qle H2lo H2lo'. hyp_Qle H2hi H2hi'.
  rewrite Ht in H1hi', H1lo'.
  assert (Hd : (Qabs (inject_Z (Z.of_N (peano_count (fun n => cyl_bool lo hi (u n)) N0))
                / inject_Z (Z.of_N N0) - (hi - lo)) <= 2 * delta)%Q).
  { apply (proj2 (Qabs_Qle_condition _ _)). split; lra. }
  goal_QleS_from Hd.
Defined.

Lemma dwin_grid_lt : forall (b : N) (d : N -> N), NleS 1%N b ->
  forall (K n f : N),
  BoolEq (negb (Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) K)
                         (dwin b d n K)))
         (N.ltb (pn5_block_val b d K n) f).
Proof.
  intros b d Hb K n f.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  pose proof (dwin_scale b d n K Hb) as Hsc. hyp_QeqS Hsc Hsc'.
  assert (Pbq : (0 < inject_Z (Z.of_N b))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Ppk : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) K)) by (apply Qpow_N_pos; goal_QltS_from Pbq).
  hyp_Qlt Ppk Ppkp.
  destruct (N.ltb (pn5_block_val b d K n) f) eqn:Eb.
  - apply N.ltb_lt in Eb.
    pose proof (qlt_of_nlt _ _ (nlt_of_lt _ _ Eb)) as Ebz.
    assert (Hm : (dwin b d n K * Qpow_N (inject_Z (Z.of_N b)) K < inject_Z (Z.of_N f))%Q).
    { rewrite Hsc'. unfold Qlt, inject_Z. cbn [Qnum Qden]. lia. }
    assert (Hshift : (dwin b d n K < inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) K)%Q).
    { apply (Qlt_shift_div_l (dwin b d n K) (inject_Z (Z.of_N f)) (Qpow_N (inject_Z (Z.of_N b)) K)).
      - exact Ppkp.
      - exact Hm. }
    destruct (Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) K) (dwin b d n K))
      eqn:Eq.
    + exfalso. apply Qle_bool_iff in Eq. exact (Qlt_not_le _ _ Hshift Eq).
    + reflexivity.
  - apply N.ltb_ge in Eb.
    pose proof (qle_of_nle f (pn5_block_val b d K n) (nleS_of_le f (pn5_block_val b d K n) Eb)) as Ebz.
    assert (Hm : (inject_Z (Z.of_N f) <= dwin b d n K * Qpow_N (inject_Z (Z.of_N b)) K)%Q).
    { rewrite Hsc'. unfold Qle, inject_Z. cbn [Qnum Qden]. lia. }
    assert (Hle : (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) K <= dwin b d n K)%Q).
    { apply (Qle_shift_div_r (inject_Z (Z.of_N f)) (Qpow_N (inject_Z (Z.of_N b)) K) (dwin b d n K)).
      - exact Ppkp.
      - exact Hm. }
    destruct (Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) K) (dwin b d n K))
      eqn:Eq.
    + reflexivity.
    + exfalso.
      assert (Htrue : Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) K)
                               (dwin b d n K) = true)
        by (apply Qle_bool_iff; exact Hle).
      rewrite Htrue in Eq. discriminate Eq.
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Cylinder bridge: window readings hit the cylinder iff the block hits   *)
(* ------------------------------------------------------------------------- *)

Lemma dwin_cyl_block : forall (b : N) (d : N -> N),
  (forall j : N, NltS (d j) b) -> NleS 1%N b ->
  forall (L B n K : N), NltS L K ->
  BoolEq (cyl_ind b B L (dwin b d n K)) (N.eqb (pn5_block_val b d L n) B).
Proof.
  intros b d Hd Hb L B n K Hlt.
  hyp_Nle Hb Pb1.
  assert (conv : forall x y : Q, QltS x y -> (x < y)%Q).
  { intros x y Hq.
    assert (Hbq : negb (Qle_bool y x) = true) by (destruct Hq; reflexivity).
    destruct (Qle_bool y x) eqn:Eqq; [discriminate Hbq |].
    destruct (Qlt_le_dec x y) as [Hltx | Hlex]; [exact Hltx |].
    apply Qle_bool_iff in Hlex; rewrite Hlex in Eqq; discriminate Eqq. }
  pose proof (NltS_leS L K Hlt) as HleLK.
  pose proof (dwin_tail_le b d Hd Hb n L K HleLK) as Htl. hyp_Qle Htl Ptl.
  pose proof (qpowb_neg_pos b K Hb) as Hqk. pose proof (conv _ _ Hqk) as Pqk.
  pose proof (qpowb_neg_pos b L Hb) as Hql. pose proof (conv _ _ Hql) as Pql.
  pose proof (Qlt_le_weak 0%Q _ Pql) as Pql0.
  pose proof (dwin_scale b d n L Hb) as Psc. hyp_QeqS Psc Psc'.
  assert (PPLnz : ~ Qpow_N (inject_Z (Z.of_N b)) L == 0).
  { assert (Pbq : (0 < inject_Z (Z.of_N b))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    assert (Pp : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) L))
      by (apply Qpow_N_pos; goal_QltS_from Pbq).
    pose proof (conv _ _ Pp) as Ppp.
    apply Qnot_eq_sym. apply Qlt_not_eq. exact Ppp. }
  pose proof (qdiv_eq_from_mul (dwin b d n L) (inject_Z (Z.of_N (pn5_block_val b d L n)))
              (Qpow_N (inject_Z (Z.of_N b)) L) Psc' PPLnz) as HdwL0.
  assert (EQL : ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L == qpowb_neg b L)%Q) by reflexivity.
  rewrite EQL in HdwL0.
  assert (Edivlo : (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L
                  == inject_Z (Z.of_N B) * qpowb_neg b L)%Q) by (unfold qpowb_neg, Qdiv; ring).
  assert (Edivhi : (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L
                  == inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)%Q)
    by (unfold qpowb_neg, Qdiv; ring).
  destruct (N.leb B (pn5_block_val b d L n)) eqn:Eb.
  - apply N.leb_le in Eb.
    pose proof (qle_of_nle B (pn5_block_val b d L n) (nleS_of_le B (pn5_block_val b d L n) Eb)) as Pge.
    assert (Hge : (inject_Z (Z.of_N B) * qpowb_neg b L <= dwin b d n L)%Q).
    { assert (Ht : (inject_Z (Z.of_N B) * qpowb_neg b L
                  <= inject_Z (Z.of_N (pn5_block_val b d L n)) * qpowb_neg b L)%Q).
      { apply Qmult_le_compat_r; [exact Pge | exact Pql0]. }
      rewrite <- HdwL0 in Ht. exact Ht. }
    pose proof (dwin_mono b d Hd Hb n L K HleLK) as Pm. hyp_Qle Pm Pm'.
    assert (Hlo : (inject_Z (Z.of_N B) * qpowb_neg b L <= dwin b d n K)%Q) by lra.
    assert (Hb1 : Qle_bool (inject_Z (Z.of_N B) * qpowb_neg b L) (dwin b d n K) = true)
      by (apply Qle_bool_iff; exact Hlo).
    destruct (N.eqb (pn5_block_val b d L n) B) eqn:Eqb.
    + apply N.eqb_eq in Eqb.
      assert (HeqB : (inject_Z (Z.of_N (pn5_block_val b d L n)) == inject_Z (Z.of_N B))%Q).
      { unfold Qeq, inject_Z. cbn [Qnum Qden]. rewrite Eqb. reflexivity. }
      rewrite HeqB in HdwL0.
      assert (Hbase : (dwin b d n K
                     == dwin b d n L + (dwin b d n K - dwin b d n L))%Q) by ring.
      rewrite HdwL0 in Hbase.
      assert (Hhi : (dwin b d n K < inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)%Q).
      { pose proof (injZ_succN B) as Hz1. hyp_QeqS Hz1 Hz1'.
        assert (Hr2 : (inject_Z (Z.of_N B) * qpowb_neg b L + qpowb_neg b L
                     == inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)%Q) by (rewrite Hz1'; ring).
        lra. }
      assert (Hb2 : Qle_bool (inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)
                             (dwin b d n K) = false).
      { destruct (Qle_bool (inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)
                           (dwin b d n K)) eqn:E; [| reflexivity].
        exfalso. apply Qle_bool_iff in E. exact (Qlt_not_le _ _ Hhi E). }
      setoid_rewrite <- Edivlo in Hb1. setoid_rewrite <- Edivhi in Hb2.
      unfold cyl_ind. rewrite Hb1, Hb2. exact (booleq_refl true).
    + apply N.eqb_neq in Eqb.
      assert (Hltb : (B < pn5_block_val b d L n)%N).
      { destruct (N.ltb B (pn5_block_val b d L n)) eqn:Hc; [apply N.ltb_lt in Hc; exact Hc |].
        exfalso. apply N.ltb_ge in Hc. apply Eqb. lia. }
      assert (Hhi2 : (inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L <= dwin b d n K)%Q).
      { assert (Hsn : (N.succ B <= pn5_block_val b d L n)%N) by lia.
        pose proof (qle_of_nle (N.succ B) (pn5_block_val b d L n) (nleS_of_le (N.succ B) (pn5_block_val b d L n) Hsn)) as Pge2.
        assert (Ht : (inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L
                    <= inject_Z (Z.of_N (pn5_block_val b d L n)) * qpowb_neg b L)%Q).
        { apply Qmult_le_compat_r; [exact Pge2 | exact Pql0]. }
        rewrite <- HdwL0 in Ht.
        pose proof (dwin_mono b d Hd Hb n L K HleLK) as Pm2. hyp_Qle Pm2 Pm2'.
        lra. }
      assert (Hb2 : Qle_bool (inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)
                             (dwin b d n K) = true)
        by (apply Qle_bool_iff; exact Hhi2).
      assert (Eeb : N.eqb (pn5_block_val b d L n) B = false).
      { destruct (N.eqb (pn5_block_val b d L n) B) eqn:E; [| reflexivity].
        exfalso. apply N.eqb_eq in E. rewrite E in Hltb. lia. }
      setoid_rewrite <- Edivlo in Hb1. setoid_rewrite <- Edivhi in Hb2.
      unfold cyl_ind. rewrite Hb1, Hb2. exact (booleq_refl false).
  - apply N.leb_gt in Eb.
    pose proof (qlt_of_nlt _ _ (nlt_of_lt _ _ Eb)) as Pblt.
    assert (HdwL2 : (dwin b d n L < inject_Z (Z.of_N B) * qpowb_neg b L)%Q).
    { rewrite HdwL0. apply Qmult_lt_compat_r; [exact Pql | exact Pblt]. }
    assert (Hup : (dwin b d n K < dwin b d n L + qpowb_neg b L)%Q).
    { assert (Hr : (dwin b d n K
                  == dwin b d n L + (dwin b d n K - dwin b d n L))%Q) by ring.
      rewrite Hr. lra. }
    assert (Hb1 : Qle_bool (inject_Z (Z.of_N B) * qpowb_neg b L) (dwin b d n K) = false).
    { destruct (Qle_bool (inject_Z (Z.of_N B) * qpowb_neg b L) (dwin b d n K)) eqn:E;
        [| reflexivity].
      exfalso. apply Qle_bool_iff in E.
      assert (HvB : (pn5_block_val b d L n + 1 <= B)%N) by lia.
      pose proof (injZ_add (pn5_block_val b d L n) 1%N) as Hz1a. hyp_QeqS Hz1a Hz1a'.
      assert (Eone : (inject_Z (Z.of_N 1%N) == 1)%Q) by reflexivity.
      assert (H2 : (dwin b d n K
                 <= dwin b d n L + qpowb_neg b L - qpowb_neg b K)%Q) by lra.
      rewrite HdwL0 in H2.
      assert (H3 : (inject_Z (Z.of_N (pn5_block_val b d L n)) * qpowb_neg b L
                 + qpowb_neg b L
                 == inject_Z (Z.of_N (pn5_block_val b d L n + 1)) * qpowb_neg b L)%Q).
      { rewrite Hz1a', Eone. ring. }
      rewrite H3 in H2.
      assert (E2 : (inject_Z (Z.of_N (pn5_block_val b d L n + 1)) * qpowb_neg b L
                 <= inject_Z (Z.of_N B) * qpowb_neg b L)%Q).
      { apply Qmult_le_compat_r;
          [exact (qle_of_nle (pn5_block_val b d L n + 1) B
                     (nleS_of_le (pn5_block_val b d L n + 1) B HvB))
          | exact Pql0]. }
      lra. }
    assert (Hhi : (dwin b d n K < inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)%Q).
    { pose proof (injZ_succN B) as Hz1. hyp_QeqS Hz1 Hz1'.
      assert (Hr2 : (inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L
                  == inject_Z (Z.of_N B) * qpowb_neg b L + qpowb_neg b L)%Q)
        by (rewrite Hz1'; ring).
      lra. }
    assert (Hb2 : Qle_bool (inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)
                           (dwin b d n K) = false).
    { destruct (Qle_bool (inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)
                         (dwin b d n K)) eqn:E; [| reflexivity].
      exfalso. apply Qle_bool_iff in E. exact (Qlt_not_le _ _ Hhi E). }
    assert (Eeb : N.eqb (pn5_block_val b d L n) B = false).
    { destruct (N.eqb (pn5_block_val b d L n) B) eqn:E; [| reflexivity].
      exfalso. apply N.eqb_eq in E. rewrite E in Eb. lia. }
    setoid_rewrite <- Edivlo in Hb1. setoid_rewrite <- Edivhi in Hb2.
    unfold cyl_ind. rewrite Hb1, Hb2, Eeb. exact (booleq_refl false).
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. Specification faces (records, all Set-carried)                         *)
(* ------------------------------------------------------------------------- *)

Definition pn5_block_count (b : N) (d : N -> N) (L B N0 : N) : N :=
  peano_count (fun j => N.eqb (pn5_block_val b d L j) B) N0.

Definition pn5_block_count_sum (b : N) (d : N -> N) (K N0 F : N) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun Bx acc => (acc + pn5_block_count b d K Bx N0)%N) F.

Lemma pn5_block_count_sum_succ : forall (b : N) (d : N -> N) (K N0 F : N),
  NeqS (pn5_block_count_sum b d K N0 (N.succ F))
       ((pn5_block_count_sum b d K N0 F + pn5_block_count b d K F N0)%N).
Proof.
  intros b d K N0 F.
  assert (P : pn5_block_count_sum b d K N0 (N.succ F)
           = (pn5_block_count_sum b d K N0 F + pn5_block_count b d K F N0)%N).
  { unfold pn5_block_count_sum. rewrite N.peano_rect_succ. reflexivity. }
  goal_NeqS_eq P.
Defined.

Lemma block_count_cum : forall (b : N) (d : N -> N) (K N0 F : N),
  NeqS (peano_count (fun n => N.ltb (pn5_block_val b d K n) F) N0)
       (pn5_block_count_sum b d K N0 F).
Proof.
  intros b d K N0.
  induction F as [| F IH] using N.peano_rect.
  - pose proof (peano_count_f0 (pn5_block_val b d K) N0) as H0. hyp_NeqS H0 E0.
    assert (Ez : pn5_block_count_sum b d K N0 0%N = 0%N) by reflexivity.
    rewrite E0, Ez. apply NeqS_refl.
  - pose proof (peano_count_split (pn5_block_val b d K) F N0) as S1. hyp_NeqS S1 E1.
    pose proof (IH) as Hi. hyp_NeqS Hi Ei.
    assert (Ed : pn5_block_count b d K F N0
              = peano_count (fun n => N.eqb (pn5_block_val b d K n) F) N0) by reflexivity.
    assert (Es : pn5_block_count_sum b d K N0 (N.succ F)
              = (pn5_block_count_sum b d K N0 F + pn5_block_count b d K F N0)%N).
    { unfold pn5_block_count_sum. rewrite N.peano_rect_succ. reflexivity. }
    assert (P : peano_count (fun n => N.ltb (pn5_block_val b d K n) (N.succ F)) N0
             = (pn5_block_count_sum b d K N0 F + pn5_block_count b d K F N0)%N).
    { rewrite E1, Ei, Ed. reflexivity. }
    rewrite P.
    assert (Es' : (pn5_block_count_sum b d K N0 F + pn5_block_count b d K F N0)%N
              = pn5_block_count_sum b d K N0 (N.succ F)) by (symmetry; exact Es).
    goal_NeqS_eq Es'.
Defined.

Lemma block_count_sum_dev : forall (b : N) (d : N -> N) (K N0 F : N) (c eta : Q),
  NleS 1%N N0 ->
  (forall Bx : N, NltS Bx F ->
    QleS (Qabs (inject_Z (Z.of_N (pn5_block_count b d K Bx N0)) / inject_Z (Z.of_N N0) - c))
         eta) ->
  QleS (Qabs (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F)) / inject_Z (Z.of_N N0)
              - inject_Z (Z.of_N F) * c))
       (inject_Z (Z.of_N F) * eta).
Proof.
  intros b d K N0.
  induction F as [| F IH] using N.peano_rect; intros c eta HN01 HF.
  - assert (Ez : pn5_block_count_sum b d K N0 0%N = 0%N) by reflexivity.
    assert (H : (Qabs (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 0%N))
                       / inject_Z (Z.of_N N0) - inject_Z (Z.of_N 0%N) * c)
                <= inject_Z (Z.of_N 0%N) * eta)%Q).
    { rewrite Ez.
      replace (inject_Z (Z.of_N 0%N)) with 0%Q by reflexivity.
      apply (proj2 (Qabs_Qle_condition _ _)). split;
        (unfold Qle; cbn [Qnum Qden Qmult Qminus Qopp Qplus Qdiv Z.mul Pos.mul]; lia). }
    goal_QleS_from H.
  - pose proof (pn5_block_count_sum_succ b d K N0 F) as Ss. hyp_NeqS Ss Es.
    pose proof (IH c eta HN01
      (fun Bx HBx => HF Bx (NltS_trans Bx F (N.succ F) HBx (NltS_succ_diag F)))) as Pi.
    hyp_Qle Pi Pi'.
    pose proof (HF F (NltS_succ_diag F)) as HfB. hyp_Qle HfB HfB'.
    pose proof (injZ_add (pn5_block_count_sum b d K N0 F)
                         (pn5_block_count b d K F N0)) as Hz1. hyp_QeqS Hz1 Hz1'.
    pose proof (injZ_succN F) as Hz2. hyp_QeqS Hz2 Hz2'.
    assert (Htri : QleS (Qabs (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F))
                              / inject_Z (Z.of_N N0) - inject_Z (Z.of_N F) * c
                              + (inject_Z (Z.of_N (pn5_block_count b d K N0 F))
                                 / inject_Z (Z.of_N N0) - c)))
                  (Qabs (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F))
                   / inject_Z (Z.of_N N0) - inject_Z (Z.of_N F) * c)
                   + Qabs (inject_Z (Z.of_N (pn5_block_count b d K N0 F))
                   / inject_Z (Z.of_N N0) - c))) by apply Qabs_triangle_S.
    hyp_Qle Htri Htri'.
    assert (H : (Qabs (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F)))
                  / inject_Z (Z.of_N N0) - inject_Z (Z.of_N (N.succ F)) * c)
                <= inject_Z (Z.of_N (N.succ F)) * eta)%Q).
    { assert (Hr0 : ((inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F))))
                  / inject_Z (Z.of_N N0)
                  == inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F))
                     / inject_Z (Z.of_N N0)
                     + inject_Z (Z.of_N (pn5_block_count b d K F N0))
                     / inject_Z (Z.of_N N0))%Q).
      { rewrite Es. unfold Qdiv. setoid_rewrite Hz1'. rewrite Qmult_plus_distr_l. reflexivity. }
      pose proof (proj1 (Qabs_Qle_condition _ _) Pi') as [Pia Pib].
      pose proof (proj1 (Qabs_Qle_condition _ _) HfB') as [Hfa Hfb].
      apply (proj2 (Qabs_Qle_condition _ _)).
      split; (setoid_rewrite Hr0; setoid_rewrite Hz2'; lra).
    }
    goal_QleS_from H.
Defined.

(* Block-frequency carrier: every fixed-length block B is observed with      *)
(* frequency converging to b^(-L) at the explicit threshold bfm_mod L eta.   *)

Record BlockFreqModulus (b : N) (d : N -> N) : Set := mkBlockFreqModulus {
  bfm_mod : N -> Q -> N;
  bfm_mod_pos : forall (L : N) (eta : Q), QltS 0 eta -> NleS 1%N (bfm_mod L eta);
  bfm_freq : forall (L : N) (eta : Q) (N0 : N), NleS 1%N L -> QltS 0 eta ->
    NleS (bfm_mod L eta) N0 -> forall (B : N), NltS B (N.pow b L) ->
    QleS (Qabs (inject_Z (Z.of_N (pn5_block_count b d L B N0)) / inject_Z (Z.of_N N0)
                - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)) eta
}.

(* Orbit-equidistribution carrier: the depth-K torus readings of the shift   *)
(* orbit equidistribute, with an explicit depth placement oem_depth and an   *)
(* explicit per-depth threshold oem_mod.  The coupling 2 * b^(-K) <= eps is  *)
(* the grid-resolution requirement of the reading depth.                     *)

Record OrbitEquidistModulus (b : N) (d : N -> N) : Set := mkOrbitEquidistModulus {
  oem_depth : Q -> N;
  oem_depth_pos : forall eps : Q, NleS 1%N (oem_depth eps);
  oem_depth_ok : forall eps : Q, QltS 0 eps ->
    QleS (2 * qpowb_neg b (oem_depth eps)) eps;
  oem_mod : N -> Q -> N;
  oem_mod_pos : forall (K : N) (eps : Q), QltS 0 eps ->
    QleS (2 * qpowb_neg b K) eps -> NleS 1%N (oem_mod K eps);
  oem_disc : forall (K : N) (eps : Q) (N0 : N) (t : Q), NleS 1%N K -> QltS 0 eps ->
    NleS (oem_mod K eps) N0 -> QleS (2 * qpowb_neg b K) eps ->
    QleS 0 t -> QleS t 1 ->
    QleS (Qabs (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                / inject_Z (Z.of_N N0) - t)) eps
}.

(* ------------------------------------------------------------------------- *)
(* 9. Bridge one: block frequencies imply orbit equidistribution             *)
(* ------------------------------------------------------------------------- *)

Theorem bfm_to_oem : forall (b : N) (d : N -> N), NleS 2%N b ->
  (forall j : N, NltS (d j) b) -> BlockFreqModulus b d -> OrbitEquidistModulus b d.
Proof.
  intros b d Hb Hd BF.
  assert (Pb2 : (2 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  pose proof (NleS_trans 1%N 2%N b nle_1_2 Hb) as Hb1.
  refine (mkOrbitEquidistModulus b d
    (fun eps => N.pos (Pos.size (Qden ((1 # 2) * eps)))) _ _
    (fun K eps => bfm_mod b d BF K
       ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))) _ _).
  - intro eps. exact (Npos_size_ge1 (Qden ((1 # 2) * eps))).
  - intros eps Heps.
    hyp_Qlt Heps Pep.
    assert (H12 : QltS 0 ((1 # 2) * eps)).
    { assert (H0 : (0 * eps < (1 # 2) * eps)%Q).
      { apply Qmult_lt_compat_r; [exact Pep | unfold Qlt; cbn [Qnum Qden]; lia]. }
      rewrite Qmult_0_l in H0. goal_QltS_from H0. }
    pose proof (qpowb_neg_size_lt b ((1 # 2) * eps) Hb H12) as Hcap. hyp_Qlt Hcap Pcap.
    assert (H : (2 * qpowb_neg b (N.pos (Pos.size (Qden ((1 # 2) * eps)))) <= eps)%Q) by lra.
    goal_QleS_from H.
  - intros K eps Heps Hcoup.
    hyp_Qle Hcoup Pcoup.
    assert (Pbq : (0 < inject_Z (Z.of_N b))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    pose proof (qpowb_neg_pos b K Hb1) as Hqk. hyp_Qlt Hqk Pqk.
    assert (Htol : (0 < (eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))%Q).
    { assert (Hnum : (0 < eps - qpowb_neg b K)%Q) by lra.
      assert (Pp : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) K))
        by (apply Qpow_N_pos; goal_QltS_from Pbq).
      hyp_Qlt Pp Pp'.
      assert (Hden : (0 < Qpow_N (inject_Z (Z.of_N b)) K + 1)%Q) by lra.
      apply (Qlt_shift_div_l 0%Q (eps - qpowb_neg b K)
               (Qpow_N (inject_Z (Z.of_N b)) K + 1)).
      - exact Hden.
      - rewrite Qmult_0_l. exact Hnum. }
    apply (bfm_mod_pos b d BF K
             ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))).
    goal_QltS_from Htol.
  - intros K eps N0 t HK Heps HN0 Hcoup Ht0 Ht1.
    assert (Pbq : (0 < inject_Z (Z.of_N b))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    hyp_Qle Hcoup Pcoup.
    hyp_Qle Ht0 Pt0.
    pose proof (qpowb_neg_pos b K Hb1) as Hqk. hyp_Qlt Hqk Pqk.
    assert (Htol0 : (0 < (eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))%Q).
    { assert (Hnum : (0 < eps - qpowb_neg b K)%Q) by lra.
      assert (Pp : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) K))
        by (apply Qpow_N_pos; goal_QltS_from Pbq).
      hyp_Qlt Pp Pp'.
      assert (Hden : (0 < Qpow_N (inject_Z (Z.of_N b)) K + 1)%Q) by lra.
      apply (Qlt_shift_div_l 0%Q (eps - qpowb_neg b K)
               (Qpow_N (inject_Z (Z.of_N b)) K + 1)).
      - exact Hden.
      - rewrite Qmult_0_l. exact Hnum. }
    assert (Htolc : QltS 0 ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
      by (goal_QltS_from Htol0).
    assert (HN01 : NleS 1%N N0).
    { apply (NleS_trans 1%N (bfm_mod b d BF K
              ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))) N0).
      - apply (bfm_mod_pos b d BF K
              ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))).
        exact Htolc.
      - exact HN0. }
    pose proof (qpowN_inj_npow b K) as Hpk. hyp_QeqS Hpk Ppk.
    assert (PpkS : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) K))
      by (apply Qpow_N_pos; goal_QltS_from Pbq).
    hyp_Qlt PpkS PpK.
    destruct (Qeq_bool t 1) eqn:Et1.
    + apply Qeq_bool_iff in Et1.
      assert (Hall : forall j : N, BoolEq (Qle_bool t (dwin b d j K)) false).
      { intro j. pose proof (dwin_lt1 b d Hd Hb1 j K) as Hlt1.
        assert (Hbeq : Qle_bool t (dwin b d j K) = Qle_bool 1 (dwin b d j K))
          by (apply (Qleb_comp t 1 Et1 (dwin b d j K)); reflexivity).
        rewrite Hbeq. exact (QltS_leb_false _ _ Hlt1). }
      pose proof (count_lt_full (fun n => dwin b d n K) N0 t Hall) as Hfull.
      hyp_NeqS Hfull Efull.
      assert (Hnz : ~ inject_Z (Z.of_N N0) == 0).
      { apply Qnot_eq_sym. apply Qlt_not_eq.
        unfold Qlt, inject_Z. cbn [Qnum Qden].
        pose proof (proj1 (N2Z.inj_le 1%N N0) (NleS_leb_le _ _ HN01)) as Pz. lia. }
      assert (Hdiv : (inject_Z (Z.of_N N0) / inject_Z (Z.of_N N0) == 1)%Q).
      { unfold Qdiv. apply Qmult_inv_r. exact Hnz. }
      assert (Habs1 : (Qabs (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                  / inject_Z (Z.of_N N0) - t) <= eps)%Q).
      { apply (proj2 (Qabs_Qle_condition _ _)).
        split; (rewrite Efull; setoid_rewrite Et1; setoid_rewrite Hdiv; lra). }
      goal_QleS_from Habs1.
    + assert (Htlt : (t < 1)%Q).
      { destruct (Qlt_le_dec t 1) as [Hc | Hc]; [exact Hc |].
        exfalso.
        hyp_Qle Ht1 Ht1'.
        assert (Htb : Qeq_bool t 1 = true) by (apply Qeq_bool_iff; lra).
        rewrite Htb in Et1. discriminate Et1. }
      assert (Pzq : (0 <= inject_Z (Z.of_N b))%Q)
        by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
      assert (Pz0 : QleS 0 (inject_Z (Z.of_N b))).
      { goal_QleS_from Pzq. }
      assert (Htp : (0 <= t * Qpow_N (inject_Z (Z.of_N b)) K)%Q).
      { assert (Ht2 : (0 * Qpow_N (inject_Z (Z.of_N b)) K
                     <= t * Qpow_N (inject_Z (Z.of_N b)) K)%Q).
        { apply Qmult_le_compat_r; [exact Pt0 |].
          pose proof (Qpow_N_nonneg (inject_Z (Z.of_N b)) K Pz0) as Hq. hyp_Qle Hq Hq'. exact Hq'. }
        rewrite Qmult_0_l in Ht2. exact Ht2. }
      pose proof (Qfloor_le (t * Qpow_N (inject_Z (Z.of_N b)) K)) as Pfl.
      pose proof (Qlt_floor (t * Qpow_N (inject_Z (Z.of_N b)) K)) as PfH.
      assert (PFz0 : (0 <= Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))%Z).
      { destruct (Z_lt_le_dec (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K)) 0%Z)
          as [Hn | Hp]; [| exact Hp].
        exfalso.
        assert (Hz1 : inject_Z (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K) + 1) <= 0).
        { assert (Hz0 : ((Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K) + 1) <= 0)%Z) by lia.
          rewrite Zle_Qle in Hz0. exact Hz0. }
        assert (Hneg : (t * Qpow_N (inject_Z (Z.of_N b)) K < 0)%Q)
          by (apply (Qlt_le_trans _ _ 0 PfH Hz1)).
        exact (Qlt_irrefl 0 (Qle_lt_trans _ _ 0 Htp Hneg)). }
      assert (Htz : (t * Qpow_N (inject_Z (Z.of_N b)) K
                   < Qpow_N (inject_Z (Z.of_N b)) K)%Q).
      { assert (H0 : (t * Qpow_N (inject_Z (Z.of_N b)) K
                    < 1 * Qpow_N (inject_Z (Z.of_N b)) K)%Q).
        { apply Qmult_lt_compat_r; [exact PpK | exact Htlt]. }
        rewrite Qmult_1_l in H0. exact H0. }
      assert (HFz : (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K)
                   < Z.of_N (N.pow b K))%Z).
      { pose proof Htz as Htzp. pose proof Pfl as Pflp.
        assert (Hq : (inject_Z (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))
                    < inject_Z (Z.of_N (N.pow b K)))%Q).
        { apply (Qle_lt_trans _ (t * Qpow_N (inject_Z (Z.of_N b)) K)).
          - exact Pflp.
          - rewrite <- Ppk. exact Htzp. }
        rewrite <- (Zlt_Qlt (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))
                     (Z.of_N (N.pow b K))) in Hq.
        exact Hq. }
      assert (HFb : (Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))
                   < N.pow b K)%N).
      { apply (proj2 (N2Z.inj_lt (Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K)))
                                 (N.pow b K))).
        assert (HZFN : (Z.of_N (Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K)))
                      = Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))%Z)
          by lia.
        rewrite HZFN. exact HFz. }
      assert (EFz : inject_Z (Z.of_N (Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))))
                  == inject_Z (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))).
      { assert (Hz : (Z.of_N (Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K)))
                    = Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))%Z) by lia.
        rewrite Hz. reflexivity. }
      assert (EFzS : inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K)))))
                   == inject_Z (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K) + 1)%Z).
      { assert (H1 : (Z.of_N (N.succ (Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))))
                    = (Z.of_N (Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K)))) + 1)%Z)
          by (rewrite N2Z.inj_succ; reflexivity).
        assert (Hz : (Z.of_N (Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K)))
                    = Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))%Z) by lia.
        rewrite H1, Hz. reflexivity. }
      set (F := Z.to_N (Qfloor (t * Qpow_N (inject_Z (Z.of_N b)) K))) in *.
      assert (PFlo : (inject_Z (Z.of_N F) / Qpow_N (inject_Z (Z.of_N b)) K <= t)%Q).
      { apply (Qle_shift_div_r (inject_Z (Z.of_N F))
                 (Qpow_N (inject_Z (Z.of_N b)) K) t).
        - exact PpK.
        - rewrite EFz. exact Pfl. }
      assert (PFhi : (t < inject_Z (Z.of_N (N.succ F))
                            / Qpow_N (inject_Z (Z.of_N b)) K)%Q).
      { apply (Qlt_shift_div_l t (inject_Z (Z.of_N (N.succ F)))
                 (Qpow_N (inject_Z (Z.of_N b)) K)).
        - exact PpK.
        - rewrite EFzS. exact PfH. }
      pose proof (count_lt_peano (fun n => dwin b d n K) N0
                  (inject_Z (Z.of_N (N.succ F)) / Qpow_N (inject_Z (Z.of_N b)) K)) as Hp1.
      hyp_NeqS Hp1 Echi1.
      pose proof (block_count_cum b d K N0 (N.succ F)) as Hc1. hyp_NeqS Hc1 Echi2.
      assert (Hchi : NeqS (count_lt (fun n => dwin b d n K) N0
                            (inject_Z (Z.of_N (N.succ F)) / Qpow_N (inject_Z (Z.of_N b)) K))
                     (pn5_block_count_sum b d K N0 (N.succ F))).
      { rewrite Echi1, <- Echi2. apply peano_count_ext. intros j _.
        exact (dwin_grid_lt b d Hb1 K j (N.succ F)). }
      pose proof (count_lt_peano (fun n => dwin b d n K) N0
                  (inject_Z (Z.of_N F) / Qpow_N (inject_Z (Z.of_N b)) K)) as Hp2.
      hyp_NeqS Hp2 Eclo1.
      pose proof (block_count_cum b d K N0 F) as Hc2. hyp_NeqS Hc2 Eclo2.
      assert (Hclo : NeqS (count_lt (fun n => dwin b d n K) N0
                            (inject_Z (Z.of_N F) / Qpow_N (inject_Z (Z.of_N b)) K))
                     (pn5_block_count_sum b d K N0 F)).
      { rewrite Eclo1, <- Eclo2. apply peano_count_ext. intros j _.
        exact (dwin_grid_lt b d Hb1 K j F). }
      assert (Hdev : forall Bx : N, NltS Bx (N.succ F) ->
        QleS (Qabs (inject_Z (Z.of_N (pn5_block_count b d K Bx N0)) / inject_Z (Z.of_N N0)
                    - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) K))
             ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))).
      { intros Bx HBx. hyp_Nlt HBx PBx.
        assert (HBpow : NltS Bx (N.pow b K)) by (apply (nlt_of_lt Bx (N.pow b K)); lia).
        exact (bfm_freq b d BF K ((eps - qpowb_neg b K)
                / (Qpow_N (inject_Z (Z.of_N b)) K + 1)) N0 HK Htolc HN0 Bx HBpow). }
      pose proof (block_count_sum_dev b d K N0 (N.succ F)
                  ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) K)
                  ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                  HN01 Hdev) as Hsum1. hyp_Qle Hsum1 Hsum1'.
      assert (HdevF : forall Bx : N, NltS Bx F ->
        QleS (Qabs (inject_Z (Z.of_N (pn5_block_count b d K Bx N0)) / inject_Z (Z.of_N N0)
                    - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) K))
             ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))).
      { intros Bx HBx. apply Hdev.
        exact (NltS_trans Bx F (N.succ F) HBx (NltS_succ_diag F)). }
      pose proof (block_count_sum_dev b d K N0 F
                  ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) K)
                  ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                  HN01 HdevF) as Hsum2. hyp_Qle Hsum2 Hsum2'.
      assert (HloS : QleS (inject_Z (Z.of_N F) / Qpow_N (inject_Z (Z.of_N b)) K) t)
        by (goal_QleS_from PFlo).
      pose proof (count_lt_mono (fun n => dwin b d n K) N0
                  (inject_Z (Z.of_N F) / Qpow_N (inject_Z (Z.of_N b)) K) t HloS) as Pm1.
      hyp_Nle Pm1 Pm1'.
      pose proof (Qlt_le_weak t (inject_Z (Z.of_N (N.succ F))
                 / Qpow_N (inject_Z (Z.of_N b)) K) PFhi) as Hwk.
      assert (HtS : QleS t (inject_Z (Z.of_N (N.succ F))
                                  / Qpow_N (inject_Z (Z.of_N b)) K))
        by (goal_QleS_from Hwk).
      pose proof (count_lt_mono (fun n => dwin b d n K) N0 t
                  (inject_Z (Z.of_N (N.succ F)) / Qpow_N (inject_Z (Z.of_N b)) K) HtS) as Pm2.
      hyp_Nle Pm2 Pm2'.
      hyp_NeqS Hchi EchiF. hyp_NeqS Hclo EcloF.
      rewrite EchiF in Pm2'. rewrite EcloF in Pm1'.
      pose proof (qdiv_mono_inj (count_lt (fun n => dwin b d n K) N0 t)
                  (pn5_block_count_sum b d K N0 (N.succ F)) N0 HN01
                  (nleS_of_le _ _ Pm2')) as Hub1.
      pose proof (qdiv_mono_inj (pn5_block_count_sum b d K N0 F)
                  (count_lt (fun n => dwin b d n K) N0 t) N0 HN01
                  (nleS_of_le _ _ Pm1')) as Hlo1.
      assert (Hsft : (0 <= inject_Z (Z.of_N (N.succ F))
                     * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))%Q).
      { apply qmul_nonneg.
        - unfold Qle, inject_Z. cbn [Qnum Qden]. lia.
        - exact (Qlt_le_weak 0%Q _ Htol0). }
      assert (HsftS : QleS 0 (inject_Z (Z.of_N (N.succ F))
                     * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))
        by (goal_QleS_from Hsft).
      destruct (Qabs_le_cases (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F)))
                               / inject_Z (Z.of_N N0)
                               - inject_Z (Z.of_N (N.succ F))
                                 * ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) K))
                              (inject_Z (Z.of_N (N.succ F))
                               * ((eps - qpowb_neg b K)
                                  / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                              HsftS Hsum1) as [Hs1lo Hs1hi].
      hyp_Qle Hs1hi Hs1hi'.
      assert (Hsft2 : (0 <= inject_Z (Z.of_N F)
                     * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))%Q).
      { apply qmul_nonneg.
        - unfold Qle, inject_Z. cbn [Qnum Qden]. lia.
        - exact (Qlt_le_weak 0%Q _ Htol0). }
      assert (Hsft2S : QleS 0 (inject_Z (Z.of_N F)
                     * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))
        by (goal_QleS_from Hsft2).
      destruct (Qabs_le_cases (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F))
                               / inject_Z (Z.of_N N0)
                               - inject_Z (Z.of_N F)
                                 * ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) K))
                              (inject_Z (Z.of_N F)
                               * ((eps - qpowb_neg b K)
                                  / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                              Hsft2S Hsum2) as [Hs2lo Hs2hi].
      hyp_Qle Hs2lo Hs2lo'.
      assert (HSF : (inject_Z (Z.of_N (N.succ F)) <= Qpow_N (inject_Z (Z.of_N b)) K)%Q).
      { pose proof HFb as HFbp.
        assert (Hn : (N.succ F <= N.pow b K)%N) by lia.
        pose proof (qle_of_nle (N.succ F) (N.pow b K) (nleS_of_le (N.succ F) (N.pow b K) Hn)) as Pq.
        rewrite <- Ppk in Pq. exact Pq. }
      assert (Hsftol3 : (inject_Z (Z.of_N (N.succ F))
                         * ((eps - qpowb_neg b K)
                            / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                      <= Qpow_N (inject_Z (Z.of_N b)) K
                         * ((eps - qpowb_neg b K)
                            / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))%Q).
      { apply Qmult_le_compat_r; [exact HSF | exact (Qlt_le_weak 0%Q _ Htol0)]. }
      assert (Ec : ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) K == qpowb_neg b K)%Q)
        by reflexivity.
      assert (Ecc2 : (inject_Z (Z.of_N F) / Qpow_N (inject_Z (Z.of_N b)) K
                    == inject_Z (Z.of_N F) * qpowb_neg b K)%Q)
        by (unfold qpowb_neg, Qdiv; ring).
      assert (Ecc3 : (inject_Z (Z.of_N (N.succ F)) / Qpow_N (inject_Z (Z.of_N b)) K
                    == inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K)%Q)
        by (unfold qpowb_neg, Qdiv; ring).
      rewrite Ec in Hs1hi', Hs2lo'.
      rewrite Ecc2 in PFlo. rewrite Ecc3 in PFhi.
      assert (Hsfdec : (inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K
                     == inject_Z (Z.of_N F) * qpowb_neg b K + qpowb_neg b K)%Q).
      { pose proof (injZ_succN F) as HzF. hyp_QeqS HzF HzF'.
        rewrite HzF'. ring. }
      (* Molecular order facts for the Hup/Hlo3 brackets: q' <= eps,
         tolerance positivity, and the shared bound Nk * W + q' <= eps
         for every Nk <= X, where W = (eps - q') / (X + 1). *)
      assert (Sq0 : (0 <= qpowb_neg b K)%Q) by (exact (Qlt_le_weak 0%Q _ Pqk)).
      assert (Hqeps : (qpowb_neg b K <= eps)%Q).
      { assert (E2q : (2 * qpowb_neg b K == qpowb_neg b K + qpowb_neg b K)%Q) by ring.
        rewrite E2q in Pcoup.
        pose proof (proj2 (Qplus_le_r 0%Q (qpowb_neg b K) (qpowb_neg b K)) Sq0) as Hq2.
        rewrite Qplus_0_r in Hq2.
        exact (Qle_trans (qpowb_neg b K) (qpowb_neg b K + qpowb_neg b K) eps Hq2 Pcoup). }
      assert (HW0 : (0 <= eps - qpowb_neg b K)%Q).
      { assert (Ez0 : (0 == qpowb_neg b K - qpowb_neg b K)%Q) by ring.
        rewrite Ez0.
        exact (proj2 (Qplus_le_l (qpowb_neg b K) eps (- qpowb_neg b K)) Hqeps). }
      assert (HXle1 : (Qpow_N (inject_Z (Z.of_N b)) K
                     <= Qpow_N (inject_Z (Z.of_N b)) K + 1)%Q).
      { assert (H01 : (0 <= 1)%Q) by (unfold Qle; cbn [Qnum Qden]; lia).
        pose proof (proj2 (Qplus_le_l 0%Q 1%Q (Qpow_N (inject_Z (Z.of_N b)) K)) H01) as Hx0.
        assert (Ex0 : (0 + Qpow_N (inject_Z (Z.of_N b)) K
                    == Qpow_N (inject_Z (Z.of_N b)) K)%Q) by ring.
        assert (Ex1 : (1 + Qpow_N (inject_Z (Z.of_N b)) K
                    == Qpow_N (inject_Z (Z.of_N b)) K + 1)%Q) by ring.
        rewrite Ex0, Ex1 in Hx0. exact Hx0. }
      assert (HXp1 : (0 < Qpow_N (inject_Z (Z.of_N b)) K + 1)%Q)
        by (exact (Qlt_le_trans 0%Q _ _ PpK HXle1)).
      assert (HWpos : (0 <= (eps - qpowb_neg b K)
                         / (Qpow_N (inject_Z (Z.of_N b)) K + 1))%Q).
      { apply (Qle_shift_div_l 0%Q (eps - qpowb_neg b K)
                 (Qpow_N (inject_Z (Z.of_N b)) K + 1)).
        - exact HXp1.
        - rewrite Qmult_0_l. exact HW0. }
      assert (HcX : (Qpow_N (inject_Z (Z.of_N b)) K
                   * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                   <= eps - qpowb_neg b K)%Q).
      { assert (ExX : (Qpow_N (inject_Z (Z.of_N b)) K
                    * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                    == Qpow_N (inject_Z (Z.of_N b)) K * (eps - qpowb_neg b K)
                     / (Qpow_N (inject_Z (Z.of_N b)) K + 1))%Q) by (unfold Qdiv; ring).
        rewrite ExX.
        apply (Qle_shift_div_r (Qpow_N (inject_Z (Z.of_N b)) K * (eps - qpowb_neg b K))
                 (Qpow_N (inject_Z (Z.of_N b)) K + 1) (eps - qpowb_neg b K)).
        - exact HXp1.
        - pose proof (Qmult_le_compat_r (Qpow_N (inject_Z (Z.of_N b)) K)
                        (Qpow_N (inject_Z (Z.of_N b)) K + 1) (eps - qpowb_neg b K)
                        HXle1 HW0) as Hxm.
          assert (Ecm : ((Qpow_N (inject_Z (Z.of_N b)) K + 1) * (eps - qpowb_neg b K)
                      == (eps - qpowb_neg b K) * (Qpow_N (inject_Z (Z.of_N b)) K + 1))%Q)
            by ring.
          rewrite Ecm in Hxm. exact Hxm. }
      assert (Htolbd : forall Nk : N, (inject_Z (Z.of_N Nk)
                                   <= Qpow_N (inject_Z (Z.of_N b)) K)%Q ->
        (inject_Z (Z.of_N Nk) * ((eps - qpowb_neg b K)
           / (Qpow_N (inject_Z (Z.of_N b)) K + 1)) + qpowb_neg b K <= eps)%Q).
      { intros Nk HNk.
        apply (Qle_trans (inject_Z (Z.of_N Nk)
                 * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                 + qpowb_neg b K)
                ((eps - qpowb_neg b K) + qpowb_neg b K) eps).
        - apply (proj2 (Qplus_le_l (inject_Z (Z.of_N Nk)
                            * ((eps - qpowb_neg b K)
                               / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                          (eps - qpowb_neg b K) (qpowb_neg b K))).
          apply (Qle_trans (inject_Z (Z.of_N Nk)
                   * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                  (Qpow_N (inject_Z (Z.of_N b)) K
                   * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                  (eps - qpowb_neg b K)).
          + apply (Qmult_le_compat_r _ _ _ HNk HWpos).
          + exact HcX.
        - assert (Eps0 : ((eps - qpowb_neg b K) + qpowb_neg b K == eps)%Q) by ring.
          rewrite Eps0. apply Qle_refl. }
      assert (FSle : (inject_Z (Z.of_N F) <= Qpow_N (inject_Z (Z.of_N b)) K)%Q).
      { pose proof (qle_of_nle F (N.pow b K)
              (NltS_leS F (N.pow b K) (nlt_of_lt F (N.pow b K) HFb))) as HqF.
        rewrite <- Ppk in HqF. exact HqF. }
      assert (Hup : (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                   / inject_Z (Z.of_N N0) - t <= eps)%Q).
      { apply (Qle_trans (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
               / inject_Z (Z.of_N N0) - t)
              (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F)))
               / inject_Z (Z.of_N N0) - t) eps).
        - apply (proj2 (Qplus_le_l (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                            / inject_Z (Z.of_N N0))
                           (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F)))
                            / inject_Z (Z.of_N N0)) (- t))). exact Hub1.
        - apply (Qle_trans (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F)))
                 / inject_Z (Z.of_N N0) - t)
                (inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K
                 + inject_Z (Z.of_N (N.succ F))
                   * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                 - t) eps).
          + pose proof (proj2 (Qplus_le_r (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F)))
                                   / inject_Z (Z.of_N N0)
                                   - inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K)
                                  (inject_Z (Z.of_N (N.succ F))
                                   * ((eps - qpowb_neg b K)
                                      / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                                  (inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K))
                         Hs1hi') as Hs1s.
            assert (Ea1 : (inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K
                       + (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F)))
                          / inject_Z (Z.of_N N0)
                          - inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K)
                       == inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F)))
                        / inject_Z (Z.of_N N0))%Q) by ring.
            rewrite Ea1 in Hs1s.
            apply (proj2 (Qplus_le_l (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 (N.succ F)))
                              / inject_Z (Z.of_N N0))
                             (inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K
                              + inject_Z (Z.of_N (N.succ F))
                                * ((eps - qpowb_neg b K)
                                   / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                             (- t))). exact Hs1s.
          + apply (Qle_trans (inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K
                   + inject_Z (Z.of_N (N.succ F))
                     * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                   - t)
                  (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                    * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                  eps).
            * rewrite Hsfdec.
              apply (Qle_trans ((inject_Z (Z.of_N F) * qpowb_neg b K + qpowb_neg b K)
                         + inject_Z (Z.of_N (N.succ F))
                         * ((eps - qpowb_neg b K)
                            / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                         - t)
                        ((inject_Z (Z.of_N F) * qpowb_neg b K - t)
                         + (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                             * ((eps - qpowb_neg b K)
                                / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))
                        (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                          * ((eps - qpowb_neg b K)
                             / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))).
              -- assert (Eb1 : ((inject_Z (Z.of_N F) * qpowb_neg b K + qpowb_neg b K)
                          + inject_Z (Z.of_N (N.succ F))
                          * ((eps - qpowb_neg b K)
                             / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                          - t
                          == (inject_Z (Z.of_N F) * qpowb_neg b K - t)
                          + (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                              * ((eps - qpowb_neg b K)
                                 / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))%Q) by ring.
                 rewrite Eb1. apply Qle_refl.
              -- apply (Qle_trans ((inject_Z (Z.of_N F) * qpowb_neg b K - t)
                        + (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                            * ((eps - qpowb_neg b K)
                               / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))
                       (0 + (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                           * ((eps - qpowb_neg b K)
                              / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))
                       (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                         * ((eps - qpowb_neg b K)
                            / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))).
                 ++ pose proof (proj2 (Qplus_le_l (inject_Z (Z.of_N F) * qpowb_neg b K) t
                              (- t)) PFlo) as Hfl0.
                    assert (Et0 : (t + - t == 0)%Q) by ring. rewrite Et0 in Hfl0.
                    apply (proj2 (Qplus_le_l (inject_Z (Z.of_N F) * qpowb_neg b K + - t)
                              0%Q
                              (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                                * ((eps - qpowb_neg b K)
                                   / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))).
                    exact Hfl0.
                 ++ assert (El0 : (0 + (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                              * ((eps - qpowb_neg b K)
                                 / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                          == qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                              * ((eps - qpowb_neg b K)
                                 / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))%Q) by ring.
                    rewrite El0. apply Qle_refl.
            * assert (Eqc : (qpowb_neg b K + inject_Z (Z.of_N (N.succ F))
                          * ((eps - qpowb_neg b K)
                             / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                          == inject_Z (Z.of_N (N.succ F))
                          * ((eps - qpowb_neg b K)
                             / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                          + qpowb_neg b K)%Q) by ring.
              rewrite Eqc. apply (Htolbd (N.succ F) HSF). }
      assert (Hftol : (inject_Z (Z.of_N F)
                       * ((eps - qpowb_neg b K)
                          / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                    <= inject_Z (Z.of_N (N.succ F))
                       * ((eps - qpowb_neg b K)
                          / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))%Q).
      { apply Qmult_le_compat_r.
        - pose proof (NltS_leS F (N.succ F) (NltS_succ_diag F)) as Hfs.
          exact (qle_of_nle F (N.succ F) Hfs).
        - exact (Qlt_le_weak 0%Q _ Htol0). }
      assert (Hs2ge : (inject_Z (Z.of_N F) * qpowb_neg b K
                    - inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                        / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                    <= inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F))
                     / inject_Z (Z.of_N N0))%Q).
      { pose proof (proj2 (Qplus_le_r
              (- (inject_Z (Z.of_N F)
                  * ((eps - qpowb_neg b K) / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))
              (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F)) / inject_Z (Z.of_N N0)
               - inject_Z (Z.of_N F) * qpowb_neg b K)
              (inject_Z (Z.of_N F) * qpowb_neg b K)) Hs2lo') as Hx2.
        assert (Ea3 : (inject_Z (Z.of_N F) * qpowb_neg b K
                    + (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F))
                       / inject_Z (Z.of_N N0)
                       - inject_Z (Z.of_N F) * qpowb_neg b K)
                    == inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F))
                     / inject_Z (Z.of_N N0))%Q) by ring.
        rewrite Ea3 in Hx2.
        assert (Eb3 : (inject_Z (Z.of_N F) * qpowb_neg b K
                    - inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                        / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                    == inject_Z (Z.of_N F) * qpowb_neg b K
                     + - (inject_Z (Z.of_N F)
                          * ((eps - qpowb_neg b K)
                             / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))%Q) by ring.
        rewrite Eb3. exact Hx2. }
      assert (HFlU : (inject_Z (Z.of_N F) * qpowb_neg b K
                   <= inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                     / inject_Z (Z.of_N N0)
                   + inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                       / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))%Q).
      { apply (Qle_trans (inject_Z (Z.of_N F) * qpowb_neg b K)
              (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F)) / inject_Z (Z.of_N N0)
               + inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                   / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
              (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
               / inject_Z (Z.of_N N0)
               + inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                   / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))).
        - assert (Efl2 : (inject_Z (Z.of_N F) * qpowb_neg b K
                       == (inject_Z (Z.of_N F) * qpowb_neg b K
                           + - (inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                               / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))
                          + inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                              / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))%Q) by ring.
          rewrite Efl2.
          apply (proj2 (Qplus_le_l (inject_Z (Z.of_N F) * qpowb_neg b K
                             + - (inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                                 / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))
                            (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F))
                             / inject_Z (Z.of_N N0))
                            (inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                                / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))). exact Hs2ge.
        - apply (proj2 (Qplus_le_l (inject_Z (Z.of_N (pn5_block_count_sum b d K N0 F))
                            / inject_Z (Z.of_N N0))
                           (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                            / inject_Z (Z.of_N N0))
                           (inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                               / (Qpow_N (inject_Z (Z.of_N b)) K + 1))))). exact Hlo1. }
      assert (Hlo3 : (t - inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                    / inject_Z (Z.of_N N0) <= eps)%Q).
      { apply (Qle_trans (t - inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
               / inject_Z (Z.of_N N0))
              (inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K
               - inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
               / inject_Z (Z.of_N N0)) eps).
        - apply (proj2 (Qplus_le_l t (inject_Z (Z.of_N (N.succ F)) * qpowb_neg b K)
                           (- (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                              / inject_Z (Z.of_N N0))))).
          apply (Qlt_le_weak _ _ PFhi).
        - rewrite Hsfdec.
          apply (Qle_trans ((inject_Z (Z.of_N F) * qpowb_neg b K + qpowb_neg b K)
                     - inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                     / inject_Z (Z.of_N N0))
                    (qpowb_neg b K + inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                         / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                    eps).
          + assert (Esw2 : ((inject_Z (Z.of_N F) * qpowb_neg b K + qpowb_neg b K)
                       - inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                       / inject_Z (Z.of_N N0)
                       == qpowb_neg b K + (inject_Z (Z.of_N F) * qpowb_neg b K
                            - inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                            / inject_Z (Z.of_N N0)))%Q) by ring.
            rewrite Esw2.
            apply (proj2 (Qplus_le_r (inject_Z (Z.of_N F) * qpowb_neg b K
                              - inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                              / inject_Z (Z.of_N N0))
                             (inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                                 / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                             (qpowb_neg b K))).
            assert (Eo2 : (inject_Z (Z.of_N F) * qpowb_neg b K
                        - inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                        / inject_Z (Z.of_N N0)
                        == inject_Z (Z.of_N F) * qpowb_neg b K
                         + - (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                              / inject_Z (Z.of_N N0)))%Q) by ring.
            rewrite Eo2.
            assert (Etg : (inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                        / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                     == (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                         / inject_Z (Z.of_N N0)
                         + inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                             / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                      + - (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                           / inject_Z (Z.of_N N0)))%Q) by ring.
            rewrite Etg.
            apply (proj2 (Qplus_le_l (inject_Z (Z.of_N F) * qpowb_neg b K)
                      (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                       / inject_Z (Z.of_N N0)
                       + inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                           / (Qpow_N (inject_Z (Z.of_N b)) K + 1)))
                      (- (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                          / inject_Z (Z.of_N N0))))). exact HFlU.
          + assert (Eqc2 : (qpowb_neg b K + inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                         / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                      == inject_Z (Z.of_N F) * ((eps - qpowb_neg b K)
                          / (Qpow_N (inject_Z (Z.of_N b)) K + 1))
                      + qpowb_neg b K)%Q) by ring.
            rewrite Eqc2. apply (Htolbd F FSle). }
      assert (Hlo3' : (- eps <= inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                        / inject_Z (Z.of_N N0) - t)%Q).
      { assert (Eo3 : (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                    / inject_Z (Z.of_N N0) - t
                    == - (t - inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                          / inject_Z (Z.of_N N0)))%Q) by ring.
        rewrite Eo3. apply (Qopp_le_compat _ _ Hlo3). }
      assert (Hdv : (Qabs (inject_Z (Z.of_N (count_lt (fun n => dwin b d n K) N0 t))
                     / inject_Z (Z.of_N N0) - t) <= eps)%Q)
        by (apply (proj2 (Qabs_Qle_condition _ _)); split; [exact Hlo3' | exact Hup]).
      goal_QleS_from Hdv.
Defined.

(* ------------------------------------------------------------------------- *)
(* 10. Bridge two: orbit equidistribution implies block frequencies          *)
(* ------------------------------------------------------------------------- *)

Theorem oem_to_bfm : forall (b : N) (d : N -> N), NleS 1%N b ->
  (forall j : N, NltS (d j) b) -> OrbitEquidistModulus b d -> BlockFreqModulus b d.
Proof.
  intros b d Hb Hd OE.
  hyp_Nle Hb Pb1.
  refine (mkBlockFreqModulus b d
    (fun L eta => oem_mod b d OE
       (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta))) ((1 # 2) * eta)) _ _).
  - intros L eta He. hyp_Qlt He Pet. apply (oem_mod_pos b d OE).
    assert (H0 : (0 * eta < (1 # 2) * eta)%Q).
    { apply Qmult_lt_compat_r; [exact Pet | unfold Qlt; cbn [Qnum Qden]; lia]. }
    rewrite Qmult_0_l in H0. goal_QltS_from H0.
    assert (HepS : QltS 0 ((1 # 2) * eta)).
    { assert (H02 : (0 * eta < (1 # 2) * eta)%Q).
      { apply Qmult_lt_compat_r; [exact Pet | unfold Qlt; cbn [Qnum Qden]; lia]. }
      rewrite Qmult_0_l in H02. goal_QltS_from H02. }
    pose proof (oem_depth_ok b d OE ((1 # 2) * eta) HepS) as Hdo. hyp_Qle Hdo Hdo'.
    pose proof (qpowb_neg_anti b (oem_depth b d OE ((1 # 2) * eta))
                (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta))) Hb
                (Nle_le_NleS (oem_depth b d OE ((1 # 2) * eta))
                   (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta)))
                   (N.le_max_r _ _))) as Hanti. hyp_Qle Hanti Hanti'.
    assert (Hcoup : (2 * qpowb_neg b (N.max (N.succ L)
                       (oem_depth b d OE ((1 # 2) * eta))) <= (1 # 2) * eta)%Q).
    { assert (Hc2 : (0 <= 2)%Q) by (unfold Qle; cbn [Qnum Qden]; lia).
      pose proof (Qmult_le_compat_r (qpowb_neg b (N.max (N.succ L)
                                  (oem_depth b d OE ((1 # 2) * eta))))
                               (qpowb_neg b (oem_depth b d OE ((1 # 2) * eta)))
                               2%Q Hanti' Hc2) as Hmul.
      assert (Eqm : (2 * qpowb_neg b (N.max (N.succ L)
                          (oem_depth b d OE ((1 # 2) * eta)))
                   == qpowb_neg b (N.max (N.succ L)
                       (oem_depth b d OE ((1 # 2) * eta))) * 2)%Q) by ring.
      rewrite Eqm.
      assert (Eqm2 : (2 * qpowb_neg b (oem_depth b d OE ((1 # 2) * eta))
                   == qpowb_neg b (oem_depth b d OE ((1 # 2) * eta)) * 2)%Q) by ring.
      rewrite Eqm2 in Hdo'.
      exact (Qle_trans _ (qpowb_neg b (oem_depth b d OE ((1 # 2) * eta)) * 2)
                       ((1 # 2) * eta) Hmul Hdo'). }
    goal_QleS_from Hcoup.
  - intros L eta N0 Hleq He HN0 B HB.
    hyp_Qlt He Pet.
    assert (Hep : (0 < (1 # 2) * eta)%Q).
    { assert (H0 : (0 * eta < (1 # 2) * eta)%Q).
      { apply Qmult_lt_compat_r; [exact Pet | unfold Qlt; cbn [Qnum Qden]; lia]. }
      rewrite Qmult_0_l in H0. exact H0. }
    assert (HepS : QltS 0 ((1 # 2) * eta)) by (goal_QltS_from Hep).
    pose proof (oem_depth_ok b d OE ((1 # 2) * eta) HepS) as Hdo. hyp_Qle Hdo Hdo'.
    pose proof (qpowb_neg_anti b (oem_depth b d OE ((1 # 2) * eta))
                (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta))) Hb
                (Nle_le_NleS (oem_depth b d OE ((1 # 2) * eta))
                   (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta)))
                   (N.le_max_r _ _))) as Hanti.
    hyp_Qle Hanti Hanti'.
    assert (Hcoup : (2 * qpowb_neg b (N.max (N.succ L)
                       (oem_depth b d OE ((1 # 2) * eta))) <= (1 # 2) * eta)%Q) by lra.
    assert (HcoupS : QleS (2 * qpowb_neg b (N.max (N.succ L)
                       (oem_depth b d OE ((1 # 2) * eta)))) ((1 # 2) * eta))
      by (goal_QleS_from Hcoup).
    assert (HN01 : NleS 1%N N0).
    { apply (NleS_trans 1%N
             (oem_mod b d OE (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta)))
                ((1 # 2) * eta)) N0).
      - exact (oem_mod_pos b d OE (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta)))
                 ((1 # 2) * eta) HepS HcoupS).
      - exact HN0. }
    assert (HK1 : NleS 1%N (N.max (N.succ L)
                     (oem_depth b d OE ((1 # 2) * eta)))).
    { apply Nle_le_NleS. apply (N.le_trans 1%N (oem_depth b d OE ((1 # 2) * eta))).
      - apply NleS_leb_le. exact (oem_depth_pos b d OE ((1 # 2) * eta)).
      - apply N.le_max_r. }
    assert (HKL : NleS (N.succ L) (N.max (N.succ L)
                    (oem_depth b d OE ((1 # 2) * eta))))
      by (apply Nle_le_NleS; apply N.le_max_l).
    pose proof (nltS_of_succ_le L _ HKL) as HltLK.
    pose proof (qpowb_neg_pos b L Hb) as Hql. hyp_Qlt Hql Pql.
    pose proof (Qlt_le_weak 0%Q _ Pql) as Pql0.
    pose proof (qpowN_inj_npow b L) as Hpk. hyp_QeqS Hpk Ppk.
    assert (Hpowpos : (0 < Z.of_N (N.pow b L))%Z).
    { assert (Hpow : (Z.of_N (N.pow b L) = (Z.of_N b) ^ (Z.of_N L))%Z) by apply N2Z.inj_pow.
      rewrite Hpow. apply Z.pow_pos_nonneg;
        [lia | apply (proj1 (N2Z.inj_le 0%N L)); apply N.le_0_l]. }
    assert (HZs : ZleS (Z.of_N B) (Z.of_N (N.succ B)))
      by (apply ZltS_leS; apply ZofN_lt; exact (NltS_succ_diag B)).
    pose proof (inj_div_le_S (Z.of_N B) (Z.of_N (N.succ B)) (Z.of_N (N.pow b L))
                Hpowpos HZs) as Hlh0.
    hyp_Qle Hlh0 Hlh0p.
    rewrite <- Ppk in Hlh0p.
    assert (HlhS : QleS (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L)
                        (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L))
      by (goal_QleS_from Hlh0p).
    assert (Hlo0 : QleS 0 (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L)).
    { assert (Hr : (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L
                  == inject_Z (Z.of_N B) * qpowb_neg b L)%Q) by (unfold qpowb_neg, Qdiv; ring).
      assert (Hp : (0 <= inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
      { rewrite Hr. apply qmul_nonneg.
        - unfold Qle, inject_Z. cbn [Qnum Qden]. lia.
        - exact Pql0. }
      goal_QleS_from Hp. }
    assert (Hhi0 : QleS 0 (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L)).
    { assert (Hr : (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L
                  == inject_Z (Z.of_N (N.succ B)) * qpowb_neg b L)%Q)
        by (unfold qpowb_neg, Qdiv; ring).
      assert (Hp : (0 <= inject_Z (Z.of_N (N.succ B))
                     / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
      { rewrite Hr. apply qmul_nonneg.
        - unfold Qle, inject_Z. cbn [Qnum Qden]. lia.
        - exact Pql0. }
      goal_QleS_from Hp. }
    assert (Hhi1 : QleS (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L) 1).
    { pose proof HB as HBp. hyp_Nlt HBp PB.
      assert (Hn : (N.succ B <= N.pow b L)%N) by lia.
      pose proof (qle_of_nle (N.succ B) (N.pow b L) (nleS_of_le (N.succ B) (N.pow b L) Hn)) as Pq.
      rewrite <- Ppk in Pq.
      assert (Pbq : (0 < inject_Z (Z.of_N b))%Q)
        by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
      assert (Pqpos : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) L))
        by (apply Qpow_N_pos; goal_QltS_from Pbq).
      hyp_Qlt Pqpos Pqpos'.
      assert (Hq1 : (inject_Z (Z.of_N (N.succ B))
                     / Qpow_N (inject_Z (Z.of_N b)) L <= 1)%Q).
      { apply (Qle_shift_div_r (inject_Z (Z.of_N (N.succ B)))
                 (Qpow_N (inject_Z (Z.of_N b)) L) 1%Q).
        - exact Pqpos'.
        - rewrite Qmult_1_l. exact Pq. }
      goal_QleS_from Hq1. }
    assert (Hlo1 : QleS (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L) 1).
    { pose proof HB as HBp. hyp_Nlt HBp PB.
      assert (Hn : (B <= N.pow b L)%N) by lia.
      pose proof (qle_of_nle B (N.pow b L) (nleS_of_le B (N.pow b L) Hn)) as Pq.
      rewrite <- Ppk in Pq.
      assert (Pbq : (0 < inject_Z (Z.of_N b))%Q)
        by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
      assert (Pqpos : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) L))
        by (apply Qpow_N_pos; goal_QltS_from Pbq).
      hyp_Qlt Pqpos Pqpos'.
      assert (Hq1 : (inject_Z (Z.of_N B)
                     / Qpow_N (inject_Z (Z.of_N b)) L <= 1)%Q).
      { apply (Qle_shift_div_r (inject_Z (Z.of_N B))
                 (Qpow_N (inject_Z (Z.of_N b)) L) 1%Q).
        - exact Pqpos'.
        - rewrite Qmult_1_l. exact Pq. }
      goal_QleS_from Hq1. }
    pose proof (count_lt_split
                (fun n => dwin b d n (N.max (N.succ L)
                          (oem_depth b d OE ((1 # 2) * eta)))) N0
                (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L)
                (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L)
                HlhS) as Hsp. hyp_NeqS Hsp Esp.
    assert (Hpc : forall j : N,
      BoolEq (cyl_bool (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L)
                       (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L)
                       (dwin b d j (N.max (N.succ L)
                          (oem_depth b d OE ((1 # 2) * eta)))))
             (N.eqb (pn5_block_val b d L j) B)).
    { intro j. exact (dwin_cyl_block b d Hd Hb L B j
                        (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta))) HltLK). }
    (* Cylinder-count deviation from the two endpoint discrepancies. *)
    assert (Hbceq : NeqS (peano_count (fun n => cyl_bool
                      (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L)
                      (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L)
                      (dwin b d n (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta))))) N0)
                 (pn5_block_count b d L B N0)).
    { unfold pn5_block_count. apply peano_count_ext. intros j _.
      exact (dwin_cyl_block b d Hd Hb L B j
               (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta))) HltLK). }
    hyp_NeqS Hbceq Hbceq'.
    pose proof (oem_disc b d OE (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta)))
                ((1 # 2) * eta) N0 (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L)
                HK1 HepS HN0 HcoupS Hhi0 Hhi1) as Hd1.
    pose proof (oem_disc b d OE (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta)))
                ((1 # 2) * eta) N0 (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L)
                HK1 HepS HN0 HcoupS Hlo0 Hlo1) as Hd2.
    assert (Hsft : (0 <= (1 # 2) * eta)%Q) by (exact (Qlt_le_weak 0%Q _ Hep)).
    assert (HsftS : QleS 0 ((1 # 2) * eta)) by (goal_QleS_from Hsft).
    assert (Peta2 : (2 * ((1 # 2) * eta) <= eta)%Q).
    { assert (Eh : (2 * ((1 # 2) * eta) == eta)%Q) by ring. rewrite Eh. apply Qle_refl. }
    assert (HsftEta : QleS (2 * ((1 # 2) * eta)) eta) by (goal_QleS_from Peta2).
    destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt (fun n => dwin b d n (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta)))) N0 (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0) - (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L))
                ((1 # 2) * eta) HsftS Hd1) as [Hd1lo Hd1hi].
    destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt (fun n => dwin b d n (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta)))) N0 (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0) - (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L))
                ((1 # 2) * eta) HsftS Hd2) as [Hd2lo Hd2hi].
    hyp_Qle Hd1lo Hd1lo'. hyp_Qle Hd1hi Hd1hi'.
    hyp_Qle Hd2lo Hd2lo'. hyp_Qle Hd2hi Hd2hi'.
    assert (Hhl : (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L - inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L == qpowb_neg b L)%Q).
    { pose proof (injZ_succN B) as Hz2. hyp_QeqS Hz2 Hz2'.
      unfold qpowb_neg, Qdiv. rewrite Hz2'. ring. }
    pose proof (count_split_freq (fun n => dwin b d n (N.max (N.succ L) (oem_depth b d OE ((1 # 2) * eta)))) N0 (inject_Z (Z.of_N B) / Qpow_N (inject_Z (Z.of_N b)) L) (inject_Z (Z.of_N (N.succ B)) / Qpow_N (inject_Z (Z.of_N b)) L)
                ((1 # 2) * eta) HN01 HlhS HsftS Hd1 Hd2) as Hcf.
    cbv beta in Hcf. hyp_Qle Hcf Hcf'.
    rewrite Hhl in Hcf'. rewrite Hbceq' in Hcf'.
    assert (Edn : ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L == qpowb_neg b L)%Q)
      by reflexivity.
    rewrite <- Edn in Hcf'.
    pose proof (Qle_trans _ _ _ Hcf' Peta2) as Hfin.
    goal_QleS_from Hfin.
Defined.

(* ------------------------------------------------------------------------- *)
(* 11. Single-digit transfer with explicit modulus conversion                *)
(* ------------------------------------------------------------------------- *)

(* Local minimal definition forms mirroring the pn2 shapes (see the upstream *)
(* registration note); the pn5_ prefix marks them for the pending unification. *)

Definition pn5_digit_count (d : N -> N) (a N0 : N) : N :=
  peano_count (fun k => N.eqb (d (N.succ k)) a) N0.

Definition pn5_digit_freq (d : N -> N) (a N0 : N) : Q :=
  inject_Z (Z.of_N (pn5_digit_count d a N0)) / inject_Z (Z.of_N N0).

Definition pn5_digit_dev (d : N -> N) (a N0 : N) : Q :=
  Qabs (pn5_digit_freq d a N0 - (1 # 1) / Qpow_N (inject_Z (Z.of_N 16%N)) 1%N).

Definition pn5_isnormal_modulus16 (d : N -> N) (mu : N -> Q) : Set :=
  forall (a N0 : N), NltS a 16%N -> NleS 1%N N0 ->
    QleS (pn5_digit_dev d a N0) (mu N0).

Definition pn5_isnormal_threshold16 (d : N -> N) (Nth : Q -> N) : Set :=
  forall (eps : Q) (a N0 : N), QltS 0 eps -> NleS (Nth eps) N0 -> NltS a 16%N ->
    NleS 1%N N0 -> QleS (pn5_digit_dev d a N0) eps.

Lemma pn5_digit_count_le : forall (d : N -> N) (a N0 : N),
  NleS (pn5_digit_count d a N0) N0.
Proof.
  intros d a.
  induction N0 as [| k IH] using N.peano_rect.
  - assert (Pz : pn5_digit_count d a 0%N = 0%N) by reflexivity.
    rewrite Pz. apply Nle_le_NleS. lia.
  - assert (S2 : pn5_digit_count d a (N.succ k)
               = (pn5_digit_count d a k + (if N.eqb (d (N.succ k)) a then 1%N else 0%N))%N).
    { pose proof (peano_count_succ (fun k => N.eqb (d (N.succ k)) a) k) as Sp. hyp_NeqS Sp Sp'.
      assert (P : pn5_digit_count d a (N.succ k)
                = peano_count (fun k => N.eqb (d (N.succ k)) a) (N.succ k)) by reflexivity.
      rewrite P, Sp'. reflexivity. }
    apply Nle_le_NleS. rewrite S2. hyp_Nle IH Hi.
    destruct (N.eqb (d (N.succ k)) a); cbn in *; lia.
Defined.

Lemma pn5_block1_count_eq : forall (d : N -> N) (a N0 : N),
  NeqS (pn5_block_count 16%N d 1%N a N0) (pn5_digit_count d a N0).
Proof.
  intros d a N0.
  unfold pn5_block_count, pn5_digit_count.
  apply peano_count_ext. intros j _.
  assert (E2 : (j + N.succ 0%N)%N = N.succ j%N) by lia.
  assert (E1 : pn5_block_val 16%N d 1%N j = d (N.succ j)).
  { unfold pn5_block_val. cbn [N.peano_rect].
    rewrite N.mul_0_r, N.add_0_l, E2. reflexivity. }
  rewrite E1. reflexivity.
Defined.

Lemma pn5_digit_dev_le1 : forall (d : N -> N) (a N0 : N),
  NleS 1%N N0 -> QleS (pn5_digit_dev d a N0) (1 # 1).
Proof.
  intros d a N0 Hn.
  pose proof (pn5_digit_count_le d a N0) as Hc. hyp_Nle Hc Pc.
  assert (Pcz : (0 <= Z.of_N (pn5_digit_count d a N0))%Z)
    by (apply (proj1 (N2Z.inj_le 0%N (pn5_digit_count d a N0))); apply N.le_0_l).
  assert (Pcle : (Z.of_N (pn5_digit_count d a N0) <= Z.of_N N0)%Z)
    by (apply (proj1 (N2Z.inj_le (pn5_digit_count d a N0) N0)); exact Pc).
  assert (Pnz : (1 <= Z.of_N N0)%Z)
    by (apply (proj1 (N2Z.inj_le 1%N N0)); apply NleS_leb_le; exact Hn).
  unfold pn5_digit_dev, pn5_digit_freq.
  assert (Hc0 : ((1 # 1) / Qpow_N (inject_Z (Z.of_N 16%N)) 1%N
              == (1 # 1) / inject_Z (Z.of_N 16%N))%Q) by reflexivity.
  assert (Pd : (0 < inject_Z (Z.of_N N0))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hnz : ~ inject_Z (Z.of_N N0) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Pd).
  assert (Pczq : (0 <= inject_Z (Z.of_N (pn5_digit_count d a N0)))%Q)
    by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
  assert (Pinj : (inject_Z (Z.of_N (pn5_digit_count d a N0))
                <= inject_Z (Z.of_N N0))%Q)
    by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hf1 : (inject_Z (Z.of_N (pn5_digit_count d a N0)) / inject_Z (Z.of_N N0)
               <= 1 # 1)%Q).
  { apply (Qmult_lt_0_le_reg_r (inject_Z (Z.of_N (pn5_digit_count d a N0))
                                  / inject_Z (Z.of_N N0)) (1 # 1)
             (inject_Z (Z.of_N N0)) Pd).
    rewrite (Qmult_comm (inject_Z (Z.of_N (pn5_digit_count d a N0))
              / inject_Z (Z.of_N N0)) (inject_Z (Z.of_N N0))).
    rewrite (Qmult_div_r (inject_Z (Z.of_N (pn5_digit_count d a N0)))
              (inject_Z (Z.of_N N0)) Hnz).
    rewrite Qmult_1_l. exact Pinj. }
  assert (Hf0 : (0 <= inject_Z (Z.of_N (pn5_digit_count d a N0))
                   / inject_Z (Z.of_N N0))%Q).
  { apply (Qmult_lt_0_le_reg_r 0%Q (inject_Z (Z.of_N (pn5_digit_count d a N0))
              / inject_Z (Z.of_N N0)) (inject_Z (Z.of_N N0)) Pd).
    rewrite (Qmult_comm (inject_Z (Z.of_N (pn5_digit_count d a N0))
              / inject_Z (Z.of_N N0)) (inject_Z (Z.of_N N0))).
    rewrite (Qmult_div_r (inject_Z (Z.of_N (pn5_digit_count d a N0)))
              (inject_Z (Z.of_N N0)) Hnz).
    rewrite Qmult_0_l. exact Pczq. }
  assert (P16pos : (0 < 16%N)%N) by lia.
  assert (Pd16 : (0 < inject_Z (Z.of_N 16%N))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hnz16 : ~ inject_Z (Z.of_N 16%N) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Pd16).
  assert (P16ge : ((1 # 1) <= inject_Z (Z.of_N 16%N))%Q)
    by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
  assert (Ht1 : ((1 # 1) / inject_Z (Z.of_N 16%N) <= 1 # 1)%Q).
  { apply (Qmult_lt_0_le_reg_r ((1 # 1) / inject_Z (Z.of_N 16%N)) (1 # 1)
             (inject_Z (Z.of_N 16%N)) Pd16).
    rewrite (Qmult_comm ((1 # 1) / inject_Z (Z.of_N 16%N))
              (inject_Z (Z.of_N 16%N))).
    rewrite (Qmult_div_r (1 # 1) (inject_Z (Z.of_N 16%N)) Hnz16).
    rewrite Qmult_1_l. exact P16ge. }
  assert (Ht0 : (0 <= (1 # 1) / inject_Z (Z.of_N 16%N))%Q).
  { apply (Qmult_lt_0_le_reg_r 0%Q ((1 # 1) / inject_Z (Z.of_N 16%N))
             (inject_Z (Z.of_N 16%N)) Pd16).
    rewrite (Qmult_comm ((1 # 1) / inject_Z (Z.of_N 16%N))
              (inject_Z (Z.of_N 16%N))).
    rewrite (Qmult_div_r (1 # 1) (inject_Z (Z.of_N 16%N)) Hnz16).
    rewrite Qmult_0_l. exact (Qlt_le_weak 0%Q _ Pd16). }
  assert (Hc1 : (Qabs (inject_Z (Z.of_N (pn5_digit_count d a N0))
                   / inject_Z (Z.of_N N0)
                   - (1 # 1) / Qpow_N (inject_Z (Z.of_N 16%N)) 1%N)
                <= 1 # 1)%Q).
  { rewrite Hc0.
    apply (proj2 (Qabs_Qle_condition _ _)). split; lra. }
  goal_QleS_from Hc1.
Defined.

Theorem bfm_to_threshold16 : forall (d : N -> N) (BF : BlockFreqModulus 16%N d),
  pn5_isnormal_threshold16 d (fun eps => bfm_mod 16%N d BF 1%N eps).
Proof.
  intros d BF eps a N0 He Hle Ha Hn.
  pose proof (bfm_freq 16%N d BF 1%N eps N0 (NleS_refl 1%N) He Hle a Ha) as Hf.
  pose proof (pn5_block1_count_eq d a N0) as Hcc. hyp_NeqS Hcc Ecc.
  rewrite Ecc in Hf.
  exact Hf.
Defined.

Theorem bfm_to_modulus16 : forall (d : N -> N) (BF : BlockFreqModulus 16%N d),
  pn5_isnormal_modulus16 d
    (fun N0 => if N.leb (bfm_mod 16%N d BF 1%N (1 # 16)) N0
               then (1 # 16) else 1 # 1).
Proof.
  intros d BF a N0 Ha Hn.
  destruct (N.leb (bfm_mod 16%N d BF 1%N (1 # 16)) N0) eqn:Eth.
  - assert (Hp : (0 < (1 # 16))%Q) by (unfold Qlt; cbn [Qnum Qden]; lia).
    assert (H16 : QltS 0 (1 # 16)) by (goal_QltS_from Hp).
    assert (EthS : NleS (bfm_mod 16%N d BF 1%N (1 # 16)) N0)
      by (unfold NleS; rewrite Eth; apply booleq_refl).
    pose proof (bfm_freq 16%N d BF 1%N (1 # 16) N0 (NleS_refl 1%N) H16 EthS a Ha) as Hf.
    pose proof (pn5_block1_count_eq d a N0) as Hcc. hyp_NeqS Hcc Ecc.
    rewrite Ecc in Hf. exact Hf.
  - pose proof (pn5_digit_dev_le1 d a N0 Hn) as Hd. exact Hd.
Defined.

(* ------------------------------------------------------------------------- *)
(* 12. Pi face: instantiation and the equivalence of the two carriers        *)
(* ------------------------------------------------------------------------- *)

Definition pi_hex_digits (pi : QReal) (Wpi : NonBadicWitness 16%N pi) : N -> N :=
  DigitStream 16%N pi Wpi.

Lemma pi_hex_digits_range : forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi) (j : N),
  NltS (pi_hex_digits pi Wpi j) 16%N.
Proof.
  intros pi Wpi j.
  exact (digit_at_range 16%N pi Wpi j).
Defined.

Definition normal_16_pi (pi : QReal) (Wpi : NonBadicWitness 16%N pi) : Set :=
  BlockFreqModulus 16%N (pi_hex_digits pi Wpi).

Definition orbit_equidist_16_pi (pi : QReal) (Wpi : NonBadicWitness 16%N pi) : Set :=
  OrbitEquidistModulus 16%N (pi_hex_digits pi Wpi).

Theorem normal16_pi_to_equidist16_pi :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi),
  normal_16_pi pi Wpi -> orbit_equidist_16_pi pi Wpi.
Proof.
  intros pi Wpi Hn.
  exact (bfm_to_oem 16%N (pi_hex_digits pi Wpi) nle_2_16
           (pi_hex_digits_range pi Wpi) Hn).
Defined.

Theorem equidist16_pi_to_normal16_pi :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi),
  orbit_equidist_16_pi pi Wpi -> normal_16_pi pi Wpi.
Proof.
  intros pi Wpi Ho.
  exact (oem_to_bfm 16%N (pi_hex_digits pi Wpi) nle_1_16
           (pi_hex_digits_range pi Wpi) Ho).
Defined.

Theorem normal16_pi_iff_equidist16_pi :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi),
  prod (normal_16_pi pi Wpi -> orbit_equidist_16_pi pi Wpi)
       (orbit_equidist_16_pi pi Wpi -> normal_16_pi pi Wpi).
Proof.
  intros pi Wpi.
  split; [apply normal16_pi_to_equidist16_pi | apply equidist16_pi_to_normal16_pi].
Defined.

(* ------------------------------------------------------------------------- *)
(* 13. Phase-window transfer: the integrand is the sliding window            *)
(* ------------------------------------------------------------------------- *)

Definition orbit_phase (h b : N) (d : N -> N) (n K : N) : Q :=
  inject_Z (Z.of_N h) * dwin b d n K.

Theorem orbit_phase_window_margin : forall (b : N) (d : N -> N),
  (forall j : N, NltS (d j) b) -> NleS 1%N b ->
  forall (h n K K' : N), NleS K K' ->
  QleS (Qabs (orbit_phase h b d n K' - orbit_phase h b d n K))
       (inject_Z (Z.of_N h) * qpowb_neg b K * (17 # 15)).
Proof.
  intros b d Hd Hb h n K K' Hle.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  pose proof (orbit_window_identity b d Hd Hb n K K' Hle) as Hw.
  destruct Hw as [Hw1 Hw2].
  hyp_Qle Hw1 Hw1'. hyp_Qle Hw2 Hw2'.
  destruct h as [| h'].
  - unfold orbit_phase.
    assert (Ez : inject_Z (Z.of_N 0%N) == 0%Q) by reflexivity.
    assert (Hr0 : (inject_Z (Z.of_N 0%N) * dwin b d n K'
                 - inject_Z (Z.of_N 0%N) * dwin b d n K == 0)%Q) by (rewrite Ez; ring).
    assert (Hz0 : (Qabs (inject_Z (Z.of_N 0%N) * dwin b d n K'
                 - inject_Z (Z.of_N 0%N) * dwin b d n K) == 0)%Q)
      by (rewrite Hr0; reflexivity).
    assert (Hr1 : (inject_Z (Z.of_N 0%N) * qpowb_neg b K * (17 # 15) == 0)%Q)
      by (rewrite Ez; ring).
    assert (Hfin : (Qabs (inject_Z (Z.of_N 0%N) * dwin b d n K'
                 - inject_Z (Z.of_N 0%N) * dwin b d n K)
                 <= inject_Z (Z.of_N 0%N) * qpowb_neg b K * (17 # 15))%Q).
    { rewrite Hz0, Hr1. apply Qle_refl. }
    goal_QleS_from Hfin.
  - unfold orbit_phase.
    assert (Ph0p : (0 < inject_Z (Z.of_N (N.pos h')))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    assert (Ph0le : (0 <= inject_Z (Z.of_N (N.pos h')))%Q)
      by (apply Qlt_le_weak; exact Ph0p).
    assert (Hr : (inject_Z (Z.of_N (N.pos h')) * dwin b d n K'
                - inject_Z (Z.of_N (N.pos h')) * dwin b d n K
                == inject_Z (Z.of_N (N.pos h')) * (dwin b d n K' - dwin b d n K))%Q)
      by ring.
    assert (Habs2 : (Qabs (dwin b d n K' - dwin b d n K)
                  == dwin b d n K' - dwin b d n K)%Q)
      by (rewrite (Qabs_pos _ Hw1'); reflexivity).
    assert (Hfin : (Qabs (inject_Z (Z.of_N (N.pos h')) * dwin b d n K'
                  - inject_Z (Z.of_N (N.pos h')) * dwin b d n K)
                  <= inject_Z (Z.of_N (N.pos h')) * qpowb_neg b K * (17 # 15))%Q).
    { rewrite Hr, Qabs_Qmult, (Qabs_pos (inject_Z (Z.of_N (N.pos h'))) Ph0le), Habs2.
      rewrite <- Qmult_assoc.
      rewrite (Qmult_comm (inject_Z (Z.of_N (N.pos h')))
                (dwin b d n K' - dwin b d n K)).
      rewrite (Qmult_comm (inject_Z (Z.of_N (N.pos h')))
                (qpowb_neg b K * (17 # 15))).
      apply Qmult_le_compat_r.
      + exact Hw2'.
      + exact (Qlt_le_weak 0%Q _ Ph0p). }
    goal_QleS_from Hfin.
Defined.

Definition phase_fold (h b : N) (d : N -> N) (N0 K : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun n acc => acc + inject_Z (Z.of_N h) * dwin b d n K) N0.

Lemma phase_fold_succ : forall (h b : N) (d : N -> N) (N0 K : N),
  QeqS (phase_fold h b d (N.succ N0) K)
       (phase_fold h b d N0 K + inject_Z (Z.of_N h) * dwin b d N0 K).
Proof.
  intros h b d N0 K.
  assert (Hq : (phase_fold h b d (N.succ N0) K
              == phase_fold h b d N0 K + inject_Z (Z.of_N h) * dwin b d N0 K)%Q)
    by (unfold phase_fold; rewrite N.peano_rect_succ; reflexivity).
  goal_QeqS_from Hq.
Defined.

Theorem phase_fold_window_margin : forall (b : N) (d : N -> N),
  (forall j : N, NltS (d j) b) -> NleS 1%N b ->
  forall (h N0 K K' : N), NleS K K' ->
  QleS (Qabs (phase_fold h b d N0 K' - phase_fold h b d N0 K))
       (inject_Z (Z.of_N N0) * inject_Z (Z.of_N h) * qpowb_neg b K * (17 # 15)).
Proof.
  intros b d Hd Hb h.
  assert (Pb1 : (1 <= b)%N) by (apply N.leb_le; destruct Hb; reflexivity).
  induction N0 as [| N0 IH] using N.peano_rect; intros K K' Hle.
  - assert (Ez : Qabs (phase_fold h b d 0%N K' - phase_fold h b d 0%N K) == 0%Q)
      by reflexivity.
    assert (Ezr : (inject_Z (Z.of_N 0%N) * inject_Z (Z.of_N h) * qpowb_neg b K
                 * (17 # 15) == 0%Q)%Q).
    { assert (Ez0 : inject_Z (Z.of_N 0%N) == 0%Q) by reflexivity.
      rewrite Ez0. ring. }
    assert (Hfin : (Qabs (phase_fold h b d 0%N K' - phase_fold h b d 0%N K)
                  <= inject_Z (Z.of_N 0%N) * inject_Z (Z.of_N h) * qpowb_neg b K
                  * (17 # 15))%Q).
    { rewrite Ezr, Ez. apply Qle_refl. }
    goal_QleS_from Hfin.
  - pose proof (phase_fold_succ h b d N0 K') as S1. hyp_QeqS S1 E1.
    pose proof (phase_fold_succ h b d N0 K) as S2. hyp_QeqS S2 E2.
    pose proof (IH K K' Hle) as Pi. hyp_Qle Pi Pi'.
    pose proof (orbit_phase_window_margin b d Hd Hb h N0 K K' Hle) as Hm.
    hyp_Qle Hm Hm'. unfold orbit_phase in Hm'.
    pose proof (injZ_succN N0) as Hz. hyp_QeqS Hz Hz'.
    assert (Hr : (phase_fold h b d (N.succ N0) K' - phase_fold h b d (N.succ N0) K
                == phase_fold h b d N0 K' - phase_fold h b d N0 K
                   + (inject_Z (Z.of_N h) * dwin b d N0 K'
                      - inject_Z (Z.of_N h) * dwin b d N0 K))%Q)
      by (rewrite E1, E2; ring).
    assert (Hr2 : (inject_Z (Z.of_N (N.succ N0)) * inject_Z (Z.of_N h)
                   * qpowb_neg b K * (17 # 15)
                == inject_Z (Z.of_N N0) * inject_Z (Z.of_N h) * qpowb_neg b K * (17 # 15)
                   + inject_Z (Z.of_N h) * qpowb_neg b K * (17 # 15))%Q) by (rewrite Hz'; ring).
    assert (Hfin : (Qabs (phase_fold h b d (N.succ N0) K' - phase_fold h b d (N.succ N0) K)
                  <= inject_Z (Z.of_N (N.succ N0)) * inject_Z (Z.of_N h) * qpowb_neg b K
                  * (17 # 15))%Q).
    { rewrite Hr, Hr2.
      apply (Qle_trans _ (Qabs (phase_fold h b d N0 K' - phase_fold h b d N0 K)
                        + Qabs (inject_Z (Z.of_N h) * dwin b d N0 K'
                                - inject_Z (Z.of_N h) * dwin b d N0 K))).
      - pose proof (Qabs_triangle_S (phase_fold h b d N0 K' - phase_fold h b d N0 K)
                    (inject_Z (Z.of_N h) * dwin b d N0 K'
                     - inject_Z (Z.of_N h) * dwin b d N0 K)) as Pt.
        hyp_Qle Pt Pt'. exact Pt'.
      - apply Qplus_le_compat.
        + exact Pi'.
        + exact Hm'. }
    goal_QleS_from Hfin.
Defined.

(* ------------------------------------------------------------------------- *)
(* 14. Assumption certificates for the main theorems                         *)
(* ------------------------------------------------------------------------- *)

Print Assumptions orbit_window_identity.
Print Assumptions orbit_read_eq_win.
Print Assumptions dwin_cyl_block.
Print Assumptions dwin_grid_lt.
Print Assumptions count_lt_split.
Print Assumptions block_count_cum.
Print Assumptions block_count_sum_dev.
Print Assumptions bfm_to_oem.
Print Assumptions oem_to_bfm.
Print Assumptions bfm_to_threshold16.
Print Assumptions bfm_to_modulus16.
Print Assumptions pi_hex_digits_range.
Print Assumptions normal16_pi_to_equidist16_pi.
Print Assumptions equidist16_pi_to_normal16_pi.
Print Assumptions normal16_pi_iff_equidist16_pi.
Print Assumptions orbit_phase_window_margin.
Print Assumptions phase_fold_window_margin.
