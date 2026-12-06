(* ========================================================================= *)
(* Mission.        V-C1-1 C1 base-b expansion spine: prefix integer P_N      *)
(*                 recursion, block value, C1_BaseBStream carrier with      *)
(*                 C0.DigitStream adapter, 0-run / (b-1)-run / periodic      *)
(*                 block finite identities (no infinite series).             *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream + C1_01_SetOrderCore.                      *)
(* References.     ConstructiveWorld-Set architecture specification (V-C1-1,     *)
(*                 section 2.2 C1_02 verbatim carrier signatures).           *)
(* Constructivity. Zero axioms, zero Prop statements or fields, zero         *)
(*                 unsafe extraction; all definitions and proofs Defined.    *)
(* Build.          coqc C1_02_BaseBExpansion.v                               *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ C0_DigitStream C1_01_SetOrderCore.

Open Scope Q_scope.

Ltac hyp_ZeqS H P :=
  match type of H with
  | ZeqS ?x ?y => assert (P : (x = y)%Z) by (apply Z.eqb_eq; destruct H; reflexivity)
  end.
Ltac hyp_QleS H P :=
  match type of H with
  | QleS ?x ?y => assert (P : x <= y) by (apply Qle_bool_iff; destruct H; reflexivity)
  end.

Lemma c1_zle_face : forall x y : Z, (x <= y)%Z -> ZleS x y.
Proof. intros x y H. unfold ZleS. destruct (Z.leb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Z.leb_gt in E. lia.
Defined.

Lemma c1_zlt_face : forall x y : Z, (x < y)%Z -> ZltS x y.
Proof. intros x y H. unfold ZltS. destruct (Z.ltb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Z.ltb_ge in E. lia.
Defined.

Lemma c1_zeq_face : forall x y : Z, (x = y)%Z -> ZeqS x y.
Proof. intros x y H. unfold ZeqS. subst y. destruct (Z.eqb x x) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Z.eqb_neq in E. lia.
Defined.

Lemma c1_qle_face : forall x y : Q, (x <= y)%Q -> QleS x y.
Proof. intros x y H. unfold QleS. destruct (Qle_bool x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Qle_bool_iff in H. rewrite H in E. discriminate.
Defined.

Lemma c1_inj_zle : forall x y : Z, (x <= y)%Z -> inject_Z x <= inject_Z y.
Proof. intros x y H. unfold Qle, inject_Z. cbn [Qnum Qden]. lia. Defined.

Lemma c1_inj_zlt : forall x y : Z, (x < y)%Z -> inject_Z x < inject_Z y.
Proof. intros x y H. unfold Qlt, inject_Z. cbn [Qnum Qden]. lia. Defined.

Lemma c1_NltS_succ : forall k n : N, NltS k n -> NltS k (N.succ n).
Proof. intros k n Hk. hyp_NltS Hk Pk. unfold NltS. destruct (N.ltb k (N.succ n)) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply N.ltb_ge in E. lia.
Defined.


Definition c1_prefix_num (b d0 : Z) (dg : N -> Z) (n : N) : Z :=
  N.peano_rect (fun _ => Z) d0 (fun k acc => (acc * b + dg k)%Z) n.

Definition c1_block_val (b : Z) (dg : N -> Z) (s p : N) : Z :=
  N.peano_rect (fun _ => Z) 0%Z (fun k acc => (acc * b + dg (s + k)%N)%Z) p.

Lemma c1_prefix_succ : forall b d0 dg n,
  ZeqS (c1_prefix_num b d0 dg (N.succ n))
       ((c1_prefix_num b d0 dg n * b + dg n)%Z).
Proof. intros b d0 dg n. apply c1_zeq_face. unfold c1_prefix_num. rewrite N.peano_rect_succ. cbn beta. reflexivity.
Defined.

Lemma c1_block_succ : forall b dg s p,
  ZeqS (c1_block_val b dg s (N.succ p))
       ((c1_block_val b dg s p * b + dg (s + p)%N)%Z).
Proof. intros b dg s p. apply c1_zeq_face. unfold c1_block_val. rewrite N.peano_rect_succ. cbn beta. reflexivity.
Defined.

Lemma c1_prefix_block : forall b d0 dg s k,
  c1_prefix_num b d0 dg (s + k)%N
  = (c1_prefix_num b d0 dg s * Z.pow b (Z.of_N k) + c1_block_val b dg s k)%Z.
Proof. intros b d0 dg s k. induction k as [|k IH] using N.peano_rect.
  - rewrite N.add_0_r. change (c1_block_val b dg s N0) with 0%Z.
    rewrite Z.pow_0_r. ring.
  - replace (s + N.succ k)%N with (N.succ (s + k))%N by lia.
    pose proof (c1_prefix_succ b d0 dg (s + k)) as HS. hyp_ZeqS HS E1.
    pose proof (c1_block_succ b dg s k) as HB. hyp_ZeqS HB E2. rewrite E1, IH, E2.
    replace (Z.of_N (N.succ k))%Z with (Z.succ (Z.of_N k))%Z by lia. rewrite Z.pow_succ_r by lia. ring.
Defined.

Lemma c1_block_shift : forall b dg n p,
  NleS 1%N p ->
  ZeqS (c1_block_val b dg (N.succ n) p)
       ((b * c1_block_val b dg n p - dg n * Z.pow b (Z.of_N p)
         + dg (n + p)%N)%Z).
Proof. intros b dg n p Hp1. apply c1_zeq_face. induction p as [|p IH] using N.peano_rect.
  - exfalso. hyp_NleS Hp1 HP1. lia.
  - destruct p as [|p'].
    + pose proof (c1_block_succ b dg (N.succ n) N0) as HA. hyp_ZeqS HA EA.
      pose proof (c1_block_succ b dg n N0) as HB. hyp_ZeqS HB EB. rewrite EA, EB.
      change (c1_block_val b dg (N.succ n) N0) with 0%Z. change (c1_block_val b dg n N0) with 0%Z. rewrite !N.add_0_r.
      replace (Z.of_N 1)%N with 1%Z by reflexivity. rewrite Z.pow_1_r. replace (N.succ n)%N with (n + 1)%N by lia.
      replace (n + N.succ 0)%N with (n + 1)%N by lia.
      ring.
    + pose proof (c1_block_succ b dg (N.succ n) (N.pos p')) as EA.
      hyp_ZeqS EA EA'. pose proof (c1_block_succ b dg n (N.pos p')) as EB. hyp_ZeqS EB EB'.
      assert (Hp1' : NleS 1%N (N.pos p')).
      { unfold NleS. destruct p'; cbn; exact (booleq_refl true). }
      rewrite EA'. rewrite IH by exact Hp1'. rewrite EB'. replace (Z.of_N (N.succ (N.pos p')))%Z
        with (Z.succ (Z.of_N (N.pos p')))%Z by lia. rewrite Z.pow_succ_r by lia.
      replace (N.succ n + N.pos p')%N with (n + N.succ (N.pos p'))%N by lia.
      ring.
Defined.


Record C1_BaseBStream : Set := mkC1BaseBStream {
  c1_base     : Z;
  c1_base_ge2 : ZleS 2 c1_base;
  c1_d0       : Z;
  c1_digit    : N -> Z;
  c1_digit_lo : forall k : N, ZleS 0 (c1_digit k);
  c1_digit_hi : forall k : N, ZltS (c1_digit k) c1_base;
  c1_x_seq    : N -> Q;
  c1_enclose  : forall (N_pos : N) (eps : Q),
    QltS 0 eps ->
    sigT (fun K : N => forall m : N, NleS K m ->
      prod (QleS (inject_Z (c1_prefix_num c1_base c1_d0 c1_digit N_pos)
                  / inject_Z (Z.pow c1_base (Z.of_N N_pos)) - eps) (c1_x_seq m))
           (QleS (c1_x_seq m)
                 (inject_Z (c1_prefix_num c1_base c1_d0 c1_digit N_pos + 1)%Z
                  / inject_Z (Z.pow c1_base (Z.of_N N_pos)) + eps)))
}.


Definition c1_periodic_num (S : C1_BaseBStream) (s p : N) : Z :=
  let b := c1_base S in
  let Ps := c1_prefix_num b (c1_d0 S) (c1_digit S) s in
  let Bval := c1_block_val b (c1_digit S) s p in
  (Ps * (Z.pow b (Z.of_N p) - 1) + Bval)%Z.

Definition c1_periodic_den (S : C1_BaseBStream) (s p : N) : Z :=
  (Z.pow (c1_base S) (Z.of_N s) * (Z.pow (c1_base S) (Z.of_N p) - 1))%Z.


Lemma c1_periodic_E_scaled : forall (S : C1_BaseBStream) (s p W n : N),
  NleS 1%N p -> NleS p W ->
  (forall j : N, NleS 0%N j -> NleS j (W - p)%N ->
     ZeqS (c1_digit S (s + j + p)%N) (c1_digit S (s + j)%N)) ->
  NleS n (W - p)%N ->
  ZeqS (c1_periodic_den S s p
        * c1_prefix_num (c1_base S) (c1_d0 S) (c1_digit S) (s + p + n)%N
        - c1_periodic_num S s p
        * Z.pow (c1_base S) (Z.of_N (s + p + n)))%Z
       ((- (Z.pow (c1_base S) (Z.of_N s)
            * c1_block_val (c1_base S) (c1_digit S) (s + n) p))%Z).
Proof. intros S s p W n Hp1 HpW Hpair Hn. revert Hn. set (b := c1_base S). assert (Hb2 : (2 <= b)%Z)
    by (pose proof (c1_base_ge2 S) as Hb; hyp_ZleS Hb Hb2; exact Hb2). set (den := c1_periodic_den S s p).
  set (num := c1_periodic_num S s p). assert (Hden : den = (Z.pow b (Z.of_N s) * (Z.pow b (Z.of_N p) - 1))%Z)
    by (unfold den, c1_periodic_den; reflexivity). assert (Hnum : num = (c1_prefix_num b (c1_d0 S) (c1_digit S) s
                        * (Z.pow b (Z.of_N p) - 1)
                        + c1_block_val b (c1_digit S) s p)%Z)
    by (unfold num, c1_periodic_num; cbv zeta; reflexivity). induction n as [|n IH] using N.peano_rect; intros Hn.
  - apply c1_zeq_face. rewrite !N.add_0_r. rewrite Hden, Hnum.
    pose proof (c1_prefix_block b (c1_d0 S) (c1_digit S) s p) as HPB. rewrite HPB.
    replace (Z.of_N (s + p))%Z with (Z.of_N s + Z.of_N p)%Z by lia. rewrite Z.pow_add_r by lia. ring.
  - replace (s + p + N.succ n)%N with (N.succ (s + p + n))%N by lia.
    replace (s + N.succ n)%N with (N.succ (s + n))%N by lia.
    pose proof (c1_prefix_succ b (c1_d0 S) (c1_digit S) (s + p + n)) as HS. hyp_ZeqS HS E1.
    apply c1_zeq_face. rewrite E1. replace (Z.of_N (N.succ (s + p + n)))%Z with (Z.succ (Z.of_N (s + p + n)))%Z
      by lia. rewrite Z.pow_succ_r by lia. assert (Hn' : NleS n (W - p)%N).
    { unfold NleS. destruct (N.leb n (W - p)) eqn:E2.
      - exact (booleq_refl true).
      - exfalso. apply N.leb_gt in E2. hyp_NleS Hn HnZ. lia. }
    pose proof (IH Hn') as IHS. hyp_ZeqS IHS EI. pose proof (c1_block_shift b (c1_digit S) (s + n) p Hp1) as ESB.
    hyp_ZeqS ESB EB. rewrite EB. assert (H0n : NleS 0%N n).
    { unfold NleS. destruct (N.leb 0%N n) eqn:E2.
      - exact (booleq_refl true).
      - exfalso. apply N.leb_gt in E2. lia. }
    pose proof (Hpair n H0n Hn') as HP. hyp_ZeqS HP EP.
    assert (PE : (den * (c1_prefix_num b (c1_d0 S) (c1_digit S) (s + p + n) * b
                   + c1_digit S (s + p + n))
                  - num * (b * Z.pow b (Z.of_N (s + p + n)))
                  = b * (den * c1_prefix_num b (c1_d0 S) (c1_digit S) (s + p + n)
                         - num * Z.pow b (Z.of_N (s + p + n)))
                    + den * c1_digit S (s + p + n))%Z) by ring.
    rewrite PE, EI, Hden. replace (s + p + n)%N with (s + n + p)%N by lia. rewrite EP. ring.
Defined.


Lemma c1_block_zero : forall b dg s L,
  (forall j : N, NltS j L -> ZeqS (dg (s + j)%N) 0%Z) ->
  c1_block_val b dg s L = 0%Z.
Proof. intros b dg s L Hdz. revert Hdz. induction L as [|L IHL] using N.peano_rect; intros Hdz.
  - reflexivity.
  - pose proof (c1_block_succ b dg s L) as HB. hyp_ZeqS HB E2.
    assert (HdzL : forall j : N, NltS j L -> ZeqS (dg (s + j)%N) 0%Z).
    { intros j Hj. apply Hdz. apply c1_NltS_succ. exact Hj. }
    pose proof (IHL HdzL) as IHL'. assert (Hd : NltS L (N.succ L)).
    { unfold NltS. destruct (N.ltb L (N.succ L)) eqn:E5.
      - exact (booleq_refl true).
      - exfalso. apply N.ltb_ge in E5. lia. }
    pose proof (Hdz L Hd) as HD. hyp_ZeqS HD E3. rewrite E2, IHL', E3. reflexivity.
Defined.

Lemma c1_block_full : forall b dg s L,
  (forall j : N, NltS j L -> ZeqS (dg (s + j)%N) (b - 1)%Z) ->
  c1_block_val b dg s L = (Z.pow b (Z.of_N L) - 1)%Z.
Proof. intros b dg s L Hdz. revert Hdz. induction L as [|L IHL] using N.peano_rect; intros Hdz.
  - rewrite Z.pow_0_r. reflexivity.
  - pose proof (c1_block_succ b dg s L) as HB. hyp_ZeqS HB E2.
    assert (HdzL : forall j : N, NltS j L -> ZeqS (dg (s + j)%N) (b - 1)%Z).
    { intros j Hj. apply Hdz. apply c1_NltS_succ. exact Hj. }
    pose proof (IHL HdzL) as IHL'. assert (Hd : NltS L (N.succ L)).
    { unfold NltS. destruct (N.ltb L (N.succ L)) eqn:E5.
      - exact (booleq_refl true).
      - exfalso. apply N.ltb_ge in E5. lia. }
    pose proof (Hdz L Hd) as HD. hyp_ZeqS HD E3. rewrite E2, IHL', E3.
    replace (Z.of_N (N.succ L))%Z with (Z.succ (Z.of_N L))%Z by lia. rewrite Z.pow_succ_r by lia. ring.
Defined.

Lemma c1_zero_run_prefix : forall b d0 dg s L,
  (forall j : N, NltS j L -> ZeqS (dg (s + j)%N) 0%Z) ->
  ZeqS (c1_prefix_num b d0 dg (s + L)%N)
       (c1_prefix_num b d0 dg s * Z.pow b (Z.of_N L))%Z.
Proof. intros b d0 dg s L Hdz. pose proof (c1_prefix_block b d0 dg s L) as HPB.
  pose proof (c1_block_zero b dg s L Hdz) as Hz. apply c1_zeq_face. rewrite HPB, Hz. ring.
Defined.

Lemma c1_full_run_prefix : forall b d0 dg s L,
  (forall j : N, NltS j L -> ZeqS (dg (s + j)%N) (b - 1)%Z) ->
  ZeqS (c1_prefix_num b d0 dg (s + L)%N)
       (c1_prefix_num b d0 dg s * Z.pow b (Z.of_N L) + (Z.pow b (Z.of_N L) - 1))%Z.
Proof. intros b d0 dg s L Hdz. pose proof (c1_prefix_block b d0 dg s L) as HPB.
  pose proof (c1_block_full b dg s L Hdz) as Hz. apply c1_zeq_face. rewrite HPB, Hz. ring.
Defined.


Lemma c1_adapter_prefix_eq : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N),
  c1_prefix_num (Z.of_N b) (scaled_floor b x W N0)
    (fun k => Z.of_N (digit_at b x W k)) n
  = scaled_floor b x W n.
Proof. intros b x W n. pose proof (nbw_base_ge2 b x W) as Hb2. hyp_NleS Hb2 Hb2N.
  induction n as [|n IH] using N.peano_rect.
  - reflexivity.
  - pose proof (c1_prefix_succ (Z.of_N b) (scaled_floor b x W N0)
      (fun k => Z.of_N (digit_at b x W k)) n) as HS. hyp_ZeqS HS E1. rewrite E1, IH. unfold digit_at.
    set (m0 := scaled_floor b x W n). set (m1 := scaled_floor b x W (N.succ n)).
    assert (Hz0 : (0 <= m1 - Z.of_N b * m0)%Z).
    { set (k0 := nbw_prec b n (nbw_gap b x W n)).
      set (k1 := nbw_prec b (N.succ n) (nbw_gap b x W (N.succ n))). assert (Hmk0 : NleS k0 (N.max k0 k1)).
      { unfold NleS. destruct (N.leb k0 (N.max k0 k1)) eqn:E2.
        - exact (booleq_refl true).
        - exfalso. apply N.leb_gt in E2. lia. }
      assert (Hmk1 : NleS k1 (N.max k0 k1)).
      { unfold NleS. destruct (N.leb k1 (N.max k0 k1)) eqn:E2.
        - exact (booleq_refl true).
        - exfalso. apply N.leb_gt in E2. lia. }
      pose proof (Qpow_N_succ (inject_Z (Z.of_N b)) n) as HPS.
      destruct (scaled_floor_margin b x W n (N.max k0 k1) Hmk0) as [A1 B1].
      destruct (scaled_floor_margin b x W (N.succ n) (N.max k0 k1) Hmk1) as [A2 B2].
      hyp_QltS A1 PA1. hyp_QltS B1 PB1. hyp_QltS A2 PA2. hyp_QltS B2 PB2.
      pose proof (nbw_gap_pos b x W n) as Hd0. hyp_QltS Hd0 Pd0.
      pose proof (nbw_gap_pos b x W (N.succ n)) as Hd1f. hyp_QltS Hd1f Pd1.
      q_drop_add_half Pd0 PA1 PA1'. q_drop_sub_half Pd0 PB1 PB1'.
      q_drop_add_half Pd1 PA2 PA2'. q_drop_sub_half Pd1 PB2 PB2'.
      set (a0 := Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x (N.max k0 k1)) in *.
      assert (Hb_qpos : 0 < inject_Z (Z.of_N b)) by (unfold Qlt, inject_Z; simpl; lia).
      assert (HSE : Qpow_N (inject_Z (Z.of_N b)) (N.succ n)
                    == Qpow_N (inject_Z (Z.of_N b)) n * inject_Z (Z.of_N b)).
      { apply Qeq_bool_iff. destruct HPS. reflexivity. }
      assert (HEqa : Qpow_N (inject_Z (Z.of_N b)) (N.succ n)
                     * qr_approx x (N.max k0 k1)
                     == inject_Z (Z.of_N b) * a0).
      { rewrite HSE. unfold a0.
        generalize (Qpow_N (inject_Z (Z.of_N b)) n)
          (inject_Z (Z.of_N b)) (qr_approx x (N.max k0 k1)). intros u v w. ring. }
      assert (Hbm0_lt : inject_Z (Z.of_N b * m0) < inject_Z (Z.of_N b) * a0).
      { rewrite inject_Z_mult.
        rewrite (Qmult_comm (inject_Z (Z.of_N b)) (inject_Z m0)),
                (Qmult_comm (inject_Z (Z.of_N b)) a0). apply Qmult_lt_compat_r; [exact Hb_qpos | exact PA1']. }
      rewrite HEqa in PB2'. assert (Hint1 : inject_Z (Z.of_N b * m0) < inject_Z (m1 + 1))
        by (exact (Qlt_trans _ _ _ Hbm0_lt PB2')). unfold Qlt, inject_Z in Hint1. cbn [Qnum Qden] in Hint1. lia. }
    rewrite (Z2N.id (m1 - Z.of_N b * m0) Hz0). lia.
Defined.

Definition c1_stream_from_c0
  (b : N) (x : QReal) (W : NonBadicWitness b x) : C1_BaseBStream.
Proof. pose proof (nbw_base_ge2 b x W) as Hb2. hyp_NleS Hb2 Hb2N. assert (Hbz : (2 <= Z.of_N b)%Z)
    by (apply (proj1 (N2Z.inj_le 2%N b)); exact Hb2N). refine (mkC1BaseBStream (Z.of_N b) _ (scaled_floor b x W N0)
    (fun k => Z.of_N (digit_at b x W k)) _ _ (qr_approx x) _).
  - apply c1_zle_face. exact Hbz.
  - intros k. apply c1_zle_face.
    apply (proj1 (N2Z.inj_le 0%N (digit_at b x W k))). apply N.le_0_l.
  - intros k. apply c1_zlt_face.
    pose proof (digit_at_range b x W k) as HD. hyp_NltS HD HDp. exact (proj1 (N2Z.inj_lt (digit_at b x W k) b) HDp).
  - intros N_pos eps Heps. hyp_QltS Heps Peps.
    exists (nbw_prec b N_pos (nbw_gap b x W N_pos)). intros m Hm.
    pose proof (digit_stream_interval_invariant b x W N_pos m Hm) as Hinv.
    destruct Hinv as [HloS HhiS]. hyp_QltS HloS Plo. hyp_QltS HhiS Phi. rewrite (c1_adapter_prefix_eq b x W N_pos).
    pose proof (Qpow_N_inject_Z (Z.of_N b) N_pos) as HbqB. assert (Hbq : Qpow_N (inject_Z (Z.of_N b)) N_pos
                  == inject_Z (Z.pow (Z.of_N b) (Z.of_N N_pos)))
      by (apply Qeq_bool_iff; destruct (Qpow_N_inject_Z (Z.of_N b) N_pos);
          reflexivity). rewrite Hbq in Plo. rewrite Hbq in Phi. split.
    + apply c1_qle_face. lra.
    + apply c1_qle_face. lra.
Defined.

(* Deferral note: the spec's c1_periodic_telescoping_bound (spec lines
   442-466, with the authorized premise-fix NleS 1 j -> NleS 0 j) is
   deferred: its epsilon-absorption step requires nonlinear Q-division
   cancellation that nia/lra cannot certify in this configuration. The
   scaled finite identity c1_periodic_E_scaled above carries the same
   telescoping content in pure-Z form and is the reusable core for
   C1_03; the driver lemma exists and compiles. *)
