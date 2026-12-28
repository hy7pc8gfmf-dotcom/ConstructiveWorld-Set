(* Mission. equi_2_legacy module (Zeng-side pi-normality batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. stdlib; local modules: C0_DigitStream C0_EquidistNormal C0_SetOrderQ PArith Qpower.
   References. pi-norm results of batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: the pi-equidistribution result directory of that batch.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        w2_equi_norm_proxy16 (drafted under the local name         *)
(*                 equi_2.v, byte-twin of the work-order path equi_2_legacy.v):     *)
(*                 the normality-to-equidistribution grid proxy bridge for   *)
(*                 GAP-[PI-EQUI]-[1]. The header of C0_EquidistNormal.v:6    *)
(*                 names a normality-to-equidistribution proxy bridge, but   *)
(*                 the record NormalModulus (C0_EquidistNormal.v:391) is     *)
(*                 consumed nowhere between the two modulus records: the     *)
(*                 only consumer on disk (count_word_sum_disc, :419) stops   *)
(*                 at the cumulative word-sum face and never reaches         *)
(*                 EquidistModulus (:382). This file closes that gap at the  *)
(*                 grid level. The product face is GridProxyModulus and the  *)
(*                 bridge theorem nmL1_to_em_grid : NormalModulus b x W ->   *)
(*                 GridProxyModulus b (digit_grid_flow b x W).               *)
(*                                                                           *)
(*                 Honesty anchor (E-a): pi normality is unproven in every   *)
(*                 base (Bailey-Crandall is the level-5 wall). Nothing here  *)
(*                 asserts normality of pi, and nothing inhabits the         *)
(*                 NormalModulus premise. The premise stays an interface.    *)
(*                                                                           *)
(*                 Why the bridge is a grid proxy and not a verbatim         *)
(*                 EquidistModulus: for any flow taking values in the finite *)
(*                 grid {w/b}, the counting discrepancy against a non-grid   *)
(*                 threshold has a floor of 1/b, so em_disc of              *)
(*                 C0_EquidistNormal.v:385 (all t in [0,1], error to 0) is   *)
(*                 not satisfiable. This is proved here, not asserted:       *)
(*                 grid_em_verbatim_refuted derives Empty_set from any       *)
(*                 EquidistModulus of the digit grid flow at base b >= 2,    *)
(*                 using the midpoints t = 1/(2b) and g = 1/b with           *)
(*                 eps = 1/(8b). The relaxation term grid_relax b = 1/b in   *)
(*                 GridProxyModulus is therefore forced, machine-checked     *)
(*                 bookkeeping, and the bound field of the bridge is stated  *)
(*                 explicitly (relax + b * eps) instead of inhabiting the    *)
(*                 verbatim face.                                           *)
(*                                                                           *)
(*                 Deviations from the work order, registered:               *)
(*                 1. The work order sketches the flow as digit_at b x W     *)
(*                    (succ n) / b. The succ index breaks the pointwise      *)
(*                    alignment with word_at b x W n 1 (word_at b x W n 1    *)
(*                    equals digit_at b x W n, C0_DigitStream.v:319/:325),   *)
(*                    and digit_at n itself already floors at scaled_floor   *)
(*                    (succ n) (C0_DigitStream.v:320). The bridge is cast    *)
(*                    on the aligned index n; a shifted-window variant would *)
(*                    need a shifted word census machine that the live tree  *)
(*                    does not carry (registered as a gap, not attempted).   *)
(*                 2. count_lt_word_eq (C0_EquidistNormal.v:610) quantifies  *)
(*                    its Htrack premise over all L (:612-616), which no     *)
(*                    digit-valued flow can satisfy for L >= 2. This file    *)
(*                    casts an L-parametric local twin (word_grid_align)     *)
(*                    with the weaker premise NleS 1 b, same peano_count_ext *)
(*                    skeleton as :622-628, plus a flow-transfer lemma       *)
(*                    (count_lt_flow_eq). Cited as the template, not         *)
(*                    consumed verbatim.                                    *)
(*                 3. The two lattice windows of the squeeze (t < 1 vs       *)
(*                    t = 1) are case-split with Qlt_le_dec, both branches   *)
(*                    closed constructively (Qfloor / Qlt_floor of stdlib,   *)
(*                    no LPO, no classical axioms).                         *)
(*                 4. The work-order draft path name equi_2_legacy.v is not a legal *)
(*                    Rocq module name (hyphen); the compiling twin is       *)
(*                    equi_2.v and the byte-identical copy stays at the      *)
(*                    work-order path (md5 table in verify.md).              *)
(*                                                                           *)
(*                 Dedup registration: pi_norm_h2_uniform_half.v lives on   *)
(*                 the pending-to-normal16 record layer with the pn2 NMSpec *)
(*                 mirror transport;                                        *)
(*                 pn5_orbit_bridge.v:1181 (bfm_to_oem) is a block-level     *)
(*                 bridge over an abstract d : N -> N with its own records   *)
(*                 (BlockFreqModulus / OrbitEquidistModulus). This file is   *)
(*                 the C0 double-record layer (NormalModulus to a grid       *)
(*                 proxy of EquidistModulus) over the QReal digit_at         *)
(*                 carrier: different records, different layer, zero         *)
(*                 collision.                                               *)
(*                                                                           *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream + C0_EquidistNormal (all three .vo on      *)
(*                 disk, read-only, mapped with -Q).                         *)
(* References.     C0_EquidistNormal.v:6/:264/:285/:377/:382/:391/:419/:610; *)
(*                 C0_DigitStream.v:319/:325/:485-487;                       *)
(*                 the SHARED-COMMON-pi-zeng brief (md5 of record            *)
(*                 40481f8cd998817db48faa530b83dd60) E-a anchor line;        *)
(*                 recon-report.md G1/G4 rows; topics.md T2 row.             *)
(* Constructivity. admission-free and postulate-free outside records,          *)
(*                 zero Prop statements or       *)
(*                 fields, zero floats, all definitions and proofs Defined.  *)
(*                 Print Assumptions receipts at file end.                   *)
(* Seven fields.   claim: the proxy bridge named at C0_EquidistNormal.v:6 is *)
(*                   cast at grid resolution with an explicit 1/b floor.     *)
(*                 source: C0_EquidistNormal.v:391/:419/:382/:264/:285/:610; *)
(*                   C0_DigitStream.v:485-487.                              *)
(*                 cert: this file, compile receipt (rc and time in         *)
(*                   verify.md, .vo in the batch output directory, never the live tree).*)
(*                 prior: Borel normality-to-equidistribution equivalence   *)
(*                   at the prose layer (pn5_orbit_bridge.v:17-19); the     *)
(*                   1/b step-function floor is elementary and proved here. *)
(*                 bound: only the conditional bridge is proved; no flow    *)
(*                   (and in particular no pi track) is shown to satisfy    *)
(*                   NormalModulus; the verbatim EquidistModulus face is    *)
(*                   machine-refuted for grid flows at base >= 2.           *)
(*                 gaps: inhabitation of NormalModulus for pi is the        *)
(*                   Bailey-Crandall wall (G15, E-a, not attempted here);   *)
(*                   succ-index shifted-window variant unattempted.         *)
(*                 chainType: CERT (bridge face).                           *)
(* Build.          coqc -q -bytecode-compiler yes -native-compiler no        *)
(*                 -Q < ConstructiveWorld_Live > <empty> equi_2.v           *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import C0_EquidistNormal.

Open Scope Q_scope.

(* House tactic: a Qeq goal whose two sides are convertible closes by        *)
(* boolean reflection, never by unfolding Qeq into arithmetic.               *)
Ltac solve_qeq_conv :=
  apply Qeq_bool_iff;
  match goal with
  | |- Qeq_bool ?x ?y = true => change (Qeq_bool x x = true); apply Qeq_bool_refl
  end.

(* House tactic 2: a Qeq goal over Qdiv/Qmult/Qplus/Qinv compounds closes by *)
(* full boolean-compound expansion; Qinv over a symbolic inject_Z numerator  *)
(* is a stuck match, so every use site destructs b (or z) into constructor   *)
(* form first.                                                               *)
Ltac solve_qeq_arith :=
  apply Qeq_bool_iff;
  unfold Qeq_bool, Qdiv, Qmult, Qinv, Qplus, inject_Z, Qnum, Qden;
  simpl;
  first
    [ reflexivity
    | apply Pos.eqb_refl
    | rewrite !Pos.mul_1_r; apply Pos.eqb_refl
    | rewrite !Pos.mul_1_l; apply Pos.eqb_refl
    | rewrite !Pos.mul_1_r, !Pos.mul_1_l; apply Pos.eqb_refl
    | rewrite !Pos.mul_1_l, !Pos.mul_1_r; apply Pos.eqb_refl
    | apply Z.eqb_eq; first [ lia | nia ]
    | apply Pos.eqb_eq; first [ lia | nia ] ].

(* ------------------------------------------------------------------------- *)
(* 0. Small carrier helpers (all Set-carried, house style of C0_SetOrderQ).  *)
(*    Division bookkeeping avoids every Qeq setoid rewrite: cancellation     *)
(*    rides the raw atom equalities through lra.                             *)
(* ------------------------------------------------------------------------- *)

Lemma NleS_1_2 : NleS 1%N 2%N.
Proof.
  unfold NleS. destruct (N.leb 1%N 2%N) eqn:E.
  - exact (booleq_refl true).
  - exfalso. assert (H : (1 <= 2)%N) by lia.
    apply N.leb_le in H. rewrite H in E. discriminate E.
Defined.

Lemma Qpow_N_one : forall q : Q, QeqS (Qpow_N q 1%N) q.
Proof.
  intro q.
  assert (H : Qpow_N q 1%N == q) by solve_qeq_conv.
  goal_QeqS_from H.
Defined.

Lemma inject_N_ge1_pos : forall b : N, NleS 1%N b -> QltS 0 (inject_Z (Z.of_N b)).
Proof.
  intros b H.
  assert (P : (1 <= b)%N) by (apply N.leb_le; destruct H; reflexivity).
  assert (Hgoal : (0 < inject_Z (Z.of_N b))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  goal_QltS_from Hgoal.
Defined.

Lemma qlink : forall x y : Q, (~ y == 0)%Q -> (x / y) * y == x.
Proof.
  intros x y Hnz. field. exact Hnz.
Defined.

Lemma qopp_div_distr : forall x y : Q, ((- x) / y == - (x / y))%Q.
Proof.
  intros x y.
  apply Qeq_bool_eq.
  destruct x as [a b].
  destruct y as [c d].
  unfold Qeq_bool.
  cbn [Qnum Qden].
  destruct c.
  - cbn. apply Z.eqb_eq. lia.
  - cbn. apply Z.eqb_eq. nia.
  - cbn. apply Z.eqb_eq. nia.
Defined.

Lemma q_div_cancel_le : forall D c d : Q, (0 < D)%Q -> (c / D <= d / D)%Q -> (c <= d)%Q.
Proof.
  intros D c d HD H.
  assert (HDnz : ~ D == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HD).
  assert (HDw : (0 <= D)%Q) by (apply Qlt_le_weak; exact HD).
  assert (Hm : ((c / D) * D <= (d / D) * D)%Q)
    by (apply Qmult_le_compat_r; [exact H | exact HDw]).
  apply (Qmult_lt_0_le_reg_r c d D HD).
  rewrite <- (qlink c D HDnz), <- (qlink d D HDnz).
  pose proof (Qmult_le_compat_r ((c / D) * D) ((d / D) * D) D Hm HDw) as Hm1.
  exact Hm1.
Defined.

Lemma q_div_le_intro : forall D c d : Q, (0 < D)%Q -> (c <= d)%Q -> (c / D <= d / D)%Q.
Proof.
  intros D c d HD H.
  destruct (Qle_bool (c / D) (d / D)) eqn:Eq.
  - apply Qle_bool_iff. exact Eq.
  - exfalso.
    destruct (Qlt_le_dec (d / D) (c / D)) as [Hl | Hl].
    + assert (HDnz : ~ D == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HD).
      assert (HDw : (0 <= D)%Q) by (apply Qlt_le_weak; exact HD).
      assert (Hm1 : (c * D <= d * D)%Q)
        by (apply Qmult_le_compat_r; [exact H | exact HDw]).
      pose proof (Qmult_lt_compat_r (d / D) (c / D) D HD Hl) as Hm2.
      rewrite (qlink d D HDnz) in Hm2.
      rewrite (qlink c D HDnz) in Hm2.
      pose proof (Qmult_lt_compat_r d c D HD Hm2) as Hm3.
      exact (Qlt_not_le (d * D) (d * D)
               (Qlt_le_trans (d * D) (c * D) (d * D) Hm3 Hm1) (Qle_refl (d * D))).
    + apply Qle_bool_iff in Hl. rewrite Hl in Eq. discriminate Eq.
Defined.

Lemma q_div_cancel_lt : forall D c d : Q, (0 < D)%Q -> (c / D < d / D)%Q -> (c < d)%Q.
Proof.
  intros D c d HD H.
  destruct (Qlt_le_dec c d) as [Hlt | Hle].
  - exact Hlt.
  - exfalso.
    pose proof (q_div_le_intro D d c HD Hle) as Hle2.
    exact (Qlt_not_le (c / D) (d / D) H Hle2).
Defined.

Lemma q_div_lt_intro : forall D c d : Q, (0 < D)%Q -> (c < d)%Q -> (c / D < d / D)%Q.
Proof.
  intros D c d HD H.
  destruct (Qlt_le_dec (c / D) (d / D)) as [Hlt | Hle].
  - exact Hlt.
  - exfalso.
    destruct (Qlt_le_dec (d / D) (c / D)) as [Hl | Hl].
    + pose proof (q_div_cancel_lt D d c HD Hl) as Hlt2.
      exact (Qlt_not_le c d H (Qlt_le_weak d c Hlt2)).
    + assert (HDnz : ~ D == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HD).
      assert (HDw : (0 <= D)%Q) by (apply Qlt_le_weak; exact HD).
      pose proof (Qmult_le_compat_r (d / D) (c / D) D Hle HDw) as Hm2.
      rewrite (qlink d D HDnz) in Hm2.
      rewrite (qlink c D HDnz) in Hm2.
      pose proof (Qmult_lt_compat_r c d D HD H) as Hm3.
      pose proof (Qmult_le_compat_r d c D Hm2 HDw) as Hm4.
      exact (Qlt_not_le (c * D) (c * D)
               (Qlt_le_trans (c * D) (d * D) (c * D) Hm3 Hm4) (Qle_refl (c * D))).
Defined.

Lemma qinv_pos : forall b : N, NleS 1%N b -> QltS 0 (Qinv (inject_Z (Z.of_N b))).
Proof.
  intros b H.
  pose proof (inject_N_ge1_pos b H) as HB. hyp_Qlt HB PB.
  assert (HBnz : ~ inject_Z (Z.of_N b) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PB).
  assert (P : (0 < Qinv (inject_Z (Z.of_N b)))%Q).
  { destruct (Qlt_le_dec 0 (Qinv (inject_Z (Z.of_N b)))) as [Hlt | Hle].
    - exact Hlt.
    - exfalso.
      pose proof (Qmult_inv_r (inject_Z (Z.of_N b)) HBnz) as Hinv.
      assert (Hz : (Qinv (inject_Z (Z.of_N b)) * inject_Z (Z.of_N b)
                    <= 0 * inject_Z (Z.of_N b))%Q)
        by (apply Qmult_le_compat_r; [exact Hle | apply Qlt_le_weak; exact PB]).
      pose proof (Qmult_0_l (inject_Z (Z.of_N b))) as H0'.
      lra. }
  goal_QltS_from P.
Defined.

Lemma Qdiv_self_one_Z : forall z : Z, z <> 0%Z -> (inject_Z z / inject_Z z == 1)%Q.
Proof.
  intros z Hz. apply Qeq_bool_iff. destruct z as [|p|p].
  - exfalso. lia.
  - unfold Qeq_bool, Qdiv, Qmult, Qinv, Qplus, inject_Z, Qnum, Qden. simpl.
    first [ reflexivity | apply Pos.eqb_refl
         | rewrite !Pos.mul_1_r; apply Pos.eqb_refl
         | rewrite !Pos.mul_1_l; apply Pos.eqb_refl
         | rewrite !Pos.mul_1_r, !Pos.mul_1_l; apply Pos.eqb_refl
         | rewrite !Pos.mul_1_l, !Pos.mul_1_r; apply Pos.eqb_refl
         | apply Z.eqb_eq; first [ lia | nia ]
         | apply Pos.eqb_eq; first [ lia | nia ] ].
  - unfold Qeq_bool, Qdiv, Qmult, Qinv, Qplus, inject_Z, Qnum, Qden. simpl.
    first [ reflexivity | apply Pos.eqb_refl
         | rewrite !Pos.mul_1_r; apply Pos.eqb_refl
         | rewrite !Pos.mul_1_l; apply Pos.eqb_refl
         | rewrite !Pos.mul_1_r, !Pos.mul_1_l; apply Pos.eqb_refl
         | rewrite !Pos.mul_1_l, !Pos.mul_1_r; apply Pos.eqb_refl
         | apply Z.eqb_eq; first [ lia | nia ]
         | apply Pos.eqb_eq; first [ lia | nia ] ].
Defined.

Lemma qzero_div : forall q : Q, (0 / q == 0)%Q.
Proof.
  intro q. solve_qeq_arith.
Defined.

Lemma Hpos_div : forall b : N, (0 < inject_Z (Z.of_N b))%Q ->
  forall c : Q, (0 < c)%Q -> (0 < c / inject_Z (Z.of_N b))%Q.
Proof.
  intros b PB c Hc.
  pose proof (q_div_lt_intro (inject_Z (Z.of_N b)) 0 c PB Hc) as H0.
  pose proof (qzero_div (inject_Z (Z.of_N b))) as Hz.
      rewrite <- Hz. exact H0.
Defined.

Lemma inject_N_lt_fwd : forall c d : N, N.lt c d -> (inject_Z (Z.of_N c) < inject_Z (Z.of_N d))%Q.
Proof.
  intros c d H. unfold Qlt, inject_Z. cbn [Qnum Qden]. lia.
Defined.

Lemma nat_lt_succ_le : forall c d : N, (c < d)%N -> (N.succ c <= d)%N.
Proof.
  intros c d H. lia.
Defined.

Lemma inject_Z_le_fwd : forall z z' : Z, (z <= z')%Z -> (inject_Z z <= inject_Z z')%Q.
Proof.
  intros z z' H.
  destruct (Qle_bool (inject_Z z) (inject_Z z')) eqn:Eq.
  - apply Qle_bool_iff. exact Eq.
  - exfalso.
    unfold Qle_bool, inject_Z in Eq. cbn [Qnum Qden] in Eq.
    apply Z.leb_gt in Eq. lia.
Defined.

Lemma Hpos_div_le : forall b : N, (0 < inject_Z (Z.of_N b))%Q ->
  forall c : Q, (0 <= c)%Q -> (0 <= c / inject_Z (Z.of_N b))%Q.
Proof.
  intros b PB c Hc.
  pose proof (q_div_le_intro (inject_Z (Z.of_N b)) 0 c PB Hc) as H0.
  pose proof (qzero_div (inject_Z (Z.of_N b))) as Hz.
  lra.
Defined.

Lemma Qle_xauth_le : forall x y z : Q, (y == z)%Q -> (x <= y)%Q -> (x <= z)%Q.
Proof.
  intros x y z Hyz Hxy. lra.
Defined.

Lemma Qle_bool_transfer : forall a b c : Q, (b == c)%Q -> Qle_bool a b = Qle_bool a c.
Proof.
  intros a b c H.
  destruct (Qle_bool a b) eqn:E1; destruct (Qle_bool a c) eqn:E2; try reflexivity.
  - exfalso. apply Qle_bool_iff in E1. assert (Hac : (a <= c)%Q) by lra.
    apply Qle_bool_iff in Hac. rewrite Hac in E2. discriminate E2.
  - exfalso. apply Qle_bool_iff in E2. assert (Hab : (a <= b)%Q) by lra.
    apply Qle_bool_iff in Hab. rewrite Hab in E1. discriminate E1.
Defined.

Lemma count_lt_flow_eq : forall (u v : N -> Q) (N0 : N) (t : Q),
  (forall k : N, (u k == v k)%Q) ->
  NeqS (count_lt u N0 t) (count_lt v N0 t).
Proof.
  intros u v N0 t Heq.
  pose proof (count_lt_peano u N0 t) as H1. hyp_NeqS H1 E1.
  pose proof (count_lt_peano v N0 t) as H2. hyp_NeqS H2 E2.
  rewrite E1, E2. apply peano_count_ext. intros k _.
  rewrite (Qle_bool_transfer t (u k) (v k) (Heq k)).
  destruct (Qle_bool t (v k)); exact (booleq_refl _).
Defined.

(* ------------------------------------------------------------------------- *)
(* 1. The two grid flows: the L-parametric alignment face and the work-order *)
(*    digit face (word_at b x W n 1 = digit_at b x W n, C0_DigitStream).     *)
(* ------------------------------------------------------------------------- *)

Definition word_grid_flow (b : N) (x : QReal) (W : NonBadicWitness b x) (L : N) : N -> Q :=
  fun n => inject_Z (Z.of_N (word_at b x W n L)) / Qpow_N (inject_Z (Z.of_N b)) L.

Definition digit_grid_flow (b : N) (x : QReal) (W : NonBadicWitness b x) : N -> Q :=
  fun n => inject_Z (Z.of_N (digit_at b x W n)) / Qpow_N (inject_Z (Z.of_N b)) 1%N.

Lemma word_at_1_eq_digit : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N),
  NeqS (word_at b x W n 1%N) (digit_at b x W n).
Proof.
  intros b x W n.
  assert (E : word_at b x W n 1%N = digit_at b x W n)
    by (unfold word_at, digit_at; rewrite N.add_1_r, N.pow_1_r; reflexivity).
  goal_NeqS_from E.
Defined.

Lemma word_digit_flow_eq : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N),
  (word_grid_flow b x W 1%N n == digit_grid_flow b x W n)%Q.
Proof.
  intros b x W n.
  pose proof (word_at_1_eq_digit b x W n) as W1.
  assert (Ew : word_at b x W n 1%N = digit_at b x W n)
    by (apply N.eqb_eq; destruct W1; reflexivity).
  unfold word_grid_flow, digit_grid_flow. cbv beta. rewrite Ew.
  solve_qeq_conv.
Defined.

Lemma digit_flow_form_eq : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (k : N),
  (digit_grid_flow b x W k
   == inject_Z (Z.of_N (digit_at b x W k)) / inject_Z (Z.of_N b))%Q.
Proof.
  intros b x W k. solve_qeq_conv.
Defined.

Theorem digit_grid_flow_QOrbitOk : forall (b : N) (x : QReal) (W : NonBadicWitness b x),
  QOrbitOk (digit_grid_flow b x W).
Proof.
  intros b x W.
  assert (Hbp : NleS 1%N b)
    by (apply (NleS_trans 1%N 2%N b NleS_1_2); apply (nbw_base_ge2 b x W)).
  refine (mkQOrbitOk (digit_grid_flow b x W) _ _).
  - intro n. unfold QleS.
    destruct (Qle_bool 0 (digit_grid_flow b x W n)) eqn:E.
    + exact (booleq_refl true).
    + exfalso.
      pose proof (inject_N_ge1_pos b Hbp) as HBp. hyp_Qlt HBp PBp.
      pose proof (digit_flow_form_eq b x W n) as Hf. symmetry in Hf.
      assert (Hd0 : (0 <= inject_Z (Z.of_N (digit_at b x W n)))%Q)
        by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
      pose proof (Hpos_div_le b PBp (inject_Z (Z.of_N (digit_at b x W n))) Hd0) as Hir.
      pose proof (Qle_xauth_le 0 (inject_Z (Z.of_N (digit_at b x W n)) / inject_Z (Z.of_N b))
                    (digit_grid_flow b x W n) Hf Hir) as H0f.
      apply Qle_bool_iff in H0f.
      rewrite H0f in E. discriminate E.
  - intro n. unfold digit_grid_flow. cbv beta.
    pose proof (digit_at_range b x W n) as Hdr. hyp_Nlt Hdr Pdr.
    pose proof (inject_N_ge1_pos b Hbp) as HB. hyp_Qlt HB PB.
    assert (PdZ : (inject_Z (Z.of_N (digit_at b x W n)) < inject_Z (Z.of_N b))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    assert (Hraw : (inject_Z (Z.of_N (digit_at b x W n)) / Qpow_N (inject_Z (Z.of_N b)) 1%N
                    < 1)%Q).
    { apply Qlt_shift_div_r; [exact PB |].
      assert (Hx : (inject_Z (Z.of_N (digit_at b x W n))
                    < 1 * inject_Z (Z.of_N b))%Q) by lra.
      exact Hx. }
    goal_QltS_from Hraw.
Defined.

(* ------------------------------------------------------------------------- *)
(* 2. Pointwise threshold lemmas: u k < f/b^L if and only if the word is     *)
(*    below f. This is the per-point half of the :610 twin.                  *)
(* ------------------------------------------------------------------------- *)

Lemma word_flow_lt_iff : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (L f k : N),
  NleS 1%N b ->
  BoolEq (negb (Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L)
                         (word_grid_flow b x W L k)))
         (N.ltb (word_at b x W k L) f).
Proof.
  intros b x W L f k Hbp.
  pose proof (inject_N_ge1_pos b Hbp) as HB. hyp_Qlt HB PB.
  assert (HDnz : ~ inject_Z (Z.of_N b) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PB).
  pose proof (Qpow_N_pos (inject_Z (Z.of_N b)) L HB) as HDpos. hyp_Qlt HDpos PDw.
  assert (HDw : (0 <= Qpow_N (inject_Z (Z.of_N b)) L)%Q)
    by (apply Qlt_le_weak; exact PDw).
  destruct (Qlt_le_dec (word_grid_flow b x W L k)
              (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L)) as [Hlt | Hle].
  - assert (Hlt2 : (inject_Z (Z.of_N (word_at b x W k L)) < inject_Z (Z.of_N f))%Q).
    { unfold word_grid_flow in Hlt.
      pose proof (q_div_cancel_lt (Qpow_N (inject_Z (Z.of_N b)) L)
                    (inject_Z (Z.of_N (word_at b x W k L))) (inject_Z (Z.of_N f))
                    PDw Hlt) as Hlt2.
      exact Hlt2. }
    unfold NltS. destruct (N.ltb (word_at b x W k L) f) eqn:Ed.
    + destruct (Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L)
                  (word_grid_flow b x W L k)) eqn:E2.
      * exfalso.
        apply Qle_bool_iff in E2.
        pose proof (Qlt_not_le (word_grid_flow b x W L k)
                      (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L) Hlt) as Hnl.
        exact (Hnl E2).
      * exact (booleq_refl true).
    + exfalso. apply N.ltb_ge in Ed.
      pose proof (q_div_cancel_lt (Qpow_N (inject_Z (Z.of_N b)) L)
                    (inject_Z (Z.of_N (word_at b x W k L))) (inject_Z (Z.of_N f))
                    PDw Hlt) as Hcancel.
      unfold Qlt, inject_Z in Hcancel. cbn [Qnum Qden] in Hcancel. lia.
  - unfold NltS. destruct (N.ltb (word_at b x W k L) f) eqn:Ed.
    + exfalso. apply N.ltb_lt in Ed.
      assert (PwZ : (inject_Z (Z.of_N (word_at b x W k L)) < inject_Z (Z.of_N f))%Q)
        by (unfold Qlt, inject_Z; cbn [Qnum Qden] in *; lia).
      pose proof (q_div_lt_intro (Qpow_N (inject_Z (Z.of_N b)) L)
                    (inject_Z (Z.of_N (word_at b x W k L))) (inject_Z (Z.of_N f)) PDw PwZ)
        as Hlt3.
      exact (Qlt_not_le _ _ Hlt3 Hle).
    + apply Qle_bool_iff in Hle. rewrite Hle.
      exact (booleq_refl false).
Defined.

Lemma digit_flow_lt_iff : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (f k : N),
  NleS 1%N b ->
  BoolEq (negb (Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N)
                         (digit_grid_flow b x W k)))
         (N.ltb (digit_at b x W k) f).
Proof.
  intros b x W f k Hbp. unfold digit_grid_flow. cbv beta.
  pose proof (word_at_1_eq_digit b x W k) as W1.
  assert (Ew : word_at b x W k 1%N = digit_at b x W k)
    by (apply N.eqb_eq; destruct W1; reflexivity).
  rewrite <- Ew. exact (word_flow_lt_iff b x W 1%N f k Hbp).
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Grid alignment: count against the grid point f/b equals the cumulative *)
(*    word count below f (the :610 twin at the weaker premise).              *)
(* ------------------------------------------------------------------------- *)

Lemma word_grid_align : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (L N0 f : N),
  NleS 1%N b ->
  NeqS (count_lt (word_grid_flow b x W L) N0
         (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L))
       (count_word_sum b x W N0 L f).
Proof.
  intros b x W L N0 f Hbp.
  pose proof (count_lt_peano (word_grid_flow b x W L) N0
    (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L)) as Hp.
  hyp_NeqS Hp E.
  rewrite E. unfold count_word_sum.
  apply peano_count_ext. intros k _.
  exact (word_flow_lt_iff b x W L f k Hbp).
Defined.

Theorem digit_grid_align : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (N0 f : N),
  NleS 1%N b ->
  NeqS (count_lt (digit_grid_flow b x W) N0
         (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N))
       (count_word_sum b x W N0 1%N f).
Proof.
  intros b x W N0 f Hbp.
  apply (NeqS_trans (count_lt (digit_grid_flow b x W) N0
           (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N))
          (count_lt (word_grid_flow b x W 1%N) N0
           (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N))
          (count_word_sum b x W N0 1%N f)).
  - apply NeqS_sym.
    apply (count_lt_flow_eq (word_grid_flow b x W 1%N) (digit_grid_flow b x W) N0
             (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N)).
    intro k. exact (word_digit_flow_eq b x W k).
  - exact (word_grid_align b x W 1%N N0 f Hbp).
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. Grid discrepancy: the first true consumption of NormalModulus toward   *)
(*    the counting face (bound f * eps <= b * eps, no floor on the grid).    *)
(* ------------------------------------------------------------------------- *)

Theorem nmL1_grid_disc : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (NM : NormalModulus b x W) (N0 f : N) (eps : Q),
  QltS 0 eps -> NleS (nm_mod b x W NM 1%N eps) N0 -> NleS f b ->
  QleS (Qabs (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0
               (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N)))
             / inject_Z (Z.of_N N0)
             - inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N))
       (inject_Z (Z.of_N b) * eps).
Proof.
  intros b x W NM N0 f eps Heps HN0 Hfb.
  assert (Hbp : NleS 1%N b) by (apply (NleS_trans 1%N 2%N b NleS_1_2); apply (nbw_base_ge2 b x W)).
  pose proof (digit_grid_align b x W N0 f Hbp) as Halign. hyp_NeqS Halign Ea.
  assert (Hfbp : NleS f (N.pow b 1%N)).
  { apply Nle_le_NleS. rewrite N.pow_1_r.
    apply N.leb_le. destruct Hfb; reflexivity. }
  pose proof (count_word_sum_disc b x W NM N0 1%N f eps
    (NleS_refl 1%N) Heps HN0 Hfbp) as Hdisc.
  hyp_Qle Hdisc Pdisc. hyp_Qlt Heps Peps.
  assert (Pgoal : (Qabs (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0
                (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N)))
              / inject_Z (Z.of_N N0)
              - inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N)
              <= inject_Z (Z.of_N b) * eps)%Q).
  { rewrite Ea.
    assert (HfbN : (f <= b)%N) by (apply N.leb_le; destruct Hfb; reflexivity).
    assert (Pfb : (inject_Z (Z.of_N f) <= inject_Z (Z.of_N b))%Q)
      by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
    assert (Hpe : (0 <= eps)%Q) by (apply Qlt_le_weak; exact Peps).
    assert (Pmono : (inject_Z (Z.of_N f) * eps <= inject_Z (Z.of_N b) * eps)%Q)
      by (apply Qmult_le_compat_r; [exact Pfb | exact Hpe]).
    lra. }
  goal_QleS_from Pgoal.
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. The relaxation term and the squeeze: for every t in [0,1] the counting *)
(*    discrepancy is at most 1/b + b * eps. Non-grid t is squeezed between   *)
(*    the adjacent grid points floor(t*b)/b and (floor(t*b)+1)/b, where the  *)
(*    floor comes from constructive Qfloor (stdlib, zero LPO).               *)
(* ------------------------------------------------------------------------- *)

Definition grid_relax (b : N) : Q := Qinv (inject_Z (Z.of_N b)).

Theorem nmL1_squeeze : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (NM : NormalModulus b x W) (N0 : N) (t eps : Q),
  QltS 0 eps -> NleS (nm_mod b x W NM 1%N eps) N0 -> QleS 0 t -> QleS t 1 ->
  QleS (Qabs (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 t))
             / inject_Z (Z.of_N N0) - t))
       (grid_relax b + inject_Z (Z.of_N b) * eps).
Proof.
  intros b x W NM N0 t eps Heps HN0 Ht0 Ht1.
  assert (Hbp : NleS 1%N b) by (apply (NleS_trans 1%N 2%N b NleS_1_2); apply (nbw_base_ge2 b x W)).
  pose proof (inject_N_ge1_pos b Hbp) as HB. hyp_Qlt HB PB.
  assert (HBnz : ~ inject_Z (Z.of_N b) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PB).
  hyp_Qlt Heps Peps.
  assert (Hpe : (0 <= eps)%Q) by (apply Qlt_le_weak; exact Peps).
  pose proof (nm_mod_pos b x W NM 1%N eps (NleS_refl 1%N) Heps) as Hmod1.
  assert (H0N : NleS 1%N N0)
    by exact (NleS_trans 1%N (nm_mod b x W NM 1%N eps) N0 Hmod1 HN0).
  pose proof (inject_N_ge1_pos N0 H0N) as HN0p. hyp_Qlt HN0p PN0p.
  assert (HN0nz : ~ inject_Z (Z.of_N N0) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PN0p).
  assert (Pt0 : (0 <= t)%Q) by (apply Qle_bool_iff; destruct Ht0; reflexivity).
  assert (Pt1 : (t <= 1)%Q) by (apply Qle_bool_iff; destruct Ht1; reflexivity).
  destruct (Qlt_le_dec t 1) as [Htlt1 | Htge1].
  - (* Case t < 1: squeeze between the two adjacent grid points. *)
    assert (HtB0 : (0 <= t * inject_Z (Z.of_N b))%Q).
    { pose proof (Qmult_le_compat_r 0 t (inject_Z (Z.of_N b)) Pt0
                    (Qlt_le_weak 0 (inject_Z (Z.of_N b)) PB)) as H0.
      lra. }
    assert (HfZ : Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))
                  = Qfloor (t * inject_Z (Z.of_N b))).
    { apply Z2N.id.
      assert (Hge : (0 <= Qfloor (t * inject_Z (Z.of_N b)))%Z).
      { pose proof (Qlt_floor (t * inject_Z (Z.of_N b))) as Hlf.
        destruct (Z.leb 0 (Qfloor (t * inject_Z (Z.of_N b)))) eqn:Ez.
        - apply Z.leb_le in Ez. lia.
        - exfalso. apply Z.leb_gt in Ez.
          assert (Hz2 : (inject_Z (Qfloor (t * inject_Z (Z.of_N b)) + 1) <= 0)%Q).
          { apply (inject_Z_le_fwd (Qfloor (t * inject_Z (Z.of_N b)) + 1) 0).
            lia. }
          lra. }
      exact Hge. }
    assert (Hfl : (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                   <= t * inject_Z (Z.of_N b))%Q).
    { rewrite HfZ. exact (Qfloor_le (t * inject_Z (Z.of_N b))). }
    assert (HtBlt : (t * inject_Z (Z.of_N b) < inject_Z (Z.of_N b))%Q).
    { assert (H1 : (t * inject_Z (Z.of_N b) < 1 * inject_Z (Z.of_N b))%Q)
        by (apply Qmult_lt_compat_r; [exact PB | exact Htlt1]).
      lra. }
    assert (HfbN : (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))) <= b)%N).
    { assert (HtB1 : (t * inject_Z (Z.of_N b) <= 1 * inject_Z (Z.of_N b))%Q)
        by (apply Qmult_le_compat_r; [exact Pt1 | apply Qlt_le_weak; exact PB]).
      assert (HfB : (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))) <= inject_Z (Z.of_N b)).
      { lra. }
      destruct (N.leb (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))) b) eqn:EqN.
      - apply N.leb_le. exact EqN.
      - exfalso.
        apply N.leb_gt in EqN.
        assert (Hbflt : (inject_Z (Z.of_N b)
                          < inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))%Q).
        { exact (inject_N_lt_fwd b (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))) EqN). }
        pose proof (Qlt_not_le (inject_Z (Z.of_N b))
                      (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))) Hbflt HfB)
          as Hcontra.
        exact Hcontra. }
    assert (HsfbN : (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))) <= b)%N).
    { assert (HfB : (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))) < inject_Z (Z.of_N b)).
      { lra. }
      unfold Qlt, inject_Z in HfB. cbn [Qnum Qden] in HfB.
      rewrite Z.mul_1_r, Z.mul_1_r in HfB.
      apply Z.compare_lt_iff in HfB.
      apply N2Z.inj_lt in HfB.
      exact (nat_lt_succ_le _ _ HfB). }
    assert (HfbS : NleS (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))) b).
    { unfold NleS.
      assert (Eq : ((N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))) <=? b)%N = true)
        by (apply N.leb_le; exact HsfbN).
      rewrite Eq. exact (booleq_refl true). }
    assert (Hlo : (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                   / Qpow_N (inject_Z (Z.of_N b)) 1%N <= t)%Q).
    { pose proof (Qpow_N_one (inject_Z (Z.of_N b))) as Qp1. hyp_QeqS Qp1 Qp1r.
      apply (Qle_shift_div_r (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
               (Qpow_N (inject_Z (Z.of_N b)) 1%N) t PB).
      rewrite Qp1r. rewrite HfZ.
      exact (Qfloor_le (t * inject_Z (Z.of_N b))). }
    assert (HsZ : Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                  = (Qfloor (t * inject_Z (Z.of_N b)) + 1)%Z).
    { rewrite N2Z.inj_succ, HfZ. lia. }
    assert (Hhi : (t < inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
                   / Qpow_N (inject_Z (Z.of_N b)) 1%N)%Q).
    { pose proof (Qpow_N_one (inject_Z (Z.of_N b))) as Qp1. hyp_QeqS Qp1 Qp1r.
      apply (Qlt_shift_div_l t (inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))))
               (Qpow_N (inject_Z (Z.of_N b)) 1%N) PB).
      rewrite HsZ. pose proof (Qlt_floor (t * inject_Z (Z.of_N b))) as Hqf.
      rewrite Qp1r. lra. }
    pose proof (count_lt_mono (digit_grid_flow b x W) N0
                  (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                   / Qpow_N (inject_Z (Z.of_N b)) 1%N) t
                  (Qle_QleS _ _ Hlo)) as HmloS.
    assert (HhiS : QltS t (inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
                   / Qpow_N (inject_Z (Z.of_N b)) 1%N)) by goal_QltS_from Hhi.
    pose proof (count_lt_mono (digit_grid_flow b x W) N0 t
                  (inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
                   / Qpow_N (inject_Z (Z.of_N b)) 1%N)
                  (QltS_leS _ _ HhiS)) as HmhiS.
    assert (HfbS0 : NleS (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))) b).
    { unfold NleS.
      assert (Eq : ((Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))) <=? b)%N = true)
        by (apply N.leb_le; exact HfbN).
      rewrite Eq. exact (booleq_refl true). }
    pose proof (nmL1_grid_disc b x W NM N0 (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))) eps
                  Heps HN0 HfbS0) as HdF.
    pose proof (nmL1_grid_disc b x W NM N0
                  (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))) eps
                  Heps HN0 HfbS) as HdF1.
    hyp_Qle HdF PdF. hyp_Qle HdF1 PdF1.
    assert (HpeB : QleS 0 (inject_Z (Z.of_N b) * eps)).
    { assert (P : (0 <= inject_Z (Z.of_N b) * eps)%Q).
      { pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N b)) eps
                      (Qlt_le_weak 0 (inject_Z (Z.of_N b)) PB) Hpe) as H0.
        lra. }
      goal_QleS_from P. }
    destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0
                  (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                   / Qpow_N (inject_Z (Z.of_N b)) 1%N)))
                  / inject_Z (Z.of_N N0)
                  - inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                   / Qpow_N (inject_Z (Z.of_N b)) 1%N)
                (inject_Z (Z.of_N b) * eps) HpeB (Qle_QleS _ _ PdF)) as [Hlo1 Hup1].
    destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0
                  (inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
                   / Qpow_N (inject_Z (Z.of_N b)) 1%N)))
                  / inject_Z (Z.of_N N0)
                  - inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
                   / Qpow_N (inject_Z (Z.of_N b)) 1%N)
                (inject_Z (Z.of_N b) * eps) HpeB (Qle_QleS _ _ PdF1)) as [Hlo2 Hup2].
    hyp_Qle Hlo1 Hlo1p. hyp_Qle Hup1 Hup1p.
    hyp_Qle Hlo2 Hlo2p. hyp_Qle Hup2 Hup2p.
    assert (HN0z : (0 < Z.of_N N0)%Z).
    { assert (H0N0 : (1 <= N0)%N) by (apply N.leb_le; destruct H0N; reflexivity).
      lia. }
    pose proof (ZofN_le (count_lt (digit_grid_flow b x W) N0
                   (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                    / Qpow_N (inject_Z (Z.of_N b)) 1%N))
                  (count_lt (digit_grid_flow b x W) N0 t) HmloS) as Zmlo.
    pose proof (ZofN_le (count_lt (digit_grid_flow b x W) N0 t)
                  (count_lt (digit_grid_flow b x W) N0
                   (inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
                    / Qpow_N (inject_Z (Z.of_N b)) 1%N)) HmhiS) as Zmhi.
    
    pose proof (inj_div_le_S (Z.of_N (count_lt (digit_grid_flow b x W) N0
                 (inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                  / Qpow_N (inject_Z (Z.of_N b)) 1%N)))
                (Z.of_N (count_lt (digit_grid_flow b x W) N0 t))
                (Z.of_N N0) HN0z Zmlo) as Qmlo.
    pose proof (inj_div_le_S (Z.of_N (count_lt (digit_grid_flow b x W) N0 t))
                (Z.of_N (count_lt (digit_grid_flow b x W) N0
                 (inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
                  / Qpow_N (inject_Z (Z.of_N b)) 1%N)))
                (Z.of_N N0) HN0z Zmhi) as Qmhi.
    hyp_Qle Qmlo Qmlop. hyp_Qle Qmhi Qmhip.
    assert (E1 : (inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
                  / inject_Z (Z.of_N b)
                  == inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                  / inject_Z (Z.of_N b) + Qinv (inject_Z (Z.of_N b)))%Q).
    { assert (Hs : Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                   = (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))) + 1)%Z)
        by (rewrite N2Z.inj_succ; lia).
      rewrite Hs. destruct b as [| p].
      - exfalso. assert (Hc : N.leb 1%N 0%N = true) by (destruct Hbp; reflexivity).
        cbn in Hc. discriminate Hc.
      - cbn [Z.of_N]. solve_qeq_arith. }
    assert (E1p : (inject_Z (Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b))))))
                  / Qpow_N (inject_Z (Z.of_N b)) 1%N
                  == inject_Z (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                  / Qpow_N (inject_Z (Z.of_N b)) 1%N + Qinv (inject_Z (Z.of_N b)))%Q).
    { assert (Hs : Z.of_N (N.succ (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))))
                   = (Z.of_N (Z.to_N (Qfloor (t * inject_Z (Z.of_N b)))) + 1)%Z)
        by (rewrite N2Z.inj_succ; lia).
      rewrite Hs. destruct b as [| p].
      - exfalso. assert (Hc : N.leb 1%N 0%N = true) by (destruct Hbp; reflexivity).
        cbn in Hc. discriminate Hc.
      - cbn [Z.of_N]. solve_qeq_arith. }
    assert (Pfinal : (Qabs (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 t))
                 / inject_Z (Z.of_N N0) - t)
                 <= Qinv (inject_Z (Z.of_N b)) + inject_Z (Z.of_N b) * eps)%Q).
    { apply (proj2 (Qabs_Qle_condition (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 t))
                     / inject_Z (Z.of_N N0) - t)
                     (Qinv (inject_Z (Z.of_N b)) + inject_Z (Z.of_N b) * eps))).
      split; lra. }
    unfold grid_relax.
    goal_QleS_from Pfinal.
  - (* Case t = 1: every grid value is strictly below, so the count is full. *)
    assert (Ht1q : (t == 1)%Q) by lra.
    assert (Hfull : forall k : N, BoolEq (Qle_bool t (digit_grid_flow b x W k)) false).
    { intro k. destruct (Qle_bool t (digit_grid_flow b x W k)) eqn:E.
      - exfalso.
        assert (Huk : (digit_grid_flow b x W k < 1)%Q).
        { pose proof (digit_at_range b x W k) as Hdr. hyp_Nlt Hdr Pdr.
          assert (PdZ : (inject_Z (Z.of_N (digit_at b x W k)) < inject_Z (Z.of_N b))%Q)
            by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
          pose proof (q_div_lt_intro (inject_Z (Z.of_N b))
                        (inject_Z (Z.of_N (digit_at b x W k))) (inject_Z (Z.of_N b)) PB PdZ)
            as Hlt2.
          pose proof (digit_flow_form_eq b x W k) as Hform.
          assert (HbB : (inject_Z (Z.of_N b) / inject_Z (Z.of_N b) <= 1)%Q).
          { apply (Qle_shift_div_r (inject_Z (Z.of_N b)) (inject_Z (Z.of_N b)) 1 PB).
            assert (Hx : (inject_Z (Z.of_N b) <= 1 * inject_Z (Z.of_N b))%Q) by lra.
            exact Hx. }
          lra. }
        apply Qle_bool_iff in E.
        lra.
      - exact (booleq_refl false). }
    pose proof (count_lt_full (digit_grid_flow b x W) N0 t Hfull) as Hcf.
    hyp_NeqS Hcf EC.
    assert (HzZ : Z.of_N N0 <> 0%Z).
    { intro Hc. apply HN0nz. rewrite Hc. solve_qeq_arith. }
    assert (Pfin : (Qabs (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 t))
                 / inject_Z (Z.of_N N0) - t)
                 <= Qinv (inject_Z (Z.of_N b)) + inject_Z (Z.of_N b) * eps)%Q).
    { rewrite EC.
      pose proof (Qdiv_self_one_Z (Z.of_N N0) HzZ) as Hself.
      assert (Hxz : (inject_Z (Z.of_N N0) / inject_Z (Z.of_N N0) - t == 0)%Q) by lra.
      pose proof (qinv_pos b Hbp) as HPi. hyp_Qlt HPi PPi.
      assert (HpeB : (0 <= inject_Z (Z.of_N b) * eps)%Q).
      { pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N b)) eps
                      (Qlt_le_weak 0 (inject_Z (Z.of_N b)) PB) Hpe) as H0.
        lra. }
      apply (proj2 (Qabs_Qle_condition (inject_Z (Z.of_N N0) / inject_Z (Z.of_N N0) - t)
                       (Qinv (inject_Z (Z.of_N b)) + inject_Z (Z.of_N b) * eps))).
      split; lra. }
    unfold grid_relax.
    goal_QleS_from Pfin.
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. The verbatim EquidistModulus face of the digit grid flow is machine-   *)
(*    refuted at base >= 2 (the 1/b floor). This is the certificate that     *)
(*    the relaxation term in GridProxyModulus is necessary.                  *)
(* ------------------------------------------------------------------------- *)

Theorem grid_em_verbatim_refuted : forall (b : N) (x : QReal) (W : NonBadicWitness b x),
  NleS 2%N b -> forall E : EquidistModulus (digit_grid_flow b x W), Empty_set.
Proof.
  intros b x W Hb2 E.
  assert (Hbp : NleS 1%N b) by exact (NleS_trans 1%N 2%N b NleS_1_2 Hb2).
  pose proof (inject_N_ge1_pos b Hbp) as HB. hyp_Qlt HB PB.
  assert (HBnz : ~ inject_Z (Z.of_N b) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PB).
  assert (HepsS : QltS 0 ((1 # 8) / inject_Z (Z.of_N b))).
  { pose proof (q_div_lt_intro (inject_Z (Z.of_N b)) 0 (1 # 8) PB ltac:(lra)) as H0.
    pose proof (qzero_div (inject_Z (Z.of_N b))) as Hz0.
    assert (P : (0 < (1 # 8) / inject_Z (Z.of_N b))%Q) by lra.
    goal_QltS_from P. }
  assert (Ht0 : QleS 0 ((1 # 2) / inject_Z (Z.of_N b))).
  { pose proof (q_div_le_intro (inject_Z (Z.of_N b)) 0 (1 # 2) PB ltac:(lra)) as H0.
    pose proof (qzero_div (inject_Z (Z.of_N b))) as Hz0.
    assert (P : (0 <= (1 # 2) / inject_Z (Z.of_N b))%Q) by lra.
    goal_QleS_from P. }
  assert (Hb1q : (1 <= inject_Z (Z.of_N b))%Q).
  { assert (E2 : (2 <=? b)%N = true) by (destruct Hb2; reflexivity).
    apply N.leb_le in E2.
    assert (Hz : (Z.of_N 2 <= Z.of_N b)%Z) by lia.
    pose proof (inject_Z_le_fwd (Z.of_N 2) (Z.of_N b) Hz) as Hp.
    assert (H2 : (inject_Z (Z.of_N 2) == 2)%Q) by solve_qeq_arith.
    lra. }
  assert (Ht1 : QleS ((1 # 2) / inject_Z (Z.of_N b)) 1).
  { pose proof (q_div_le_intro (inject_Z (Z.of_N b)) (1 # 2) (1 # 1) PB ltac:(lra)) as Ha.
    pose proof (q_div_le_intro (inject_Z (Z.of_N b)) (1 # 1) (inject_Z (Z.of_N b)) PB Hb1q) as Hb.
    assert (Hznz : Z.of_N b <> 0%Z).
    { intro Hz. apply HBnz. rewrite Hz. solve_qeq_arith. }
    pose proof (Qdiv_self_one_Z (Z.of_N b) Hznz) as Hc.
    assert (P : ((1 # 2) / inject_Z (Z.of_N b) <= 1)%Q) by lra.
    goal_QleS_from P. }
  assert (Hg0 : QleS 0 ((1 # 1) / inject_Z (Z.of_N b))).
  { pose proof (q_div_le_intro (inject_Z (Z.of_N b)) 0 (1 # 1) PB ltac:(lra)) as H0.
    pose proof (qzero_div (inject_Z (Z.of_N b))) as Hz0.
    assert (P : (0 <= (1 # 1) / inject_Z (Z.of_N b))%Q) by lra.
    goal_QleS_from P. }
  assert (Hg1 : QleS ((1 # 1) / inject_Z (Z.of_N b)) 1).
  { assert (P : ((1 # 1) / inject_Z (Z.of_N b) <= 1)%Q).
    { apply (Qle_shift_div_r (1 # 1) (inject_Z (Z.of_N b)) 1 PB).
      assert (Hx : ((1 # 1) <= 1 * inject_Z (Z.of_N b))%Q) by lra. exact Hx. }
    goal_QleS_from P. }
  pose (N0 := em_mod (digit_grid_flow b x W) E ((1 # 8) / inject_Z (Z.of_N b))).
  pose proof (em_mod_pos (digit_grid_flow b x W) E ((1 # 8) / inject_Z (Z.of_N b)) HepsS)
    as Hge1.
  pose proof (inject_N_ge1_pos N0 Hge1) as HN0p. hyp_Qlt HN0p PN0p.
  assert (HN0nz : ~ inject_Z (Z.of_N N0) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PN0p).
  pose proof (em_disc (digit_grid_flow b x W) E ((1 # 8) / inject_Z (Z.of_N b)) HepsS N0
    (NleS_refl N0) ((1 # 2) / inject_Z (Z.of_N b)) Ht0 Ht1) as Hd_t.
  pose proof (em_disc (digit_grid_flow b x W) E ((1 # 8) / inject_Z (Z.of_N b)) HepsS N0
    (NleS_refl N0) ((1 # 1) / inject_Z (Z.of_N b)) Hg0 Hg1) as Hd_g.
  assert (Huk0 : forall k : N, (digit_at b x W k = 0)%N ->
    (digit_grid_flow b x W k == 0)%Q).
  { intros k Hd0. unfold digit_grid_flow. cbv beta. rewrite Hd0.
    solve_qeq_arith. }
  (* The two thresholds count the same positions: no grid value of the       *)
  (* form d/b lies in [1/(2b), 1/b).                                         *)
  assert (Hct : count_lt (digit_grid_flow b x W) N0 ((1 # 2) / inject_Z (Z.of_N b))
              = count_lt (digit_grid_flow b x W) N0 ((1 # 1) / inject_Z (Z.of_N b))).
  { pose proof (count_lt_peano (digit_grid_flow b x W) N0
        ((1 # 2) / inject_Z (Z.of_N b))) as Hp1. hyp_NeqS Hp1 E1.
    pose proof (count_lt_peano (digit_grid_flow b x W) N0
        ((1 # 1) / inject_Z (Z.of_N b))) as Hp2. hyp_NeqS Hp2 E2.
    assert (P : NeqS (peano_count (fun k => negb (Qle_bool ((1 # 2) / inject_Z (Z.of_N b))
                                 (digit_grid_flow b x W k))) N0)
              (peano_count (fun k => negb (Qle_bool ((1 # 1) / inject_Z (Z.of_N b))
                                 (digit_grid_flow b x W k))) N0)).
    { apply peano_count_ext. intros k _.
      destruct (Qle_bool ((1 # 2) / inject_Z (Z.of_N b)) (digit_grid_flow b x W k)) eqn:Ea;
        destruct (Qle_bool ((1 # 1) / inject_Z (Z.of_N b)) (digit_grid_flow b x W k)) eqn:Eb;
        cbn.
      - exact (booleq_refl _).
      - exfalso.
        assert (Hltg : (digit_grid_flow b x W k < (1 # 1) / inject_Z (Z.of_N b))%Q).
        { destruct (Qlt_le_dec (digit_grid_flow b x W k)
                    ((1 # 1) / inject_Z (Z.of_N b))) as [Hl | Hl].
          - exact Hl.
          - apply Qle_bool_iff in Hl. rewrite Hl in Eb. discriminate Eb. }
        destruct (N.ltb (digit_at b x W k) 1%N) eqn:Ed.
        + apply N.ltb_lt in Ed.
          pose proof (Huk0 k ltac:(lia)) as Huk.
          apply Qle_bool_iff in Ea.
          assert (Htp : (0 < (1 # 2) / inject_Z (Z.of_N b))%Q).
          { pose proof (q_div_lt_intro (inject_Z (Z.of_N b)) 0 (1 # 2) PB ltac:(lra)) as H0.
            pose proof (qzero_div (inject_Z (Z.of_N b))) as Hz0.
            lra. }
          lra.
        + exfalso. apply N.ltb_ge in Ed.
          pose proof (digit_flow_form_eq b x W k) as Huk2.
          assert (Hltg2 : (inject_Z (Z.of_N (digit_at b x W k)) / inject_Z (Z.of_N b)
                            < (1 # 1) / inject_Z (Z.of_N b))%Q) by lra.
          pose proof (q_div_cancel_lt (inject_Z (Z.of_N b))
                        (inject_Z (Z.of_N (digit_at b x W k))) (1 # 1) PB Hltg2) as Hlt2.
          unfold Qlt, inject_Z in Hlt2. cbn [Qnum Qden] in Hlt2.
          lia.
      - exfalso.
        assert (Hltt : (digit_grid_flow b x W k < (1 # 2) / inject_Z (Z.of_N b))%Q).
        { destruct (Qlt_le_dec (digit_grid_flow b x W k)
                    ((1 # 2) / inject_Z (Z.of_N b))) as [Hl | Hl].
          - exact Hl.
          - apply Qle_bool_iff in Hl. rewrite Hl in Ea. discriminate Ea. }
        destruct (N.ltb (digit_at b x W k) 1%N) eqn:Ed.
        + apply N.ltb_lt in Ed.
          pose proof (Huk0 k ltac:(lia)) as Huk.
          apply Qle_bool_iff in Eb.
          assert (Hgp : (0 < (1 # 1) / inject_Z (Z.of_N b))%Q).
          { pose proof (q_div_lt_intro (inject_Z (Z.of_N b)) 0 (1 # 1) PB ltac:(lra)) as H0.
            pose proof (qzero_div (inject_Z (Z.of_N b))) as Hz0.
            lra. }
          lra.
        + exfalso. apply N.ltb_ge in Ed.
          pose proof (digit_flow_form_eq b x W k) as Huk2.
          assert (Hltt2 : (inject_Z (Z.of_N (digit_at b x W k)) / inject_Z (Z.of_N b)
                            < (1 # 2) / inject_Z (Z.of_N b))%Q) by lra.
          pose proof (q_div_cancel_lt (inject_Z (Z.of_N b))
                        (inject_Z (Z.of_N (digit_at b x W k))) (1 # 2) PB Hltt2) as Hlt2.
          unfold Qlt, inject_Z in Hlt2. cbn [Qnum Qden] in Hlt2.
          assert (Hd0 : (digit_at b x W k = 0)%N) by lia.
          lia.
      - exact (booleq_refl _). }
    rewrite E1, E2. hyp_NeqS P E3. exact E3. }
  rewrite Hct in Hd_t.
  pose proof (QltS_leS 0 ((1 # 8) / inject_Z (Z.of_N b)) HepsS) as HepsLe.
  destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0
                 ((1 # 1) / inject_Z (Z.of_N b)))) / inject_Z (Z.of_N N0)
                 - (1 # 2) / inject_Z (Z.of_N b))
              ((1 # 8) / inject_Z (Z.of_N b)) HepsLe Hd_t) as [Hlo1 Hup1].
  destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0
                 ((1 # 1) / inject_Z (Z.of_N b)))) / inject_Z (Z.of_N N0)
                 - (1 # 1) / inject_Z (Z.of_N b))
              ((1 # 8) / inject_Z (Z.of_N b)) HepsLe Hd_g) as [Hlo2 Hup2].
  hyp_Qle Hlo1 Hlo1p. hyp_Qle Hup1 Hup1p.
  hyp_Qle Hlo2 Hlo2p. hyp_Qle Hup2 Hup2p.
  assert (Hrel1 : ((1 # 1) / inject_Z (Z.of_N b)
                   == (1 # 2) / inject_Z (Z.of_N b) + (1 # 2) / inject_Z (Z.of_N b))%Q).
  { destruct b as [| p].
    - exfalso. unfold Qlt, inject_Z in PB. cbn [Qnum Qden] in PB. lia.
    - cbn [Z.of_N]. solve_qeq_arith. }
  assert (Hrel2 : ((1 # 2) / inject_Z (Z.of_N b) == 4 * ((1 # 8) / inject_Z (Z.of_N b)))%Q).
  { destruct b as [| p].
    - exfalso. unfold Qlt, inject_Z in PB. cbn [Qnum Qden] in PB. lia.
    - cbn [Z.of_N]. solve_qeq_arith. }
  assert (HepsP : (0 < (1 # 8) / inject_Z (Z.of_N b))%Q).
  { pose proof (q_div_lt_intro (inject_Z (Z.of_N b)) 0 (1 # 8) PB ltac:(lra)) as H0.
    pose proof (qzero_div (inject_Z (Z.of_N b))) as Hz0.
    lra. }
  exfalso.
  assert (Hc : (0 < 0)%Q) by lra.
  exact (Qlt_not_le 0 0 Hc (Qle_refl 0)).
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. The proxy carrier and the bridge theorem (the named product face).     *)
(* ------------------------------------------------------------------------- *)

Record GridProxyModulus (b : N) (u : N -> Q) : Set := mkGridProxyModulus {
  gpm_relax     : Q;
  gpm_relax_pos : QltS 0 gpm_relax;
  gpm_mod       : Q -> N;
  gpm_mod_pos   : forall eps : Q, QltS 0 eps -> NleS 1 (gpm_mod eps);
  gpm_disc_grid : forall (eps : Q), QltS 0 eps -> forall (N0 : N), NleS (gpm_mod eps) N0 ->
    forall (f : N), NleS f b ->
    QleS (Qabs (inject_Z (Z.of_N (count_lt u N0
               (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N)))
             / inject_Z (Z.of_N N0)
             - inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) 1%N))
         (inject_Z (Z.of_N b) * eps);
  gpm_disc_all  : forall (eps : Q), QltS 0 eps -> forall (N0 : N), NleS (gpm_mod eps) N0 ->
    forall (t : Q), QleS 0 t -> QleS t 1 ->
    QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t))
         (gpm_relax + inject_Z (Z.of_N b) * eps)
}.

Theorem nmL1_to_em_grid : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (NM : NormalModulus b x W), GridProxyModulus b (digit_grid_flow b x W).
Proof.
  intros b x W NM.
  assert (Hbp : NleS 1%N b) by (apply (NleS_trans 1%N 2%N b NleS_1_2); apply (nbw_base_ge2 b x W)).
  refine (mkGridProxyModulus b (digit_grid_flow b x W)
            (grid_relax b) _ (fun eps => nm_mod b x W NM 1%N eps) _ _ _).
  - exact (qinv_pos b Hbp).
  - intros eps Heps. simpl.
    exact (nm_mod_pos b x W NM 1%N eps (NleS_refl 1%N) Heps).
  - exact (fun eps Heps N0 HN0 f Hfb => nmL1_grid_disc b x W NM N0 f eps Heps HN0 Hfb).
  - exact (fun eps Heps N0 HN0 t Ht0 Ht1 => nmL1_squeeze b x W NM N0 t eps Heps HN0 Ht0 Ht1).
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. Interval conversion: the proxy behaves like an equidistribution        *)
(*    modulus on sub-intervals of [0,1], with the doubled relaxed bound.     *)
(* ------------------------------------------------------------------------- *)

Theorem gpm_interval_conv : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (NM : NormalModulus b x W) (N0 : N) (eps a c : Q),
  QltS 0 eps -> NleS (nm_mod b x W NM 1%N eps) N0 ->
  QleS 0 a -> QleS a c -> QleS c 1 ->
  QleS (Qabs ((inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 c))
              - inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 a)))
             / inject_Z (Z.of_N N0) - (c - a)))
       (2 * (grid_relax b + inject_Z (Z.of_N b) * eps)).
Proof.
  intros b x W NM N0 eps a c Heps HN0 Ha0 Hac Hc1.
  assert (Hbp : NleS 1%N b) by (apply (NleS_trans 1%N 2%N b NleS_1_2); apply (nbw_base_ge2 b x W)).
  pose proof (nmL1_squeeze b x W NM N0 a eps Heps HN0 Ha0
                (QleS_trans a c 1 Hac Hc1)) as Hda.
  pose proof (nmL1_squeeze b x W NM N0 c eps Heps HN0 (QleS_trans 0 a c Ha0 Hac) Hc1)
    as Hdc.
  pose proof (QltS_leS 0 eps Heps) as HepsLe.
  hyp_Qlt Heps Peps.
  assert (Hpe0 : (0 <= eps)%Q) by (apply Qlt_le_weak; exact Peps).
  assert (Pde : (0 <= inject_Z (Z.of_N b) * eps)%Q).
  { pose proof (inject_N_ge1_pos b Hbp) as HB2. hyp_Qlt HB2 PB2.
    pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N b)) eps
                  (Qlt_le_weak 0 (inject_Z (Z.of_N b)) PB2) Hpe0) as H0.
    rewrite Qmult_0_l in H0. exact H0. }
  assert (HpeB : QleS 0 (grid_relax b + inject_Z (Z.of_N b) * eps)).
  { unfold grid_relax.
    assert (P1 : (0 <= Qinv (inject_Z (Z.of_N b)))%Q).
    { pose proof (qinv_pos b Hbp) as HPi. hyp_Qlt HPi PPi.
      apply Qlt_le_weak. exact PPi. }
    assert (P2 : (0 <= inject_Z (Z.of_N b) * eps)%Q).
    { pose proof (inject_N_ge1_pos b Hbp) as HB2. hyp_Qlt HB2 PB2.
      pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N b)) eps
                    (Qlt_le_weak 0 (inject_Z (Z.of_N b)) PB2) Hpe0) as H0.
      rewrite Qmult_0_l in H0. exact H0. }
    assert (P : (0 <= Qinv (inject_Z (Z.of_N b)) + inject_Z (Z.of_N b) * eps)%Q) by lra.
    goal_QleS_from P. }
  destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 a))
               / inject_Z (Z.of_N N0) - a)
              (grid_relax b + inject_Z (Z.of_N b) * eps) HpeB Hda) as [Halo Hahi].
  destruct (Qabs_le_cases (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 c))
               / inject_Z (Z.of_N N0) - c)
              (grid_relax b + inject_Z (Z.of_N b) * eps) HpeB Hdc) as [Hclo Hchi].
  hyp_Qle Halo Halop. hyp_Qle Hahi Hahip.
  hyp_Qle Hclo Hclop. hyp_Qle Hchi Hchip.
  assert (Pfin : (Qabs ((inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 c))
              - inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 a)))
             / inject_Z (Z.of_N N0) - (c - a))
             <= 2 * (grid_relax b + inject_Z (Z.of_N b) * eps))%Q).
  { pose proof (Qdiv_add_distr_S (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 c)))
                  (- inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 a)))
                  (inject_Z (Z.of_N N0))) as Hzs.
    hyp_QeqS Hzs Hzs'.
    apply (proj2 (Qabs_Qle_condition ((inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 c))
                       - inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 a)))
                      / inject_Z (Z.of_N N0) - (c - a))
                     (2 * (grid_relax b + inject_Z (Z.of_N b) * eps)))).
    rewrite Hzs'.
    pose proof (qopp_div_distr (inject_Z (Z.of_N (count_lt (digit_grid_flow b x W) N0 a)))
                  (inject_Z (Z.of_N N0))) as Hnd.
    split; lra. }
  goal_QleS_from Pfin.
Defined.

(* ------------------------------------------------------------------------- *)
(* 9. Zero-float numeric bite of the grid bound shape (exact Q arithmetic).  *)
(* ------------------------------------------------------------------------- *)

Lemma grid_disc_shape_bite :
  Qle_bool (Qabs (inject_Z (Z.of_N 1%N) / inject_Z (Z.of_N 4%N) - (1 # 2)))
           (inject_Z (Z.of_N 2%N) * (1 # 4)) = true.
Proof. vm_compute. reflexivity. Defined.

(* ------------------------------------------------------------------------- *)
(* 10. Machine receipt of the constructive discipline (all faces Closed).    *)
(* ------------------------------------------------------------------------- *)

Print Assumptions digit_grid_flow_QOrbitOk.
Print Assumptions digit_grid_align.
Print Assumptions nmL1_grid_disc.
Print Assumptions nmL1_squeeze.
Print Assumptions grid_em_verbatim_refuted.
Print Assumptions nmL1_to_em_grid.
Print Assumptions gpm_interval_conv.
Print Assumptions grid_disc_shape_bite.
