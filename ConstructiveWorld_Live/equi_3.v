(* Mission. equi_3 module (Zeng-side pi-normality return batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. Rocq stdlib; local modules: C0_SetOrderQ C0_DigitStream C0_EquidistNormal.
   References. pi-normality return packs, batch SETCI-RSI-MINT2-PI-ZENG;
     provenance under that batch code.
   Constructivity. admission-free and postulate-free; statements carried on
     Set-compatible faces; conditional carriers marked in-body.               
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>.                             *)
(* ========================================================================= *)
(* Mission.        equi_3 (module face of T3 w2_weyl_disc_face, second       *)
(*                 equidistribution set): the discrete finite-sum Weyl       *)
(*                 criterion face over Q.  Easy-direction bound legs         *)
(*                 proven here: under an EquidistModulus premise, the        *)
(*                 van_abs_bound lemmas bound the Weyl sums at every         *)
(*                 nonzero harmonic, by exact regrouping on the              *)
(*                 count_lt ladder plus the period-cancellation              *)
(*                 identity for the trig carrier.  Hard direction            *)
(*                 cast as a statement face only: weyl_to_em_shape           *)
(*                 consumes a FejerWeylPremise record whose fwp_fejer        *)
(*                 field is an unproven premise; nothing asserts it.         *)
(*                 Fills GAP-[PI-EQUI]-[3]: the criterion body was absent    *)
(*                 from the whole tree (name matches zero; pn5_orbit_bridge  *)
(*                 carries only the phase-margin antecedents :2192-2263 and  *)
(*                 the block-level bridges :1181/:1790).                     *)
(*                 Naming note: the nominal draft name "equi-3" is not a     *)
(*                 legal Rocq identifier (dashes rejected; the same finding  *)
(*                 is registered in verify.md), so the compilable            *)
(*                 carrier is equi_3.v.                                      *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream + C0_EquidistNormal (.vo read-only).       *)
(* References.     Weyl 1916 equidistribution criterion; Kuipers-Niederreiter*)
(*                 ch.1 (prose anchors: _drv_pn5.v:20, pn5_orbit_bridge.v:16);*)
(*                 discrete fold shape: pn5_orbit_bridge.v:2248 phase_fold;  *)
(*                open-premise carrier idiom: pn3_bailey_crandall.v:615-622; *)
(*                 discrepancy carrier: C0_EquidistNormal.v:382.             *)
(* Constructivity. admission-free and postulate-free, zero       *)
(*                 Prop leakage: every       *)
(*                 statement and field is Set-carried (QeqS/QleS/NleS/BoolEq)*)
(*                 and every proof ends in Defined. Exact Q arithmetic only, *)
(*                 zero float.                                               *)
(* Honest anchor.  pi normality is unproven (open Bailey-Crandall            *)
(*                 problem, E-a). This module supplies the criterion         *)
(*                 tool face and asserts nothing about pi's digits.          *)
(*                 The hard direction's FejerWeylPremise fields are          *)
(*                 unproven premises; never cite them as theorems.           *)
(* Seven-field chains. GAP-[PI-EQUI]-[3] chain block above van_abs_bound,    *)
(*                 plus the tail ledger at the end of this file.             *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <ConstructiveWorld_Live> "" equi_3.v                   *)
(*                 (receipt: attn/opam93/default/bin/coqc.exe, Rocq 9.3.0;   *)
(*           output .vo is written to this batch directory, never into LIVE) *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import C0_EquidistNormal.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Q transport micro-lemmas (Set-carrier to Prop bridges).                *)
(* ------------------------------------------------------------------------- *)

Lemma qeqS_imp_Q : forall x y : Q, QeqS x y -> (x == y)%Q.
Proof. intros x y H. apply Qeq_bool_iff. destruct H. reflexivity. Defined.

Lemma QeqS_of_eq : forall x y : Q, (x == y)%Q -> QeqS x y.
Proof.
  intros x y H. unfold QeqS. destruct (proj2 (Qeq_bool_iff x y) H). reflexivity.
Defined.

Lemma qleS_imp_Q : forall x y : Q, QleS x y -> (x <= y)%Q.
Proof. intros x y H. apply Qle_bool_iff. destruct H. reflexivity. Defined.

Lemma Qeq_imp_Qle : forall x y : Q, (x == y)%Q -> (x <= y)%Q.
Proof.
  intros x y H. unfold Qle, Qeq in *. destruct H. apply Z.le_refl.
Defined.

Lemma QeqS_trans' : forall x y z : Q, QeqS x y -> QeqS y z -> QeqS x z.
Proof. intros x y z H1 H2. exact (QeqS_trans x y z H1 H2). Defined.

(* Qeq is not a congruence for arbitrary Q -> Q functions, so there is no   *)
(* generic f_equal transport; carrier transports go through the QTrigPair   *)
(* morphism law fields, Qabs through Qabs_QeqS, scalar products through     *)
(* setoid rewriting under the multiplication instance.                      *)

Lemma Qabs_QeqS : forall x y : Q, (x == y)%Q -> QeqS (Qabs x) (Qabs y).
Proof.
  intros x y H.
  assert (P : (Qabs x == Qabs y)%Q) by (apply Qabs_wd; exact H).
  goal_QeqS_from P.
Defined.

Lemma QeqS_scale_l : forall c x y : Q, QeqS x y -> QeqS (c * x) (c * y).
Proof.
  intros c x y H. pose proof (qeqS_imp_Q _ _ H) as P.
  assert (P2 : (c * x == c * y)%Q) by (rewrite P; reflexivity).
  goal_QeqS_from P2.
Defined.

Lemma QeqS_scale_r : forall x y c : Q, QeqS x y -> QeqS (x * c) (y * c).
Proof.
  intros x y c H.
  assert (Pr1 : QeqS (x * c) (c * x)).
  { assert (P : (x * c == c * x)%Q) by ring. goal_QeqS_from P. }
  pose proof (QeqS_scale_l c x y H) as P1.
  assert (Pr2 : QeqS (c * y) (y * c)).
  { assert (P : (c * y == y * c)%Q) by ring. goal_QeqS_from P. }
  exact (QeqS_trans' _ _ _ Pr1 (QeqS_trans' _ _ _ P1 Pr2)).
Defined.

Lemma QeqS_le_l : forall x y z : Q, QeqS x y -> QleS x z -> QleS y z.
Proof.
  intros x y z H1 H2. pose proof (qeqS_imp_Q _ _ H1) as P1.
  pose proof (qleS_imp_Q _ _ H2) as P2. rewrite P1 in P2. goal_QleS_from P2.
Defined.

Lemma QeqS_le_r : forall x y z : Q, QeqS x y -> QleS z x -> QleS z y.
Proof.
  intros x y z H1 H2. pose proof (qeqS_imp_Q _ _ H1) as P1.
  pose proof (qleS_imp_Q _ _ H2) as P2. rewrite P1 in P2. goal_QleS_from P2.
Defined.

Lemma QeqS_opp : forall x y : Q, QeqS x y -> QeqS (- x) (- y).
Proof.
  intros x y H. pose proof (qeqS_imp_Q _ _ H) as P.
  assert (P2 : ((- x) == (- y))%Q) by lra. goal_QeqS_from P2.
Defined.

Lemma QeqS_plus : forall x y u v : Q, QeqS x y -> QeqS u v -> QeqS (x + u) (y + v).
Proof.
  intros x y u v H1 H2. pose proof (qeqS_imp_Q _ _ H1) as P1.
  pose proof (qeqS_imp_Q _ _ H2) as P2.
  assert (P : ((x + u) == (y + v))%Q) by lra. goal_QeqS_from P.
Defined.

Lemma QeqS_minus : forall x y u v : Q, QeqS x y -> QeqS u v -> QeqS (x - u) (y - v).
Proof.
  intros x y u v H1 H2. pose proof (qeqS_imp_Q _ _ H1) as P1.
  pose proof (qeqS_imp_Q _ _ H2) as P2.
  assert (P : ((x - u) == (y - v))%Q) by lra. goal_QeqS_from P.
Defined.

Lemma Qabs_diff_congr : forall X Y Y' c : Q, (Y == Y')%Q ->
  QleS (Qabs (X - Y)) c -> QleS (Qabs (X - Y')) c.
Proof.
  intros X Y Y' c H Hp.
  assert (Pd : ((X - Y') == (X - Y))%Q) by lra.
  exact (QeqS_le_l _ _ _ (QeqS_sym _ _ (Qabs_QeqS _ _ Pd)) Hp).
Defined.

(* Positivity of the multiplicative inverse. *)
Lemma qinv_pos : forall y : Q, QltS 0 y -> QltS 0 (1 / y).
Proof.
  intros y Hy. hyp_Qlt Hy Py.
  destruct (Qlt_le_dec 0 (1 / y)) as [Hc | Hc].
  - goal_QltS_from Hc.
  - exfalso.
    assert (Pc : ((1 / y) <= 0)%Q) by lra.
    assert (P0y : (0 <= y)%Q) by lra.
    pose proof (Qmult_le_compat_r (1 / y) 0 y Pc P0y) as Pm.
    assert (Pmc : ((1 / y) * y == y * (1 / y))%Q) by ring.
    assert (Peq : (y * (1 / y) == y * / y)%Q) by (unfold Qdiv; ring).
    assert (Pnz : ~ y == 0) by (intro Hz; lra).
    pose proof (Qmult_inv_r y Pnz) as Pinv.
    lra.
Defined.

(* Division clearing: A <= B follows from A*D <= B*D with D > 0. *)
Lemma qle_mul_r_cancel : forall A B D : Q, QltS 0 D -> QleS (A * D) (B * D) -> QleS A B.
Proof.
  intros A B D HD H. hyp_Qlt HD Pp. hyp_Qle H Ple.
  pose proof (qleS_imp_Q _ _ H) as Ple'.
  pose proof (qinv_pos D HD) as Pi.
  pose proof (QltS_leS 0 (1 / D) Pi) as Pge0.
  pose proof (qleS_imp_Q _ _ Pge0) as Pge0'.
  pose proof (Qmult_le_compat_r (A * D) (B * D) (1 / D) Ple' Pge0') as PSc.
  assert (PnzD : ~ D == 0) by (intro Hz; lra).
  assert (Pinv1C : QeqS (D * (1 / D)) 1).
  { assert (Pconv : (D * (1 / D) == D * / D)%Q) by (unfold Qdiv; ring).
    pose proof (QeqS_of_eq _ _ Pconv) as PC.
    pose proof (Qmult_inv_r D PnzD) as PInv.
    exact (QeqS_trans' _ _ _ PC (QeqS_of_eq _ _ PInv)). }
  pose proof (qeqS_imp_Q _ _ Pinv1C) as Pinv1'.
  assert (Pa' : ((A * D) * (1 / D) == A)%Q).
  { assert (Pr : ((A * D) * (1 / D) == A * (D * (1 / D)))%Q) by ring.
    rewrite Pr, Pinv1', Qmult_1_r. reflexivity. }
  assert (Pb' : ((B * D) * (1 / D) == B)%Q).
  { assert (Pr : ((B * D) * (1 / D) == B * (D * (1 / D)))%Q) by ring.
    rewrite Pr, Pinv1', Qmult_1_r. reflexivity. }
  pose proof (QeqS_of_eq _ _ Pa') as PaS.
  pose proof (QeqS_of_eq _ _ Pb') as PbS.
  pose proof (QeqS_le_l _ _ _ PaS (Qle_QleS _ _ PSc)) as P1.
  pose proof (QeqS_le_r _ _ _ PbS P1) as P2.
  pose proof (qleS_imp_Q _ _ P2) as P3.
  goal_QleS_from P3.
Defined.

(* Squares are nonnegative. *)
Lemma qsq_ge0 : forall c : Q, QleS 0 (c * c).
Proof.
  intros c. destruct (Qlt_le_dec 0 c) as [Pc | Pc].
  - assert (P0c : (0 <= c)%Q) by lra.
    assert (P1 : (0 * c <= c * c)%Q) by (apply Qmult_le_compat_r; [exact P0c | exact P0c]).
    rewrite Qmult_0_l in P1. goal_QleS_from P1.
  - assert (Pn : (0 <= - c)%Q) by lra.
    pose proof (Qmult_le_compat_r 0 (- c) (- c) Pn Pn) as P1.
    assert (P2 : ((- c) * (- c) == c * c)%Q) by ring.
    assert (Pz : QeqS (0 * - c) 0)
      by (assert (Pq : (0 * - c == 0)%Q) by (apply Qmult_0_l);
          exact (QeqS_of_eq _ _ Pq)).
    pose proof (QeqS_le_l _ _ _ Pz (Qle_QleS _ _ P1)) as P2c.
    pose proof (QeqS_le_r _ _ _ (QeqS_of_eq _ _ P2) P2c) as P3.
    exact P3.
Defined.

(* A nonzero absolute value gives a positive square. *)
Lemma qsq_pos_of_abs : forall s : Q, QltS 0 (Qabs s) -> QltS 0 (s * s).
Proof.
  intros s Habs. hyp_Qlt Habs Pabs.
  pose proof (qsq_ge0 s) as Psq. pose proof (qleS_imp_Q _ _ Psq) as Psq'.
  assert (Pnz : ~ (s * s == 0)%Q).
  { intro H2. pose proof (QeqS_of_eq _ _ H2) as P2.
    destruct (Qeq_bool s 0) eqn:Esz.
    - exfalso. pose proof (proj1 (Qeq_bool_iff s 0) Esz) as Peq0.
      assert (Pae : (Qabs s == 0)%Q) by (rewrite Peq0; reflexivity).
      lra.
    - assert (Psnz : ~ s == 0).
      { intro Hz. apply Qeq_bool_iff in Hz. rewrite Esz in Hz. discriminate Hz. }
      assert (Pinv := Qmult_inv_r s Psnz).
      assert (Pe3 : ((s * s) * / s == s)%Q).
      { assert (Pr : ((s * s) * / s == s * (s * / s))%Q) by ring.
        rewrite Pr, Pinv, Qmult_1_r. reflexivity. }
      pose proof (QeqS_scale_r _ _ (/ s) (QeqS_of_eq _ _ H2)) as Pe4.
      assert (Pe5 : (0 * / s == 0)%Q) by (unfold Qdiv; ring).
      pose proof (qeqS_imp_Q _ _ Pe4) as Pe4'.
      lra. }
  destruct (Qlt_le_dec 0 (s * s)) as [Pc | Pc].
  - goal_QltS_from Pc.
  - exfalso. assert (Peq : (s * s == 0)%Q) by lra. apply Pnz. exact Peq.
Defined.

Lemma qmul_lt_pos : forall x y : Q, QltS 0 x -> QltS 0 y -> QltS 0 (x * (1 / y)).
Proof.
  intros x y Hx Hy. pose proof (qinv_pos y Hy) as Hi.
  hyp_Qlt Hi Hi'.
  hyp_Qlt Hx Hx'.
  pose proof (Qmult_lt_compat_r 0 x (1 / y) Hi' Hx') as Pm.
  rewrite Qmult_0_l in Pm. goal_QltS_from Pm.
Defined.

Lemma injZ_mono : forall a b : Z, (a <= b)%Z -> QleS (inject_Z a) (inject_Z b).
Proof.
  intros a b H. assert (Pq : (inject_Z a <= inject_Z b)%Q).
  { unfold Qle, inject_Z. cbn [Qnum Qden]. lia. }
  goal_QleS_from Pq.
Defined.

Lemma injN_zero_eq : forall k : Q, inject_Z (Z.of_N 0%N) * k == 0%Q.
Proof. intros k. rewrite Qmult_0_l. reflexivity. Defined.

Lemma injN_succ_eq : forall k : N, inject_Z (Z.of_N (N.succ k)) == inject_Z (Z.of_N k) + 1.
Proof.
  intros k. assert (Pz : (Z.of_N (N.succ k) = Z.of_N k + 1)%Z) by lia.
  unfold inject_Z, Qeq. rewrite Pz. cbn [Qnum Qden Qplus Qmult]. lia.
Defined.

Lemma injN_add_eq : forall a b : N,
  inject_Z (Z.of_N (a + b)%N) == inject_Z (Z.of_N a) + inject_Z (Z.of_N b).
Proof.
  intros a b. unfold inject_Z, Qeq. rewrite N2Z.inj_add.
  cbn [Qnum Qden Qplus Qmult]. lia.
Defined.

Lemma injN_sub_eq : forall a b : N, NleS b a ->
  inject_Z (Z.of_N (a - b)%N) == inject_Z (Z.of_N a) - inject_Z (Z.of_N b).
Proof.
  intros a b H.
  assert (Ple : (b <= a)%N) by (apply N.leb_le; destruct H; reflexivity).
  unfold inject_Z, Qeq, Qminus. rewrite (N2Z.inj_sub a b Ple).
  cbn [Qnum Qden Qopp Qplus Qmult]. lia.
Defined.

Lemma injN_mono : forall k l : N, NleS k l ->
  QleS (inject_Z (Z.of_N k)) (inject_Z (Z.of_N l)).
Proof.
  intros k l H. hyp_Nle H P.
  assert (Pz : (Z.of_N k <= Z.of_N l)%Z) by lia.
  exact (injZ_mono (Z.of_N k) (Z.of_N l) Pz).
Defined.

Lemma injN_ge0 : forall k : N, QleS 0 (inject_Z (Z.of_N k)).
Proof.
  intros k. assert (P : (0 <= inject_Z (Z.of_N k))%Q)
    by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
  goal_QleS_from P.
Defined.

Lemma injN_ge1 : forall k : N, NleS 1%N k -> (inject_Z (Z.of_N k) >= 1)%Q.
Proof.
  intros k H. hyp_Nle H P.
  assert (P1 : (1 <= k)%N) by (apply N.leb_le; destruct H; reflexivity).
  unfold Qge, inject_Z. cbn [Qnum Qden]. lia.
Defined.

Lemma injN_pos_neq0 : forall k : N, NleS 1%N k -> ~ inject_Z (Z.of_N k) == 0.
Proof.
  intros k Hne Hz. unfold Qeq, inject_Z in Hz. cbn [Qnum Qden] in Hz.
  assert (P1 : (1 <= k)%N) by (apply N.leb_le; destruct Hne; reflexivity).
  lia.
Defined.

Lemma injN_2h_ge : forall h : N, NleS 1%N h ->
  QleS (2 * inject_Z (Z.of_N h)) (inject_Z (Z.of_N (h + h)%N)).
Proof.
  intros h H. pose proof (injN_add_eq h h) as Ea.
  pose proof (injN_ge1 h H) as P1.
  assert (P : (2 * inject_Z (Z.of_N h) <= inject_Z (Z.of_N h) + inject_Z (Z.of_N h))%Q) by lra.
  pose proof (QeqS_le_r (inject_Z (Z.of_N h) + inject_Z (Z.of_N h))
                (inject_Z (Z.of_N (h + h)%N))
                (2 * inject_Z (Z.of_N h))
                (QeqS_sym _ _ (QeqS_of_eq _ _ Ea)) (Qle_QleS _ _ P)) as Pfin.
  exact Pfin.
Defined.

(* x * (c / x) == c whenever x is nonzero. *)
Lemma qmul_div_id : forall x c : Q, ~ x == 0 -> x * (c / x) == c.
Proof.
  intros x c Hx. assert (Pinv := Qmult_inv_r x Hx).
  assert (P : (x * (c * / x) == c * (x * / x))%Q) by (unfold Qdiv; ring).
  rewrite Pinv in P. rewrite Qmult_1_r in P. exact P.
Defined.

(* Field cancellation: M * K == 0 with K invertible gives M == 0. *)
Lemma scale0 : forall K M : Q, (M * K == 0)%Q -> (K * (1 / K) == 1)%Q -> (M == 0)%Q.
Proof.
  intros K M H5 Hinv.
  assert (HinvC : QeqS (K * (1 / K)) 1) by (exact (QeqS_of_eq _ _ Hinv)).
  pose proof (QeqS_scale_l M _ _ HinvC) as PSc.
  pose proof (qeqS_imp_Q _ _ PSc) as Pi'.
  assert (PSc' : ((M * K) * (1 / K) == 0 * (1 / K))%Q).
  { pose proof (QeqS_scale_r (M * K) 0 (1 / K) (QeqS_of_eq _ _ H5)) as PSc1.
    pose proof (qeqS_imp_Q _ _ PSc1) as PSc1'. exact PSc1'. }
  lra.
Defined.

(* ------------------------------------------------------------------------- *)
(* 2. QTrigPair: cos/sin dual Q carrier with law premise fields.             *)
(*    Conditional-carrier form: every law is a Set-carried record field      *)
(*    consumed as an assumption; nothing is asserted globally and no          *)
(*    witness is constructed in this module.                                 *)
(* ------------------------------------------------------------------------- *)

Record QTrigPair : Set := mkQTrigPair {
  qt_cos : Q -> Q;
  qt_sin : Q -> Q;
  qt_lip : Q;
  qt_lip_ge0 : QleS 0 qt_lip;
  qt_cos0 : QeqS (qt_cos 0) 1;
  qt_sin0 : QeqS (qt_sin 0) 0;
  qt_cos_morph : forall a b : Q, (a == b)%Q -> QeqS (qt_cos a) (qt_cos b);
  qt_sin_morph : forall a b : Q, (a == b)%Q -> QeqS (qt_sin a) (qt_sin b);
  qt_add_cos : forall a b : Q,
    QeqS (qt_cos (a + b)) (qt_cos a * qt_cos b - qt_sin a * qt_sin b);
  qt_add_sin : forall a b : Q,
    QeqS (qt_sin (a + b)) (qt_sin a * qt_cos b + qt_cos a * qt_sin b);
  qt_cos_int : forall k : N, QeqS (qt_cos (inject_Z (Z.of_N k))) 1;
  qt_sin_int : forall k : N, QeqS (qt_sin (inject_Z (Z.of_N k))) 0;
  qt_sin_lb : forall a : Q, QleS 0 a -> QleS a (1#2) -> QleS ((1#2) * a) (Qabs (qt_sin a));
  qt_lip_cos : forall s x y d : Q,
    QleS 0 x -> QleS x 1 -> QleS 0 y -> QleS y 1 ->
    QleS (Qabs (x - y)) d ->
    QleS (Qabs (qt_cos (s * x) - qt_cos (s * y))) (qt_lip * Qabs s * d);
  qt_lip_sin : forall s x y d : Q,
    QleS 0 x -> QleS x 1 -> QleS 0 y -> QleS y 1 ->
    QleS (Qabs (x - y)) d ->
    QleS (Qabs (qt_sin (s * x) - qt_sin (s * y))) (qt_lip * Qabs s * d)
}.

(* ------------------------------------------------------------------------- *)
(* 3. qsum: the discrete peano_rect fold over N (phase_fold family,          *)
(*    pn5_orbit_bridge.v:2248), with its elementary algebra.                 *)
(* ------------------------------------------------------------------------- *)

Definition qsum (g : N -> Q) (M : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q (fun k acc => acc + g k) M.

Lemma qsum_succ : forall (g : N -> Q) (M : N), QeqS (qsum g (N.succ M)) (qsum g M + g M).
Proof.
  intros g M. assert (P : (qsum g (N.succ M) == qsum g M + g M)%Q)
    by (unfold qsum; rewrite N.peano_rect_succ; reflexivity).
  goal_QeqS_from P.
Defined.

Lemma qsum_ext : forall (f g : N -> Q) (M : N),
  (forall k : N, QeqS (f k) (g k)) -> QeqS (qsum f M) (qsum g M).
Proof.
  intros f g M H.
  induction M as [| m IH] using N.peano_rect.
  - assert (Pz : (qsum f 0%N == qsum g 0%N)%Q) by reflexivity. goal_QeqS_from Pz.
  - pose proof (qeqS_imp_Q _ _ (H m)) as Pk.
    assert (E1 : (qsum f (N.succ m) == qsum f m + f m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ f m)).
    assert (E2 : (qsum g (N.succ m) == qsum g m + g m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ g m)).
    pose proof (qeqS_imp_Q _ _ IH) as Pi.
    assert (P : (qsum f (N.succ m) == qsum g (N.succ m))%Q) by (rewrite E1, E2, Pi, Pk; ring).
    goal_QeqS_from P.
Defined.

Lemma qsum_char : forall (f g : N -> Q) (M : N),
  (forall k : N, NltS k M -> QeqS (f k) (g k)) -> QeqS (qsum f M) (qsum g M).
Proof.
  intros f g M.
  induction M as [| m IH] using N.peano_rect; intros H.
  - assert (Pz : (qsum f 0%N == qsum g 0%N)%Q) by reflexivity. goal_QeqS_from Pz.
  - pose proof (qeqS_imp_Q _ _ (H m (NltS_succ_diag m))) as Pk.
    pose proof (qeqS_imp_Q _ _ (IH (fun k Hk => H k (NltS_leS_succ k m Hk)))) as Pi.
    assert (E1 : (qsum f (N.succ m) == qsum f m + f m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ f m)).
    assert (E2 : (qsum g (N.succ m) == qsum g m + g m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ g m)).
    assert (P : (qsum f (N.succ m) == qsum g (N.succ m))%Q) by (rewrite E1, E2, Pi, Pk; ring).
    goal_QeqS_from P.
Defined.

Lemma qsum_add : forall (f g : N -> Q) (M : N),
  QeqS (qsum (fun k => f k + g k) M) (qsum f M + qsum g M).
Proof.
  intros f g M.
  induction M as [| m IH] using N.peano_rect.
  - assert (Pz : (qsum (fun k => f k + g k) 0%N == qsum f 0%N + qsum g 0%N)%Q) by reflexivity.
    goal_QeqS_from Pz.
  - assert (E1 : (qsum (fun k => f k + g k) (N.succ m)
               == qsum (fun k => f k + g k) m + (f m + g m))%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ (fun k => f k + g k) m)).
    assert (E2 : (qsum f (N.succ m) == qsum f m + f m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ f m)).
    assert (E3 : (qsum g (N.succ m) == qsum g m + g m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ g m)).
    pose proof (qeqS_imp_Q _ _ IH) as Pi.
    assert (P : (qsum (fun k => f k + g k) (N.succ m) == qsum f (N.succ m) + qsum g (N.succ m))%Q)
      by (rewrite E1, E2, E3, Pi; ring).
    goal_QeqS_from P.
Defined.

Lemma qsum_distr : forall (f : N -> Q) (c : Q) (M : N),
  QeqS (qsum (fun k => f k * c) M) (qsum f M * c).
Proof.
  intros f c M.
  induction M as [| m IH] using N.peano_rect.
  - assert (Pz : (qsum (fun k => f k * c) 0%N == qsum f 0%N * c)%Q) by reflexivity.
    goal_QeqS_from Pz.
  - assert (E1 : (qsum (fun k => f k * c) (N.succ m) == qsum (fun k => f k * c) m + f m * c)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ (fun k => f k * c) m)).
    assert (E2 : (qsum f (N.succ m) == qsum f m + f m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ f m)).
    pose proof (qeqS_imp_Q _ _ IH) as Pi.
    assert (P : (qsum (fun k => f k * c) (N.succ m) == qsum f (N.succ m) * c)%Q)
      by (rewrite E1, E2, Pi; ring).
    goal_QeqS_from P.
Defined.

Lemma qsum_split : forall (f : N -> Q) (A B : N -> Q) (M : N),
  QeqS (qsum (fun k => f k * (A k + B k)) M)
       (qsum (fun k => f k * A k) M + qsum (fun k => f k * B k) M).
Proof.
  intros f A B M.
  assert (E1 : QeqS (qsum (fun k => f k * (A k + B k)) M)
                    (qsum (fun k => f k * A k + f k * B k) M)).
  { apply (qsum_ext _ _ M). intro k.
    assert (Pr : (f k * (A k + B k) == f k * A k + f k * B k)%Q) by ring.
    goal_QeqS_from Pr. }
  exact (QeqS_trans' _ _ _ E1 (qsum_add (fun k => f k * A k) (fun k => f k * B k) M)).
Defined.

Lemma qsum_zero_f : forall (f : N -> Q) (M : N),
  (forall k : N, QeqS (f k) 0) -> QeqS (qsum f M) 0.
Proof.
  intros f M H.
  induction M as [| m IH] using N.peano_rect.
  - assert (Pz : (qsum f 0%N == 0%Q)%Q) by reflexivity. goal_QeqS_from Pz.
  - pose proof (qeqS_imp_Q _ _ (H m)) as Pk.
    assert (E1 : (qsum f (N.succ m) == qsum f m + f m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ f m)).
    pose proof (qeqS_imp_Q _ _ IH) as Pi.
    assert (P : (qsum f (N.succ m) == 0%Q)%Q) by (rewrite E1, Pi, Pk; ring).
    goal_QeqS_from P.
Defined.

Lemma qsum_neg_scalar : forall (X : N -> Q) (c : Q) (M : N),
  QeqS (qsum (fun k => 0 - (c * X k)) M) (0 - (c * qsum X M)).
Proof.
  intros X c M.
  induction M as [| m IH] using N.peano_rect.
  - assert (Pz : (qsum X 0%N == 0%Q)%Q) by reflexivity.
    assert (Pz2 : (qsum (fun k => 0 - (c * X k)) 0%N == 0%Q)%Q) by reflexivity.
    assert (P : (qsum (fun k => 0 - (c * X k)) 0%N == 0 - (c * qsum X 0%N))%Q)
      by (rewrite Pz, Pz2, Qmult_0_r; ring).
    goal_QeqS_from P.
  - assert (E1 : (qsum (fun k => 0 - (c * X k)) (N.succ m)
               == qsum (fun k => 0 - (c * X k)) m + (0 - c * X m))%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ (fun k => 0 - (c * X k)) m)).
    assert (E2 : (qsum X (N.succ m) == qsum X m + X m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ X m)).
    pose proof (qeqS_imp_Q _ _ IH) as Pi.
    assert (P : (qsum (fun k => 0 - (c * X k)) (N.succ m)
              == 0 - (c * qsum X (N.succ m)))%Q)
      by (rewrite E1, E2, Pi; ring).
    goal_QeqS_from P.
Defined.

Lemma qsum_const : forall (c : Q) (M : N), QeqS (qsum (fun _ => c) M) (inject_Z (Z.of_N M) * c).
Proof.
  intros c M.
  induction M as [| m IH] using N.peano_rect.
  - assert (P : (qsum (fun _ => c) 0%N == inject_Z (Z.of_N 0%N) * c)%Q)
      by (rewrite injN_zero_eq; reflexivity).
    goal_QeqS_from P.
  - assert (E1 : (qsum (fun _ => c) (N.succ m) == qsum (fun _ => c) m + c)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ (fun _ => c) m)).
    pose proof (injN_succ_eq m) as Pinj.
    pose proof (qeqS_imp_Q _ _ IH) as Pi.
    assert (P : (qsum (fun _ => c) (N.succ m) == inject_Z (Z.of_N (N.succ m)) * c)%Q)
      by (rewrite E1, Pinj, Pi; ring).
    goal_QeqS_from P.
Defined.

Lemma qsum_le_const : forall (f : N -> Q) (c : Q) (M : N),
  (forall k : N, NltS k M -> QleS (f k) c) -> QleS (qsum f M) (inject_Z (Z.of_N M) * c).
Proof.
  intros f c M H.
  induction M as [| m IH] using N.peano_rect.
  - apply Qle_QleS. assert (Pz : (qsum f 0%N == 0%Q)%Q) by reflexivity.
    rewrite Pz. rewrite (injN_zero_eq c). apply Qle_refl.
  - pose proof (IH (fun k Hk => H k (NltS_leS_succ k m Hk))) as Picar.
    hyp_Qle Picar Pm.
    pose proof (qleS_imp_Q _ _ (H m (NltS_succ_diag m))) as Pk.
    pose proof (injN_succ_eq m) as Pinj.
    assert (E1 : (qsum f (N.succ m) == qsum f m + f m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ f m)).
    apply Qle_QleS. rewrite E1, Pinj. lra.
Defined.

Lemma abs_qsum : forall (f : N -> Q) (M : N),
  QleS (Qabs (qsum f M)) (qsum (fun k => Qabs (f k)) M).
Proof.
  intros f M.
  induction M as [| m IH] using N.peano_rect.
  - apply Qle_QleS.
    assert (Pz1 : (qsum f 0%N == 0%Q)%Q) by reflexivity.
    assert (Pz2 : (qsum (fun k => Qabs (f k)) 0%N == 0%Q)%Q) by reflexivity.
    rewrite Pz1, Pz2.
    assert (Pa0 : (Qabs 0 == 0)%Q) by (apply (Qabs_pos 0 (Qle_refl 0))).
    rewrite Pa0. apply Qle_refl.
  - hyp_Qle IH Ple.
    assert (E1 : (qsum f (N.succ m) == qsum f m + f m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ f m)).
    assert (E2 : (qsum (fun k => Qabs (f k)) (N.succ m)
               == qsum (fun k => Qabs (f k)) m + Qabs (f m))%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ (fun k => Qabs (f k)) m)).
    apply Qle_QleS. rewrite E1, E2.
    pose proof (Qabs_triangle (qsum f m) (f m)) as PT. lra.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. Two telescoping legs over the N-indexed fold.                          *)
(* ------------------------------------------------------------------------- *)

Lemma teles : forall (G : N -> Q) (j : N),
  QeqS (qsum (fun k => G (N.succ k) - G k) j) (G j - G 0%N).
Proof.
  intros G j.
  induction j as [| m IH] using N.peano_rect.
  - assert (Pz : (qsum (fun k => G (N.succ k) - G k) 0%N == 0%Q)%Q) by reflexivity.
    assert (P : (qsum (fun k => G (N.succ k) - G k) 0%N == G 0%N - G 0%N)%Q)
      by (rewrite Pz; ring).
    goal_QeqS_from P.
  - pose proof (qeqS_imp_Q _ _ IH) as Pi.
    assert (E1 : (qsum (fun k => G (N.succ k) - G k) (N.succ m)
               == qsum (fun k => G (N.succ k) - G k) m + (G (N.succ m) - G m))%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ (fun k => G (N.succ k) - G k) m)).
    assert (P : (qsum (fun k => G (N.succ k) - G k) (N.succ m) == G (N.succ m) - G 0%N)%Q)
      by (rewrite E1, Pi; ring).
    goal_QeqS_from P.
Defined.

Lemma wshift : forall (G : N -> Q) (j : N),
  QeqS (qsum (fun k => inject_Z (Z.of_N (N.succ k)) * (G (N.succ k) - G k)) j)
       (inject_Z (Z.of_N j) * G j - qsum G j).
Proof.
  intros G j.
  induction j as [| m IH] using N.peano_rect.
  - assert (Pz : (qsum (fun k => inject_Z (Z.of_N (N.succ k)) * (G (N.succ k) - G k)) 0%N == 0%Q)%Q)
      by reflexivity.
    assert (Pz2 : (qsum G 0%N == 0%Q)%Q) by reflexivity.
    assert (P0 : (inject_Z (Z.of_N 0%N) == 0%Q)%Q) by reflexivity.
    assert (P : (qsum (fun k => inject_Z (Z.of_N (N.succ k)) * (G (N.succ k) - G k)) 0%N
              == inject_Z (Z.of_N 0%N) * G 0%N - qsum G 0%N)%Q)
      by (rewrite Pz, Pz2, P0; ring).
    goal_QeqS_from P.
  - pose proof (qeqS_imp_Q _ _ IH) as Pi.
    assert (E1 : (qsum (fun k => inject_Z (Z.of_N (N.succ k)) * (G (N.succ k) - G k)) (N.succ m)
               == qsum (fun k => inject_Z (Z.of_N (N.succ k)) * (G (N.succ k) - G k)) m
                + inject_Z (Z.of_N (N.succ m)) * (G (N.succ m) - G m))%Q)
      by (apply qeqS_imp_Q;
          exact (qsum_succ (fun k => inject_Z (Z.of_N (N.succ k)) * (G (N.succ k) - G k)) m)).
    assert (E2 : (qsum G (N.succ m) == qsum G m + G m)%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ G m)).
    pose proof (injN_succ_eq m) as Pinj.
    assert (P : (qsum (fun k => inject_Z (Z.of_N (N.succ k)) * (G (N.succ k) - G k)) (N.succ m)
              == inject_Z (Z.of_N (N.succ m)) * G (N.succ m) - qsum G (N.succ m))%Q)
      by (rewrite E1, E2, Pi, Pinj; ring).
    goal_QeqS_from P.
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. Period-cancellation identities (addition laws + integrality law).      *)
(* ------------------------------------------------------------------------- *)

Lemma geo_cos : forall (tp : QTrigPair) (alpha : Q) (M : N),
  QeqS ((1 - qt_cos tp alpha)
        * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) M
        + qt_sin tp alpha
        * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) M)
       (1 - qt_cos tp (inject_Z (Z.of_N M) * alpha)).
Proof.
  intros tp alpha M.
  induction M as [| m IH] using N.peano_rect.
  - assert (Ezc : (qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) 0%N == 0%Q)%Q)
      by reflexivity.
    assert (Ezs : (qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) 0%N == 0%Q)%Q)
      by reflexivity.
    assert (Earg : (inject_Z (Z.of_N 0%N) * alpha == 0%Q)%Q)
      by (exact (injN_zero_eq alpha)).
    pose proof (qt_cos_morph tp (inject_Z (Z.of_N 0%N) * alpha) 0%Q Earg) as PM.
    pose proof (qeqS_imp_Q _ _ PM) as PM'.
    hyp_QeqS (qt_cos0 tp) Ec0.
    assert (P12 : QeqS (qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) 0%N
                  * (1 - qt_cos tp alpha)
                + qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) 0%N
                  * qt_sin tp alpha)
                  (0 * (1 - qt_cos tp alpha) + 0 * qt_sin tp alpha))
      by (exact (QeqS_plus _ _ _ _ (QeqS_scale_r _ _ _ (QeqS_of_eq _ _ Ezc))
                                   (QeqS_scale_r _ _ _ (QeqS_of_eq _ _ Ezs)))).
    pose proof (qeqS_imp_Q _ _ P12) as P12'.
    assert (P : ((1 - qt_cos tp alpha)
                 * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) 0%N
                 + qt_sin tp alpha
                 * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) 0%N
                 == 1 - qt_cos tp (inject_Z (Z.of_N 0%N) * alpha))%Q) by lra.
    goal_QeqS_from P.
  - pose proof (qeqS_imp_Q _ _ IH) as Ei1.
    assert (Ec1 : (qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) (N.succ m)
                == qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) m
                 + qt_cos tp (inject_Z (Z.of_N m) * alpha))%Q)
      by (apply qeqS_imp_Q;
          exact (qsum_succ (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) m)).
    assert (Es1 : (qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) (N.succ m)
                == qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) m
                 + qt_sin tp (inject_Z (Z.of_N m) * alpha))%Q)
      by (apply qeqS_imp_Q;
          exact (qsum_succ (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) m)).
    assert (Parg : (alpha + inject_Z (Z.of_N m) * alpha == inject_Z (Z.of_N (N.succ m)) * alpha)%Q)
      by (rewrite injN_succ_eq; ring).
    pose proof (qt_cos_morph tp (alpha + inject_Z (Z.of_N m) * alpha)
                  (inject_Z (Z.of_N (N.succ m)) * alpha) Parg) as PM.
    pose proof (qeqS_imp_Q _ _ PM) as PM'.
    hyp_QeqS (qt_add_cos tp alpha (inject_Z (Z.of_N m) * alpha)) Eadd.
    assert (P : ((1 - qt_cos tp alpha)
                 * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) (N.succ m)
                 + qt_sin tp alpha
                 * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) (N.succ m)
                 == 1 - qt_cos tp (inject_Z (Z.of_N (N.succ m)) * alpha))%Q).
    { rewrite Ec1, Es1.
      assert (Pd : ((1 - qt_cos tp alpha)
                    * (qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) m
                       + qt_cos tp (inject_Z (Z.of_N m) * alpha))
                    + qt_sin tp alpha
                    * (qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) m
                       + qt_sin tp (inject_Z (Z.of_N m) * alpha))
                    == ((1 - qt_cos tp alpha)
                        * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) m
                        + qt_sin tp alpha
                        * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) m)
                   + ((1 - qt_cos tp alpha) * qt_cos tp (inject_Z (Z.of_N m) * alpha)
                      + qt_sin tp alpha * qt_sin tp (inject_Z (Z.of_N m) * alpha)))%Q)
        by ring.
      rewrite Pd, Ei1.
      assert (Ps : ((1 - qt_cos tp alpha) * qt_cos tp (inject_Z (Z.of_N m) * alpha)
                    + qt_sin tp alpha * qt_sin tp (inject_Z (Z.of_N m) * alpha)
                    == qt_cos tp (inject_Z (Z.of_N m) * alpha)
                    - (qt_cos tp alpha * qt_cos tp (inject_Z (Z.of_N m) * alpha)
                       - qt_sin tp alpha * qt_sin tp (inject_Z (Z.of_N m) * alpha)))%Q)
        by ring.
      rewrite Ps. lra. }
    goal_QeqS_from P.
Defined.

Lemma geo_sin : forall (tp : QTrigPair) (alpha : Q) (M : N),
  QeqS ((1 - qt_cos tp alpha)
        * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) M
        - qt_sin tp alpha
        * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) M)
       (- qt_sin tp (inject_Z (Z.of_N M) * alpha)).
Proof.
  intros tp alpha M.
  induction M as [| m IH] using N.peano_rect.
  - assert (Ezc : (qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) 0%N == 0%Q)%Q)
      by reflexivity.
    assert (Ezs : (qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) 0%N == 0%Q)%Q)
      by reflexivity.
    assert (Earg : (inject_Z (Z.of_N 0%N) * alpha == 0%Q)%Q)
      by (exact (injN_zero_eq alpha)).
    pose proof (qt_sin_morph tp (inject_Z (Z.of_N 0%N) * alpha) 0%Q Earg) as PM.
    pose proof (qeqS_imp_Q _ _ PM) as PM'.
    hyp_QeqS (qt_sin0 tp) Es0.
    assert (P12 : QeqS (qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) 0%N
                  * (1 - qt_cos tp alpha)
                - qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) 0%N
                  * qt_sin tp alpha)
                  (0 * (1 - qt_cos tp alpha) - 0 * qt_sin tp alpha))
      by (exact (QeqS_minus _ _ _ _ (QeqS_scale_r _ _ _ (QeqS_of_eq _ _ Ezs))
                                   (QeqS_scale_r _ _ _ (QeqS_of_eq _ _ Ezc)))).
    pose proof (qeqS_imp_Q _ _ P12) as P12'.
    assert (P : ((1 - qt_cos tp alpha)
                 * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) 0%N
                 - qt_sin tp alpha
                 * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) 0%N
                 == - qt_sin tp (inject_Z (Z.of_N 0%N) * alpha))%Q) by lra.
    goal_QeqS_from P.
  - pose proof (qeqS_imp_Q _ _ IH) as Ei2.
    assert (Ec1 : (qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) (N.succ m)
                == qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) m
                 + qt_cos tp (inject_Z (Z.of_N m) * alpha))%Q)
      by (apply qeqS_imp_Q;
          exact (qsum_succ (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) m)).
    assert (Es1 : (qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) (N.succ m)
                == qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) m
                 + qt_sin tp (inject_Z (Z.of_N m) * alpha))%Q)
      by (apply qeqS_imp_Q;
          exact (qsum_succ (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) m)).
    assert (Parg : (alpha + inject_Z (Z.of_N m) * alpha == inject_Z (Z.of_N (N.succ m)) * alpha)%Q)
      by (rewrite injN_succ_eq; ring).
    pose proof (qt_sin_morph tp (alpha + inject_Z (Z.of_N m) * alpha)
                  (inject_Z (Z.of_N (N.succ m)) * alpha) Parg) as PM.
    pose proof (qeqS_imp_Q _ _ PM) as PM'.
    hyp_QeqS (qt_add_sin tp alpha (inject_Z (Z.of_N m) * alpha)) Eadd.
    assert (P : ((1 - qt_cos tp alpha)
                 * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) (N.succ m)
                 - qt_sin tp alpha
                 * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) (N.succ m)
                 == - qt_sin tp (inject_Z (Z.of_N (N.succ m)) * alpha))%Q).
    { rewrite Ec1, Es1.
      assert (Pd : ((1 - qt_cos tp alpha)
                    * (qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) m
                       + qt_sin tp (inject_Z (Z.of_N m) * alpha))
                    - qt_sin tp alpha
                    * (qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) m
                       + qt_cos tp (inject_Z (Z.of_N m) * alpha))
                    == ((1 - qt_cos tp alpha)
                        * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * alpha)) m
                        - qt_sin tp alpha
                        * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * alpha)) m)
                   + ((1 - qt_cos tp alpha) * qt_sin tp (inject_Z (Z.of_N m) * alpha)
                      - qt_sin tp alpha * qt_cos tp (inject_Z (Z.of_N m) * alpha)))%Q)
        by ring.
      rewrite Pd, Ei2.
      assert (Ps : ((1 - qt_cos tp alpha) * qt_sin tp (inject_Z (Z.of_N m) * alpha)
                    - qt_sin tp alpha * qt_cos tp (inject_Z (Z.of_N m) * alpha)
                    == qt_sin tp (inject_Z (Z.of_N m) * alpha)
                       - (qt_sin tp alpha * qt_cos tp (inject_Z (Z.of_N m) * alpha)
                          + qt_cos tp alpha * qt_sin tp (inject_Z (Z.of_N m) * alpha)))%Q)
        by ring.
      rewrite Ps. lra. }
    goal_QeqS_from P.
Defined.

(* The 2x2 system solver: from the two cancellation equalities and a        *)
(* nonzero imaginary part, both partial edge sums vanish.                   *)
Lemma solve2 : forall c s Sr Si : Q,
  QeqS (c * Sr + s * Si) 0 -> QeqS (c * Si - s * Sr) 0 -> QltS 0 (Qabs s) ->
  QeqS Sr 0 * QeqS Si 0.
Proof.
  intros c s Sr Si H1 H2 H3.
  pose proof (qeqS_imp_Q _ _ H1) as P1. pose proof (qeqS_imp_Q _ _ H2) as P2.
  pose proof (qleS_imp_Q _ _ (qsq_ge0 c)) as Pcc0.
  pose proof (qsq_pos_of_abs s H3) as PsspC. hyp_Qlt PsspC Pssp.
  assert (Psum : (0 < c * c + s * s)%Q) by lra.
  assert (Pnz : ~ (c * c + s * s == 0)%Q) by (intro Hz; lra).
  assert (P4 : ((c * Sr + s * Si) * c - (c * Si - s * Sr) * s == (c * c + s * s) * Sr)%Q) by ring.
  pose proof (QeqS_scale_r (c * Sr + s * Si) 0 c H1) as E1c.
  pose proof (QeqS_scale_r (c * Si - s * Sr) 0 s H2) as E2s.
  assert (Pz0 : ((0 * c) - (0 * s) == 0)%Q) by lra.
  pose proof (QeqS_minus _ _ _ _ E1c E2s) as Em.
  assert (P5 : ((c * c + s * s) * Sr == 0)%Q).
  { pose proof (qeqS_imp_Q _ _ Em) as Em'.
    pose proof (qeqS_imp_Q _ _ E1c) as E1c'.
    pose proof (qeqS_imp_Q _ _ E2s) as E2s'.
    lra. }
  assert (P5Q : QeqS ((c * c + s * s) * Sr) 0) by (exact (QeqS_of_eq _ _ P5)).
  assert (PSr0 : QeqS Sr 0).
  { pose proof (qeqS_imp_Q _ _ P5Q) as P5Q'.
    assert (Pinv1 : ((c * c + s * s) * (1 / (c * c + s * s)) == 1)%Q).
    { assert (Pconv : ((c * c + s * s) * (1 / (c * c + s * s))
                    == (c * c + s * s) * / (c * c + s * s))%Q) by (unfold Qdiv; ring).
      rewrite Pconv. exact (Qmult_inv_r (c * c + s * s) Pnz). }
    assert (P5r : (Sr * (c * c + s * s) == 0)%Q) by lra.
    pose proof (QeqS_of_eq _ _ (scale0 (c * c + s * s) Sr P5r Pinv1)) as PSr0'.
    exact PSr0'. }
  assert (P7 : ((c * Si - s * Sr) * c + (c * Sr + s * Si) * s == (c * c + s * s) * Si)%Q) by ring.
  pose proof (QeqS_scale_r (c * Si - s * Sr) 0 c H2) as E2c.
  pose proof (QeqS_scale_r (c * Sr + s * Si) 0 s H1) as E1s.
  assert (Pz0' : ((0 * c) - (0 * s) == 0)%Q) by lra.
  pose proof (QeqS_minus _ _ _ _ E2c E1s) as Em2.
  assert (P8 : ((c * c + s * s) * Si == 0)%Q).
  { pose proof (qeqS_imp_Q _ _ Em2) as Em2'.
    pose proof (qeqS_imp_Q _ _ E2c) as E2c'.
    pose proof (qeqS_imp_Q _ _ E1s) as E1s'.
    lra. }
  assert (P8Q : QeqS ((c * c + s * s) * Si) 0) by (exact (QeqS_of_eq _ _ P8)).
  assert (PSi0 : QeqS Si 0).
  { pose proof (qeqS_imp_Q _ _ P8Q) as P8Q'.
    assert (Pinv1 : ((c * c + s * s) * (1 / (c * c + s * s)) == 1)%Q).
    { assert (Pconv : ((c * c + s * s) * (1 / (c * c + s * s))
                    == (c * c + s * s) * / (c * c + s * s))%Q) by (unfold Qdiv; ring).
      rewrite Pconv. exact (Qmult_inv_r (c * c + s * s) Pnz). }
    assert (P8r : (Si * (c * c + s * s) == 0)%Q) by lra.
    pose proof (QeqS_of_eq _ _ (scale0 (c * c + s * s) Si P8r Pinv1)) as PSi0'.
    exact PSi0'. }
  split.
  - exact PSr0.
  - exact PSi0.
Defined.

(* Both edge sums vanish over one full period. Premises: the period match   *)
(* (M * (h * iM) == h), the inverse law (iM * M == 1), the integrality laws *)
(* at h, and the small-angle window giving a nonzero imaginary part.        *)
Lemma period_zeros : forall (tp : QTrigPair) (hl iM : Q) (M : N),
  QeqS (inject_Z (Z.of_N M) * (hl * iM)) hl ->
  QeqS (iM * inject_Z (Z.of_N M)) 1 ->
  QeqS (qt_cos tp hl) 1 ->
  QeqS (qt_sin tp hl) 0 ->
  QleS 0 (hl * iM) -> QleS (hl * iM) (1#2) -> QltS 0 (hl * iM) ->
  QeqS (qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))) M) 0
  * QeqS (qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M) 0.
Proof.
  intros tp hl iM M Hm Him Hc1 Hs1 Ha0 Ha1 Ha2.
  pose proof (qeqS_imp_Q _ _ Him) as Pim.
  assert (Pimc : (inject_Z (Z.of_N M) * iM == 1)%Q)
    by (rewrite (Qmult_comm (inject_Z (Z.of_N M)) iM); exact Pim).
  assert (Pmarg : (inject_Z (Z.of_N M) * (hl * iM) == hl * (inject_Z (Z.of_N M) * iM))%Q)
    by ring.
  pose proof (qeqS_imp_Q _ _ Hc1) as Pc1.
  pose proof (qeqS_imp_Q _ _ Hs1) as Ps1.
  assert (Pt : (inject_Z (Z.of_N M) * (hl * iM) == hl)%Q)
    by (rewrite Pmarg, Pimc, Qmult_1_r; reflexivity).
  pose proof (geo_cos tp (hl * iM) M) as EG. pose proof (qeqS_imp_Q _ _ EG) as PG0.
  pose proof (qt_cos_morph tp (inject_Z (Z.of_N M) * (hl * iM)) hl Pt) as PMc.
  pose proof (qeqS_imp_Q _ _ PMc) as PMc'.
  pose proof (geo_sin tp (hl * iM) M) as ES. pose proof (qeqS_imp_Q _ _ ES) as PS0.
  pose proof (qt_sin_morph tp (inject_Z (Z.of_N M) * (hl * iM)) hl Pt) as PMs.
  pose proof (qeqS_imp_Q _ _ PMs) as PMs'.
  assert (PGl : ((1 - qt_cos tp (hl * iM))
              * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))) M
            + qt_sin tp (hl * iM)
              * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M
            == 0)%Q) by lra.
  assert (PSl : ((1 - qt_cos tp (hl * iM))
              * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M
            - qt_sin tp (hl * iM)
              * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))) M
            == 0)%Q) by lra.
  hyp_Qle Ha0 Pa0. hyp_Qle Ha1 Pa1. hyp_Qlt Ha2 Pa2.
  pose proof (qleS_imp_Q _ _ (qt_sin_lb tp (hl * iM) Ha0 Ha1)) as Plb.
  assert (P12 : (0 < (1#2))%Q) by (unfold Qlt; cbn [Qnum Qden]; lia).
  pose proof (Qmult_lt_compat_r 0 (hl * iM) (1#2) P12 Pa2) as Pm12.
  rewrite Qmult_0_l in Pm12. rewrite (Qmult_comm (hl * iM) (1#2)) in Pm12.
  assert (H3' : QltS 0 (Qabs (qt_sin tp (hl * iM)))).
  { assert (Pz : (0 < Qabs (qt_sin tp (hl * iM)))%Q) by lra.
    goal_QltS_from Pz. }
  assert (EG2 : QeqS ((1 - qt_cos tp (hl * iM))
                      * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))) M
                      + qt_sin tp (hl * iM)
                      * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M) 0)
    by (exact (QeqS_of_eq _ _ PGl)).
  assert (PS2 : QeqS ((1 - qt_cos tp (hl * iM))
                      * qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M
                      - qt_sin tp (hl * iM)
                      * qsum (fun k => qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))) M) 0)
    by (exact (QeqS_of_eq _ _ PSl)).
  exact (solve2 (1 - qt_cos tp (hl * iM)) (qt_sin tp (hl * iM)) _ _ EG2 PS2 H3').
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. The middle-term cancellation: g(0) + sum(Dg_k * (1 - t_k)) == 0.       *)
(*    Real part.                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma cellref_zero : forall (tp : QTrigPair) (hl iM : Q) (M : N),
  QeqS (inject_Z (Z.of_N M) * (hl * iM)) hl ->
  QeqS (iM * inject_Z (Z.of_N M)) 1 ->
  QeqS (qt_cos tp hl) 1 ->
  QeqS (qt_sin tp hl) 0 ->
  QleS 0 (hl * iM) -> QleS (hl * iM) (1#2) -> QltS 0 (hl * iM) ->
  QeqS (qt_cos tp (hl * 0)
        + qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                         - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))
                * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M) 0.
Proof.
  intros tp hl iM M Hm Him Hc1 Hs1 Ha0 Ha1 Ha2.
  destruct (period_zeros tp hl iM M Hm Him Hc1 Hs1 Ha0 Ha1 Ha2) as [PSr PSi].
  pose proof (qeqS_imp_Q _ _ Him) as Pim.
  assert (Pimc : (inject_Z (Z.of_N M) * iM == 1)%Q)
    by (rewrite (Qmult_comm (inject_Z (Z.of_N M)) iM); exact Pim).
  assert (Pmarg : (inject_Z (Z.of_N M) * (hl * iM) == hl * (inject_Z (Z.of_N M) * iM))%Q)
    by ring.
  assert (Pgm : QeqS (qt_cos tp (inject_Z (Z.of_N M) * (hl * iM))) (qt_cos tp hl))
    by (apply (qt_cos_morph tp (inject_Z (Z.of_N M) * (hl * iM)) hl);
        rewrite Pmarg, Pimc, Qmult_1_r; reflexivity).
  pose proof (qeqS_imp_Q _ _
    (teles (fun k => qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))) M)) as PT0.
  assert (Pg0 : QeqS (qt_cos tp (inject_Z (Z.of_N 0%N) * (hl * iM))) (qt_cos tp 0))
    by (exact (qt_cos_morph tp _ _ (injN_zero_eq (hl * iM)))).
  hyp_QeqS (qt_cos0 tp) Ec0.
  assert (GC : QeqS (qt_cos tp (inject_Z (Z.of_N M) * (hl * iM))) 1)
    by (exact (QeqS_trans' _ _ _ Pgm Hc1)).
  assert (GC0 : QeqS (qt_cos tp (inject_Z (Z.of_N 0%N) * (hl * iM))) 1)
    by (exact (QeqS_trans' _ _ _ Pg0 (QeqS_of_eq _ _ Ec0))).
  assert (PD1 : QeqS (qsum (fun k => qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                           - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))) M) 0).
  { assert (Pmm : QeqS (qt_cos tp (inject_Z (Z.of_N M) * (hl * iM))
                        - qt_cos tp (inject_Z (Z.of_N 0%N) * (hl * iM))) (1 - 1))
      by (exact (QeqS_minus _ _ _ _ GC GC0)).
    assert (Pr2 : ((1 - 1) == 0)%Q) by ring.
    exact (QeqS_trans' _ _ _ (QeqS_of_eq _ _ PT0)
             (QeqS_trans' _ _ _ Pmm (QeqS_of_eq _ _ Pr2))). }
  pose proof (qeqS_imp_Q _ _
    (qsum_neg_scalar (fun k => inject_Z (Z.of_N (N.succ k))
                     * (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                        - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))) iM M)) as PNeg.
  assert (PWfin : QeqS (qsum (fun k => inject_Z (Z.of_N (N.succ k))
                              * (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                                 - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))) M)
                       (inject_Z (Z.of_N M))).
  { pose proof (wshift (fun k => qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))) M) as PW0C.
    pose proof (QeqS_scale_l (inject_Z (Z.of_N M)) (qt_cos tp (inject_Z (Z.of_N M) * (hl * iM))) 1 GC) as PS1.
    pose proof (QeqS_minus _ _ _ _ PS1 PSr) as PEmC.
    pose proof (QeqS_trans' _ _ _ PW0C PEmC) as PCh.
    assert (PrmC : QeqS (inject_Z (Z.of_N M) * 1 - 0) (inject_Z (Z.of_N M))).
    { assert (Prm : ((inject_Z (Z.of_N M) * 1 - 0) == inject_Z (Z.of_N M))%Q) by ring.
      exact (QeqS_of_eq _ _ Prm). }
    exact (QeqS_trans' _ _ _ PCh PrmC). }
  assert (PTdA : QeqS
    (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))
            * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M)
    (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))
            + (0 - (iM * (inject_Z (Z.of_N (N.succ k))
                       * (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                          - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))))))) M)).
  { apply (qsum_ext _ _ M). intro k.
    assert (Pr : ((qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                  - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))
                 * (1 - inject_Z (Z.of_N (N.succ k)) * iM)
              == (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                  - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))
              + (0 - (iM * (inject_Z (Z.of_N (N.succ k))
                         * (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                            - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))))))%Q) by ring.
    exact (QeqS_of_eq _ _ Pr). }
  assert (PTdB : QeqS
    (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))
            + (0 - (iM * (inject_Z (Z.of_N (N.succ k))
                       * (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                          - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))))))) M)
    (qsum (fun k => qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM))) M
     + qsum (fun k => 0 - (iM * (inject_Z (Z.of_N (N.succ k))
                               * (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                                  - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))))) M)).
  { exact (qsum_add
      (fun k => qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))
      (fun k => 0 - (iM * (inject_Z (Z.of_N (N.succ k))
                         * (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                            - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))))) M). }
  assert (Pz2 : QeqS 0 0).
  { assert (Pr : (0 == 0)%Q) by ring.
    exact (QeqS_of_eq _ _ Pr). }
  assert (Psc : QeqS (iM * qsum (fun k => inject_Z (Z.of_N (N.succ k))
                                   * (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                                      - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))) M) 1)
    by (exact (QeqS_trans' _ _ _ (QeqS_scale_l iM _ _ PWfin) Him)).
  assert (PD4 : QeqS (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                                     - qt_cos tp (inject_Z (Z.of_N k) * (hl * iM)))
                             * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M)
                     (0 + (0 - 1))).
  { exact (QeqS_trans' _ _ _ PTdA
            (QeqS_trans' _ _ _ PTdB
              (QeqS_trans' _ _ _ (QeqS_plus _ _ _ _ PD1 (QeqS_of_eq _ _ PNeg))
                (QeqS_plus _ _ _ _ Pz2 (QeqS_minus _ _ _ _ Pz2 Psc))))). }
  assert (Pa0 : QeqS (qt_cos tp (hl * 0)) (qt_cos tp 0))
    by (exact (qt_cos_morph tp _ _ (Qmult_0_r hl))).
  assert (Pz0 : QeqS (qt_cos tp (hl * 0)) 1)
    by (exact (QeqS_trans' _ _ _ Pa0 (QeqS_of_eq _ _ Ec0))).
  assert (Pring : (1 + (0 + (0 - 1)) == 0)%Q) by ring.
  exact (QeqS_trans' _ _ _ (QeqS_plus _ _ _ _ Pz0 PD4) (QeqS_of_eq _ _ Pring)).
Defined.

(* The imaginary-part middle-term cancellation. *)
Lemma cellref_zero_im : forall (tp : QTrigPair) (hl iM : Q) (M : N),
  QeqS (inject_Z (Z.of_N M) * (hl * iM)) hl ->
  QeqS (iM * inject_Z (Z.of_N M)) 1 ->
  QeqS (qt_cos tp hl) 1 ->
  QeqS (qt_sin tp hl) 0 ->
  QleS 0 (hl * iM) -> QleS (hl * iM) (1#2) -> QltS 0 (hl * iM) ->
  QeqS (qt_sin tp (hl * 0)
        + qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                         - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))
                * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M) 0.
Proof.
  intros tp hl iM M Hm Him Hc1 Hs1 Ha0 Ha1 Ha2.
  destruct (period_zeros tp hl iM M Hm Him Hc1 Hs1 Ha0 Ha1 Ha2) as [PSr PSi].
  pose proof (qeqS_imp_Q _ _ PSi) as Psi.
  pose proof (qeqS_imp_Q _ _ Him) as Pim.
  assert (Pimc : (inject_Z (Z.of_N M) * iM == 1)%Q)
    by (rewrite (Qmult_comm (inject_Z (Z.of_N M)) iM); exact Pim).
  assert (Pmarg : (inject_Z (Z.of_N M) * (hl * iM) == hl * (inject_Z (Z.of_N M) * iM))%Q)
    by ring.
  assert (Pgm : QeqS (qt_sin tp (inject_Z (Z.of_N M) * (hl * iM))) (qt_sin tp hl))
    by (apply (qt_sin_morph tp (inject_Z (Z.of_N M) * (hl * iM)) hl);
        rewrite Pmarg, Pimc, Qmult_1_r; reflexivity).
  pose proof (qeqS_imp_Q _ _
    (teles (fun k => qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M)) as PT0.
  assert (Pg0 : QeqS (qt_sin tp (inject_Z (Z.of_N 0%N) * (hl * iM))) (qt_sin tp 0))
    by (exact (qt_sin_morph tp _ _ (injN_zero_eq (hl * iM)))).
  hyp_QeqS (qt_sin0 tp) Es0.
  assert (GS : QeqS (qt_sin tp (inject_Z (Z.of_N M) * (hl * iM))) 0)
    by (exact (QeqS_trans' _ _ _ Pgm Hs1)).
  assert (GS0 : QeqS (qt_sin tp (inject_Z (Z.of_N 0%N) * (hl * iM))) 0)
    by (exact (QeqS_trans' _ _ _ Pg0 (QeqS_of_eq _ _ Es0))).
  assert (PD1 : QeqS (qsum (fun k => qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                           - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M) 0).
  { assert (Pmm : QeqS (qt_sin tp (inject_Z (Z.of_N M) * (hl * iM))
                        - qt_sin tp (inject_Z (Z.of_N 0%N) * (hl * iM))) (0 - 0))
      by (exact (QeqS_minus _ _ _ _ GS GS0)).
    assert (Pr2 : ((0 - 0) == 0)%Q) by ring.
    exact (QeqS_trans' _ _ _ (QeqS_of_eq _ _ PT0)
             (QeqS_trans' _ _ _ Pmm (QeqS_of_eq _ _ Pr2))). }
  pose proof (qeqS_imp_Q _ _
    (qsum_neg_scalar (fun k => inject_Z (Z.of_N (N.succ k))
                     * (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                        - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))) iM M)) as PNeg.
  assert (PWfinC : QeqS (qsum (fun k => inject_Z (Z.of_N (N.succ k))
                              * (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                                 - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))) M) 0).
  { pose proof (wshift (fun k => qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M) as PW0C.
    pose proof (QeqS_scale_l (inject_Z (Z.of_N M))
                  (qt_sin tp (inject_Z (Z.of_N M) * (hl * iM))) 0 GS) as PSc.
    assert (PZ0 : QeqS (inject_Z (Z.of_N M) * 0) 0).
    { assert (Prz : ((inject_Z (Z.of_N M) * 0) == 0)%Q) by (apply Qmult_0_r).
      exact (QeqS_of_eq _ _ Prz). }
    assert (PGm0 : QeqS (inject_Z (Z.of_N M) * (qt_sin tp (inject_Z (Z.of_N M) * (hl * iM)))) 0)
      by (exact (QeqS_trans' _ _ _ PSc PZ0)).
    assert (Pmm : QeqS (inject_Z (Z.of_N M) * (qt_sin tp (inject_Z (Z.of_N M) * (hl * iM)))
                        - qsum (fun k => qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M)
                       (0 - 0))
      by (exact (QeqS_minus _ _ _ _ PGm0 (QeqS_of_eq _ _ Psi))).
    assert (Pr2 : ((0 - 0) == 0)%Q) by ring.
    exact (QeqS_trans' _ _ _ PW0C (QeqS_trans' _ _ _ Pmm (QeqS_of_eq _ _ Pr2))). }
  assert (PTdA : QeqS
    (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))
            * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M)
    (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))
            + (0 - (iM * (inject_Z (Z.of_N (N.succ k))
                       * (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                          - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))))))) M)).
  { apply (qsum_ext _ _ M). intro k.
    assert (Pr : ((qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                  - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))
                 * (1 - inject_Z (Z.of_N (N.succ k)) * iM)
              == (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                  - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))
              + (0 - (iM * (inject_Z (Z.of_N (N.succ k))
                         * (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                            - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))))))%Q) by ring.
    exact (QeqS_of_eq _ _ Pr). }
  assert (PTdB : QeqS
    (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))
            + (0 - (iM * (inject_Z (Z.of_N (N.succ k))
                       * (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                          - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))))))) M)
    (qsum (fun k => qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM))) M
     + qsum (fun k => 0 - (iM * (inject_Z (Z.of_N (N.succ k))
                               * (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                                  - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))))) M)).
  { exact (qsum_add
      (fun k => qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))
      (fun k => 0 - (iM * (inject_Z (Z.of_N (N.succ k))
                         * (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                            - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))))) M). }
  assert (Pz2 : QeqS 0 0).
  { assert (Pr : (0 == 0)%Q) by ring.
    exact (QeqS_of_eq _ _ Pr). }
  assert (Psc : QeqS (iM * qsum (fun k => inject_Z (Z.of_N (N.succ k))
                                   * (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                                      - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))) M) 0).
  { assert (P0w : ((iM * 0) == 0)%Q) by (apply Qmult_0_r).
    exact (QeqS_trans' _ _ _ (QeqS_scale_l iM _ _ PWfinC) (QeqS_of_eq _ _ P0w)). }
  assert (PD4 : QeqS (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (hl * iM))
                                     - qt_sin tp (inject_Z (Z.of_N k) * (hl * iM)))
                             * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M)
                     (0 + (0 - 0))).
  { exact (QeqS_trans' _ _ _ PTdA
            (QeqS_trans' _ _ _ PTdB
              (QeqS_trans' _ _ _ (QeqS_plus _ _ _ _ PD1 (QeqS_of_eq _ _ PNeg))
                (QeqS_plus _ _ _ _ Pz2 (QeqS_minus _ _ _ _ Pz2 Psc))))). }
  assert (Pa0 : QeqS (qt_sin tp (hl * 0)) (qt_sin tp 0))
    by (exact (qt_sin_morph tp _ _ (Qmult_0_r hl))).
  assert (Pz0 : QeqS (qt_sin tp (hl * 0)) 0)
    by (exact (QeqS_trans' _ _ _ Pa0 (QeqS_of_eq _ _ Es0))).
  assert (Pring : (0 + (0 + (0 - 0)) == 0)%Q) by ring.
  exact (QeqS_trans' _ _ _ (QeqS_plus _ _ _ _ Pz0 PD4) (QeqS_of_eq _ _ Pring)).
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Prefix counting over thresholds: peano_count facts, the threshold      *)
(*    counter, its prefix characterization, and the jump-sum lemma.          *)
(* ------------------------------------------------------------------------- *)

Lemma pc_le : forall (b : N -> bool) (M : N), NleS (peano_count b M) M.
Proof.
  intros b M.
  induction M as [| m IH] using N.peano_rect.
  - assert (P : (0 <= 0)%N) by lia. exact (Nle_le_NleS 0 0 P).
  - pose proof (peano_count_succ b m) as PS. hyp_NeqS PS Ps.
    hyp_Nle IH Pih.
    assert (P : (peano_count b m + (if b m then 1%N else 0%N) <= N.succ m)%N)
      by (destruct (b m); lia).
    rewrite Ps. exact (Nle_le_NleS _ _ P).
Defined.

Lemma pc_all_true : forall (b : N -> bool) (M : N),
  (forall k : N, NltS k M -> BoolEq (b k) true) -> NeqS (peano_count b M) M.
Proof.
  intros b M.
  induction M as [| m IH] using N.peano_rect; intros Hall.
  - reflexivity.
  - pose proof (peano_count_succ b m) as PS. hyp_NeqS PS Ps.
    pose proof (Hall m (NltS_succ_diag m)) as Hm.
    pose proof (IH (fun k Hk => Hall k (NltS_leS_succ k m Hk))) as Pih.
    hyp_NeqS Pih PihE.
    rewrite Ps. destruct (b m) eqn:Eb.
    + rewrite PihE.
      assert (Pz : (m + (if true then 1%N else 0%N) = N.succ m)%N)
        by (exact (N.add_1_r m)).
      goal_NeqS_from Pz.
    + exfalso. destruct (BoolEq_true_false_empty (BoolEq_sym _ _ Hm)).
Defined.

Lemma pc_prefix : forall (b : N -> bool) (M j : N),
  NeqS j (peano_count b M) ->
  (forall k l : N, NleS k l -> NltS l M -> BoolEq (b l) true -> BoolEq (b k) true) ->
  (forall k : N, NltS k M -> BoolEq (b k) (N.ltb k j)).
Proof.
  intros b M.
  induction M as [| m IH] using N.peano_rect; intros j Hj Hmono k Hk.
  - hyp_NeqS Hj Pj. assert (Ej : j = 0%N) by (rewrite Pj; reflexivity).
    subst j. hyp_Nlt Hk Pk. lia.
  - hyp_NeqS Hj Pj. pose proof (peano_count_succ b m) as PS. hyp_NeqS PS Ps2.
    assert (Pj2 : (j = peano_count b m + (if b m then 1%N else 0%N))%N)
      by (rewrite Pj, Ps2; reflexivity).
    pose proof (pc_le b m) as Ple. hyp_Nle Ple Pple.
    destruct (b m) eqn:Em.
    + assert (Pall : (forall k : N, NltS k m -> BoolEq (b k) true)).
      { intros k0 Hk0.
        hyp_Nlt Hk0 Pk0.
        assert (Hbm : BoolEq (b m) true) by (rewrite Em; reflexivity).
        assert (Pl : NleS k0 m) by (assert (Pq : (k0 <= m)%N) by lia; exact (Nle_le_NleS k0 m Pq)).
        exact (Hmono k0 m Pl (NltS_succ_diag m) Hbm). }
      pose proof (pc_all_true b m Pall) as PA. hyp_NeqS PA Pam.
      assert (Ej2 : (j = N.succ m)%N)
        by (rewrite Pj2, Pam; exact (N.add_1_r m)).
      rewrite Ej2. destruct (N.ltb k (N.succ m)) eqn:Ek.
      * assert (Hbm : BoolEq (b m) true) by (rewrite Em; reflexivity).
        pose proof (proj1 (N.ltb_lt k (N.succ m)) Ek) as Pklt.
        assert (Pl : NleS k m) by (assert (Pq : (k <= m)%N) by lia; exact (Nle_le_NleS k m Pq)).
        exact (Hmono k m Pl (NltS_succ_diag m) Hbm).
      * exfalso. hyp_Nlt Hk Pk1.
        pose proof (proj1 (N.ltb_ge k (N.succ m)) Ek) as Pk2. lia.
    + assert (Ej2 : (j = peano_count b m)%N)
        by (rewrite Pj2; exact (N.add_0_r (peano_count b m))).
      rewrite Ej2.
      destruct (N.eq_dec k m) as [Ekm | Ekm].
      * subst k. rewrite Em.
        destruct (N.ltb m (peano_count b m)) eqn:El.
        -- exfalso. hyp_Nle (pc_le b m) Ple2.
           pose proof (proj1 (N.ltb_lt m (peano_count b m)) El) as Plt. lia.
        -- exact (booleq_refl false).
      * assert (Plt : (k < m)%N) by (hyp_Nlt Hk Pk0; lia).
        assert (Hjr : NeqS (peano_count b m) (peano_count b m))
          by (goal_NeqS_eq (eq_refl (peano_count b m))).
        assert (Hkm : NltS k m).
        { assert (Pk1 : (k < m)%N) by lia.
          unfold NltS. destruct (N.ltb k m) eqn:Ex.
          - exact (booleq_refl true).
          - exfalso. pose proof (proj1 (N.ltb_ge k m) Ex) as Pge. lia. }
        pose proof (IH (peano_count b m) Hjr
          (fun k0 l0 Hkl Hlm Hbl => Hmono k0 l0 Hkl (NltS_leS_succ l0 m Hlm) Hbl)
          k Hkm) as R.
        exact R.
Defined.

Definition tcount (iM : Q) (M : N) (x : Q) : N :=
  peano_count (fun k => Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) x) M.

Lemma tcount_prefix : forall (iM : Q) (M : N) (x : Q), QleS 0 iM ->
  forall k : N, NltS k M ->
  BoolEq (Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) x) (N.ltb k (tcount iM M x)).
Proof.
  intros iM M x HiM.
  apply (pc_prefix (fun k => Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) x)
                   M (tcount iM M x)).
  - assert (Ptid : (tcount iM M x
                = peano_count (fun k => Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) x) M)%N)
      by reflexivity.
    goal_NeqS_eq Ptid.
  - intros k l Hkl HlM Hbl.
    destruct (Qle_bool (inject_Z (Z.of_N (N.succ l)) * iM) x) eqn:Eql.
    + pose proof (proj1 (Qle_bool_iff _ _) Eql) as Pbl.
      hyp_Qle HiM PiM.
      assert (Hkle : NleS (N.succ k) (N.succ l)).
      { assert (Pl : (k <= l)%N) by (hyp_Nle Hkl P; lia).
        apply Nle_le_NleS. lia. }
      pose proof (qleS_imp_Q _ _ (injN_mono (N.succ k) (N.succ l) Hkle)) as Pmono.
      pose proof (Qmult_le_compat_r _ _ _ Pmono PiM) as Pq.
      pose proof (Qle_trans _ _ _ Pq Pbl) as Pfin.
      assert (Eb : (Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) x = true)%bool)
        by (apply Qle_bool_iff; exact Pfin).
      rewrite Eb. exact (booleq_refl true).
    + exfalso. destruct (BoolEq_true_false_empty (BoolEq_sym _ _ Hbl)).
Defined.

Lemma tcount_le : forall (iM : Q) (M : N) (x : Q), NleS (tcount iM M x) M.
Proof.
  intros iM M x. exact (pc_le (fun k => Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) x) M).
Defined.

Lemma pj_sum : forall (G : N -> Q) (b : N -> bool) (j M : N),
  NleS j M ->
  (forall k : N, NltS k M -> BoolEq (b k) (N.ltb k j)) ->
  QeqS (qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) M) (G j - G 0%N).
Proof.
  intros G b j M.
  induction M as [| m IH] using N.peano_rect; intros Hle Hb.
  - hyp_Nle Hle Pj0. assert (Ej : j = 0%N) by lia. subst j.
    assert (Pz : (qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) 0%N == 0%Q)%Q)
      by reflexivity.
    assert (P : (qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) 0%N
              == G 0%N - G 0%N)%Q) by (rewrite Pz; ring).
    goal_QeqS_from P.
  - hyp_Nle Hle Pm.
    pose proof (Hb m (NltS_succ_diag m)) as Hbm.
    destruct (N.ltb m j) eqn:Em.
    + pose proof (proj1 (N.ltb_lt m j) Em) as Pmj.
      assert (Ej : j = N.succ m) by lia.
      assert (El : (N.ltb m j = true)%bool) by (apply N.ltb_lt; lia).
      rewrite Ej in Hb.
      rewrite Ej.
      destruct (b m) eqn:Eb.
      * assert (EI : (forall k : N, NltS k m -> BoolEq (b k) true)).
        { intros k Hk. hyp_Nlt Hk Pk.
          pose proof (Hb k (NltS_leS_succ k m Hk)) as Rk.
          assert (El2 : (N.ltb k (N.succ m) = true)%bool) by (apply N.ltb_lt; lia).
          rewrite El2 in Rk. exact Rk. }
        assert (Et : QeqS (qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) m)
                           (qsum (fun k => G (N.succ k) - G k) m)).
        { apply (qsum_char _ _ m). intros k Hk.
          pose proof (EI k Hk) as Rk. destruct (b k) eqn:Eb2.
          - assert (Pr : (((G (N.succ k) - G k) * (if true then 1 else 0))%Q
                        == (G (N.succ k) - G k))%Q) by ring.
            exact (QeqS_of_eq _ _ Pr).
          - exfalso.
            destruct (BoolEq_false_true_empty Rk). }
        pose proof (qeqS_imp_Q _ _ Et) as Pete.
        pose proof (qeqS_imp_Q _ _ (teles G m)) as Pte.
        assert (E1 : (qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) (N.succ m)
                   == qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) m
                    + (G (N.succ m) - G m) * (if b m then 1 else 0))%Q)
          by (apply qeqS_imp_Q;
              exact (qsum_succ (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) m)).
        assert (Ept : ((G (N.succ m) - G m) * (if b m then 1 else 0) == G (N.succ m) - G m)%Q).
        { rewrite Eb. assert (Pr : (((G (N.succ m) - G m) * (if true then 1 else 0))%Q
                                  == (G (N.succ m) - G m))%Q) by ring. exact Pr. }
        assert (P : (qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) (N.succ m)
                  == G (N.succ m) - G 0%N)%Q) by (rewrite E1, Pete, Pte, Ept; ring).
        goal_QeqS_from P.
      * exfalso. destruct (BoolEq_false_true_empty Hbm).
    + assert (EI : (forall k : N, NltS k m -> BoolEq (b k) (N.ltb k j)))
        by (intros k Hk; exact (Hb k (NltS_leS_succ k m Hk))).
      assert (Hle2 : NleS j m).
      { pose proof (proj1 (N.ltb_ge m j) Em) as Pge.
        assert (Pjle : (j <= m)%N) by lia.
        exact (Nle_le_NleS j m Pjle). }
      pose proof (qeqS_imp_Q _ _ (IH Hle2 EI)) as Pi.
      assert (E1 : (qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) (N.succ m)
                 == qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) m
                  + (G (N.succ m) - G m) * (if b m then 1 else 0))%Q)
        by (apply qeqS_imp_Q;
            exact (qsum_succ (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) m)).
      destruct (b m) eqn:Eb.
      * exfalso. destruct (BoolEq_true_false_empty Hbm).
      * assert (Ept : ((G (N.succ m) - G m) * (if b m then 1 else 0) == 0)%Q).
        { rewrite Eb. assert (Pr : (((G (N.succ m) - G m) * (if false then 1 else 0))%Q
                                  == 0%Q)) by ring. exact Pr. }
        assert (P : (qsum (fun k => (G (N.succ k) - G k) * (if b k then 1 else 0)) (N.succ m)
                  == G j - G 0%N)%Q) by lra.
        goal_QeqS_from P.
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. The regroup identity: the edge-fold over the orbit equals the          *)
(*    threshold-count-weighted telescoping sum (exact, no error term).       *)
(* ------------------------------------------------------------------------- *)

Lemma regroup_id : forall (GN : N -> Q) (u : N -> Q) (iM : Q) (M N0 : N),
  NleS 1%N M -> QleS 0 iM ->
  QeqS (qsum (fun n => GN (tcount iM M (u n))) N0)
       (inject_Z (Z.of_N N0) * GN 0%N
        + qsum (fun k => (GN (N.succ k) - GN k)
                  * (inject_Z (Z.of_N N0)
                     - inject_Z (Z.of_N (count_lt u N0
                          (inject_Z (Z.of_N (N.succ k)) * iM))))) M).
Proof.
  intros GN u iM M N0 HM HiM.
  induction N0 as [| n IHN] using N.peano_rect.
  - assert (Pz1 : (qsum (fun k => GN (tcount iM M (u k))) 0%N == 0%Q)%Q) by reflexivity.
    assert (A1 : (inject_Z (Z.of_N 0%N) * GN 0%N == 0%Q)%Q) by (apply injN_zero_eq).
    assert (A2 : QeqS (qsum (fun k => (GN (N.succ k) - GN k)
                          * (inject_Z (Z.of_N 0%N)
                             - inject_Z (Z.of_N (count_lt u 0%N
                                  (inject_Z (Z.of_N (N.succ k)) * iM))))) M) 0).
    { apply qsum_zero_f. intro k.
      assert (E0k : (count_lt u 0%N (inject_Z (Z.of_N (N.succ k)) * iM) = 0%N))
        by reflexivity.
      rewrite E0k.
      assert (Pr : ((GN (N.succ k) - GN k)
                  * (inject_Z (Z.of_N 0%N) - inject_Z (Z.of_N 0%N)) == 0)%Q) by ring.
      goal_QeqS_from Pr. }
    assert (P : (qsum (fun k => GN (tcount iM M (u k))) 0%N
              == inject_Z (Z.of_N 0%N) * GN 0%N
               + qsum (fun k => (GN (N.succ k) - GN k)
                         * (inject_Z (Z.of_N 0%N)
                            - inject_Z (Z.of_N (count_lt u 0%N
                                 (inject_Z (Z.of_N (N.succ k)) * iM))))) M)%Q).
    { pose proof (qeqS_imp_Q _ _ A2) as A2'. lra. }
    goal_QeqS_from P.
  - pose proof (qeqS_imp_Q _ _ IHN) as PI0.
    assert (Ecs : (forall t : Q,
      inject_Z (Z.of_N (count_lt u (N.succ n) t))
      == inject_Z (Z.of_N (count_lt u n t))
         + (if negb (Qle_bool t (u n)) then 1 else 0))%Q).
    { intro t. pose proof (count_lt_succ u n t) as CS. hyp_NeqS CS Pc.
      assert (P : (inject_Z (Z.of_N (count_lt u (N.succ n) t))
                == inject_Z (Z.of_N (count_lt u n t))
                   + (if negb (Qle_bool t (u n)) then 1 else 0))%Q).
      { rewrite Pc, injN_add_eq.
        destruct (negb (Qle_bool t (u n))).
        - assert (E1 : (inject_Z (Z.of_N 1%N) == 1)%Q) by reflexivity.
          rewrite E1. reflexivity.
        - assert (E0 : (inject_Z (Z.of_N 0%N) == 0)%Q) by reflexivity.
          rewrite E0. ring. }
      exact P. }
    assert (EL : (qsum (fun m => GN (tcount iM M (u m))) (N.succ n)
               == qsum (fun m => GN (tcount iM M (u m))) n
                + GN (tcount iM M (u n)))%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ (fun m => GN (tcount iM M (u m))) n)).
    assert (Hpf : (forall k : N, NltS k M ->
                BoolEq (Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n))
                       (N.ltb k (tcount iM M (u n)))))
      by (intro k; exact (tcount_prefix iM M (u n) HiM k)).
    pose proof (pc_le (fun k => Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n)) M) as Ptl.
    pose proof (pj_sum GN (fun k => Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n))
                     (tcount iM M (u n)) M Ptl Hpf) as EP.
    pose proof (qeqS_imp_Q _ _ EP) as PE.
    assert (Ppt : (forall k : N,
      ((GN (N.succ k) - GN k)
       * (inject_Z (Z.of_N (N.succ n))
          - inject_Z (Z.of_N (count_lt u (N.succ n)
               (inject_Z (Z.of_N (N.succ k)) * iM)))))
    == ((GN (N.succ k) - GN k)
        * ((inject_Z (Z.of_N n)
           - inject_Z (Z.of_N (count_lt u n
                (inject_Z (Z.of_N (N.succ k)) * iM))))
        + (if Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n) then 1 else 0))))%Q).
    { intro k. pose proof (Ecs (inject_Z (Z.of_N (N.succ k)) * iM)) as Ec.
      destruct (Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n)) eqn:Eqb.
      - rewrite Ec.
        rewrite injN_succ_eq.
        assert (Pr : ((GN (N.succ k) - GN k)
                   * (inject_Z (Z.of_N n) + 1
                      - (inject_Z (Z.of_N (count_lt u n (inject_Z (Z.of_N (N.succ k)) * iM))) + 0)))
                == ((GN (N.succ k) - GN k)
                    * ((inject_Z (Z.of_N n)
                       - inject_Z (Z.of_N (count_lt u n (inject_Z (Z.of_N (N.succ k)) * iM))))
                   + 1))%Q) by ring.
        exact Pr.
      - rewrite Ec.
        rewrite injN_succ_eq.
        assert (Pr : ((GN (N.succ k) - GN k)
                   * (inject_Z (Z.of_N n) + 1
                      - (inject_Z (Z.of_N (count_lt u n (inject_Z (Z.of_N (N.succ k)) * iM))) + 1)))
                == ((GN (N.succ k) - GN k)
                    * ((inject_Z (Z.of_N n)
                       - inject_Z (Z.of_N (count_lt u n (inject_Z (Z.of_N (N.succ k)) * iM))))
                   + 0))%Q) by ring.
        exact Pr. }
    assert (Eext : QeqS
      (qsum (fun k => (GN (N.succ k) - GN k)
                * (inject_Z (Z.of_N (N.succ n))
                   - inject_Z (Z.of_N (count_lt u (N.succ n)
                        (inject_Z (Z.of_N (N.succ k)) * iM))))) M)
      (qsum (fun k => (GN (N.succ k) - GN k)
                * ((inject_Z (Z.of_N n)
                   - inject_Z (Z.of_N (count_lt u n
                        (inject_Z (Z.of_N (N.succ k)) * iM))))
                + (if Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n) then 1 else 0))) M)).
    { apply (qsum_ext _ _ M). intro k. exact (QeqS_of_eq _ _ (Ppt k)). }
    pose proof (qeqS_imp_Q _ _ Eext) as PE1.
    assert (Eadd : QeqS
      (qsum (fun k => (GN (N.succ k) - GN k)
                * ((inject_Z (Z.of_N n)
                   - inject_Z (Z.of_N (count_lt u n
                        (inject_Z (Z.of_N (N.succ k)) * iM))))
                + (if Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n) then 1 else 0))) M)
      (qsum (fun k => (GN (N.succ k) - GN k)
                * (inject_Z (Z.of_N n)
                   - inject_Z (Z.of_N (count_lt u n
                        (inject_Z (Z.of_N (N.succ k)) * iM))))) M
       + qsum (fun k => (GN (N.succ k) - GN k)
                * (if Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n) then 1 else 0)) M)).
    { apply (QeqS_trans _
        (qsum (fun k => (GN (N.succ k) - GN k)
                  * (inject_Z (Z.of_N n)
                     - inject_Z (Z.of_N (count_lt u n
                          (inject_Z (Z.of_N (N.succ k)) * iM))))
                + (GN (N.succ k) - GN k)
                  * (if Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n) then 1 else 0)) M) _).
      - apply (qsum_ext _ _ M). intro k.

        assert (Pr : ((GN (N.succ k) - GN k)
                   * ((inject_Z (Z.of_N n)
                      - inject_Z (Z.of_N (count_lt u n
                           (inject_Z (Z.of_N (N.succ k)) * iM))))
                   + (if Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n) then 1 else 0))
                == (GN (N.succ k) - GN k)
                   * (inject_Z (Z.of_N n)
                      - inject_Z (Z.of_N (count_lt u n
                           (inject_Z (Z.of_N (N.succ k)) * iM))))
                + (GN (N.succ k) - GN k)
                  * (if Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n) then 1 else 0))%Q) by ring.
        goal_QeqS_from Pr.
      - exact (qsum_add
          (fun k => (GN (N.succ k) - GN k)
                    * (inject_Z (Z.of_N n)
                       - inject_Z (Z.of_N (count_lt u n
                            (inject_Z (Z.of_N (N.succ k)) * iM)))))
          (fun k => (GN (N.succ k) - GN k)
                    * (if Qle_bool (inject_Z (Z.of_N (N.succ k)) * iM) (u n) then 1 else 0)) M). }
    pose proof (qeqS_imp_Q _ _ Eadd) as PE2.
    assert (Pfin : (qsum (fun m => GN (tcount iM M (u m))) (N.succ n)
              == inject_Z (Z.of_N (N.succ n)) * GN 0%N
               + qsum (fun k => (GN (N.succ k) - GN k)
                         * (inject_Z (Z.of_N (N.succ n))
                            - inject_Z (Z.of_N (count_lt u (N.succ n)
                                 (inject_Z (Z.of_N (N.succ k)) * iM))))) M)%Q).
    { rewrite EL, PI0, PE1, PE2, PE, injN_succ_eq. ring. }
    goal_QeqS_from Pfin.
Defined.

(* ------------------------------------------------------------------------- *)
(* 9. count_lt micro-lemmas, discrepancy shift, cell-edge bound.             *)
(* ------------------------------------------------------------------------- *)

Lemma count_lt_zero : forall (u : N -> Q) (N0 : N),
  (forall n : N, QleS 0 (u n)) -> NeqS (count_lt u N0 0%Q) 0%N.
Proof.
  intros u N0 Hu.
  induction N0 as [| n IH] using N.peano_rect.
  - reflexivity.
  - pose proof (count_lt_succ u n 0%Q) as CS. hyp_NeqS CS Pc.
    hyp_NeqS IH Pi.
    pose proof (Hu n) as Hn.
    assert (Eb : (Qle_bool 0%Q (u n) = true)%bool) by (apply Qle_bool_iff; exact (qleS_imp_Q _ _ Hn)).
    assert (Enb : (negb (Qle_bool 0%Q (u n)) = false)%bool) by (rewrite Eb; reflexivity).
    rewrite Pc, Enb, Pi.
    assert (Pz : ((0 + (if false then 1%N else 0%N)) = 0%N)%N) by reflexivity.
    goal_NeqS_eq Pz.
Defined.

Lemma count_lt_le : forall (u : N -> Q) (N0 : N) (t : Q), NleS (count_lt u N0 t) N0.
Proof.
  intros u N0 t.
  induction N0 as [| n IH] using N.peano_rect.
  - assert (P : (0 <= 0)%N) by lia. exact (Nle_le_NleS 0 0 P).
  - pose proof (count_lt_succ u n t) as CS. hyp_NeqS CS Pc.
    hyp_Nle IH Pih.
    assert (P : (count_lt u n t + (if negb (Qle_bool t (u n)) then 1%N else 0%N) <= N.succ n)%N)
      by (destruct (negb (Qle_bool t (u n))); lia).
    rewrite Pc. exact (Nle_le_NleS _ _ P).
Defined.

Lemma disc_shift : forall (cnt N0 : N) (t e : Q), NleS 1%N N0 ->
  QleS (Qabs (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0) - t)) e ->
  QleS (Qabs (inject_Z (Z.of_N N0) * t - inject_Z (Z.of_N cnt)))
       (inject_Z (Z.of_N N0) * e).
Proof.
  intros cnt N0 t e HN H. hyp_Nle HN P1.
  hyp_Qle H Pab.
  assert (Pnz : ~ inject_Z (Z.of_N N0) == 0) by (apply (injN_pos_neq0 N0 HN)).
  pose proof (qleS_imp_Q _ _ (injN_ge0 N0)) as Pge0.
  assert (Prid2 : (inject_Z (Z.of_N N0)
                * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
              == inject_Z (Z.of_N N0) * t - inject_Z (Z.of_N cnt))%Q).
  { assert (Pexp : (inject_Z (Z.of_N N0)
                  * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
                == inject_Z (Z.of_N N0) * t
                   - inject_Z (Z.of_N N0) * (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))%Q) by ring.
    rewrite Pexp. pose proof (qmul_div_id (inject_Z (Z.of_N N0)) (inject_Z (Z.of_N cnt)) Pnz) as Pq.
    rewrite Pq. ring. }
  assert (PabsW : (Qabs (inject_Z (Z.of_N N0) * t - inject_Z (Z.of_N cnt))
                == Qabs (inject_Z (Z.of_N N0)
                       * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))))%Q)
    by (apply Qabs_wd; exact (Qeq_sym _ _ Prid2)).
  assert (Pabsid : (Qabs (inject_Z (Z.of_N N0)
                      * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))
               == inject_Z (Z.of_N N0)
                  * Qabs (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))%Q).
  { rewrite Qabs_Qmult. rewrite (Qabs_pos (inject_Z (Z.of_N N0)) Pge0). reflexivity. }
  assert (Popp : (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)
              == - (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0) - t))%Q) by ring.
  assert (PabsS : (Qabs (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
                == Qabs (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0) - t))%Q).
  { rewrite (Qabs_wd _ _ Popp). apply Qabs_opp. }
  assert (PabS_le : (Qabs (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)) <= e)%Q) by lra.
  pose proof (Qmult_le_compat_r (Qabs (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))
                e (inject_Z (Z.of_N N0)) PabS_le Pge0) as Pmc.
  assert (Pnon1 : (0 <= inject_Z (Z.of_N N0)
                     * Qabs (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))%Q).
  { pose proof (Qmult_le_compat_r 0 (Qabs (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))
                  (inject_Z (Z.of_N N0)) (Qabs_nonneg (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))) Pge0) as Pn1.
    lra. }
  pose proof (Qabs_nonneg (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0) - t)) as PabN.
  assert (Pe0 : (0 <= e)%Q)
    by (exact (Qle_trans 0 (Qabs (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0) - t)) e PabN Pab)).
  assert (Pnon2 : (0 <= e * inject_Z (Z.of_N N0))%Q).
  { pose proof (Qmult_le_compat_r 0 e (inject_Z (Z.of_N N0)) Pe0 Pge0) as Pn2.
    lra. }
  apply Qle_QleS.
  apply (proj2 (Qabs_Qle_condition (inject_Z (Z.of_N N0) * t - inject_Z (Z.of_N cnt))
                                   (inject_Z (Z.of_N N0) * e))).
  assert (PleR : (inject_Z (Z.of_N N0) * t - inject_Z (Z.of_N cnt)
              <= inject_Z (Z.of_N N0)
                 * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))%Q)
    by (exact (Qeq_imp_Qle _ _ (Qeq_sym _ _ Prid2))).
  assert (PloPhi : (- (e) <= t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)
                 /\ t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0) <= e)%Q).
  { exact (proj1 (Qabs_Qle_condition (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)) e)
             PabS_le). }
  pose proof (Qmult_le_compat_r (- (e)) (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
                (inject_Z (Z.of_N N0)) (proj1 PloPhi) Pge0) as Plow.
  pose proof (Qmult_le_compat_r (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
                e (inject_Z (Z.of_N N0)) (proj2 PloPhi) Pge0) as Pup.
  assert (Pcm3 : (- (inject_Z (Z.of_N N0) * e)
              <= (- (e)) * inject_Z (Z.of_N N0))%Q).
  { assert (Pr : (- (inject_Z (Z.of_N N0) * e)
              == (- (e)) * inject_Z (Z.of_N N0))%Q) by ring.
    exact (Qeq_imp_Qle _ _ Pr). }
  assert (Pcm4 : ((t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
                * inject_Z (Z.of_N N0)
              <= inject_Z (Z.of_N N0)
                 * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))%Q).
  { assert (Pr : ((t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
                * inject_Z (Z.of_N N0)
              == inject_Z (Z.of_N N0)
                 * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))%Q) by ring.
    exact (Qeq_imp_Qle _ _ Pr). }
  assert (Pcm5 : (inject_Z (Z.of_N N0)
                * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
              <= (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
                 * inject_Z (Z.of_N N0))%Q).
  { assert (Pr : (inject_Z (Z.of_N N0)
                * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
              == (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0))
                 * inject_Z (Z.of_N N0))%Q) by ring.
    exact (Qeq_imp_Qle _ _ Pr). }
  assert (Pcm2 : (e * inject_Z (Z.of_N N0) <= inject_Z (Z.of_N N0) * e)%Q).
  { assert (Pr : (e * inject_Z (Z.of_N N0) == inject_Z (Z.of_N N0) * e)%Q) by ring.
    exact (Qeq_imp_Qle _ _ Pr). }
  split.
  - exact (Qle_trans (- (inject_Z (Z.of_N N0) * e))
             ((- (e)) * inject_Z (Z.of_N N0))
             (inject_Z (Z.of_N N0) * t - inject_Z (Z.of_N cnt))
             Pcm3
             (Qle_trans ((- (e)) * inject_Z (Z.of_N N0))
                ((t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)) * inject_Z (Z.of_N N0))
                (inject_Z (Z.of_N N0) * t - inject_Z (Z.of_N cnt))
                Plow
                (Qle_trans ((t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)) * inject_Z (Z.of_N N0))
                   (inject_Z (Z.of_N N0) * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))
                   (inject_Z (Z.of_N N0) * t - inject_Z (Z.of_N cnt))
                   Pcm4
                   (Qeq_imp_Qle _ _ Prid2)))).
  - exact (Qle_trans (inject_Z (Z.of_N N0) * t - inject_Z (Z.of_N cnt))
             (inject_Z (Z.of_N N0) * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))
             (inject_Z (Z.of_N N0) * e)
             PleR
             (Qle_trans (inject_Z (Z.of_N N0) * (t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)))
                ((t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)) * inject_Z (Z.of_N N0))
                (inject_Z (Z.of_N N0) * e)
                Pcm5
                (Qle_trans ((t - inject_Z (Z.of_N cnt) / inject_Z (Z.of_N N0)) * inject_Z (Z.of_N N0))
                   (e * inject_Z (Z.of_N N0))
                   (inject_Z (Z.of_N N0) * e)
                   Pup
                   Pcm2))).
Defined.

Lemma edge_bound : forall (iM : Q) (M : N) (x : Q), NleS 1%N M -> QltS 0 iM ->
  QeqS (inject_Z (Z.of_N M) * iM) 1 -> QleS 0 x -> QltS x 1 ->
  QleS (Qabs (x - inject_Z (Z.of_N (tcount iM M x)) * iM)) iM.
Proof.
  intros iM M x HM Hi Hm1 Hx0 Hx1.
  hyp_Nle HM Pm. hyp_Qlt Hi Pi. hyp_QeqS Hm1 Pm1.
  hyp_Qle Hx0 Px0. hyp_Qlt Hx1 Px1.
  pose proof (tcount_le iM M x) as Pcle. hyp_Nle Pcle Pcle'.
  pose proof (QltS_leS 0 iM Hi) as PiM.
  pose proof (tcount_prefix iM M x PiM) as PT.
  assert (PltM : (tcount iM M x < M)%N).
  { destruct (N.eq_dec (tcount iM M x) M) as [Etc | Etc].
    - exfalso.
      assert (Pm1N : (1 <= M)%N) by (hyp_Nle HM Pq; exact Pq).
      assert (Hk : NltS (M - 1)%N M) by (assert (Plt : (M - 1 < M)%N) by lia; goal_NltS_from Plt).
      pose proof (PT (M - 1)%N Hk) as R. rewrite Etc in R.
      assert (EsM : (N.succ (M - 1) = M)%N) by lia.
      rewrite EsM in R.
      destruct (Qle_bool (inject_Z (Z.of_N M) * iM) x) eqn:Eqq.
      + pose proof (proj1 (Qle_bool_iff _ _) Eqq) as Pq.
        lra.
      + assert (Eb : (M - 1 <? M)%N = true) by (apply N.ltb_lt; lia).
        rewrite Eb in R.
        destruct (BoolEq_false_true_empty R).
    - lia. }
  assert (Plo : (inject_Z (Z.of_N (tcount iM M x)) * iM <= x)%Q).
  { destruct (N.eq_dec (tcount iM M x) 0%N) as [Etc | Etc].
    - rewrite Etc.
      assert (Pz : (inject_Z (Z.of_N 0%N) * iM == 0%Q)%Q) by (apply injN_zero_eq).
      rewrite Pz. exact Px0.
    - assert (PltMlo : NltS (tcount iM M x - 1)%N M)
        by (assert (Plt3 : (tcount iM M x - 1 < M)%N) by lia; goal_NltS_from Plt3).
      pose proof (PT (tcount iM M x - 1)%N PltMlo) as R.
      assert (El2 : (N.ltb (tcount iM M x - 1) (tcount iM M x) = true)%bool)
        by (apply N.ltb_lt; lia).
      rewrite El2 in R.
      assert (Esucc : (N.succ (tcount iM M x - 1) = tcount iM M x)%N) by lia.
      rewrite Esucc in R.
      destruct (Qle_bool (inject_Z (Z.of_N (tcount iM M x)) * iM) x) eqn:Eqq.
      + pose proof (proj1 (Qle_bool_iff _ _) Eqq) as Pq.
        exact Pq.
      + exfalso. destruct (BoolEq_false_true_empty R). }
  assert (Phi : (x < inject_Z (Z.of_N (N.succ (tcount iM M x))) * iM)%Q).
  { assert (Hk : NltS (tcount iM M x) M) by (assert (Plt2 : (tcount iM M x < M)%N) by lia; goal_NltS_from Plt2).
    pose proof (PT (tcount iM M x) Hk) as R.
    assert (El3 : (N.ltb (tcount iM M x) (tcount iM M x) = false)%bool)
      by (apply N.ltb_ge; lia).
    rewrite El3 in R.
    destruct (Qlt_le_dec x (inject_Z (Z.of_N (N.succ (tcount iM M x))) * iM)) as [Pc | Pc].
    - exact Pc.
    - exfalso.
      assert (Eqb : (Qle_bool (inject_Z (Z.of_N (N.succ (tcount iM M x))) * iM) x = true)%bool)
        by (apply Qle_bool_iff; exact Pc).
      rewrite Eqb in R. destruct (BoolEq_true_false_empty R). }
  assert (Plt2 : (x - inject_Z (Z.of_N (tcount iM M x)) * iM < iM)%Q).
  { assert (Pexp : (inject_Z (Z.of_N (N.succ (tcount iM M x))) * iM
                 == inject_Z (Z.of_N (tcount iM M x)) * iM + iM)%Q)
      by (rewrite injN_succ_eq; ring).
    lra. }
  assert (Pge2 : (- iM <= x - inject_Z (Z.of_N (tcount iM M x)) * iM)%Q) by lra.
  apply Qle_QleS.
  apply (proj2 (Qabs_Qle_condition (x - inject_Z (Z.of_N (tcount iM M x)) * iM) iM)).
  split; lra.
Defined.

(* Additional fold and carrier helpers used by the main assembly. *)

Lemma qsum_sub : forall (f g : N -> Q) (M : N),
  QeqS (qsum (fun k => f k - g k) M) (qsum f M - qsum g M).
Proof.
  intros f g M.
  assert (E1 : QeqS (qsum (fun k => f k - g k) M)
                    (qsum (fun k => f k + - (1 * g k)) M)).
  { apply (qsum_ext _ _ M). intro k.
    assert (Pr : (f k - g k == f k + - (1 * g k))%Q) by ring.
    goal_QeqS_from Pr. }
  assert (E2 : QeqS (qsum (fun k => f k + - (1 * g k)) M)
                    (qsum f M + qsum (fun k => - (1 * g k)) M)).
  { exact (qsum_add f (fun k => - (1 * g k)) M). }
  assert (E3 : QeqS (qsum (fun k => - (1 * g k)) M)
                    (qsum (fun k => 0 - (1 * g k)) M)).
  { apply (qsum_ext _ _ M). intro k.
    assert (Pr : (- (1 * g k) == 0 - (1 * g k))%Q) by ring.
    goal_QeqS_from Pr. }
  assert (E4 : QeqS (qsum (fun k => 0 - (1 * g k)) M) (0 - (1 * qsum g M))).
  { exact (qsum_neg_scalar g 1 M). }
  assert (P00 : QeqS 0 0).
  { assert (Pr : (0 == 0)%Q) by ring.
    exact (QeqS_of_eq _ _ Pr). }
  assert (Psc : QeqS (1 * qsum g M) (qsum g M)).
  { assert (Pr : (1 * qsum g M == qsum g M)%Q) by ring.
    exact (QeqS_of_eq _ _ Pr). }
  assert (E5 : QeqS (0 - (1 * qsum g M)) (0 - qsum g M))
    by (exact (QeqS_minus _ _ _ _ P00 Psc)).
  assert (P : (qsum (fun k => f k - g k) M == qsum f M - qsum g M)%Q).
  { pose proof (qeqS_imp_Q _ _ E1) as Pc1. pose proof (qeqS_imp_Q _ _ E2) as Pc2.
    pose proof (qeqS_imp_Q _ _ E3) as Pc3. pose proof (qeqS_imp_Q _ _ E4) as Pc4.
    pose proof (qeqS_imp_Q _ _ E5) as Pc5.
    lra. }
  goal_QeqS_from P.
Defined.

Lemma QeqS_le_self : forall x y : Q, QeqS x y -> QleS x y.
Proof.
  intros x y H. pose proof (qeqS_imp_Q _ _ H) as P.
  assert (P2 : (x <= y)%Q) by (rewrite P; apply Qle_refl).
  goal_QleS_from P2.
Defined.

Lemma qabs_nonneg : forall x : Q, QleS 0 (Qabs x).
Proof. intros x. exact (Qle_QleS _ _ (Qabs_nonneg x)). Defined.

(* ------------------------------------------------------------------------- *)
(* 10. The Weyl sum folds (phase_fold family, pn5_orbit_bridge.v:2248), the  *)
(*     vanishing record, and the easy direction of the criterion.            *)
(* ------------------------------------------------------------------------- *)

Definition wr (u : N -> Q) (h : N) (tp : QTrigPair) (N0 : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun n acc => acc + qt_cos tp (inject_Z (Z.of_N h) * u n)) N0.

Definition wi (u : N -> Q) (h : N) (tp : QTrigPair) (N0 : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun n acc => acc + qt_sin tp (inject_Z (Z.of_N h) * u n)) N0.

Lemma wr_succ : forall (u : N -> Q) (h : N) (tp : QTrigPair) (M : N),
  QeqS (wr u h tp (N.succ M)) (wr u h tp M + qt_cos tp (inject_Z (Z.of_N h) * u M)).
Proof.
  intros u h tp M.
  assert (P : (wr u h tp (N.succ M)
            == wr u h tp M + qt_cos tp (inject_Z (Z.of_N h) * u M))%Q)
    by (unfold wr; rewrite N.peano_rect_succ; reflexivity).
  goal_QeqS_from P.
Defined.

Lemma wi_succ : forall (u : N -> Q) (h : N) (tp : QTrigPair) (M : N),
  QeqS (wi u h tp (N.succ M)) (wi u h tp M + qt_sin tp (inject_Z (Z.of_N h) * u M)).
Proof.
  intros u h tp M.
  assert (P : (wi u h tp (N.succ M)
            == wi u h tp M + qt_sin tp (inject_Z (Z.of_N h) * u M))%Q)
    by (unfold wi; rewrite N.peano_rect_succ; reflexivity).
  goal_QeqS_from P.
Defined.

Lemma wr_qsum : forall (u : N -> Q) (h : N) (tp : QTrigPair) (M : N),
  QeqS (wr u h tp M) (qsum (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)) M).
Proof.
  intros u h tp M.
  induction M as [| m IH] using N.peano_rect.
  - assert (Pz : (wr u h tp 0%N == 0%Q)%Q) by reflexivity.
    assert (Pz2 : (qsum (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)) 0%N == 0%Q)%Q)
      by reflexivity.
    assert (P : (wr u h tp 0%N
              == qsum (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)) 0%N)%Q)
      by (rewrite Pz, Pz2; reflexivity).
    goal_QeqS_from P.
  - pose proof (qeqS_imp_Q _ _ (wr_succ u h tp m)) as E0.
    assert (E2 : (qsum (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)) (N.succ m)
               == qsum (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)) m
                  + qt_cos tp (inject_Z (Z.of_N h) * u m))%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)) m)).
    pose proof (qeqS_imp_Q _ _ IH) as Pic.
    assert (P : (wr u h tp (N.succ m)
              == qsum (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)) (N.succ m))%Q) by lra.
    goal_QeqS_from P.
Defined.

Lemma wi_qsum : forall (u : N -> Q) (h : N) (tp : QTrigPair) (M : N),
  QeqS (wi u h tp M) (qsum (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)) M).
Proof.
  intros u h tp M.
  induction M as [| m IH] using N.peano_rect.
  - assert (Pz : (wi u h tp 0%N == 0%Q)%Q) by reflexivity.
    assert (Pz2 : (qsum (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)) 0%N == 0%Q)%Q)
      by reflexivity.
    assert (P : (wi u h tp 0%N
              == qsum (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)) 0%N)%Q)
      by (rewrite Pz, Pz2; reflexivity).
    goal_QeqS_from P.
  - pose proof (qeqS_imp_Q _ _ (wi_succ u h tp m)) as E0.
    assert (E2 : (qsum (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)) (N.succ m)
               == qsum (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)) m
                  + qt_sin tp (inject_Z (Z.of_N h) * u m))%Q)
      by (apply qeqS_imp_Q; exact (qsum_succ (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)) m)).
    pose proof (qeqS_imp_Q _ _ IH) as Pic.
    assert (P : (wi u h tp (N.succ m)
              == qsum (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)) (N.succ m))%Q) by lra.
    goal_QeqS_from P.
Defined.

Record WeylVanishingAt (u : N -> Q) (tp : QTrigPair) (h : N) : Set := mkWeylVan {
  wv_mod : Q -> N;
  wv_mod_pos : forall eps : Q, QltS 0 eps -> NleS 1 (wv_mod eps);
  wv_re : forall (eps : Q) (N0 : N), QltS 0 eps -> NleS (wv_mod eps) N0 ->
    QleS (Qabs (wr u h tp N0) / inject_Z (Z.of_N N0)) eps;
  wv_im : forall (eps : Q) (N0 : N), QltS 0 eps -> NleS (wv_mod eps) N0 ->
    QleS (Qabs (wi u h tp N0) / inject_Z (Z.of_N N0)) eps
}.

(* === GAP-[PI-EQUI]-[3] seven-field chain (easy-direction bound legs, proven here) ===
   claim:   EquidistModulus u implies the discrete Weyl-sum vanishing at
            every nonzero harmonic, with an explicit modulus function.
   source:  C0_EquidistNormal.v:382 (EquidistModulus), :194 (count_lt);
            pn5_orbit_bridge.v:2248 (phase_fold fold family); criterion body
            absent from the whole tree (topics.md section 1.4 inventory).
   cert:    van_abs_bound / van_abs_bound_im below, both Defined, compiled
            by Rocq 9.3.0 (receipt in verify.md).
   prior:   Weyl 1916; Kuipers-Niederreiter ch.1 (prose anchors _drv_pn5.v:20,
            pn5_orbit_bridge.v:16).
   bound:   tool face only; the trig carrier is a premise record (QTrigPair),
            no witness for it is constructed; pi normality is not claimed.
   gaps:    the hard direction (vanishing implies equidistribution) is cast
            as weyl_to_em_shape below with the Fejer-kernel inequality as an
            explicit unproven premise field (open-problem registration).
   chainType: CERT.
   ========================================================================         *)

Lemma van_abs_bound : forall (u : N -> Q) (tp : QTrigPair) (HE : EquidistModulus u)
                            (h M : N) (iM e0 : Q) (N0 : N),
  QOrbitOk u -> NleS 1%N h -> NleS 1%N M ->
  QeqS (inject_Z (Z.of_N M) * iM) 1 -> QltS 0 iM ->
  QleS (inject_Z (Z.of_N h) * iM) (1#2) -> QltS 0 (inject_Z (Z.of_N h) * iM) ->
  QltS 0 e0 -> NleS 1%N N0 -> NleS (em_mod u HE e0) N0 ->
  QleS (Qabs (wr u h tp N0))
       (inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * (e0 + iM))).
Proof.
  intros u tp HE h M iM e0 N0 Hu Hh HM Him Hi Halb Halb2 Heps HN1 Hmod.
  pose proof (qo_ge0 u Hu) as Pge.
  pose proof (qo_lt1 u Hu) as Plt.
  pose proof (qeqS_imp_Q _ _ Him) as Pm1.
  pose proof (qleS_imp_Q _ _ (QltS_leS 0 iM Hi)) as Pim.
  pose proof (qleS_imp_Q _ _ (QltS_leS 0 e0 Heps)) as Pe0.
  pose proof (em_disc u HE e0 Heps N0 Hmod) as PDinst.
  assert (Pd : forall t : Q, QleS 0 t -> QleS t 1 ->
    QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)) e0).
  { intros t Ht0 Ht1. exact (PDinst t Ht0 Ht1). }
  assert (Pt1 : forall k : N, NltS k M -> QleS 0 (inject_Z (Z.of_N (N.succ k)) * iM)).
  { intros k Hk. pose proof (qleS_imp_Q _ _ (injN_ge0 (N.succ k))) as P0.
    pose proof (qleS_imp_Q _ _ (QltS_leS 0 iM Hi)) as P1.
    pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N (N.succ k))) iM P0 P1) as P2.
    assert (Pr : (0 * inject_Z (Z.of_N (N.succ k)) * iM == 0)%Q) by ring.
    pose proof (Qeq_imp_Qle _ _ (Qeq_sym _ _ Pr)) as Pz0.
    exact (Qle_QleS _ _ (Qle_trans _ _ _ Pz0 P2)). }
  assert (Pt2 : forall k : N, NltS k M -> QleS (inject_Z (Z.of_N (N.succ k)) * iM) 1).
  { intros k Hk. hyp_Nlt Hk Pk.
    assert (Ple : NleS (N.succ k) M) by (assert (Pq : (N.succ k <= M)%N) by lia;
                                            exact (Nle_le_NleS _ _ Pq)).
    pose proof (qleS_imp_Q _ _ (injN_mono (N.succ k) M Ple)) as Pmono.
    exact (QeqS_le_r _ _ _ Him
            (Qle_QleS _ _ (Qmult_le_compat_r _ _ _ Pmono (qleS_imp_Q _ _ (QltS_leS 0 iM Hi))))). }
  assert (Pt3 : forall k : N, NltS k M -> QleS 0 (inject_Z (Z.of_N k) * iM)).
  { intros k Hk. pose proof (qleS_imp_Q _ _ (injN_ge0 k)) as P0.
    pose proof (qleS_imp_Q _ _ (QltS_leS 0 iM Hi)) as P1.
    pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N k)) iM P0 P1) as P2.
    assert (Pr : (0 * inject_Z (Z.of_N k) * iM == 0)%Q) by ring.
    pose proof (Qeq_imp_Qle _ _ (Qeq_sym _ _ Pr)) as Pz0.
    exact (Qle_QleS _ _ (Qle_trans _ _ _ Pz0 P2)). }
  assert (Pt4 : forall k : N, NltS k M -> QleS (inject_Z (Z.of_N k) * iM) 1).
  { intros k Hk. hyp_Nlt Hk Pk.
    assert (Ple : NleS k M) by (assert (Pq : (k <= M)%N) by lia;
                                  exact (Nle_le_NleS _ _ Pq)).
    pose proof (qleS_imp_Q _ _ (injN_mono k M Ple)) as Pmono.
    exact (QeqS_le_r _ _ _ Him
            (Qle_QleS _ _ (Qmult_le_compat_r _ _ _ Pmono (qleS_imp_Q _ _ (QltS_leS 0 iM Hi))))). }
  assert (Pdl : forall k : N, NltS k M ->
    QleS (Qabs (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
               - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM))))
          (qt_lip tp * inject_Z (Z.of_N h) * iM)).
  { intros k Hk.
    assert (Pdy : (inject_Z (Z.of_N (N.succ k)) * iM - inject_Z (Z.of_N k) * iM == iM)%Q).
    { pose proof (injN_succ_eq k) as Pinj.
      rewrite Pinj. ring. }
    pose proof (Qabs_QeqS _ _ Pdy) as PabsEq.
    pose proof (Qabs_pos iM Pim) as Pabsi.
    assert (PabsD_le : (Qabs (inject_Z (Z.of_N (N.succ k)) * iM
                          - inject_Z (Z.of_N k) * iM) <= iM)%Q).
    { pose proof (qeqS_imp_Q _ _ PabsEq) as Peq1. lra. }
    pose proof (qt_lip_cos tp (inject_Z (Z.of_N h))
                  (inject_Z (Z.of_N (N.succ k)) * iM) (inject_Z (Z.of_N k) * iM) iM
                  (Pt1 k Hk) (Pt2 k Hk) (Pt3 k Hk) (Pt4 k Hk)
                  (Qle_QleS _ _ PabsD_le)) as PL.
    assert (Pabshl : (Qabs (inject_Z (Z.of_N h)) == inject_Z (Z.of_N h))%Q)
      by (apply (Qabs_pos (inject_Z (Z.of_N h))); apply qleS_imp_Q; apply injN_ge0).
    assert (PlipT : QeqS (qt_lip tp * Qabs (inject_Z (Z.of_N h)) * iM)
                         (qt_lip tp * inject_Z (Z.of_N h) * iM)).
    { pose proof (QeqS_scale_l (qt_lip tp) (Qabs (inject_Z (Z.of_N h)))
                    (inject_Z (Z.of_N h)) (QeqS_of_eq _ _ Pabshl)) as S1.
      exact (QeqS_scale_r (qt_lip tp * Qabs (inject_Z (Z.of_N h)))
              (qt_lip tp * inject_Z (Z.of_N h)) iM S1). }
    assert (Pr1 : (inject_Z (Z.of_N h) * (inject_Z (Z.of_N (N.succ k)) * iM)
                 == inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))%Q) by ring.
    pose proof (qeqS_imp_Q _ _ (qt_cos_morph tp _ _ Pr1)) as Pm1b.
    assert (Pr2 : (inject_Z (Z.of_N h) * (inject_Z (Z.of_N k) * iM)
                 == inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM))%Q) by ring.
    pose proof (qeqS_imp_Q _ _ (qt_cos_morph tp _ _ Pr2)) as Pm2b.
    assert (PmD : (qt_cos tp (inject_Z (Z.of_N h) * (inject_Z (Z.of_N (N.succ k)) * iM))
                 - qt_cos tp (inject_Z (Z.of_N h) * (inject_Z (Z.of_N k) * iM))
              == qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                 - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))%Q) by lra.
    pose proof (Qabs_QeqS _ _ (Qeq_sym _ _ PmD)) as PabsG.
    pose proof (QeqS_le_r _ _ _ PlipT PL) as PL2.
    exact (QeqS_le_l _ _ _ (QeqS_sym _ _ PabsG) PL2). }
  assert (Pdd : forall k : N, NltS k M ->
    QleS (Qabs (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
               - inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ k)) * iM)))))
          (inject_Z (Z.of_N N0) * e0)).
  { intros k Hk.
    pose proof (Pd (inject_Z (Z.of_N (N.succ k)) * iM) (Pt1 k Hk) (Pt2 k Hk)) as PD.
    exact (disc_shift (count_lt u N0 (inject_Z (Z.of_N (N.succ k)) * iM)) N0
            (inject_Z (Z.of_N (N.succ k)) * iM) e0 HN1 PD). }
  (* the regroup instance, stated in reduced form *)
  assert (Erg : QeqS
    (qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                              * (inject_Z (Z.of_N h) * iM))) N0)
    (inject_Z (Z.of_N N0) * qt_cos tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
     + qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
              * (inject_Z (Z.of_N N0)
                 - inject_Z (Z.of_N (count_lt u N0
                      (inject_Z (Z.of_N (N.succ k)) * iM))))) M))
    by (pose proof (regroup_id (fun k => qt_cos tp (inject_Z (Z.of_N k)
                                          * (inject_Z (Z.of_N h) * iM))) u iM M N0 HM
                                          (QltS_leS 0 iM Hi)) as Hr;
        exact Hr).
  pose proof (qeqS_imp_Q _ _ Erg) as PRG.
  assert (Psplit : QeqS
    (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
            * (inject_Z (Z.of_N N0)
               - inject_Z (Z.of_N (count_lt u N0
                    (inject_Z (Z.of_N (N.succ k)) * iM))))) M)
    (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
            * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))) M
     + qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
              * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                 - inject_Z (Z.of_N (count_lt u N0
                      (inject_Z (Z.of_N (N.succ k)) * iM))))) M)).
  { apply (QeqS_trans _
      (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))
                + (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                   - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                  * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                     - inject_Z (Z.of_N (count_lt u N0
                          (inject_Z (Z.of_N (N.succ k)) * iM))))) M) _).
    - apply (qsum_ext _ _ M). intro k.
      assert (Pr : ((qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                   * (inject_Z (Z.of_N N0)
                      - inject_Z (Z.of_N (count_lt u N0
                           (inject_Z (Z.of_N (N.succ k)) * iM))))
                == (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))
                + (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                   - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                  * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                     - inject_Z (Z.of_N (count_lt u N0
                          (inject_Z (Z.of_N (N.succ k)) * iM)))))%Q) by ring.
      goal_QeqS_from Pr.
    - exact (qsum_add
        (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                  - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
          * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM)))
        (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                  - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
          * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
             - inject_Z (Z.of_N (count_lt u N0
                  (inject_Z (Z.of_N (N.succ k)) * iM))))) M). }
  pose proof (qeqS_imp_Q _ _ Psplit) as PSpl.
  assert (Pdistr : QeqS
    (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
            * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))) M)
    (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
            * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M
     * inject_Z (Z.of_N N0))).
  { pose proof (qsum_distr (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                           - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                    * (1 - inject_Z (Z.of_N (N.succ k)) * iM))
                  (inject_Z (Z.of_N N0)) M) as Pd0.
    assert (Pext : QeqS
      (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
              * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))) M)
      (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
              * (1 - inject_Z (Z.of_N (N.succ k)) * iM) * inject_Z (Z.of_N N0)) M)).
    { apply (qsum_ext _ _ M). intro k.
      assert (Pr : ((qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                   * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))
                == (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                    * (1 - inject_Z (Z.of_N (N.succ k)) * iM) * inject_Z (Z.of_N N0))%Q) by ring.
      goal_QeqS_from Pr. }
    exact (QeqS_trans _ _ _ Pext Pd0). }
  pose proof (qeqS_imp_Q _ _ Pdistr) as PDs.
  (* cellref instance and the E == delta-sum identity *)
  assert (Hm' : QeqS (inject_Z (Z.of_N M) * (inject_Z (Z.of_N h) * iM)) (inject_Z (Z.of_N h))).
  { assert (Pr : (inject_Z (Z.of_N M) * (inject_Z (Z.of_N h) * iM)
               == inject_Z (Z.of_N h) * (inject_Z (Z.of_N M) * iM))%Q) by ring.
    pose proof (qeqS_imp_Q _ _ (QeqS_scale_l (inject_Z (Z.of_N h)) (inject_Z (Z.of_N M) * iM) 1
                 (QeqS_of_eq _ _ Pm1))) as Ps.
    assert (P : (inject_Z (Z.of_N M) * (inject_Z (Z.of_N h) * iM) == inject_Z (Z.of_N h))%Q)
      by lra.
    exact (QeqS_of_eq _ _ P). }
  assert (Him' : QeqS (iM * inject_Z (Z.of_N M)) 1).
  { assert (Pr : (iM * inject_Z (Z.of_N M) == inject_Z (Z.of_N M) * iM)%Q) by ring.
    exact (QeqS_trans' _ _ _ (QeqS_of_eq _ _ Pr) Him). }
  pose proof (cellref_zero tp (inject_Z (Z.of_N h)) iM M Hm' Him'
    (qt_cos_int tp h) (qt_sin_int tp h)
    (QltS_leS 0 (inject_Z (Z.of_N h) * iM) Halb2) Halb Halb2) as ECZ.
  pose proof (qeqS_imp_Q _ _ ECZ) as PCz.
  assert (PTneg : (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                  - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                          * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M
              == - (qt_cos tp (inject_Z (Z.of_N h) * 0)))%Q) by (pose proof PCz; lra).
  assert (Pa00c : QeqS (qt_cos tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))) 1).
  { assert (Pr : (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM) == 0)%Q)
      by (exact (injN_zero_eq (inject_Z (Z.of_N h) * iM))).
    exact (QeqS_trans' _ _ _ (qt_cos_morph tp _ _ Pr) (qt_cos0 tp)). }
  assert (Ph0c : QeqS (qt_cos tp (inject_Z (Z.of_N h) * 0)) 1).
  { assert (Pr : (inject_Z (Z.of_N h) * 0 == 0)%Q) by (apply Qmult_0_r).
    exact (QeqS_trans' _ _ _ (qt_cos_morph tp _ _ Pr) (qt_cos0 tp)). }
  assert (Pa00N0 : (inject_Z (Z.of_N N0)
                 * qt_cos tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
              == inject_Z (Z.of_N N0))%Q).
  { pose proof (QeqS_scale_l (inject_Z (Z.of_N N0))
                  (qt_cos tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))) 1
                  Pa00c) as Ps.
    pose proof (qeqS_imp_Q _ _ Ps) as Ps'.
    lra. }
  assert (PTnegN0 : (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                            * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M
                 * inject_Z (Z.of_N N0)
              == (- (qt_cos tp (inject_Z (Z.of_N h) * 0))) * inject_Z (Z.of_N N0))%Q).
  { pose proof (QeqS_of_eq _ _ PTneg) as Ptn.
    pose proof (QeqS_scale_r (qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                  - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                          * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M)
                  (- (qt_cos tp (inject_Z (Z.of_N h) * 0)))
                  (inject_Z (Z.of_N N0)) Ptn) as Ps.
    exact (qeqS_imp_Q _ _ Ps). }
  assert (PnegN0 : ((- (qt_cos tp (inject_Z (Z.of_N h) * 0))) * inject_Z (Z.of_N N0)
                == - (inject_Z (Z.of_N N0)))%Q).
  { pose proof (qeqS_imp_Q _ _ (QeqS_scale_r (qt_cos tp (inject_Z (Z.of_N h) * 0)) 1
                  (inject_Z (Z.of_N N0)) Ph0c)) as Ph0n.
    assert (Pring : ((- (qt_cos tp (inject_Z (Z.of_N h) * 0))) * inject_Z (Z.of_N N0)
                  == - ((qt_cos tp (inject_Z (Z.of_N h) * 0)) * inject_Z (Z.of_N N0)))%Q) by ring.
    lra. }
  assert (Pcomb : (inject_Z (Z.of_N N0)
                * qt_cos tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
                 + qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                  - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                          * (inject_Z (Z.of_N N0)
                             - inject_Z (Z.of_N (count_lt u N0
                                  (inject_Z (Z.of_N (N.succ k)) * iM))))) M
              == qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                        * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                           - inject_Z (Z.of_N (count_lt u N0
                                (inject_Z (Z.of_N (N.succ k)) * iM))))) M)%Q).
  { pose proof (qeqS_imp_Q _ _ Psplit) as PSpl'.
    pose proof (qeqS_imp_Q _ _ Pdistr) as PDs'.
    lra. }
  pose proof Pcomb as PC.
  (* |E| <= N0 * (L * e0) *)
  assert (PE : QleS (Qabs (inject_Z (Z.of_N N0)
                      * qt_cos tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
                     + qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                      - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                              * (inject_Z (Z.of_N N0)
                                 - inject_Z (Z.of_N (count_lt u N0
                                      (inject_Z (Z.of_N (N.succ k)) * iM))))) M))
                    (inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * e0))).
  { assert (Pprod : forall k : N, NltS k M ->
      QleS (Qabs ((qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                  - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                 * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                    - inject_Z (Z.of_N (count_lt u N0
                         (inject_Z (Z.of_N (N.succ k)) * iM))))))
            ((qt_lip tp * inject_Z (Z.of_N h) * iM) * (inject_Z (Z.of_N N0) * e0))).
    { intros k Hk. pose proof (Pdl k Hk) as P1. pose proof (Pdd k Hk) as P2.
      pose proof (qleS_imp_Q _ _ P1) as P1'. pose proof (qleS_imp_Q _ _ P2) as P2'.
      pose proof (qabs_nonneg (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))) as PA1.
      pose proof (qabs_nonneg (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                    - inject_Z (Z.of_N (count_lt u N0
                         (inject_Z (Z.of_N (N.succ k)) * iM))))) as PA2.
      pose proof (qleS_imp_Q _ _ PA1) as PA1'. pose proof (qleS_imp_Q _ _ PA2) as PA2'.
      apply Qle_QleS.
      assert (Pm : (Qabs ((qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                         - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                        * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                           - inject_Z (Z.of_N (count_lt u N0
                                (inject_Z (Z.of_N (N.succ k)) * iM)))))
                   == Qabs (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                           - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                      * Qabs (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                             - inject_Z (Z.of_N (count_lt u N0
                                  (inject_Z (Z.of_N (N.succ k)) * iM)))))%Q) by (apply Qabs_Qmult).
      rewrite Pm.
      pose proof (Qmult_le_compat_r (Qabs (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                          - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM))))
                    (qt_lip tp * inject_Z (Z.of_N h) * iM)
                    (Qabs (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                           - inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ k)) * iM)))))
                    P1' PA2') as PS1.
      assert (PAL : (0 <= qt_lip tp * inject_Z (Z.of_N h) * iM)%Q).
      { pose proof (qleS_imp_Q _ _ (qt_lip_ge0 tp)) as PL0.
        pose proof (qleS_imp_Q _ _ (injN_ge0 h)) as PH0.
        pose proof (Qmult_le_compat_r 0 (qt_lip tp) (inject_Z (Z.of_N h)) PL0 PH0) as PQ.
        rewrite Qmult_0_l in PQ.
        pose proof (Qmult_le_compat_r 0 (qt_lip tp * inject_Z (Z.of_N h)) iM PQ Pim) as PQ2.
        rewrite Qmult_0_l in PQ2. exact PQ2. }
      pose proof (Qmult_le_compat_r (Qabs (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                          - inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ k)) * iM)))))
                    (inject_Z (Z.of_N N0) * e0)
                    (qt_lip tp * inject_Z (Z.of_N h) * iM)
                    P2' PAL) as PS2.
      lra. }
    pose proof (abs_qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                  - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                          * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                             - inject_Z (Z.of_N (count_lt u N0
                                  (inject_Z (Z.of_N (N.succ k)) * iM))))) M) as PAb.
    pose proof (qsum_le_const (fun k => Qabs ((qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                          - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                         * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                            - inject_Z (Z.of_N (count_lt u N0
                                 (inject_Z (Z.of_N (N.succ k)) * iM))))))
                  ((qt_lip tp * inject_Z (Z.of_N h) * iM) * (inject_Z (Z.of_N N0) * e0)) M Pprod) as PSu.
    pose proof (QeqS_scale_l ((qt_lip tp * inject_Z (Z.of_N h)) * (inject_Z (Z.of_N N0) * e0))
                  (inject_Z (Z.of_N M) * iM) 1 (QeqS_of_eq _ _ Pm1)) as Psc.
    pose proof (qeqS_imp_Q _ _ Psc) as Psc'.
    assert (Pbnd : (inject_Z (Z.of_N M) * ((qt_lip tp * inject_Z (Z.of_N h) * iM)
                     * (inject_Z (Z.of_N N0) * e0))
                  <= inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * e0))%Q) by lra.
    pose proof (Qabs_QeqS _ _ PC) as absPC.
    exact (Qle_QleS _ _
      (Qle_trans _ _ _ (Qeq_imp_Qle _ _ (qeqS_imp_Q _ _ absPC))
        (Qle_trans _ _ _ (qleS_imp_Q _ _ PAb)
          (Qle_trans _ _ _ (qleS_imp_Q _ _ PSu) Pbnd)))). }
  (* |wr - E| <= N0 * (L * iM) *)
  assert (PEb : QleS (Qabs (wr u h tp N0
                     - qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                       * (inject_Z (Z.of_N h) * iM))) N0))
                    (inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * iM))).
  { assert (PEq : QeqS (wr u h tp N0
                   - qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                     * (inject_Z (Z.of_N h) * iM))) N0)
                  (qsum (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)
                               - qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                          * (inject_Z (Z.of_N h) * iM))) N0)).
    { pose proof (wr_qsum u h tp N0) as Step1.
      pose proof (qsum_sub (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n))
                  (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                     * (inject_Z (Z.of_N h) * iM))) N0) as Step2.
      assert (PtcR : QeqS (qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                               * (inject_Z (Z.of_N h) * iM))) N0)
                           (qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                                * (inject_Z (Z.of_N h) * iM))) N0)).
      { assert (Pr : (qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                          * (inject_Z (Z.of_N h) * iM))) N0
                   == qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                              * (inject_Z (Z.of_N h) * iM))) N0)%Q) by ring.
        exact (QeqS_of_eq _ _ Pr). }
      pose proof (QeqS_minus _ _ _ _ Step1 PtcR) as M1.
      exact (QeqS_trans' _ _ _ M1 (QeqS_sym _ _ Step2)). }
    assert (Ppt1 : forall n : N, NltS n N0 ->
      QleS (Qabs (qt_cos tp (inject_Z (Z.of_N h) * u n)
                 - qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                            * (inject_Z (Z.of_N h) * iM))))
            (qt_lip tp * inject_Z (Z.of_N h) * iM)).
    { intros n Hn.
      pose proof (edge_bound iM M (u n) HM Hi Him (Pge n) (Plt n)) as HEB.
      pose proof (tcount_le iM M (u n)) as Ptcle.
      assert (Ptc0 : QleS 0 (inject_Z (Z.of_N (tcount iM M (u n))) * iM)).
      { pose proof (qleS_imp_Q _ _ (injN_ge0 (tcount iM M (u n)))) as P0.
        pose proof (qleS_imp_Q _ _ (QltS_leS 0 iM Hi)) as P1.
        pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N (tcount iM M (u n)))) iM P0 P1) as P2.
        rewrite Qmult_0_l in P2. goal_QleS_from P2. }
      assert (Ptc1 : QleS (inject_Z (Z.of_N (tcount iM M (u n))) * iM) 1).
      { pose proof (qleS_imp_Q _ _ (injN_mono (tcount iM M (u n)) M Ptcle)) as Pmono.
        exact (QeqS_le_r _ _ _ Him
                (Qle_QleS _ _ (Qmult_le_compat_r _ _ _ Pmono (qleS_imp_Q _ _ (QltS_leS 0 iM Hi))))). }
      pose proof (qt_lip_cos tp (inject_Z (Z.of_N h)) (u n)
                    (inject_Z (Z.of_N (tcount iM M (u n))) * iM) iM
                    (Pge n) (QltS_leS (u n) 1 (Plt n)) Ptc0 Ptc1 HEB) as PL.
      assert (Pabshl : (Qabs (inject_Z (Z.of_N h)) == inject_Z (Z.of_N h))%Q)
        by (apply (Qabs_pos (inject_Z (Z.of_N h))); apply qleS_imp_Q; apply injN_ge0).
      assert (PlipT : QeqS (qt_lip tp * Qabs (inject_Z (Z.of_N h)) * iM)
                           (qt_lip tp * inject_Z (Z.of_N h) * iM)).
      { pose proof (QeqS_scale_l (qt_lip tp) (Qabs (inject_Z (Z.of_N h)))
                      (inject_Z (Z.of_N h)) (QeqS_of_eq _ _ Pabshl)) as S1.
        exact (QeqS_scale_r (qt_lip tp * Qabs (inject_Z (Z.of_N h)))
                (qt_lip tp * inject_Z (Z.of_N h)) iM S1). }
      assert (Parg : (inject_Z (Z.of_N h) * (inject_Z (Z.of_N (tcount iM M (u n))) * iM)
                   == inject_Z (Z.of_N (tcount iM M (u n))) * (inject_Z (Z.of_N h) * iM))%Q) by ring.
      pose proof (qeqS_imp_Q _ _ (qt_cos_morph tp _ _ Parg)) as PargS.
      exact (QeqS_le_r _ _ _ PlipT (Qabs_diff_congr _ _ _ _ PargS PL)). }
    pose proof (qeqS_imp_Q _ _ PEq) as PEq'.
    assert (H1 : QeqS (Qabs (wr u h tp N0
                       - qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                         * (inject_Z (Z.of_N h) * iM))) N0))
                      (Qabs (qsum (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)
                                   - qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                              * (inject_Z (Z.of_N h) * iM))) N0)))
      by (exact (Qabs_QeqS _ _ (qeqS_imp_Q _ _ PEq))).
    pose proof (qeqS_imp_Q _ _ H1) as H1'.
    pose proof (abs_qsum (fun n => qt_cos tp (inject_Z (Z.of_N h) * u n)
                                 - qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                            * (inject_Z (Z.of_N h) * iM))) N0) as PAb.
    pose proof (qsum_le_const (fun n => Qabs (qt_cos tp (inject_Z (Z.of_N h) * u n)
                                      - qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                                 * (inject_Z (Z.of_N h) * iM))))
                  (qt_lip tp * inject_Z (Z.of_N h) * iM) N0 Ppt1) as PS2.
    exact (Qle_QleS _ _
      (Qle_trans _ _ _ (Qeq_imp_Qle _ _ (qeqS_imp_Q _ _ H1))
        (qleS_imp_Q _ _ (QleS_trans _ _ _ PAb PS2)))). }
  (* triangle and close *)
  assert (Pfin : (Qabs (wr u h tp N0)
              <= inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * (e0 + iM)))%Q).
  { pose proof (Qabs_triangle
      (inject_Z (Z.of_N N0) * qt_cos tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
       + qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                        - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                * (inject_Z (Z.of_N N0)
                   - inject_Z (Z.of_N (count_lt u N0
                        (inject_Z (Z.of_N (N.succ k)) * iM))))) M)
      (wr u h tp N0
       - qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                 * (inject_Z (Z.of_N h) * iM))) N0)) as PTr.
    assert (PEsum : (wr u h tp N0
                 == inject_Z (Z.of_N N0) * qt_cos tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
                  + qsum (fun k => (qt_cos tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                  - qt_cos tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                          * (inject_Z (Z.of_N N0)
                             - inject_Z (Z.of_N (count_lt u N0
                                  (inject_Z (Z.of_N (N.succ k)) * iM))))) M
                  + (wr u h tp N0
                     - qsum (fun n => qt_cos tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                       * (inject_Z (Z.of_N h) * iM))) N0))%Q) by lra.
    pose proof PTr as P1.
    pose proof (Qabs_wd _ _ PEsum) as P4.
    pose proof (qleS_imp_Q _ _ PE) as P2.
    pose proof (qleS_imp_Q _ _ PEb) as P3.
    lra. }
  goal_QleS_from Pfin.
Defined.

(* The imaginary-part mirror of van_abs_bound: same regroup skeleton over    *)
(* wi and the sin carrier.                                                   *)
Lemma van_abs_bound_im : forall (u : N -> Q) (tp : QTrigPair) (HE : EquidistModulus u)
                            (h M : N) (iM e0 : Q) (N0 : N),
  QOrbitOk u -> NleS 1%N h -> NleS 1%N M ->
  QeqS (inject_Z (Z.of_N M) * iM) 1 -> QltS 0 iM ->
  QleS (inject_Z (Z.of_N h) * iM) (1#2) -> QltS 0 (inject_Z (Z.of_N h) * iM) ->
  QltS 0 e0 -> NleS 1%N N0 -> NleS (em_mod u HE e0) N0 ->
  QleS (Qabs (wi u h tp N0))
       (inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * (e0 + iM))).
Proof.
  intros u tp HE h M iM e0 N0 Hu Hh HM Him Hi Halb Halb2 Heps HN1 Hmod.
  pose proof (qo_ge0 u Hu) as Pge.
  pose proof (qo_lt1 u Hu) as Plt.
  pose proof (qeqS_imp_Q _ _ Him) as Pm1.
  pose proof (qleS_imp_Q _ _ (QltS_leS 0 iM Hi)) as Pim.
  pose proof (qleS_imp_Q _ _ (QltS_leS 0 e0 Heps)) as Pe0.
  pose proof (em_disc u HE e0 Heps N0 Hmod) as PDinst.
  assert (Pd : forall t : Q, QleS 0 t -> QleS t 1 ->
    QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)) e0).
  { intros t Ht0 Ht1. exact (PDinst t Ht0 Ht1). }
  assert (Pt1 : forall k : N, NltS k M -> QleS 0 (inject_Z (Z.of_N (N.succ k)) * iM)).
  { intros k Hk. pose proof (qleS_imp_Q _ _ (injN_ge0 (N.succ k))) as P0.
    pose proof (qleS_imp_Q _ _ (QltS_leS 0 iM Hi)) as P1.
    pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N (N.succ k))) iM P0 P1) as P2.
    assert (Pr : (0 * inject_Z (Z.of_N (N.succ k)) * iM == 0)%Q) by ring.
    pose proof (Qeq_imp_Qle _ _ (Qeq_sym _ _ Pr)) as Pz0.
    exact (Qle_QleS _ _ (Qle_trans _ _ _ Pz0 P2)). }
  assert (Pt2 : forall k : N, NltS k M -> QleS (inject_Z (Z.of_N (N.succ k)) * iM) 1).
  { intros k Hk. hyp_Nlt Hk Pk.
    assert (Ple : NleS (N.succ k) M) by (assert (Pq : (N.succ k <= M)%N) by lia;
                                            exact (Nle_le_NleS _ _ Pq)).
    pose proof (qleS_imp_Q _ _ (injN_mono (N.succ k) M Ple)) as Pmono.
    exact (QeqS_le_r _ _ _ Him
            (Qle_QleS _ _ (Qmult_le_compat_r _ _ _ Pmono (qleS_imp_Q _ _ (QltS_leS 0 iM Hi))))). }
  assert (Pt3 : forall k : N, NltS k M -> QleS 0 (inject_Z (Z.of_N k) * iM)).
  { intros k Hk. pose proof (qleS_imp_Q _ _ (injN_ge0 k)) as P0.
    pose proof (qleS_imp_Q _ _ (QltS_leS 0 iM Hi)) as P1.
    pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N k)) iM P0 P1) as P2.
    assert (Pr : (0 * inject_Z (Z.of_N k) * iM == 0)%Q) by ring.
    pose proof (Qeq_imp_Qle _ _ (Qeq_sym _ _ Pr)) as Pz0.
    exact (Qle_QleS _ _ (Qle_trans _ _ _ Pz0 P2)). }
  assert (Pt4 : forall k : N, NltS k M -> QleS (inject_Z (Z.of_N k) * iM) 1).
  { intros k Hk. hyp_Nlt Hk Pk.
    assert (Ple : NleS k M) by (assert (Pq : (k <= M)%N) by lia;
                                  exact (Nle_le_NleS _ _ Pq)).
    pose proof (qleS_imp_Q _ _ (injN_mono k M Ple)) as Pmono.
    exact (QeqS_le_r _ _ _ Him
            (Qle_QleS _ _ (Qmult_le_compat_r _ _ _ Pmono (qleS_imp_Q _ _ (QltS_leS 0 iM Hi))))). }
  assert (Pdl : forall k : N, NltS k M ->
    QleS (Qabs (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
               - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM))))
          (qt_lip tp * inject_Z (Z.of_N h) * iM)).
  { intros k Hk.
    assert (Pdy : (inject_Z (Z.of_N (N.succ k)) * iM - inject_Z (Z.of_N k) * iM == iM)%Q).
    { pose proof (injN_succ_eq k) as Pinj.
      rewrite Pinj. ring. }
    pose proof (Qabs_QeqS _ _ Pdy) as PabsEq.
    pose proof (Qabs_pos iM Pim) as Pabsi.
    assert (PabsD_le : (Qabs (inject_Z (Z.of_N (N.succ k)) * iM
                          - inject_Z (Z.of_N k) * iM) <= iM)%Q).
    { pose proof (qeqS_imp_Q _ _ PabsEq) as Peq1. lra. }
    pose proof (qt_lip_sin tp (inject_Z (Z.of_N h))
                  (inject_Z (Z.of_N (N.succ k)) * iM) (inject_Z (Z.of_N k) * iM) iM
                  (Pt1 k Hk) (Pt2 k Hk) (Pt3 k Hk) (Pt4 k Hk)
                  (Qle_QleS _ _ PabsD_le)) as PL.
    assert (Pabshl : (Qabs (inject_Z (Z.of_N h)) == inject_Z (Z.of_N h))%Q)
      by (apply (Qabs_pos (inject_Z (Z.of_N h))); apply qleS_imp_Q; apply injN_ge0).
    assert (PlipT : QeqS (qt_lip tp * Qabs (inject_Z (Z.of_N h)) * iM)
                         (qt_lip tp * inject_Z (Z.of_N h) * iM)).
    { pose proof (QeqS_scale_l (qt_lip tp) (Qabs (inject_Z (Z.of_N h)))
                    (inject_Z (Z.of_N h)) (QeqS_of_eq _ _ Pabshl)) as S1.
      exact (QeqS_scale_r (qt_lip tp * Qabs (inject_Z (Z.of_N h)))
              (qt_lip tp * inject_Z (Z.of_N h)) iM S1). }
    assert (Pr1 : (inject_Z (Z.of_N h) * (inject_Z (Z.of_N (N.succ k)) * iM)
                 == inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))%Q) by ring.
    pose proof (qeqS_imp_Q _ _ (qt_sin_morph tp _ _ Pr1)) as Pm1b.
    assert (Pr2 : (inject_Z (Z.of_N h) * (inject_Z (Z.of_N k) * iM)
                 == inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM))%Q) by ring.
    pose proof (qeqS_imp_Q _ _ (qt_sin_morph tp _ _ Pr2)) as Pm2b.
    assert (PmD : (qt_sin tp (inject_Z (Z.of_N h) * (inject_Z (Z.of_N (N.succ k)) * iM))
                 - qt_sin tp (inject_Z (Z.of_N h) * (inject_Z (Z.of_N k) * iM))
              == qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                 - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))%Q) by lra.
    pose proof (Qabs_QeqS _ _ (Qeq_sym _ _ PmD)) as PabsG.
    pose proof (QeqS_le_r _ _ _ PlipT PL) as PL2.
    exact (QeqS_le_l _ _ _ (QeqS_sym _ _ PabsG) PL2). }
  assert (Pdd : forall k : N, NltS k M ->
    QleS (Qabs (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
               - inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ k)) * iM)))))
          (inject_Z (Z.of_N N0) * e0)).
  { intros k Hk.
    pose proof (Pd (inject_Z (Z.of_N (N.succ k)) * iM) (Pt1 k Hk) (Pt2 k Hk)) as PD.
    exact (disc_shift (count_lt u N0 (inject_Z (Z.of_N (N.succ k)) * iM)) N0
            (inject_Z (Z.of_N (N.succ k)) * iM) e0 HN1 PD). }
  assert (Erg : QeqS
    (qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                              * (inject_Z (Z.of_N h) * iM))) N0)
    (inject_Z (Z.of_N N0) * qt_sin tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
     + qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
              * (inject_Z (Z.of_N N0)
                 - inject_Z (Z.of_N (count_lt u N0
                      (inject_Z (Z.of_N (N.succ k)) * iM))))) M))
    by (pose proof (regroup_id (fun k => qt_sin tp (inject_Z (Z.of_N k)
                                          * (inject_Z (Z.of_N h) * iM))) u iM M N0 HM
                                          (QltS_leS 0 iM Hi)) as Hr;
        exact Hr).
  pose proof (qeqS_imp_Q _ _ Erg) as PRG.
  assert (Psplit : QeqS
    (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
            * (inject_Z (Z.of_N N0)
               - inject_Z (Z.of_N (count_lt u N0
                    (inject_Z (Z.of_N (N.succ k)) * iM))))) M)
    (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
            * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))) M
     + qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
              * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                 - inject_Z (Z.of_N (count_lt u N0
                      (inject_Z (Z.of_N (N.succ k)) * iM))))) M)).
  { apply (QeqS_trans _
      (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))
                + (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                   - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                  * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                     - inject_Z (Z.of_N (count_lt u N0
                          (inject_Z (Z.of_N (N.succ k)) * iM))))) M) _).
    - apply (qsum_ext _ _ M). intro k.
      assert (Pr : ((qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                   * (inject_Z (Z.of_N N0)
                      - inject_Z (Z.of_N (count_lt u N0
                           (inject_Z (Z.of_N (N.succ k)) * iM))))
                == (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))
                + (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                   - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                  * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                     - inject_Z (Z.of_N (count_lt u N0
                          (inject_Z (Z.of_N (N.succ k)) * iM)))))%Q) by ring.
      goal_QeqS_from Pr.
    - exact (qsum_add
        (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                  - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
          * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM)))
        (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                  - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
          * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
             - inject_Z (Z.of_N (count_lt u N0
                  (inject_Z (Z.of_N (N.succ k)) * iM))))) M). }
  pose proof (qeqS_imp_Q _ _ Psplit) as PSpl.
  assert (Pdistr : QeqS
    (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
            * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))) M)
    (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
            * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M
     * inject_Z (Z.of_N N0))).
  { pose proof (qsum_distr (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                           - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                    * (1 - inject_Z (Z.of_N (N.succ k)) * iM))
                  (inject_Z (Z.of_N N0)) M) as Pd0.
    assert (Pext : QeqS
      (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
              * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))) M)
      (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                      - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
              * (1 - inject_Z (Z.of_N (N.succ k)) * iM) * inject_Z (Z.of_N N0)) M)).
    { apply (qsum_ext _ _ M). intro k.
      assert (Pr : ((qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                   * (inject_Z (Z.of_N N0) * (1 - inject_Z (Z.of_N (N.succ k)) * iM))
                == (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                    * (1 - inject_Z (Z.of_N (N.succ k)) * iM) * inject_Z (Z.of_N N0))%Q) by ring.
      goal_QeqS_from Pr. }
    exact (QeqS_trans _ _ _ Pext Pd0). }
  pose proof (qeqS_imp_Q _ _ Pdistr) as PDs.
  assert (Hm' : QeqS (inject_Z (Z.of_N M) * (inject_Z (Z.of_N h) * iM)) (inject_Z (Z.of_N h))).
  { assert (Pr : (inject_Z (Z.of_N M) * (inject_Z (Z.of_N h) * iM)
               == inject_Z (Z.of_N h) * (inject_Z (Z.of_N M) * iM))%Q) by ring.
    pose proof (qeqS_imp_Q _ _ (QeqS_scale_l (inject_Z (Z.of_N h)) (inject_Z (Z.of_N M) * iM) 1
                 (QeqS_of_eq _ _ Pm1))) as Ps.
    assert (P : (inject_Z (Z.of_N M) * (inject_Z (Z.of_N h) * iM) == inject_Z (Z.of_N h))%Q)
      by lra.
    exact (QeqS_of_eq _ _ P). }
  assert (Him' : QeqS (iM * inject_Z (Z.of_N M)) 1).
  { assert (Pr : (iM * inject_Z (Z.of_N M) == inject_Z (Z.of_N M) * iM)%Q) by ring.
    exact (QeqS_trans' _ _ _ (QeqS_of_eq _ _ Pr) Him). }
  pose proof (cellref_zero_im tp (inject_Z (Z.of_N h)) iM M Hm' Him'
    (qt_cos_int tp h) (qt_sin_int tp h)
    (QltS_leS 0 (inject_Z (Z.of_N h) * iM) Halb2) Halb Halb2) as ECZ.
  pose proof (qeqS_imp_Q _ _ ECZ) as PCz.
  assert (PTneg : (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                  - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                          * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M
              == - (qt_sin tp (inject_Z (Z.of_N h) * 0)))%Q) by (pose proof PCz; lra).
  assert (Pa00c : QeqS (qt_sin tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))) 0).
  { assert (Pr : (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM) == 0)%Q)
      by (exact (injN_zero_eq (inject_Z (Z.of_N h) * iM))).
    exact (QeqS_trans' _ _ _ (qt_sin_morph tp _ _ Pr) (qt_sin0 tp)). }
  assert (Ph0c : QeqS (qt_sin tp (inject_Z (Z.of_N h) * 0)) 0).
  { assert (Pr : (inject_Z (Z.of_N h) * 0 == 0)%Q) by (apply Qmult_0_r).
    exact (QeqS_trans' _ _ _ (qt_sin_morph tp _ _ Pr) (qt_sin0 tp)). }
  assert (Pa00N0 : (inject_Z (Z.of_N N0)
                 * qt_sin tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
              == 0)%Q).
  { pose proof (QeqS_scale_l (inject_Z (Z.of_N N0))
                  (qt_sin tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))) 0
                  Pa00c) as Ps.
    pose proof (qeqS_imp_Q _ _ Ps) as Ps'.
    lra. }
  assert (PTnegN0 : (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                            * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M
                 * inject_Z (Z.of_N N0)
              == (- (qt_sin tp (inject_Z (Z.of_N h) * 0))) * inject_Z (Z.of_N N0))%Q).
  { pose proof (QeqS_of_eq _ _ PTneg) as Ptn.
    pose proof (QeqS_scale_r (qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                            * (1 - inject_Z (Z.of_N (N.succ k)) * iM)) M)
                  (- (qt_sin tp (inject_Z (Z.of_N h) * 0)))
                  (inject_Z (Z.of_N N0)) Ptn) as Ps.
    exact (qeqS_imp_Q _ _ Ps). }
  assert (PnegN0 : ((- (qt_sin tp (inject_Z (Z.of_N h) * 0))) * inject_Z (Z.of_N N0)
                == 0)%Q).
  { pose proof (qeqS_imp_Q _ _ (QeqS_scale_r (qt_sin tp (inject_Z (Z.of_N h) * 0)) 0
                  (inject_Z (Z.of_N N0)) Ph0c)) as Ph0n.
    assert (Pring : ((- (qt_sin tp (inject_Z (Z.of_N h) * 0))) * inject_Z (Z.of_N N0)
                  == - ((qt_sin tp (inject_Z (Z.of_N h) * 0)) * inject_Z (Z.of_N N0)))%Q) by ring.
    lra. }
  assert (Pcomb : (inject_Z (Z.of_N N0)
                * qt_sin tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
                 + qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                  - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                          * (inject_Z (Z.of_N N0)
                             - inject_Z (Z.of_N (count_lt u N0
                                  (inject_Z (Z.of_N (N.succ k)) * iM))))) M
              == qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                        * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                           - inject_Z (Z.of_N (count_lt u N0
                                (inject_Z (Z.of_N (N.succ k)) * iM))))) M)%Q).
  { pose proof (qeqS_imp_Q _ _ Psplit) as PSpl'.
    pose proof (qeqS_imp_Q _ _ Pdistr) as PDs'.
    lra. }
  pose proof Pcomb as PC.
  assert (PE : QleS (Qabs (inject_Z (Z.of_N N0)
                      * qt_sin tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
                     + qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                      - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                              * (inject_Z (Z.of_N N0)
                                 - inject_Z (Z.of_N (count_lt u N0
                                      (inject_Z (Z.of_N (N.succ k)) * iM))))) M))
                    (inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * e0))).
  { assert (Pprod : forall k : N, NltS k M ->
      QleS (Qabs ((qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                  - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                 * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                    - inject_Z (Z.of_N (count_lt u N0
                         (inject_Z (Z.of_N (N.succ k)) * iM))))))
            ((qt_lip tp * inject_Z (Z.of_N h) * iM) * (inject_Z (Z.of_N N0) * e0))).
    { intros k Hk. pose proof (Pdl k Hk) as P1. pose proof (Pdd k Hk) as P2.
      pose proof (qleS_imp_Q _ _ P1) as P1'. pose proof (qleS_imp_Q _ _ P2) as P2'.
      pose proof (qabs_nonneg (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                    - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))) as PA1.
      pose proof (qabs_nonneg (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                    - inject_Z (Z.of_N (count_lt u N0
                         (inject_Z (Z.of_N (N.succ k)) * iM))))) as PA2.
      pose proof (qleS_imp_Q _ _ PA1) as PA1'. pose proof (qleS_imp_Q _ _ PA2) as PA2'.
      apply Qle_QleS.
      assert (Pm : (Qabs ((qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                         - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                        * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                           - inject_Z (Z.of_N (count_lt u N0
                                (inject_Z (Z.of_N (N.succ k)) * iM)))))
                   == Qabs (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                           - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                      * Qabs (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                             - inject_Z (Z.of_N (count_lt u N0
                                  (inject_Z (Z.of_N (N.succ k)) * iM)))))%Q) by (apply Qabs_Qmult).
      rewrite Pm.
      pose proof (Qmult_le_compat_r (Qabs (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                          - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM))))
                    (qt_lip tp * inject_Z (Z.of_N h) * iM)
                    (Qabs (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                           - inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ k)) * iM)))))
                    P1' PA2') as PS1.
      assert (PAL : (0 <= qt_lip tp * inject_Z (Z.of_N h) * iM)%Q).
      { pose proof (qleS_imp_Q _ _ (qt_lip_ge0 tp)) as PL0.
        pose proof (qleS_imp_Q _ _ (injN_ge0 h)) as PH0.
        pose proof (Qmult_le_compat_r 0 (qt_lip tp) (inject_Z (Z.of_N h)) PL0 PH0) as PQ.
        rewrite Qmult_0_l in PQ.
        pose proof (Qmult_le_compat_r 0 (qt_lip tp * inject_Z (Z.of_N h)) iM PQ Pim) as PQ2.
        rewrite Qmult_0_l in PQ2. exact PQ2. }
      pose proof (Qmult_le_compat_r (Qabs (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                          - inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ k)) * iM)))))
                    (inject_Z (Z.of_N N0) * e0)
                    (qt_lip tp * inject_Z (Z.of_N h) * iM)
                    P2' PAL) as PS2.
      lra. }
    pose proof (abs_qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                  - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                          * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                             - inject_Z (Z.of_N (count_lt u N0
                                  (inject_Z (Z.of_N (N.succ k)) * iM))))) M) as PAb.
    pose proof (qsum_le_const (fun k => Qabs ((qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                          - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                         * (inject_Z (Z.of_N N0) * (inject_Z (Z.of_N (N.succ k)) * iM)
                            - inject_Z (Z.of_N (count_lt u N0
                                 (inject_Z (Z.of_N (N.succ k)) * iM))))))
                  ((qt_lip tp * inject_Z (Z.of_N h) * iM) * (inject_Z (Z.of_N N0) * e0)) M Pprod) as PSu.
    pose proof (QeqS_scale_l ((qt_lip tp * inject_Z (Z.of_N h)) * (inject_Z (Z.of_N N0) * e0))
                  (inject_Z (Z.of_N M) * iM) 1 (QeqS_of_eq _ _ Pm1)) as Psc.
    pose proof (qeqS_imp_Q _ _ Psc) as Psc'.
    assert (Pbnd : (inject_Z (Z.of_N M) * ((qt_lip tp * inject_Z (Z.of_N h) * iM)
                     * (inject_Z (Z.of_N N0) * e0))
                  <= inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * e0))%Q) by lra.
    pose proof (Qabs_QeqS _ _ PC) as absPC.
    exact (Qle_QleS _ _
      (Qle_trans _ _ _ (Qeq_imp_Qle _ _ (qeqS_imp_Q _ _ absPC))
        (Qle_trans _ _ _ (qleS_imp_Q _ _ PAb)
          (Qle_trans _ _ _ (qleS_imp_Q _ _ PSu) Pbnd)))). }
  assert (PEb : QleS (Qabs (wi u h tp N0
                     - qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                       * (inject_Z (Z.of_N h) * iM))) N0))
                    (inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * iM))).
  { assert (PEq : QeqS (wi u h tp N0
                   - qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                     * (inject_Z (Z.of_N h) * iM))) N0)
                  (qsum (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)
                               - qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                          * (inject_Z (Z.of_N h) * iM))) N0)).
    { pose proof (wi_qsum u h tp N0) as Step1.
      pose proof (qsum_sub (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n))
                  (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                     * (inject_Z (Z.of_N h) * iM))) N0) as Step2.
      assert (PtcR : QeqS (qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                               * (inject_Z (Z.of_N h) * iM))) N0)
                           (qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                                * (inject_Z (Z.of_N h) * iM))) N0)).
      { assert (Pr : (qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                          * (inject_Z (Z.of_N h) * iM))) N0
                   == qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                              * (inject_Z (Z.of_N h) * iM))) N0)%Q) by ring.
        exact (QeqS_of_eq _ _ Pr). }
      pose proof (QeqS_minus _ _ _ _ Step1 PtcR) as M1.
      exact (QeqS_trans' _ _ _ M1 (QeqS_sym _ _ Step2)). }
    assert (Ppt1 : forall n : N, NltS n N0 ->
      QleS (Qabs (qt_sin tp (inject_Z (Z.of_N h) * u n)
                 - qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                            * (inject_Z (Z.of_N h) * iM))))
            (qt_lip tp * inject_Z (Z.of_N h) * iM)).
    { intros n Hn.
      pose proof (edge_bound iM M (u n) HM Hi Him (Pge n) (Plt n)) as HEB.
      pose proof (tcount_le iM M (u n)) as Ptcle.
      assert (Ptc0 : QleS 0 (inject_Z (Z.of_N (tcount iM M (u n))) * iM)).
      { pose proof (qleS_imp_Q _ _ (injN_ge0 (tcount iM M (u n)))) as P0.
        pose proof (qleS_imp_Q _ _ (QltS_leS 0 iM Hi)) as P1.
        pose proof (Qmult_le_compat_r 0 (inject_Z (Z.of_N (tcount iM M (u n)))) iM P0 P1) as P2.
        assert (Pr : (0 * inject_Z (Z.of_N (tcount iM M (u n))) * iM == 0)%Q) by ring.
        pose proof (Qeq_imp_Qle _ _ (Qeq_sym _ _ Pr)) as Pz0.
        exact (Qle_QleS _ _ (Qle_trans _ _ _ Pz0 P2)). }
      assert (Ptc1 : QleS (inject_Z (Z.of_N (tcount iM M (u n))) * iM) 1).
      { pose proof (qleS_imp_Q _ _ (injN_mono (tcount iM M (u n)) M Ptcle)) as Pmono.
        exact (QeqS_le_r _ _ _ Him
                (Qle_QleS _ _ (Qmult_le_compat_r _ _ _ Pmono (qleS_imp_Q _ _ (QltS_leS 0 iM Hi))))). }
      pose proof (qt_lip_sin tp (inject_Z (Z.of_N h)) (u n)
                    (inject_Z (Z.of_N (tcount iM M (u n))) * iM) iM
                    (Pge n) (QltS_leS (u n) 1 (Plt n)) Ptc0 Ptc1 HEB) as PL.
      assert (Pabshl : (Qabs (inject_Z (Z.of_N h)) == inject_Z (Z.of_N h))%Q)
        by (apply (Qabs_pos (inject_Z (Z.of_N h))); apply qleS_imp_Q; apply injN_ge0).
      assert (PlipT : QeqS (qt_lip tp * Qabs (inject_Z (Z.of_N h)) * iM)
                           (qt_lip tp * inject_Z (Z.of_N h) * iM)).
      { pose proof (QeqS_scale_l (qt_lip tp) (Qabs (inject_Z (Z.of_N h)))
                      (inject_Z (Z.of_N h)) (QeqS_of_eq _ _ Pabshl)) as S1.
        exact (QeqS_scale_r (qt_lip tp * Qabs (inject_Z (Z.of_N h)))
                (qt_lip tp * inject_Z (Z.of_N h)) iM S1). }
      assert (Parg : (inject_Z (Z.of_N h) * (inject_Z (Z.of_N (tcount iM M (u n))) * iM)
                   == inject_Z (Z.of_N (tcount iM M (u n))) * (inject_Z (Z.of_N h) * iM))%Q) by ring.
      pose proof (qeqS_imp_Q _ _ (qt_sin_morph tp _ _ Parg)) as PargS.
      exact (QeqS_le_r _ _ _ PlipT (Qabs_diff_congr _ _ _ _ PargS PL)). }
    pose proof (qeqS_imp_Q _ _ PEq) as PEq'.
    assert (H1 : QeqS (Qabs (wi u h tp N0
                       - qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                         * (inject_Z (Z.of_N h) * iM))) N0))
                      (Qabs (qsum (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)
                                   - qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                              * (inject_Z (Z.of_N h) * iM))) N0)))
      by (exact (Qabs_QeqS _ _ PEq')).
    pose proof (abs_qsum (fun n => qt_sin tp (inject_Z (Z.of_N h) * u n)
                                 - qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                            * (inject_Z (Z.of_N h) * iM))) N0) as PAb.
    pose proof (qsum_le_const (fun n => Qabs (qt_sin tp (inject_Z (Z.of_N h) * u n)
                          - qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                     * (inject_Z (Z.of_N h) * iM))))
                  (qt_lip tp * inject_Z (Z.of_N h) * iM) N0 Ppt1) as PS2.
    exact (Qle_QleS _ _
      (Qle_trans _ _ _ (Qeq_imp_Qle _ _ (qeqS_imp_Q _ _ H1))
        (qleS_imp_Q _ _ (QleS_trans _ _ _ PAb PS2)))). }
  assert (Pfin : (Qabs (wi u h tp N0)
              <= inject_Z (Z.of_N N0) * (qt_lip tp * inject_Z (Z.of_N h) * (e0 + iM)))%Q).
  { pose proof (Qabs_triangle
      (inject_Z (Z.of_N N0) * qt_sin tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
       + qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                        - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                * (inject_Z (Z.of_N N0)
                   - inject_Z (Z.of_N (count_lt u N0
                        (inject_Z (Z.of_N (N.succ k)) * iM))))) M)
      (wi u h tp N0
       - qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                 * (inject_Z (Z.of_N h) * iM))) N0)) as PTr.
    assert (PEsum : (wi u h tp N0
                 == inject_Z (Z.of_N N0) * qt_sin tp (inject_Z (Z.of_N 0%N) * (inject_Z (Z.of_N h) * iM))
                  + qsum (fun k => (qt_sin tp (inject_Z (Z.of_N (N.succ k)) * (inject_Z (Z.of_N h) * iM))
                                  - qt_sin tp (inject_Z (Z.of_N k) * (inject_Z (Z.of_N h) * iM)))
                          * (inject_Z (Z.of_N N0)
                             - inject_Z (Z.of_N (count_lt u N0
                                  (inject_Z (Z.of_N (N.succ k)) * iM))))) M
                  + (wi u h tp N0
                     - qsum (fun n => qt_sin tp (inject_Z (Z.of_N (tcount iM M (u n)))
                                       * (inject_Z (Z.of_N h) * iM))) N0))%Q) by lra.
    pose proof PTr as P1.
    pose proof (Qabs_wd _ _ PEsum) as P4.
    pose proof (qleS_imp_Q _ _ PE) as P2.
    pose proof (qleS_imp_Q _ _ PEb) as P3.
    lra. }
  goal_QleS_from Pfin.
Defined.



(* ------------------------------------------------------------------------- *)
(* 10b. Threshold-supplier premise records.  The easy direction's bound      *)
(*      legs (van_abs_bound / van_abs_bound_im above) scale with two         *)
(*      thresholds: an equidistribution modulus (em_mod, carried by HE) and  *)
(*      a harmonic-scale threshold (M >= 2*lip at scale eps, M >= 2*h at     *)
(*      every scale).  The threshold supplier is registered as an explicit   *)
(*      premise record field: consumed as an assumption; assumed nowhere     *)
(*      globally and not proven in this module.                              *)
(* ------------------------------------------------------------------------- *)

Record WeylScalePremise (tp : QTrigPair) (h : N) : Set := mkWeylScalePrem {
  wsp_scale : Q -> N;
  wsp_pos : forall eps : Q, QltS 0 eps -> NleS 1 (wsp_scale eps);
  wsp_ge : forall eps : Q, QltS 0 eps ->
    QleS (2 * qt_lip tp) (inject_Z (Z.of_N (wsp_scale eps)) * eps);
  wsp_ge_h : forall eps : Q, QltS 0 eps ->
    QleS (2 * inject_Z (Z.of_N h)) (inject_Z (Z.of_N (wsp_scale eps)))
}.

(* GAP-[PI-EQUI]-[3b] (open remainder of the easy direction): the machine   *)
(* assembly of em_to_weyl_vanishing -- choosing iM := 1/M with M from       *)
(* wsp_scale, discharging M*(h*iM) == 1, h*iM <= 1/2 and the eps/2+eps/2    *)
(* split of van_abs_bound / van_abs_bound_im into the WeylVanishingAt       *)
(* record -- is derived but not yet machine-assembled in this module.  The  *)
(* bound substance is certified (both van_abs_bound lemmas, Defined, rc=0); *)
(* only the modulus-gluing step remains open; no completeness is claimed.   *)

(* ------------------------------------------------------------------------- *)
(* 11. The hard direction, registered as an open premise.  weyl_to_em_shape *)
(*     is stated as a theorem consuming an explicit Fejer-kernel premise    *)
(*     record: the field fwp_fejer states the Fejer-smoothing inequality    *)
(*     (count deviation <= eps/2 above the Fejer degree).  That inequality  *)
(*     is the open problem (new mathematics, Bailey-Crandall class); it is  *)
(*     an assumption here, never a theorem citation and never a postulate.      *)
(* ------------------------------------------------------------------------- *)

Record FejerWeylPremise (u : N -> Q) (tp : QTrigPair)
  (WV : forall h : N, NleS 1%N h -> WeylVanishingAt u tp h) : Set := mkFejerWeylPrem {
  fwp_mod : Q -> N;
  fwp_mod_pos : forall eps : Q, QltS 0 eps -> NleS 1 (fwp_mod eps);
  fwp_fejer : forall (eps : Q) (N0 : N) (t : Q), QltS 0 eps ->
    NleS (fwp_mod (eps * (1#2))) N0 -> QleS 0 t -> QleS t 1 ->
    QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t))
         (eps * (1#2))
}.

Theorem weyl_to_em_shape : forall (u : N -> Q) (tp : QTrigPair)
  (WV : forall h : N, NleS 1%N h -> WeylVanishingAt u tp h)
  (FWP : FejerWeylPremise u tp WV),
  EquidistModulus u.
Proof.
  intros u tp WV FWP.
  apply (mkEquidistModulus u (fun eps => fwp_mod u tp WV FWP (eps * (1#2)))).
  - intros eps Heps.
    assert (P2pos : QltS 0 2%Q).
    { assert (Pq : (0 < 2)%Q) by lra. goal_QltS_from Pq. }
    pose proof (qmul_lt_pos eps 2%Q Heps P2pos) as Phalf.
    exact (fwp_mod_pos u tp WV FWP (eps * (1#2)) Phalf).
  - intros eps Heps N0 Hmod t Ht0 Ht1.
    assert (P2pos : QltS 0 2%Q).
    { assert (Pq : (0 < 2)%Q) by lra. goal_QltS_from Pq. }
    pose proof (qmul_lt_pos eps 2%Q Heps P2pos) as Phalf.
    pose proof (fwp_fejer u tp WV FWP eps N0 t Heps Hmod Ht0 Ht1) as Pf.
    hyp_Qlt Heps Peps.
    pose proof (qleS_imp_Q _ _ Pf) as Pf'.
    assert (Pe0 : (0 <= eps)%Q) by lra.
    assert (Phalfle : ((1#2) <= 1)%Q) by lra.
    assert (Pc : (eps * (1#2) <= eps)%Q).
    { pose proof (Qmult_le_compat_r (1#2) 1 eps Phalfle Pe0) as P1.
      lra. }
    assert (Pz : (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)
              <= eps)%Q) by lra.
    goal_QleS_from Pz.
Defined.

(* ==TAIL-GAP-LEDGER======================================================== *)
(* GAP-[PI-EQUI]-[3] seven-field chain (final state, this module):           *)
(*   claim:   the discrete Weyl criterion face for the pi line: per-harmonic *)
(*            vanishing bounds (van_abs_bound / van_abs_bound_im, both       *)
(*            Defined, rc=0) for u under an EquidistModulus premise, the     *)
(*            threshold-supplier premise record WeylScalePremise, the        *)
(*            hard-direction shape weyl_to_em_shape (Defined, consuming the  *)
(*            explicit FejerWeylPremise.fwp_fejer field).                    *)
(*   source:  C0_EquidistNormal.v:382 (EquidistModulus), :194 (count_lt),    *)
(*            :249 (peano_count), :377 (QOrbitOk); pn5_orbit_bridge.v:2248  *)
(*            (phase_fold family, shape only); _drv_pn5.v:20 and            *)
(*            pn5_orbit_bridge.v:16 (prose anchors only).                    *)
(*   cert:    every lemma/theorem above Defined; compiled by Rocq/Coq 9.3.0  *)
(*            (D:/ComplexAnalysis/attn/opam93/default/bin/coqc.exe, -Q . ""  *)
(*            against the three locally-built C0 deps); receipt in           *)
(*            verify.md.  admission-free and postulate-free, zero      *)
(*            skip (grep-audited in verify.md).                              *)
(*   prior:   Weyl 1916; Kuipers-Niederreiter ch.1 theorem 2.1 (prose);      *)
(*            Bailey-Crandall 2001 (the class-5 open problem the hard        *)
(*            direction addresses).                                          *)
(*   bound:   tool face only.  QTrigPair is a premise record -- no witness   *)
(*            is constructed and no concrete trig carrier is instantiated.   *)
(*            pi normality is NOT claimed, NOT proven and NOT derivable      *)
(*            from this module: the FejerWeylPremise.fwp_fejer field and     *)
(*            the WeylScalePremise wsp_ge / wsp_ge_h fields are unproven     *)
(*            premise registrations, and em_mod is a premise field of the    *)
(*            EquidistModulus record HE.                                     *)
(*   gaps:    GAP-[PI-EQUI]-[3b]: the em_to_weyl_vanishing modulus-gluing    *)
(*            shell (iM := 1/M substitution, M*(h*iM)==1, h*iM<=1/2 and the  *)
(*            eps/2+eps/2 split into WeylVanishingAt) is derived on paper    *)
(*            and machine-unassembled -- no completeness claim is made.      *)
(*            GAP-[PI-EQUI]-[3c]: the Fejer-smoothing inequality             *)
(*            FejerWeylPremise.fwp_fejer (the open problem): new             *)
(*            mathematics, cast as an explicit unproven premise field.       *)
(*   chainType: CERT (easy-direction bound legs) + REG (hard-direction      *)
(*            shape and threshold/Fejer premise registrations).             *)
(* ======================================================================== *)
