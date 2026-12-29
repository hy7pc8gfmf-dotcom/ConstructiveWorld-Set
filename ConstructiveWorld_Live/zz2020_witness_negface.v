(* Mission. zz2020_witness_negface module (ZZ2020 six-premise witness wave,
   construction seat, shared brief SHARED-BRIEF-ZZ2020-WITNESS-001).  The
   structure seat (zzw/_structure_analysis.json) issued verdict
   impossible-sketch: the carrier six-premise conjunction (Section EC,
   piu_zz_e_carrier.v:642-672) is contradictory already at {Htri, Hexit},
   independent of A, B, Hp, Hcoef, Hesc, Hcage.  Per the J-branch mandate
   this module casts the impossibility lemma chain (one Lemma per step, all
   born-compile rc0) plus the structure-seat closed-form witness candidate
   (A, B, dv) as a documentation face only (five-premise control witness;
   Hexit is the killer; no premise theorem is claimed for it).
   Chain (pure-Q face, zero real numbers).  S3 machine facts ride the
   S10 canon: sc_lp_odd_diff_bound (walk tail <= lp_a (2k+2)),
   sc_lp_odd_chain / sc_lp_odd_diff_nonneg (monotone walk),
   sc_lp_four_nonneg.  S6 cap: Hexit at (-1,1) gives dv(1,1) <= xL(K1)+1.
   S2/S4: Hexit at (p0,q0) = (Qnum,Qden) of xL(k0) caps the Htri resource
   slot dv(q0,-p0) by q0*xL(j)-p0 (j := Kk+k0); S1/S5: Htri at (1,1,p0,q0)
   lifts dv(1,1) >= 1+2*xL(k0)-xL(j) >= 1+xL(k0)-(4#1)*lp_a(2k0+2).  S7:
   the explicit crossing witness k0 = 2*((4K1+5)*(4K1+7)) beats the single
   Leibniz pair at K1+1 against the Archimedean lp_a tail (condition
   2*(4K1+5)*(4K1+7) < 4*k0+5, pure lia), so floor beats cap at False.
   Verdicts: zz2020_tri_exit_empty (Htri/Hexit-shape -> False for every dv)
   and zz2020_six_premit_impossible (all six premise shapes -> False for
   every A, B, dv), so zz2020_six_premise_closure can never be non-vacuously
   instantiated on the nat->Z face (the J-branch replaces casting it).
   Dependencies. Stdlib QArith/Qabs/Qring/Setoid/Morphisms/Lia/Lqa/Qpower/
   ZArith/Arith; local: S02_CauchyComplete (QleT'), S03_QExp (q_le_div_le),
   S10_KVQuantTrig (lp_a/lp_pair/lp_odd/lp_four + sc_* walk lemmas),
   LW0MLicBridge (lw0m_xL), piu_mu_criterion (piu_mu_QleT/QeqT/ZleT/and2/
   and3/epos/Zlt_Qlt/Zle_Qle), piu_zz_e_carrier (ec_sigma/ec_tau/ec_kappa).
   References. zzw/_structure_analysis.json (S1-S7, witness_proposal,
   form_verdicts, dv_form_criterion); ConstructiveWorld_Live/
   piu_zz_e_carrier.v:642-672 (Section EC verbatim) and :55-57 (constants);
   S10_KVQuantTrig.v:2699-2930 (lp_* defs and sc_* walk lemmas);
   LW0MLicBridge.v:61-64.
   Constructivity. Scan-clean: no Axiom, no Admitted, zero Prop leakage in
   headline statements (Set-carried faces piu_mu_QleT/QeqT/QltT and
   QleT'; the two impossibility verdicts end in False, the inherent face of
   inconsistency statements, exactly as proposed by the structure seat's
   main_theorem cast-blank); proofs end Defined; lia/lra/nia/vm_compute
   only inside proof bodies; no classical extensions.  Labels: the chain is
   born-verified (rc0); the witness closed forms keep the structure seat's
   pilot-readout label and carry no certification claim (conjecture stays
   out of the certification chain per the four-label rule).
   Build. coqc (Rocq 9.3.0) -native-compiler no -q -Q ConstructiveWorld_Live
   "" zz2020_witness_negface.v (born-compile, single-shot 5400s cap). *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Arith.Arith Lia ZArith.
From Stdlib Require Import Qring.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lqa.
From Stdlib Require Import Qpower.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import LW0MLicBridge.
Require Import piu_mu_criterion.
Require Import piu_zz_e_carrier.

(* ====================================================================== *)
(* Section 0. Closed-form witness candidate (structure seat               *)
(* witness_proposal.construction; pilot-readout documentation face).      *)
(* ====================================================================== *)

Definition zz_wit_A (n : nat) : Z :=
  match n with 0%nat => 0%Z | Datatypes.S _ => (-1)%Z end.

Definition zz_wit_B (n : nat) : Z :=
  match n with 0%nat => 0%Z | Datatypes.S p => Z.of_nat (Datatypes.S p) end.

Definition zz_wit_dv (a b : Z) : Q :=
  if andb (Z.eqb a (-1)%Z) (Z.leb 2 b)
  then (Qpower (13 # 400)%Q (b - 1) * (1 # 2))%Q
  else (Qabs (inject_Z a) + Qabs (inject_Z b))%Q.

(* machine readout of the cage branch at the (n=4)-slot pair (-1, 5). *)
Lemma zz_wit_dv_readout : piu_mu_QeqT (zz_wit_dv (-1)%Z 5%Z)
  ((Qpower (13 # 400)%Q 4%Z) * (1 # 2))%Q.
Proof.
  apply piu_mu_QeqT_i.
  unfold zz_wit_dv. cbn [Z.eqb Z.leb andb].
  vm_compute. reflexivity.
Defined.

(* ====================================================================== *)
(* Section 1. Div-face infrastructure.                                    *)
(* ====================================================================== *)

(* symbolic rational a/w for w > 0 (numerator face Q, mirror of lp_a). *)
Definition zzdivQ (a : Q) (w : Z) : Q := Qdiv a (Qmake w 1).
(* integer-numerator shorthand z/w. *)
Definition zzdiv (z w : Z) : Q := zzdivQ (z # 1)%Q w.

Lemma zz_muq_of : forall x y : Q, QleT' x y -> piu_mu_QleT x y.
Proof. intros x y H. apply piu_mu_QleT_i. apply QleT'_to_Qle. exact H. Defined.

(* cleared comparison on the div face (via repo q_le_div_le, S03_QExp). *)
Lemma zz_qle_make : forall (a b c d : Z), (0 < b)%Z -> (0 < d)%Z ->
  (a * d <= c * b)%Z -> QleT' (zzdiv a b) (zzdiv c d).
Proof.
  intros a b c d Hb Hd H.
  apply (q_le_div_le (a # 1)%Q (Qmake b 1) (c # 1)%Q (Qmake d 1)).
  - apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
  - apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
  - apply Qle_to_QleT'. unfold Qle, Qmult. cbn [Qnum Qden]. lia.
Defined.

Lemma zz_div_nonneg : forall z w : Z, (0 <= z)%Z -> (0 < w)%Z ->
  piu_mu_QleT 0 (zzdiv z w).
Proof.
  intros z w Hz Hw.
  destruct w as [|p|p] eqn:E; try lia.
  apply piu_mu_QleT_i. unfold zzdiv, zzdivQ, Qdiv, Qinv.
  cbn [Qmult Qnum Qden Qinv]. unfold Qle. cbn [Qnum Qden Qmult]. lia.
Defined.

(* strict cleared comparison on the div face (single Z numerators). *)
Lemma zz_div_lt : forall (z1 z2 w1 w2 : Z), (0 < w1)%Z -> (0 < w2)%Z ->
  (z1 * w2 < z2 * w1)%Z -> (zzdiv z1 w1 < zzdiv z2 w2)%Q.
Proof.
  intros z1 z2 w1 w2 H1 H2 H.
  destruct w1 as [|p|p] eqn:E1; try lia.
  destruct w2 as [|q|q] eqn:E2; try lia.
  apply piu_mu_QltT_i. unfold zzdiv, zzdivQ, Qdiv, Qinv.
  cbn [Qinv Qmult Qnum Qden Pos.mul].
  unfold Qlt. cbn [Qnum Qden Qmult]. lia.
Defined.

(* Q-eq of a Qdiv term and its Qmake flip with positive-split denominator. *)
Lemma zz_Qeq_den_mul : forall (p : Z) (d : positive) (x : Q),
  ((p # d) == x)%Q -> (inject_Z (Z.pos d) * x == inject_Z p)%Q.
Proof.
  intros p d x H. destruct x as [nx dx].
  unfold Qeq in H. cbn [Qnum Qden] in H.
  unfold inject_Z, Qeq. cbn [Qnum Qden Qmult].
  lia.
Defined.

(* divide an equality of products by a positive Q. *)
Lemma zz_mul_le_inv : forall (e d w : Q), (0 < w)%Q ->
  (w * e <= w * d)%Q -> piu_mu_QleT e d.
Proof.
  intros e d w Hw H.
  destruct w as [wn wd]. destruct d as [dn dd]. destruct e as [en ed].
  apply piu_mu_QleT_i. unfold Qle, Qmult. cbn [Qnum Qden Qmult].
  unfold Qlt, Qmult in Hw. cbn [Qnum Qden Qmult] in Hw.
  unfold Qle, Qmult in H. cbn [Qnum Qden Qmult] in H.
  assert (Hwn : (0 < wn)%Z) by lia.
  assert (Hwd : (0 < Z.pos wd)%Z) by lia.
  assert (Hww : (0 < wn * Z.pos wd)%Z) by nia.
  replace (Z.pos (wd * dd)) with (Z.pos wd * Z.pos dd)%Z in H by reflexivity.
  replace (Z.pos (wd * ed)) with (Z.pos wd * Z.pos ed)%Z in H by reflexivity.
  replace ((wn * en) * (Z.pos wd * Z.pos dd))%Z
    with ((en * Z.pos dd) * (wn * Z.pos wd))%Z in H by ring.
  replace ((wn * dn) * (Z.pos wd * Z.pos ed))%Z
    with ((dn * Z.pos ed) * (wn * Z.pos wd))%Z in H by ring.
  exact (proj2 (Z.mul_le_mono_pos_r (en * Z.pos dd)%Z (dn * Z.pos ed)%Z
    (wn * Z.pos wd)%Z Hww) H).
Defined.

(* cancel a positive right factor from a Qle (Q-face mirror of the Z rule). *)
Lemma zz_mul_le_r_inv : forall x y w : Q, (0 < w)%Q ->
  (x * w <= y * w)%Q -> piu_mu_QleT x y.
Proof.
  intros x y w Hw H.
  destruct w as [wn wd]. destruct x as [xn xd]. destruct y as [yn yd].
  apply piu_mu_QleT_i. unfold Qle, Qmult. cbn [Qnum Qden Qmult].
  unfold Qlt in Hw. cbn [Qnum Qden Qmult] in Hw.
  unfold Qle, Qmult in H. cbn [Qnum Qden Qmult] in H.
  assert (Hwn : (0 < wn)%Z) by lia.
  assert (Hwd : (0 < Z.pos wd)%Z) by lia.
  assert (Hww : (0 < wn * Z.pos wd)%Z) by nia.
  replace (Z.pos (xd * wd)) with (Z.pos xd * Z.pos wd)%Z in H by reflexivity.
  replace (Z.pos (yd * wd)) with (Z.pos yd * Z.pos wd)%Z in H by reflexivity.
  replace ((xn * wn) * (Z.pos yd * Z.pos wd))%Z
    with ((xn * Z.pos yd) * (wn * Z.pos wd))%Z in H by ring.
  replace ((yn * wn) * (Z.pos xd * Z.pos wd))%Z
    with ((yn * Z.pos xd) * (wn * Z.pos wd))%Z in H by ring.
  exact (proj2 (Z.mul_le_mono_pos_r (xn * Z.pos yd)%Z (yn * Z.pos xd)%Z
    (wn * Z.pos wd)%Z Hww) H).
Defined.

Lemma zz_abs_eq : forall x : Q, (0 <= x)%Q -> piu_mu_QeqT (Qabs x) x.
Proof.
  intros x Hx. destruct x as [a b]. apply piu_mu_QeqT_i.
  unfold Qabs. cbn [Qnum Qden].
  destruct (Z.abs_spec a) as [[Hge1 Habs1] | [Hlt Habs1]].
  - rewrite Habs1. reflexivity.
  - rewrite Habs1. unfold Qeq. cbn [Qnum Qden].
    assert (Hb : (0 < Z.pos b)%Z) by lia.
    unfold Qle in Hx. cbn [Qnum Qden] in Hx. lia.
Defined.

(* ====================================================================== *)
(* Section 2. xL machine facts (S3 face) — riding the S10 walk canon.     *)
(* ====================================================================== *)

Lemma zz_xL_step_eq : forall k : nat,
  (lw0m_xL (Datatypes.S k) == lw0m_xL k + lp_four * lp_pair (Datatypes.S k))%Q.
Proof. intro k. unfold lw0m_xL. cbn [lp_odd]. ring. Defined.

(* S3: one walk increment is nonnegative (Leibniz pair positivity x4). *)
Lemma zz_inc_nonneg : forall i : nat,
  piu_mu_QleT 0 (lp_four * lp_pair (Datatypes.S i)).
Proof.
  intro i. apply piu_mu_QleT_i.
  apply Qmult_le_0_compat.
  - apply QleT'_to_Qle. apply sc_lp_four_nonneg.
  - apply QleT'_to_Qle. apply sc_lp_pair_nonneg.
Defined.

(* S3: xL never dips below 8/3 (walk positivity at the 4x face). *)
Lemma zz_xL_lower : forall k : nat, piu_mu_QleT (8 # 3)%Q (lw0m_xL k).
Proof.
  intro k. induction k as [|k IH].
  - apply piu_mu_QleT_i.
    assert (E0 : (lw0m_xL 0 == (8 # 3))%Q).
    { unfold lw0m_xL, lp_four, lp_odd, lp_pair, lp_a, Qdiv, Qinv.
      unfold Qeq. simpl. lia. }
    rewrite E0. apply Qle_refl.
  - apply piu_mu_QleT_i.
    destruct IH as [IHq].
    rewrite (zz_xL_step_eq k).
    apply (Qle_trans _ (lw0m_xL k)).
    + exact IHq.
    + destruct (zz_inc_nonneg k) as [H4].
      apply piu_mu_QleT_i. lra.
Defined.

(* left mult-compat (derived from the repo's right form via Qmult_comm). *)
Lemma zz_mult_le_compat_l : forall x y w : Q, (x <= y)%Q -> (0 <= w)%Q ->
  piu_mu_QleT (w * x) (w * y).
Proof.
  intros x y w Hy Hw.
  apply piu_mu_QleT_i.
  rewrite (Qmult_comm w x), (Qmult_comm w y).
  apply (Qmult_le_compat_r x y w Hy Hw).
Defined.

(* scaling: a <= b and 1 <= c lift to a <= c*b (left factor on the walk). *)
Lemma zz_le_scale_l : forall a b c : Q, (a <= b)%Q -> (0 <= b)%Q -> (1 <= c)%Q ->
  piu_mu_QleT a (c * b).
Proof.
  intros a b c Hab Hb0 Hc. apply piu_mu_QleT_i.
  apply (Qle_trans a (1 * b)).
  - rewrite Qmult_1_l. exact Hab.
  - apply (Qmult_le_compat_r 1 c b Hc Hb0).
Defined.

(* S3 closed faces: lp_a and lp_pair as zzdiv forms (destruct route). *)
Lemma zz_lpa4_closed : forall k : nat,
  (lp_four * lp_a (2 * k + 2) == zzdiv 4 (Z.of_nat (4*k+5)))%Q.
Proof.
  intro k. assert (Ha : (0 < Z.of_nat (4*k+5))%Z) by (cbn; lia).
  replace lp_four with ((4 # 1)%Q) by reflexivity.
  unfold lp_a, zzdiv, zzdivQ, Qdiv, Qinv.
  replace (2 * (2 * k + 2) + 1)%nat with (4*k+5)%nat by lia.
  destruct (Z.of_nat (4*k+5)) as [|a|a] eqn:Ea; try lia.
  cbn [Qinv Qmult]. unfold Qeq. simpl. lia.
Defined.

Lemma zz_lpair_closed : forall j : nat,
  (lp_pair (Datatypes.S j) == zzdiv 2 (Z.of_nat (4*j+5) * Z.of_nat (4*j+7)))%Q.
Proof.
  intro j. assert (Hb : (0 < Z.of_nat (4*j+5))%Z) by (cbn; lia).
  assert (Hc : (0 < Z.of_nat (4*j+7))%Z) by (cbn; lia).
  unfold lp_pair, lp_a, zzdiv, zzdivQ, Qdiv, Qinv.
  replace (2 * (2 * Datatypes.S j) + 1)%nat with (4*j+5)%nat by lia.
  replace (2 * (2 * Datatypes.S j + 1) + 1)%nat with (4*j+7)%nat by lia.
  destruct (Z.of_nat (4*j+5)) as [|b|b] eqn:Eb; try lia.
  destruct (Z.of_nat (4*j+7)) as [|c|c] eqn:Ec; try lia.
  destruct ((Z.pos b * Z.pos c))%Z as [|r|r] eqn:Er; try lia.
  cbn [Qinv Qmult Qminus]. unfold Qeq. simpl.
  replace (Z.pos_sub c b) with (Z.pos c - Z.pos b)%Z by reflexivity.
  zify. nia.
Defined.

(* S3: monotone walk at the 4x face. *)
Lemma zz_xL_mono : forall k j : nat, (k <= j)%nat ->
  piu_mu_QleT (lw0m_xL k) (lw0m_xL j).
Proof.
  intros k j Hkj.
  apply piu_mu_QleT_i.
  unfold lw0m_xL.
  apply (zz_mult_le_compat_l (lp_odd k) (lp_odd j) lp_four).
  - apply QleT'_to_Qle. apply sc_lp_odd_chain. exact Hkj.
  - apply QleT'_to_Qle. apply sc_lp_four_nonneg.
Defined.

(* S3 tail (upper): xL j - xL k <= (4#1) * lp_a (2k+2)  for  k <= j.
   (sc_lp_odd_diff_bound: lp_odd j - lp_odd k <= lp_a (2k+2); x4.) *)
Lemma zz_xL_upper_tail : forall k j : nat, (k <= j)%nat ->
  piu_mu_QleT (lw0m_xL j - lw0m_xL k) (lp_four * lp_a (2 * k + 2)).
Proof.
  intros k j Hkj.
  apply piu_mu_QleT_i.
  unfold lw0m_xL.
  setoid_replace ((lp_four * lp_odd j) - (lp_four * lp_odd k))%Q
    with (lp_four * (lp_odd j - lp_odd k))%Q by ring.
  apply (zz_mult_le_compat_l (lp_odd j - lp_odd k) (lp_a (2 * k + 2)) lp_four).
  - apply QleT'_to_Qle. apply sc_lp_odd_diff_bound. exact Hkj.
  - apply QleT'_to_Qle. apply sc_lp_four_nonneg.
Defined.

(* S3/S7 lower side: one full Leibniz pair step enters the walk:
   lp_pair (K1+1) <= xL j - xL K1  for  K1+1 <= j. *)
Lemma zz_xL_lower_tail : forall j K1 : nat, ((K1 + 1) <= j)%nat ->
  piu_mu_QleT (lp_pair ((K1 + 1)%nat)) (lw0m_xL j - lw0m_xL K1).
Proof.
  intros j K1 Hj.
  assert (Hchain : Qle (lp_odd ((K1 + 1)%nat)) (lp_odd j)).
  { apply QleT'_to_Qle. apply sc_lp_odd_chain. lia. }
  assert (Hstep : (lp_odd ((K1 + 1)%nat) - lp_odd K1 == lp_pair ((K1 + 1)%nat))%Q).
  { replace ((K1 + 1))%nat with (Datatypes.S K1)%nat by lia.
    cbn [lp_odd]. ring. }
  assert (Hge : ((lp_odd ((K1 + 1)%nat)) - lp_odd K1
                 <= lp_odd j - lp_odd K1)%Q) by lra.
  rewrite Hstep in Hge.
  assert (Hb0 : (0 <= lp_odd j - lp_odd K1)%Q).
  { apply QleT'_to_Qle. apply sc_lp_odd_diff_nonneg. lia. }
  assert (Hc4 : (1 <= lp_four)%Q).
  { unfold Qle, lp_four. simpl. lia. }
  apply piu_mu_QleT_i.
  unfold lw0m_xL.
  apply (Qle_trans (lp_pair ((K1 + 1)%nat)) (lp_four * (lp_odd j - lp_odd K1))).
  - apply (zz_le_scale_l (lp_pair ((K1 + 1)%nat))
      (lp_odd j - lp_odd K1) lp_four Hge Hb0 Hc4).
  - setoid_replace (lp_four * (lp_odd j - lp_odd K1))%Q
      with ((lp_four * lp_odd j) - (lp_four * lp_odd K1))%Q by ring.
    apply Qle_refl.
Defined.

(* S7: the crossing choice — one Leibniz pair at K1+1 dominates the
   Archimedean tail at k whenever 2*(4j+5)*(4j+7) < 4k+5. *)
Lemma zz_lp_pair_gt4 : forall j k : nat,
  ((2 * ((4*j+5) * (4*j+7)) < (4*k+5)))%nat ->
  piu_mu_QltT (lp_four * lp_a (2 * k + 2)) (lp_pair ((Datatypes.S j))).
Proof.
  intros j k Hcond.
  assert (Ha : (0 < Z.of_nat (4*k+5))%Z) by (cbn; lia).
  assert (Hxx : (0 < (Z.of_nat (4*j+5)) * (Z.of_nat (4*j+7)))%Z) by nia.
  apply piu_mu_QltT_i.
  rewrite (zz_lpa4_closed k).
  rewrite (zz_lpair_closed j).
  apply (zz_div_lt 4 2 (Z.of_nat (4*k+5)) (Z.of_nat (4*j+5) * (Z.of_nat (4*j+7)))).
  - exact Ha.
  - exact Hxx.
  - lia.
Defined.

(* atom-linear closing frame for the final contradiction. *)
Lemma zz_final_shape2 : forall (D X1 XK LPA LPP : Q),
  (D <= X1 + 1)%Q -> (1 + XK - LPA <= D)%Q ->
  (LPP <= XK - X1)%Q -> (LPA < LPP)%Q -> False.
Proof. intros D X1 XK LPA LPP H0 H1 H2 H3. lra. Defined.

(* ====================================================================== *)
(* Section 3. Premise-face chain (S6 cap, S1/S2/S4/S5/S7 assembly).       *)
(* ====================================================================== *)

(* S6: Hexit at (a,b) := (-1,1) caps dv(1,1) by xL(K)+1. *)
Lemma zz_exit_cap : forall (dv : Z -> Z -> Q) (K : nat),
  (forall k : nat, (K <= k)%nat ->
    S02_CauchyComplete.QleT' (dv 1%Z 1%Z)
      (Qabs (inject_Z 1%Z * lw0m_xL k - inject_Z (-1)%Z))) ->
  piu_mu_QleT (dv 1%Z 1%Z) (lw0m_xL K + 1).
Proof.
  intros dv K HK.
  pose proof (HK K (Nat.le_refl K)) as Hq.
  apply QleT'_to_Qle in Hq.
  setoid_replace (inject_Z 1%Z * lw0m_xL K - inject_Z (-1)%Z)%Q
    with (lw0m_xL K + 1)%Q in Hq by (unfold inject_Z; ring).
  destruct (zz_xL_lower K) as [Hlow].
  assert (Hnn : (0 <= lw0m_xL K + 1)%Q) by lra.
  destruct (zz_abs_eq (lw0m_xL K + 1) Hnn) as [Eabs].
  rewrite Eabs in Hq.
  apply piu_mu_QleT_i. exact Hq.
Defined.

(* S1+S2+S4+S5+S7: the Htri/Hexit pair is empty on the nat->Z face.
   Premise shapes are verbatim piu_zz_e_carrier.v:644-647 (Htri) and
   :669-672 (Hexit) with dv abstracted. *)
Theorem zz2020_tri_exit_empty :
  forall dv : Z -> Z -> Q,
  (forall (a b p : Z) (q : nat), (1 <= q)%nat ->
    piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
      ((inject_Z (Z.of_nat q) * dv a b
        + inject_Z (Z.abs b) * dv (Z.of_nat q) (Z.opp p))%Q)) ->
  (forall a b : Z, (1 <= b)%Z ->
    sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
      S02_CauchyComplete.QleT' (dv b (- a)%Z)
        (Qabs (inject_Z b * lw0m_xL k - inject_Z a)))) ->
  False.
Proof.
  intros dv Htri Hexit.
  (* S6: the cap at (-1, 1). *)
  destruct (Hexit (-1)%Z 1%Z ltac:(lia)) as [K1 HK1].
  pose proof (zz_exit_cap dv K1 HK1) as Hcap.
  destruct Hcap as [Hcap].
  assert (Hbq : (1 <= Z.of_nat (Pos.to_nat
                   (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))%Z)
    by lia.
  assert (Hq1 : (1 <= Pos.to_nat
                   (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))%nat)
    by lia.
  assert (Hpx : (0 < Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))%Z).
  { assert (Hex : ((Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)
                    # Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))
                   == lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%Q)
      by (destruct (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat); reflexivity).
    pose proof (zz_xL_lower (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat) as HLow.
    destruct HLow as [Hlow].
    rewrite <- Hex in Hlow.
    unfold Qle in Hlow. cbn [Qnum Qden] in Hlow.
    assert (Hd0 : (0 < Z.pos (Qden (lw0m_xL (2 * ((4 * K1 + 5)
              * (4 * K1 + 7)))%nat)))%Z) by lia.
    lia. }
  assert (Hpmul : (inject_Z (Z.of_nat (Pos.to_nat
                     (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
                   * lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat
                   == inject_Z (Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))%Q).
  { assert (Hzd : (Z.of_nat (Pos.to_nat (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))) = Z.pos (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))%Z) by lia.
    rewrite Hzd.
    apply (zz_Qeq_den_mul (Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))
                          (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))).
    destruct (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat); reflexivity. }
  (* S2: the slot cap dv(q0, -p0) <= q0*xL(j) - p0 at j := Kk + k0. *)
  destruct (Hexit (Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))
                  (Z.of_nat (Pos.to_nat
                     (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
                  Hbq) as [Kk HKk].
  pose proof (HKk ((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat) ltac:(lia)) as Hslot.
  apply QleT'_to_Qle in Hslot.
  assert (Hdiff0 : (0 <= lw0m_xL (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat))
                    - lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%Q).
  { destruct (zz_xL_mono (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat
      (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat)) ltac:(lia)) as [Hm].
    lra. }
  assert (Harg0 : (0 <= inject_Z (Z.of_nat (Pos.to_nat
                      (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
                   * lw0m_xL (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat))
                   - inject_Z (Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))%Q).
  { rewrite <- Hpmul.
    setoid_replace (inject_Z (Z.of_nat (Pos.to_nat
               (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
             * lw0m_xL (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat))
             - inject_Z (Z.of_nat (Pos.to_nat
                (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
             * lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)
      with (inject_Z (Z.of_nat (Pos.to_nat
              (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
            * (lw0m_xL (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat))
               - lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))%Q by lra.
    apply Qmult_le_0_compat.
    - assert (Hzw : (0 <= Z.of_nat (Pos.to_nat
          (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))%Z) by lia.
      destruct (piu_mu_Zle_Qle 0%Z (Z.of_nat (Pos.to_nat
        (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))) Hzw) as [Hz].
      exact Hz.
    - exact Hdiff0. }
  destruct (zz_abs_eq _ Harg0) as [Eabs].
  rewrite Eabs in Hslot.
  rewrite <- Hpmul in Hslot.
  (* S1: the Htri floor at (1, 1, p0, q0). *)
  destruct (Htri 1%Z 1%Z (Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))
                  (Pos.to_nat (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))
                  Hq1) as [Htriq].
  replace ((1 * Z.of_nat (Pos.to_nat (Qden (lw0m_xL (2 * ((4 * K1 + 5)
              * (4 * K1 + 7)))%nat)))
           + 1 * Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))%Z
    with ((Z.of_nat (Pos.to_nat (Qden (lw0m_xL (2 * ((4 * K1 + 5)
              * (4 * K1 + 7)))%nat)))
          + Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))%Z
    in Htriq by lia.
  assert (Eabs2 : (Z.abs ((Z.of_nat (Pos.to_nat (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))) + Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))%Z) = ((Z.of_nat (Pos.to_nat (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))) + Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))%Z) by (apply Z.abs_eq; lia).
  rewrite Eabs2 in Htriq.
  setoid_replace (inject_Z (Z.abs 1)) with ((1 # 1)%Q) in Htriq by reflexivity.
  rewrite Qmult_1_l in Htriq.
  setoid_replace (inject_Z (Z.of_nat (Pos.to_nat (Qden (lw0m_xL (2 * ((4 * K1 + 5)
                     * (4 * K1 + 7)))%nat)))
                   + Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))
    with (inject_Z (Z.of_nat (Pos.to_nat (Qden (lw0m_xL (2 * ((4 * K1 + 5)
                       * (4 * K1 + 7)))%nat))))
          + inject_Z (Qnum (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))%Q
    in Htriq
    by (unfold Qeq, inject_Z, Qplus; cbn [Qnum Qden Qplus Qmult]; lia).
  rewrite <- Hpmul in Htriq.
  (* S5: divide the floor through by the positive slot height. *)
  assert (Hwpos : (0 < inject_Z (Z.of_nat (Pos.to_nat
                    (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))))%Q).
  { assert (Hwz : (0 < Z.of_nat (Pos.to_nat
        (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))%Z) by lia.
    destruct (piu_mu_Zlt_Qlt (Z.of_nat (Pos.to_nat
      (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))) Hwz) as [Hw].
    exact Hw. }
  assert (Hpre : (inject_Z (Z.of_nat (Pos.to_nat
                   (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
                  * (1 + 2 * lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat
                     - lw0m_xL (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat)))
                  <= inject_Z (Z.of_nat (Pos.to_nat
                   (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
                  * dv 1%Z 1%Z)%Q).
  { setoid_replace (inject_Z (Z.of_nat (Pos.to_nat
               (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
             * (1 + 2 * lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat
                - lw0m_xL (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat))))%Q
      with (inject_Z (Z.of_nat (Pos.to_nat
               (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
            + 2 * (inject_Z (Z.of_nat (Pos.to_nat
                 (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
               * lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)
            - inject_Z (Z.of_nat (Pos.to_nat
               (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat))))
            * lw0m_xL (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat)))%Q
      by ring.
    lra. }
  pose proof (zz_mul_le_inv
    ((1%Q + 2 * lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat
     - lw0m_xL (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat))))%Q
    (dv 1%Z 1%Z)
    (inject_Z (Z.of_nat (Pos.to_nat
       (Qden (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)))))
    Hwpos Hpre) as HfloorD.
  destruct HfloorD as [Hfloor].
  (* S4/S7: tail upper at (k0, j); pair step at (K1, k0); the crossing. *)
  destruct (zz_xL_upper_tail (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat
    (((Kk + (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)%nat)) ltac:(lia)) as [Htu].
  destruct (zz_xL_lower_tail (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat K1
    ltac:(nia)) as [Htl].
  pose proof (zz_lp_pair_gt4 K1 (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat
    ltac:(lia)) as HcrT.
  destruct HcrT as [Hcrq].
  setoid_replace (lp_pair (S K1))%Q with (lp_pair ((K1 + 1)%nat))%Q in Hcrq by (rewrite Nat.add_1_r; apply Qeq_refl).
  assert (Hcr : (lp_four * lp_a (2 * (2 * ((4 * K1 + 5) * (4 * K1 + 7))) + 2) < lp_pair ((K1 + 1)%nat))%Q).
  { exact Hcrq. }
  assert (Hfloor2 : (1 + lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat
                     - (lp_four * lp_a (2 * (2 * ((4 * K1 + 5) * (4 * K1 + 7))) + 2)) <= dv 1%Z 1%Z)%Q)
    by lra.
  apply (zz_final_shape2 (dv 1%Z 1%Z) (lw0m_xL K1)
                         (lw0m_xL (2 * ((4 * K1 + 5) * (4 * K1 + 7)))%nat)
                         (lp_four * lp_a (2 * (2 * ((4 * K1 + 5) * (4 * K1 + 7))) + 2))
                         (lp_pair ((K1 + 1)%nat))).
  - exact Hcap.
  - exact Hfloor2.
  - exact Htl.
  - exact Hcr.
Defined.

(* ====================================================================== *)
(* Section 4. The six-premise verdict.                                    *)
(* ====================================================================== *)

(* All six Section-EC premise shapes (piu_zz_e_carrier.v:642-672 verbatim,
   bound to abstract A, B, dv) are jointly unsatisfiable: the four premises
   Hp/Hcoef/Hesc/Hcage are discarded and the {Htri, Hexit} core already
   closes at False.  Consequently piu_zz_ec_mu_cond can only ever be
   discharged vacuously on the nat->Z face; the J-branch replaces the
   zz2020_six_premise_closure assembly (its hypothesis side is empty). *)
Theorem zz2020_six_premit_impossible :
  forall (A B : nat -> Z) (dv : Z -> Z -> Q),
  (forall a b : Z, piu_mu_QleT 0 (dv a b)) ->
  (forall (a b p : Z) (q : nat), (1 <= q)%nat ->
    piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
      ((inject_Z (Z.of_nat q) * dv a b
        + inject_Z (Z.abs b) * dv (Z.of_nat q) (Z.opp p))%Q)) ->
  (forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n))%Z)
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n))%Z)) ->
  (forall (p : Z) (q : nat), (1 <= q)%nat ->
    sigT (fun n : nat => piu_mu_and3
      (piu_mu_QleT (inject_Z (Z.of_nat (2 * q)))
         (piu_mu_epos (piu_zz_ec_tau * n)))
      (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
      (piu_mu_QleT (Qpower (piu_mu_epos (piu_zz_ec_sigma * n))
                           (Z.of_nat piu_zz_ec_tau))
        (Qpower piu_zz_ec_kappa (Z.of_nat piu_zz_ec_tau)
         * Qpower (inject_Z (Z.of_nat q))
            (Z.of_nat (piu_zz_ec_sigma + piu_zz_ec_tau)))%Q))) ->
  (forall n : nat,
    S02_CauchyComplete.QleT' (dv (A n) (B n))
      (Qpower (13 # 400)%Q (Z.of_nat n))) ->
  (forall a b : Z, (1 <= b)%Z ->
    sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
      S02_CauchyComplete.QleT' (dv b (- a)%Z)
        (Qabs (inject_Z b * lw0m_xL k - inject_Z a)))) ->
  False.
Proof.
  intros A B dv Hp Htri Hcoef Hesc Hcage Hexit.
  exact (zz2020_tri_exit_empty dv Htri Hexit).
Defined.
