(* ============================================================================ *)
(* Mission. Band-domain block for the Leibniz-series separation kernel: locked  *)
(*   band predicate piu1866_in_band q := 35/12 < q < 41/12; a Qabs two-shore    *)
(*   transfer; band membership certificate (window, threshold, eps1 premises);  *)
(*   chain corollary (e_N1 < eps1/4 <= min(eg,el)); Qred invariance; positivity *)
(*   and two-sided bounds; valve_R1 / valve_closed tied by the mirror identity  *)
(*   via monomorphic Qeq/Qle transfer; 40h+48 bridge; height instance; table.   *)
(* Dependencies. Stdlib QArith/Qabs/Qminmax, ZArith, Lia, Lqa; S01_BaseRing     *)
(*   (Id, id_refl, And); S02_CauchyComplete (QltT, QleT', QeqT and their        *)
(*   monomorphic bridges); S03_QExp (q_fact, q_pow); LW0PiIrrational (lw0_Wb);  *)
(*   LW1PiMeasure (lw1m_height); leibsep_nsel_h_coupling (piu1864_nsel,         *)
(*   piu1864_nat_id_eq, piu1864_two_nsel_height).                               *)
(* References. Statement names from the upstream same-named module, carrier     *)
(*   faces re-anchored to the Set deciders of this tree; stdlib anchors Qred_lt *)
(*   Qle_Qabs Qabs_opp Qabs_Qminus Qlt_le_weak Qlt_trans Qle_trans.             *)
(* Constructivity. Every conclusion face is Set-carried: order via QltT and     *)
(*   QleT', equality via QeqT, conjunction via the Set product And; no Prop     *)
(*   component embedded in any Set carrier (no sigT mirror shape); Prop appears *)
(*   only as decidable premises and inside proof bodies. Qed is confined to the *)
(*   three pure proof-side transfer faces piu1866_Qeq_mult_r, piu1866_Qeq_le_r, *)
(*   piu1866_Qeq_le_l; all other statements close with Defined. Axiom-free;     *)
(*   vm_compute is confined to the pin 0 < 35/12 and the nine-point table.      *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live> ""          *)
(*   leibsep_band_domain.v (single shot; deps .vo pre-seeded).                  *)
(* ============================================================================ *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qminmax.
From Stdlib Require Import Lia ZArith Lqa.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import LW0PiIrrational.
Require Import LW1PiMeasure.
Require Import leibsep_nsel_h_coupling.

(* ============================================================ *)
(* Section 1. The band predicate: 35/12 < q < 41/12.            *)
(* ============================================================ *)

Definition piu1866_band_lo : Q := (35 # 12)%Q.
Definition piu1866_band_hi : Q := (41 # 12)%Q.

(* Membership is a pair of decidable strict-order certificates. *)
Definition piu1866_in_band (q : Q) : Set :=
  And (QltT piu1866_band_lo q) (QltT q piu1866_band_hi).

(* ============================================================ *)
(* Section 2. Qabs two-shore transfer.                          *)
(* ============================================================ *)

Lemma piu1866_qabs_shores : forall d u : Q,
  QleT' (Qabs d) u -> And (QleT' d u) (QleT' (- d) u).
Proof.
  intros d u H. split.
  - apply Qle_to_QleT'.
    exact (Qle_trans d (Qabs d) u (Qle_Qabs d) (QleT'_to_Qle _ _ H)).
  - apply Qle_to_QleT'.
    pose proof (Qle_Qabs (- d)) as H2. rewrite Qabs_opp in H2.
    exact (Qle_trans (- d) (Qabs d) u H2 (QleT'_to_Qle _ _ H)).
Defined.

(* ============================================================ *)
(* Section 3. The band membership certificate.                  *)
(* ============================================================ *)

Lemma piu1866_band_cert : forall q xL eN1 eps1 e3 el : Q,
  QleT' (Qabs (xL - q)) (eN1 + 2 * (eps1 * (1 # 8))%Q) ->
  QltT e3 (xL - 3) ->
  QltT el ((10 # 3)%Q - xL) ->
  QleT' eN1 e3 ->
  QleT' eN1 el ->
  QleT' eps1 (1 # 3)%Q ->
  piu1866_in_band q.
Proof.
  intros q xL eN1 eps1 e3 el Hwin Hx3 HxL HeN1e3 HeN1el Hep13.
  pose proof (QleT'_to_Qle _ _ Hwin) as HwinP.
  pose proof (QltT_to_Qlt _ _ Hx3) as Hx3P.
  pose proof (QltT_to_Qlt _ _ HxL) as HxLP.
  pose proof (QleT'_to_Qle _ _ HeN1e3) as H13P.
  pose proof (QleT'_to_Qle _ _ HeN1el) as H14P.
  pose proof (QleT'_to_Qle _ _ Hep13) as Hp13P.
  assert (Hs1 : Qle (xL - q) (eN1 + 2 * (eps1 * (1 # 8))%Q))
    by exact (Qle_trans (xL - q) (Qabs (xL - q))
               (eN1 + 2 * (eps1 * (1 # 8))%Q) (Qle_Qabs (xL - q)) HwinP).
  assert (Hs2 : Qle (q - xL) (eN1 + 2 * (eps1 * (1 # 8))%Q)).
  { pose proof (Qle_Qabs (q - xL)) as H2. rewrite (Qabs_Qminus q xL) in H2.
    exact (Qle_trans (q - xL) (Qabs (xL - q))
             (eN1 + 2 * (eps1 * (1 # 8))%Q) H2 HwinP). }
  unfold piu1866_in_band, piu1866_band_lo, piu1866_band_hi.
  split; apply Qlt_to_QltT; lra.
Defined.

(* ============================================================ *)
(* Section 4. Chain-instantiated certificate: the threshold     *)
(* conditions follow from e_N1 < eps1/4 <= min(eg,el).          *)
(* ============================================================ *)

Lemma piu1866_band_kernel_windows : forall q xL eN1 eps1 eg el e3 : Q,
  QleT' (Qabs (xL - q)) (eN1 + 2 * (eps1 * (1 # 8))%Q) ->
  QltT e3 (xL - 3) ->
  QltT el ((10 # 3)%Q - xL) ->
  QltT eN1 (eps1 * (1 # 4))%Q ->
  QleT' 0 eps1 ->
  QleT' eps1 eg ->
  QleT' eg e3 ->
  QleT' eps1 el ->
  QleT' eps1 (1 # 3)%Q ->
  piu1866_in_band q.
Proof.
  intros q xL eN1 eps1 eg el e3 Hwin Hx3 HxL HeN14 Hp0 Hpeg Hge3 Hpel Hep13.
  pose proof (QltT_to_Qlt _ _ HeN14) as H14P.
  pose proof (QleT'_to_Qle _ _ Hp0) as Hp0P.
  pose proof (QleT'_to_Qle _ _ Hpeg) as HpegP.
  pose proof (QleT'_to_Qle _ _ Hge3) as Hge3P.
  pose proof (QleT'_to_Qle _ _ Hpel) as HpelP.
  apply (piu1866_band_cert q xL eN1 eps1 e3 el Hwin Hx3 HxL).
  - apply Qle_to_QleT'. lra.
  - apply Qle_to_QleT'. lra.
  - exact Hep13.
Defined.

(* ============================================================ *)
(* Section 5. Qred invariance of the band.                      *)
(* ============================================================ *)

Lemma piu1866_in_band_Qred_iff : forall q : Q,
  And (piu1866_in_band q -> piu1866_in_band (Qred q))
      (piu1866_in_band (Qred q) -> piu1866_in_band q).
Proof.
  intros q. split; intros H; destruct H as [H1 H2]; split.
  - apply Qlt_to_QltT. exact (proj2 (Qred_lt piu1866_band_lo q) (QltT_to_Qlt _ _ H1)).
  - apply Qlt_to_QltT. exact (proj2 (Qred_lt q piu1866_band_hi) (QltT_to_Qlt _ _ H2)).
  - apply Qlt_to_QltT. exact (proj1 (Qred_lt piu1866_band_lo q) (QltT_to_Qlt _ _ H1)).
  - apply Qlt_to_QltT. exact (proj1 (Qred_lt q piu1866_band_hi) (QltT_to_Qlt _ _ H2)).
Defined.

(* ============================================================ *)
(* Section 6. Positivity and two-sided bounds for band points.  *)
(* ============================================================ *)

Lemma piu1866_band_bounds : forall q : Q,
  piu1866_in_band q ->
  And (QltT 0 q)
      (And (QleT' piu1866_band_lo q) (QleT' q piu1866_band_hi)).
Proof.
  intros q [H1 H2]. split; [| split].
  - apply Qlt_to_QltT. apply (Qlt_trans 0 piu1866_band_lo q).
    + vm_compute. reflexivity.
    + exact (QltT_to_Qlt _ _ H1).
  - apply Qle_to_QleT'. apply Qlt_le_weak. exact (QltT_to_Qlt _ _ H1).
  - apply Qle_to_QleT'. apply Qlt_le_weak. exact (QltT_to_Qlt _ _ H2).
Defined.

(* ============================================================ *)
(* Section 7. Valve interfaces: the WING factor form and the    *)
(* closed form, tied by the mirror identity.                    *)
(* ============================================================ *)

Definition piu1866_valve_R1 (WING K : Q) (h n_sel : nat) : Set :=
  QleT' ((8 # 1)%Q * K)
        (WING * ((Z.of_nat (Datatypes.S h) # 1)%Q * q_fact (2 * n_sel + 2)%nat)).

Definition piu1866_valve_closed (b0 q : Q) (n h : nat) (K : Q) : Set :=
  QleT' ((8 # 1)%Q * K)
        ((2 # 27)%Q * q_pow b0 n * q_pow q (2 * n + 2)%nat
                     * q_fact (n + 1)%nat * (Z.of_nat (Datatypes.S h) # 1)%Q).

(* The mirror identity: the expanded WING product equals the closed product. *)
Definition piu1866_mirror_identity (b0 q : Q) (n h : nat) : Set :=
  QeqT (q_fact n * (lw0_Wb b0 q n 0 * (2 # 27)%Q)
            * ((Z.of_nat (Datatypes.S h) # 1)%Q * q_fact (2 * n + 2)%nat))
       ((2 # 27)%Q * q_pow b0 n * q_pow q (2 * n + 2)%nat
                    * q_fact (n + 1)%nat * (Z.of_nat (Datatypes.S h) # 1)%Q).

(* Monomorphic Prop-side transfer faces (proof-side only; see header). *)
Lemma piu1866_Qeq_mult_r : forall a b c : Q, a == b -> a * c == b * c.
Proof.
  intros a b c H. unfold Qeq in *. unfold Qmult. cbn [Qnum Qden].
  rewrite !Pos2Z.inj_mul.
  transitivity ((Qnum a * Z.pos (Qden b) * (Qnum c * Z.pos (Qden c)))%Z).
  - ring.
  - rewrite H. ring.
Qed.

Lemma piu1866_Qeq_le_r : forall x y z : Q, x == y -> Qle z x -> Qle z y.
Proof.
  intros x y z Hxy Hle. unfold Qle in *. unfold Qeq in Hxy.
  assert (Dy : (0 < Z.pos (Qden y))%Z) by apply Pos2Z.is_pos.
  assert (Hm : ((Qnum z * Z.pos (Qden x) * Z.pos (Qden y)
               <= Qnum x * Z.pos (Qden z) * Z.pos (Qden y)))%Z)
    by (apply (Zmult_lt_0_le_compat_r (Qnum z * Z.pos (Qden x))
                (Qnum x * Z.pos (Qden z)) (Z.pos (Qden y)));
        [ lia | exact Hle ]).
  nia.
Qed.

Lemma piu1866_Qeq_le_l : forall x y z : Q, x == y -> Qle z y -> Qle z x.
Proof.
  intros x y z Hxy Hle. unfold Qle in *. unfold Qeq in Hxy.
  assert (Dx : (0 < Z.pos (Qden x))%Z) by apply Pos2Z.is_pos.
  assert (Hm : ((Qnum z * Z.pos (Qden y) * Z.pos (Qden x)
               <= Qnum y * Z.pos (Qden z) * Z.pos (Qden x)))%Z)
    by (apply (Zmult_lt_0_le_compat_r (Qnum z * Z.pos (Qden y))
                (Qnum y * Z.pos (Qden z)) (Z.pos (Qden x)));
        [ lia | exact Hle ]).
  nia.
Qed.

Lemma piu1866_valve_R1_mirror_facet :
  forall (WING K b0 q : Q) (n h : nat),
    QeqT WING (q_fact n * (lw0_Wb b0 q n 0 * (2 # 27)%Q)) ->
    piu1866_mirror_identity b0 q n h ->
    And (piu1866_valve_R1 WING K h n -> piu1866_valve_closed b0 q n h K)
        (piu1866_valve_closed b0 q n h K -> piu1866_valve_R1 WING K h n).
Proof.
  intros WING K b0 q n h HWing Hmirror.
  pose proof (qeqT_imp_qeq _ _ HWing) as HWingP.
  unfold piu1866_mirror_identity in Hmirror.
  pose proof (qeqT_imp_qeq _ _ Hmirror) as HmirrorP.
  assert (Hprod : WING * ((Z.of_nat (Datatypes.S h) # 1)%Q * q_fact (2 * n + 2)%nat)
              == q_fact n * (lw0_Wb b0 q n 0 * (2 # 27)%Q)
                   * ((Z.of_nat (Datatypes.S h) # 1)%Q * q_fact (2 * n + 2)%nat))
    by exact (piu1866_Qeq_mult_r _ _ _ HWingP).
  split; intros Hle.
  - apply Qle_to_QleT'.
    exact (piu1866_Qeq_le_r _ _ _ HmirrorP
             (piu1866_Qeq_le_r _ _ _ Hprod (QleT'_to_Qle _ _ Hle))).
  - apply Qle_to_QleT'.
    exact (piu1866_Qeq_le_l _ _ _ Hprod
             (piu1866_Qeq_le_l _ _ _ HmirrorP (QleT'_to_Qle _ _ Hle))).
Defined.

Lemma piu1866_valve_R1_40h48 : forall (WING K : Q) (h n_sel : nat),
  (2 * n_sel + 2)%nat = (40 * h + 48)%nat ->
  And (piu1866_valve_R1 WING K h n_sel ->
       QleT' ((8 # 1)%Q * K)
             (WING * ((Z.of_nat (Datatypes.S h) # 1)%Q * q_fact (40 * h + 48)%nat)))
      (QleT' ((8 # 1)%Q * K)
             (WING * ((Z.of_nat (Datatypes.S h) # 1)%Q * q_fact (40 * h + 48)%nat)) ->
       piu1866_valve_R1 WING K h n_sel).
Proof.
  intros WING K h n_sel Hn. unfold piu1866_valve_R1. rewrite Hn.
  split; intros HH; exact HH.
Defined.

Lemma piu1866_valve_R1_height : forall (WING K : Q) (q : Q),
  And (piu1866_valve_R1 WING K (lw1m_height q) (piu1864_nsel (Qred q)) ->
       QleT' ((8 # 1)%Q * K)
             (WING * ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
                      * q_fact (40 * lw1m_height q + 48)%nat)))
      (QleT' ((8 # 1)%Q * K)
             (WING * ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
                      * q_fact (40 * lw1m_height q + 48)%nat)) ->
       piu1866_valve_R1 WING K (lw1m_height q) (piu1864_nsel (Qred q))).
Proof.
  intros WING K q. apply piu1866_valve_R1_40h48.
  exact (piu1864_nat_id_eq _ _ (piu1864_two_nsel_height q)).
Defined.

(* ============================================================ *)
(* Section 8. Nine-point in-band computation table.             *)
(* ============================================================ *)

Lemma piu1866_band_spot_table :
  And (piu1866_in_band (3 # 1)%Q) (And (piu1866_in_band (10 # 3)%Q)
  (And (piu1866_in_band (16 # 5)%Q) (And (piu1866_in_band (22 # 7)%Q)
  (And (piu1866_in_band (29 # 9)%Q) (And (piu1866_in_band (35 # 11)%Q)
  (And (piu1866_in_band (47 # 15)%Q) (And (piu1866_in_band (61 # 19)%Q)
       (piu1866_in_band (77 # 24)%Q)))))))).
Proof.
  repeat split; unfold piu1866_in_band; split; vm_compute; apply id_refl.
Defined.

(* ============================================================ *)
(* Section 9. Assumption audit: one line per statement face.    *)
(* ============================================================ *)

Print Assumptions piu1866_band_lo.
Print Assumptions piu1866_band_hi.
Print Assumptions piu1866_in_band.
Print Assumptions piu1866_qabs_shores.
Print Assumptions piu1866_band_cert.
Print Assumptions piu1866_band_kernel_windows.
Print Assumptions piu1866_in_band_Qred_iff.
Print Assumptions piu1866_band_bounds.
Print Assumptions piu1866_valve_R1.
Print Assumptions piu1866_valve_closed.
Print Assumptions piu1866_mirror_identity.
Print Assumptions piu1866_Qeq_mult_r.
Print Assumptions piu1866_Qeq_le_r.
Print Assumptions piu1866_Qeq_le_l.
Print Assumptions piu1866_valve_R1_mirror_facet.
Print Assumptions piu1866_valve_R1_40h48.
Print Assumptions piu1866_valve_R1_height.
Print Assumptions piu1866_band_spot_table.
